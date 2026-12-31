//! The workers' hot path (port of `run_export_job`, `finish_target!`, the chamber weights, `node_row` and
//! the WallRecorder of `src/derive.jl` and `src/shards.jl`): the same tables, rows and job states, so a
//! Rust worker and the Julia supervisors and workers share the data directory.
//!
//! Volume sums are exact in fixed point: a chamber weight is stored as ⌊w · 2^600⌋ (an error below
//! 2^−600 per chamber, against the certificate's tolerance of 1e−60); the `vsum.v` strings stay decimal,
//! readable by Julia's `parse(BigFloat, …)` at 512 bits.

use crate::canon::{self, Canonizer, Digest};
use crate::engine::{deform_edge, EdgeResult, EdgeStatus, EngineA, SeenWalls, TypeSet, WallCache, WallKind, Want};
use crate::fd::{self, FdInfo, Scaling};
use crate::gluing::GluingDatum;
use crate::graph::GGraph;
use crate::linalg::{lcm_upto, row_numerators};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use rusqlite::types::Value;
use rusqlite::{params, Connection, OptionalExtension, TransactionBehavior};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::time::{Duration, Instant};

// ------------------------------------------------------------------------------------------------
// control files, time stamps

/// The pid whose control files (stop_<pid>, pause_<pid>) this process obeys: its own, or its parent's when it
/// runs on behalf of a Julia finisher (`tm-worker finish-shard --control-pid`), which the supervisor knows.
static CONTROL_PID: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

pub fn set_control_pid(pid: u32) {
    CONTROL_PID.store(pid, std::sync::atomic::Ordering::Relaxed);
}

pub fn control_pid() -> u32 {
    match CONTROL_PID.load(std::sync::atomic::Ordering::Relaxed) {
        0 => std::process::id(),
        p => p,
    }
}

pub fn should_stop(dir: &str) -> bool {
    let c = Path::new(dir).join("control");
    c.join("stop_all").exists() || c.join(format!("stop_{}", control_pid())).exists()
}

pub fn wait_while_paused(dir: &str) {
    let p = Path::new(dir).join("control").join(format!("pause_{}", control_pid()));
    while p.exists() && !should_stop(dir) {
        std::thread::sleep(Duration::from_secs(2));
    }
}

pub fn pid_alive(pid: i64) -> bool {
    pid > 0 && Path::new(&format!("/proc/{pid}")).exists()
}

/// "HH:MM:SS" in local time (`_stamp`).
pub fn stamp() -> String {
    let t = unsafe { libc::time(std::ptr::null_mut()) };
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    unsafe { libc::localtime_r(&t, &mut tm) };
    format!("{:02}:{:02}:{:02}", tm.tm_hour, tm.tm_min, tm.tm_sec)
}

fn now() -> f64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs_f64()
}

// ------------------------------------------------------------------------------------------------
// volumes in fixed point

/// Fractional bits of the fixed-point volumes.
pub const FP_BITS: u64 = 600;

/// Cat_n.
pub fn catalan(n: u64) -> u64 {
    let mut c: u64 = 1;
    for k in 0..n {
        c = c * 2 * (2 * k + 1) / (k + 2);
    }
    c
}

/// The certificate's tolerance 1e−60, in fixed point (rounded down).
pub fn tolerance_fp() -> BigUint {
    (BigUint::from(1u8) << FP_BITS) / BigUint::from(10u8).pow(60)
}

/// A decimal string (`string(::BigFloat)` in Julia: `13.99…`, `1.5e-05`, …) as ⌊x · 2^600⌋.
pub fn parse_decimal_fp(s: &str) -> Result<BigUint, String> {
    let s = s.trim();
    if s.starts_with('-') {
        return Err(format!("negative volume {s}"));
    }
    let (mant, exp) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], s[i + 1..].parse::<i64>().map_err(|e| format!("{s}: {e}"))?),
        None => (s, 0),
    };
    let (ip, fp) = match mant.find('.') {
        Some(i) => (&mant[..i], &mant[i + 1..]),
        None => (mant, ""),
    };
    let digits: String = format!("{ip}{fp}");
    if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
        return Err(format!("not a decimal: {s}"));
    }
    let m = BigUint::parse_bytes(digits.as_bytes(), 10).unwrap();
    let e10 = exp - fp.len() as i64;
    let x = m << FP_BITS;
    Ok(if e10 >= 0 { x * BigUint::from(10u8).pow(e10 as u32) } else { x / BigUint::from(10u8).pow((-e10) as u32) })
}

/// ⌊x · 2^600⌋ as a decimal string with 180 fractional digits (exact to them), for `vsum.v`.
pub fn format_fp(x: &BigUint) -> String {
    let int = x >> FP_BITS;
    let frac = x - (&int << FP_BITS);
    let scaled = (frac * BigUint::from(10u8).pow(180)) >> FP_BITS;
    format!("{int}.{:0>180}", scaled.to_string())
}

/// ⌊w · 2^600⌋ for the chamber weight w = |Mult| · n · |det B| · L^m / (Π ds · Π_j σ_j), σ_j = Σ_e
/// B[e,j]·(L/ds_e) = L·s_j(A) (`chamber_weight`).
pub fn chamber_weight_fp(info: &FdInfo, n: usize, l: i64) -> BigUint {
    let b = &info.b;
    let m = b.cols as u32;
    let num = BigUint::from(info.mult.unsigned_abs()) * BigUint::from(n) * BigUint::from(info.det_b.unsigned_abs())
        * BigUint::from(l as u64).pow(m);
    let mut den = info.ds.iter().fold(BigUint::from(1u8), |a, &d| a * BigUint::from(d as u64));
    for j in 0..b.cols {
        let mut sigma: i64 = 0;
        for e in 0..b.rows {
            sigma += b.get(e, j) * (l / info.ds[e]);
        }
        assert!(sigma > 0, "zero column sum");
        den *= BigUint::from(sigma as u64);
    }
    (num << FP_BITS) / den
}

/// The sum of a shard's partial volume sums (`shard_volume`), in fixed point, and the number of chambers.
pub fn shard_volume(db: &Connection) -> Result<(BigUint, i64), String> {
    let mut st = db.prepare("SELECT n, v FROM vsum").map_err(|e| e.to_string())?;
    let mut s = BigUint::zero();
    let mut n = 0;
    let rows = st.query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?))).map_err(|e| e.to_string())?;
    for r in rows {
        let (k, v) = r.map_err(|e| e.to_string())?;
        s += parse_decimal_fp(&v)?;
        n += k;
    }
    Ok((s, n))
}

fn volume_f64(v: &BigUint) -> f64 {
    let int = v >> FP_BITS;
    let frac = v - (&int << FP_BITS);
    int.to_f64().unwrap() + (frac >> (FP_BITS - 52)).to_f64().unwrap() / (1u64 << 52) as f64
}

// ------------------------------------------------------------------------------------------------
// databases

const SHARD_SCHEMA: &[&str] = &[
    "PRAGMA journal_mode=WAL",
    "PRAGMA synchronous=NORMAL",
    "CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT)",
    "CREATE TABLE IF NOT EXISTS node(
        id INTEGER PRIMARY KEY,
        digest BLOB NOT NULL UNIQUE,   -- canonical form of X(φ), 16 bytes
        datum BLOB NOT NULL,           -- encode(M)
        mult INTEGER NOT NULL,         -- |Mult|
        D INTEGER, lT INTEGER, tripods INTEGER, cycdil INTEGER, depth INTEGER,
        state INTEGER NOT NULL DEFAULT 0,   -- 0 frontier, 1 claimed, 2 done
        worker INTEGER,
        inH INTEGER NOT NULL DEFAULT 1,     -- 1: of the shard's type; 0: transit node of another type
        detour INTEGER NOT NULL DEFAULT 0)  -- number of steps since the last node of the shard's type",
    "CREATE INDEX IF NOT EXISTS node_open ON node(state) WHERE state < 2",
    "CREATE TABLE IF NOT EXISTS anomaly(id INTEGER PRIMARY KEY, node INTEGER, text TEXT)",
    "CREATE TABLE IF NOT EXISTS progress(t REAL, worker INTEGER, processed INTEGER, nodes INTEGER,
        walls INTEGER, unbalanced INTEGER)",
    "CREATE TABLE IF NOT EXISTS vsum(job INTEGER PRIMARY KEY, n INTEGER, v TEXT)",
    "CREATE TABLE IF NOT EXISTS nc(id INTEGER PRIMARY KEY, n INTEGER)",
    "CREATE TABLE IF NOT EXISTS nwall(id INTEGER PRIMARY KEY, n INTEGER)",
];

fn exec_all(db: &Connection, stmts: &[&str]) -> Result<(), String> {
    for s in stmts {
        // PRAGMAs return a row; step every statement to completion
        let mut st = db.prepare(s).map_err(|e| format!("{s}: {e}"))?;
        let mut q = st.query([]).map_err(|e| format!("{s}: {e}"))?;
        while q.next().map_err(|e| e.to_string())?.is_some() {}
    }
    Ok(())
}

/// The digest version of a data directory: its file DIGEST_VERSION (absent = 1).
pub fn dir_digest_version(dir: &str) -> u8 {
    std::fs::read_to_string(Path::new(dir).join("DIGEST_VERSION")).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(1)
}

fn meta_value(db: &Connection, key: &str) -> Option<String> {
    db.query_row("SELECT value FROM meta WHERE key=?1", [key], |r| r.get(0)).optional().ok().flatten()
}

/// A shard opened for work (`open_db` with the shard and derived schemas), refused if its digest
/// version differs from `version` (`check_digest_version!`); a new, empty shard is stamped.
pub fn open_shard(path: &Path, version: u8) -> Result<Connection, String> {
    // the data directory's version too (`<dir>/d<d>/<hex>.sqlite`), as check_digest_version!
    if let Some(dir) = path.parent().and_then(|p| p.parent()) {
        let dv = dir_digest_version(&dir.to_string_lossy());
        if dv != version {
            return Err(format!("{}: its data directory has digest version {dv}, this process {version}", path.display()));
        }
    }
    let db = Connection::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // 300 s, as open_db's 5 minutes: with one commit per job, a worker inserting a job's rows into a shard on a busy
    // disk can hold the write lock for over a minute
    db.busy_timeout(Duration::from_secs(300)).map_err(|e| e.to_string())?;
    exec_all(&db, SHARD_SCHEMA)?;
    exec_all(&db, &["PRAGMA cache_size=-131072"])?;
    // TM_WAL_AUTOCHECKPOINT (pages; SQLite's default 1000 = 4 MB): a larger value means fewer checkpoints and fsyncs,
    // and a page updated by many commits reaches the database file once per checkpoint.
    // <dir>/control/wal_autocheckpoint, read at every open, overrides it (for the SSD's wear: a larger
    // window writes a page that many commits change to the database file fewer times)
    let ctl = path.parent().and_then(|p| p.parent()).map(|d| d.join("control").join("wal_autocheckpoint"));
    let ctl_n = ctl.and_then(|f| std::fs::read_to_string(f).ok()).and_then(|v| v.trim().parse::<u32>().ok());
    if let Some(n) = ctl_n.or_else(|| std::env::var("TM_WAL_AUTOCHECKPOINT").ok().and_then(|v| v.trim().parse::<u32>().ok())) {
        exec_all(&db, &[format!("PRAGMA wal_autocheckpoint={n}").as_str()])?;
    }
    match meta_value(&db, "digest_version") {
        None => {
            let empty: bool = db.query_row("SELECT 1 FROM node LIMIT 1", [], |_| Ok(())).optional().map_err(|e| e.to_string())?.is_none();
            if empty {
                db.execute("INSERT OR REPLACE INTO meta(key, value) VALUES ('digest_version', ?1)", [version.to_string()])
                    .map_err(|e| e.to_string())?;
            } else if version != 1 {
                return Err(format!("{} has digest version 1, this process {version}: migrate it first", path.display()));
            }
        }
        Some(v) => {
            if v != version.to_string() {
                return Err(format!("{} has digest version {v}, this process {version}: migrate it first", path.display()));
            }
        }
    }
    Ok(db)
}

pub fn open_rw(path: &Path) -> Result<Connection, String> {
    let db = Connection::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    db.busy_timeout(Duration::from_secs(60)).map_err(|e| e.to_string())?;
    Ok(db)
}

fn open_ro(path: &Path) -> Result<Connection, String> {
    let db = Connection::open_with_flags(path, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    db.busy_timeout(Duration::from_secs(60)).map_err(|e| e.to_string())?;
    Ok(db)
}

/// `with_transaction`: BEGIN IMMEDIATE … COMMIT, rolled back on error.
fn with_tx<T>(db: &mut Connection, f: impl FnOnce(&rusqlite::Transaction) -> Result<T, String>) -> Result<T, String> {
    let tx = db.transaction_with_behavior(TransactionBehavior::Immediate).map_err(|e| e.to_string())?;
    let r = f(&tx)?;
    tx.commit().map_err(|e| e.to_string())?;
    Ok(r)
}

/// `_dbint`: an INTEGER when it fits in Int64, else TEXT.
fn dbint_i128(x: i128) -> Value {
    if x >= i64::MIN as i128 && x <= i64::MAX as i128 { Value::Integer(x as i64) } else { Value::Text(x.to_string()) }
}

// ------------------------------------------------------------------------------------------------
// node rows

/// The columns of a new node (`node_row`): digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour.
pub struct NodeRow {
    pub values: Vec<Value>,
}

pub fn node_row(m: &GluingDatum, g: usize, digest: &Digest, depth: i64, inh: i64, detour: i64) -> Result<(NodeRow, FdInfo), String> {
    let info = fd::fd_analyze(m, g).ok_or_else(|| format!("not full-dimensional: {m:?}"))?;
    let d = match fd::row_scaling(&info) {
        Scaling::Small(x) => dbint_i128(x),
        Scaling::Big(b) => Value::Text(b.to_string()),
    };
    let cyc = fd::has_cycle_dilation(&info);
    let values = vec![
        Value::Blob(digest.to_vec()),
        Value::Blob(m.encode()),
        dbint_i128(info.mult.abs()),
        d,
        Value::Integer(info.lt as i64),
        Value::Integer(fd::tripod_blocks(m, &info) as i64),
        Value::Integer(cyc as i64),
        Value::Integer(depth),
        Value::Integer(inh),
        Value::Integer(detour),
    ];
    Ok((NodeRow { values }, info))
}

// ------------------------------------------------------------------------------------------------
// wall records (walls_notable.sqlite)

const WALL_SCHEMA: &[&str] = &[
    "PRAGMA journal_mode=WAL",
    "CREATE TABLE IF NOT EXISTS wall_hist(d INTEGER, type INTEGER, kind TEXT, mult INTEGER, shape TEXT, n INTEGER,
        PRIMARY KEY(d, type, kind, mult, shape))",
    "CREATE TABLE IF NOT EXISTS notable_wall(digest BLOB PRIMARY KEY, d INTEGER, kind TEXT, mult INTEGER, shape TEXT,
        nch INTEGER, valw INTEGER, label TEXT, datum BLOB, chambers TEXT, from_type INTEGER, edge INTEGER, t REAL,
        digest_version INTEGER DEFAULT 1)",
];

/// Counts walls by (kind, multiplicity, shape) and keeps the notable ones (`WallRecorder`).
pub struct WallRecorder {
    dir: String,
    d: i64,
    ty: i64,
    version: u8,
    hist: HashMap<(String, i64, String), i64>,
    notable: Vec<Vec<Value>>,
    last: Instant,
    failed: bool,
}

/// (kind, multiplicity, shape) of a computed wall (`wall_stats`).
pub fn wall_stats(res: &EdgeResult) -> (String, i64, String) {
    let w = res.wall.as_ref().unwrap();
    let uniq: Vec<_> = res.uniq.iter().map(|&i| &res.chambers[i]).collect();
    match w.kind {
        WallKind::N => {
            let tc: Vec<usize> = (1..=3).map(|j| uniq.iter().filter(|c| c.ctype == j).count()).collect();
            let m: i128 = uniq.iter().filter(|c| c.ctype == 1).map(|c| c.mult.abs()).sum();
            ("N".into(), m as i64, format!("{},{},{}", tc[0], tc[1], tc[2]))
        }
        WallKind::T => {
            let p = uniq.iter().filter(|c| c.sign > 0).count();
            let q = uniq.iter().filter(|c| c.sign < 0).count();
            let m: i128 = uniq.iter().filter(|c| c.sign > 0).map(|c| c.mult.abs()).sum();
            ("T".into(), m as i64, format!("{p},{q}"))
        }
        WallKind::X => ("X".into(), 0, "?".into()),
    }
}

impl WallRecorder {
    pub fn new(dir: &str, d: usize, ty: i64, version: u8) -> Self {
        WallRecorder { dir: dir.into(), d: d as i64, ty, version, hist: HashMap::new(), notable: Vec::new(), last: Instant::now(), failed: false }
    }

    /// Count a wall just computed (status ok) and keep it if notable (`record_wall!`).
    pub fn record(&mut self, e: &mut EngineA, res: &mut EdgeResult, edge: i64) {
        if self.failed {
            return;
        }
        let (k, m, shape) = wall_stats(res);
        *self.hist.entry((k.clone(), m, shape.clone())).or_insert(0) += 1;
        let big = k == "N" && shape.split(',').filter_map(|x| x.parse::<i64>().ok()).max().unwrap_or(0) >= 3;
        if m >= 3 || big {
            let wd = res.wall_digest(e);
            let w = res.wall.as_ref().unwrap();
            let chs: Vec<String> = res
                .uniq
                .iter()
                .map(|&i| {
                    let c = &res.chambers[i];
                    let hex = c.digest.map_or("0".to_string(), |d| format!("{:x}", u128::from_le_bytes(d)));
                    format!("{hex}:{}:{}:{}", c.ctype, c.sign, c.mult)
                })
                .collect();
            let label = format!("({}, :{}, {}, {})", w.label.0, w.label.1.as_str(), w.label.2, w.label.3);
            self.notable.push(vec![
                Value::Blob(wd.to_vec()),
                Value::Integer(self.d),
                Value::Text(k),
                Value::Integer(m),
                Value::Text(shape),
                Value::Integer(res.uniq.len() as i64),
                Value::Integer(res.valw as i64),
                Value::Text(label),
                Value::Blob(w.m0.encode()),
                Value::Text(chs.join(";")),
                Value::Integer(self.ty),
                Value::Integer(edge),
                Value::Real(now()),
                Value::Integer(self.version as i64),
            ]);
        }
        if self.last.elapsed() > Duration::from_secs(120) {
            self.flush();
        }
    }

    /// `flush_walls!`; never lets an error reach the caller.
    pub fn flush(&mut self) {
        if self.failed || (self.hist.is_empty() && self.notable.is_empty()) {
            self.last = Instant::now();
            return;
        }
        let r = (|| -> Result<(), String> {
            let mut db = open_rw(&Path::new(&self.dir).join("walls_notable.sqlite"))?;
            exec_all(&db, WALL_SCHEMA)?;
            let cols: Vec<String> = db
                .prepare("PRAGMA table_info(notable_wall)")
                .map_err(|e| e.to_string())?
                .query_map([], |r| r.get(1))
                .map_err(|e| e.to_string())?
                .collect::<Result<_, _>>()
                .map_err(|e| e.to_string())?;
            if !cols.iter().any(|c| c == "digest_version") {
                db.execute("ALTER TABLE notable_wall ADD COLUMN digest_version INTEGER DEFAULT 1", []).map_err(|e| e.to_string())?;
            }
            let notable = std::mem::take(&mut self.notable);
            let hist = std::mem::take(&mut self.hist);
            with_tx(&mut db, |tx| {
                for x in &notable {
                    tx.execute("INSERT OR IGNORE INTO notable_wall(digest, d, kind, mult, shape, nch, valw, label, datum, chambers,
                        from_type, edge, t, digest_version) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13,?14)",
                        rusqlite::params_from_iter(x.iter()))
                        .map_err(|e| e.to_string())?;
                }
                for ((k, m, sh), n) in &hist {
                    tx.execute("INSERT INTO wall_hist(d, type, kind, mult, shape, n) VALUES (?1,?2,?3,?4,?5,?6)
                        ON CONFLICT(d, type, kind, mult, shape) DO UPDATE SET n = n + excluded.n",
                        params![self.d, self.ty, k, m, sh, n])
                        .map_err(|e| e.to_string())?;
                }
                Ok(())
            })
        })();
        if let Err(e) = r {
            self.failed = true;
            eprintln!("{} wall recording disabled for this process: {e}", stamp());
        }
        self.last = Instant::now();
    }
}

// ------------------------------------------------------------------------------------------------
// the type graph and the catalogue

fn parse_edges(s: &str) -> Vec<(usize, usize)> {
    // "[(1, 2), (3, 3), …]", 1-based
    let mut out = Vec::new();
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'(' {
            let close = s[i..].find(')').map(|k| i + k).expect("unbalanced edge list");
            let mut it = s[i + 1..close].split(',').map(|x| x.trim().parse::<usize>().expect("edge list"));
            out.push((it.next().unwrap() - 1, it.next().unwrap() - 1));
            i = close;
        }
        i += 1;
    }
    out
}

/// Claim the next pending job atomically, or None (`claim_job!`). A job created less than `hold_s` seconds ago that
/// writes to a type in the table parked (partial shards moved to an external disk) is passed over: it waits, while the
/// worker takes the next job, until the shard is back on the SSD; older ones run anyway, on the drive the shard is on.
/// The age test comes first, so the old jobs, nearly
/// all of the queue, are not looked up in job_target.
pub fn claim_job(tg: &Connection, lane: i64, hold_s: f64) -> Result<Option<i64>, String> {
    let t = now();
    tg.query_row("UPDATE job SET status='running', worker=?1, started=?2 WHERE id =
        (SELECT id FROM job WHERE status='pending' AND (coalesce(created, 0) <= ?4 OR NOT EXISTS
            (SELECT 1 FROM job_target jt JOIN parked p ON p.type = jt.type WHERE jt.job = job.id))
         ORDER BY (coalesce(lane, 0) != ?3), priority, id LIMIT 1) RETURNING id",
        params![std::process::id() as i64, t, lane, t - hold_s.max(0.0)], |r| r.get(0))
        .optional()
        .map_err(|e| e.to_string())
}

/// Seconds a young job on a parked type waits (`claim_job`): shards/control/parked_hold, read before each claim;
/// default 1800, 0 for no hold.
pub fn parked_hold(dir: &str) -> f64 {
    std::fs::read_to_string(Path::new(dir).join("control").join("parked_hold")).ok()
        .and_then(|v| v.trim().parse::<f64>().ok()).filter(|v| *v >= 0.0).unwrap_or(1800.0)
}

/// The type graph, with the columns added over time (`open_typegraph`; the tables exist already).
pub fn open_typegraph(dir: &str) -> Result<Connection, String> {
    let db = open_rw(&Path::new(dir).join("typegraph.sqlite"))?;
    for (table, col, sql) in [
        ("job", "lane", "ALTER TABLE job ADD COLUMN lane INTEGER DEFAULT 0"),
        ("target", "worker", "ALTER TABLE target ADD COLUMN worker INTEGER"),
        ("exported", "allfaces", "ALTER TABLE exported ADD COLUMN allfaces INTEGER"),
    ] {
        let cols: Vec<String> = db
            .prepare(&format!("PRAGMA table_info({table})"))
            .map_err(|e| e.to_string())?
            .query_map([], |r| r.get(1))
            .map_err(|e| e.to_string())?
            .collect::<Result<_, _>>()
            .map_err(|e| e.to_string())?;
        if !cols.iter().any(|c| c == col) {
            db.execute(sql, []).map_err(|e| e.to_string())?;
        }
    }
    // the table parked (claim_job), created here too so that a claim never fails on a missing one
    let have: Option<i64> = db.query_row("SELECT 1 FROM sqlite_master WHERE type='table' AND name='parked'", [], |r| r.get(0))
        .optional().map_err(|e| e.to_string())?;
    if have.is_none() {
        db.execute("CREATE TABLE IF NOT EXISTS parked(type INTEGER PRIMARY KEY, shard INTEGER, t REAL)", [])
            .map_err(|e| e.to_string())?;
    }
    Ok(db)
}

// ------------------------------------------------------------------------------------------------
// export jobs (transfer)

#[derive(Debug, Default)]
pub struct JobStats {
    pub scanned: i64,
    pub walls: i64,
    pub found: i64,
    pub inserted: i64,
    pub anomalies: i64,
    pub complete: bool,
    pub seconds: f64,
}

struct Target {
    db: Connection,
    buf: Vec<(NodeRow, usize, BigUint, usize)>,
    anoms: Vec<String>,
    seen: HashSet<Digest>,
}

/// Scan the source chambers of the job; for each N wall on a face of the plan, compute the wall and insert
/// the chambers of the target types (with their weights, labelled versions and boundary walls) into the
/// target shards (`run_export_job`). Partial volume sums are committed with the chambers, so a job
/// interrupted and run again counts every chamber once.
pub fn run_export_job(dir: &str, jid: i64, version: u8, stop: &dyn Fn() -> bool, flush_every: i64) -> Result<JobStats, String> {
    let tg = open_typegraph(dir)?;
    let (source, source_type, plan_s, id_from, id_to): (i64, i64, String, i64, i64) = tg
        .query_row("SELECT source, source_type, plan, id_from, id_to FROM job WHERE id=?1", [jid], |r| {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?))
        })
        .map_err(|e| format!("job {jid}: {e}"))?;
    // plan: "e:t1,t2;e:t3" with 1-based reference edges
    let mut plan: HashMap<usize, Vec<i64>> = HashMap::new();
    for part in plan_s.split(';').filter(|p| !p.is_empty()) {
        let (e, ts) = part.split_once(':').ok_or("bad plan")?;
        let mut v: Vec<i64> = ts.split(',').map(|t| t.parse().unwrap()).collect();
        v.sort();
        v.dedup();
        plan.insert(e.parse().unwrap(), v);
    }
    let mut targets: Vec<i64> = plan.values().flatten().copied().collect();
    targets.sort();
    targets.dedup();
    // a target being compressed (status 'compressing') must not be opened for
    // writing until its compressed copy has replaced it: wait (the swap takes seconds to a few minutes)
    let tlist = targets.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(",");
    let waited = Instant::now();
    loop {
        let n: i64 = tg.query_row(&format!("SELECT count(*) FROM target WHERE type IN ({tlist}) AND status='compressing'"), [],
            |r| r.get(0)).map_err(|e| e.to_string())?;
        if n == 0 || stop() || waited.elapsed().as_secs() > 1800 {
            break;
        }
        std::thread::sleep(Duration::from_secs(5));
    }
    let mut shardof: HashMap<i64, i64> = HashMap::new();
    {
        let mut st = tg.prepare(&format!("SELECT type, shard FROM target WHERE type IN ({})",
            targets.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(","))).map_err(|e| e.to_string())?;
        for r in st.query_map([], |r| Ok((r.get(0)?, r.get(1)?))).map_err(|e| e.to_string())? {
            let (t, s) = r.map_err(|e| e.to_string())?;
            shardof.insert(t, s);
        }
    }
    // a target handed over to another machine meanwhile has no target row any more
    let mut gone: Vec<i64> = targets.iter().copied().filter(|t| !shardof.contains_key(t)).collect();
    // a target certified complete meanwhile is left out too: the volume certificate says all its chambers
    // are known, so the job would only look them up. certify_targets! drops it
    // from job_target, but the plan string read here keeps it
    {
        let mut st = tg.prepare(&format!("SELECT type FROM target WHERE type IN ({tlist}) AND status='complete'"))
            .map_err(|e| e.to_string())?;
        for r in st.query_map([], |r| r.get::<_, i64>(0)).map_err(|e| e.to_string())? {
            gone.push(r.map_err(|e| e.to_string())?);
        }
    }
    if !gone.is_empty() {
        for v in plan.values_mut() {
            v.retain(|t| !gone.contains(t));
        }
        plan.retain(|_, v| !v.is_empty());
        targets.retain(|t| !gone.contains(t));
        if targets.is_empty() {
            return Ok(JobStats { complete: true, ..Default::default() });
        }
    }
    let mut ty: HashMap<i64, (i64, Vec<u8>, String, i64)> = HashMap::new();
    {
        let ids: Vec<String> = targets.iter().chain(std::iter::once(&source_type)).map(|t| t.to_string()).collect();
        let mut st = tg.prepare(&format!("SELECT id, g, hdigest, edges, autE FROM type WHERE id IN ({})", ids.join(",")))
            .map_err(|e| e.to_string())?;
        for r in st.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?))).map_err(|e| e.to_string())? {
            let (id, g, h, e, a): (i64, i64, Vec<u8>, String, i64) = r.map_err(|e| e.to_string())?;
            ty.insert(id, (g, h, e, a));
        }
    }
    drop(tg);
    let want: HashMap<Digest, i64> = targets.iter().map(|&t| (ty[&t].1.as_slice().try_into().unwrap(), t)).collect();
    let (g, _, ref_edges_s, _) = ty[&source_type].clone();
    let g = g as usize;
    let d = g / 2 + 1;
    let nh = 2 * g - 2;
    let l = lcm_upto(d);
    let mut wrec = WallRecorder::new(dir, d, source_type, version);
    let ref_edges = parse_edges(&ref_edges_s);
    let mut cz = Canonizer::new();
    let cref = cz.v1(&canon::multigraph(nh, &ref_edges), false);
    let ref_lab = cz.lab().to_vec();
    let cat = open_ro(&Path::new(dir).join("catalog.sqlite"))?;
    let mut files: HashMap<i64, String> = HashMap::new();
    {
        let ids: Vec<String> = shardof.values().chain(std::iter::once(&source)).map(|s| s.to_string()).collect();
        let mut st = cat.prepare(&format!("SELECT id, file FROM shard WHERE id IN ({})", ids.join(","))).map_err(|e| e.to_string())?;
        for r in st.query_map([], |r| Ok((r.get(0)?, r.get(1)?))).map_err(|e| e.to_string())? {
            let (id, f): (i64, String) = r.map_err(|e| e.to_string())?;
            files.insert(id, f);
        }
    }
    drop(cat);
    let src_path = Path::new(dir).join(&files[&source]);
    if !src_path.is_file() {
        // a complete source whose live file was deleted after this job was planned
        return Ok(JobStats { complete: true, ..Default::default() });
    }
    let mut tdb: HashMap<i64, Target> = HashMap::new();
    let open_target = |t: i64| -> Result<Target, String> {
        Ok(Target { db: open_shard(&Path::new(dir).join(&files[&shardof[&t]]), version)?, buf: Vec::new(), anoms: Vec::new(), seen: HashSet::new() })
    };
    let src = open_ro(&src_path)?;
    let src_has_meta = src.query_row("SELECT 1 FROM sqlite_master WHERE type='table' AND name='meta'", [], |_| Ok(()))
        .optional().map_err(|e| e.to_string())?.is_some();
    if src_has_meta {
        let v = meta_value(&src, "digest_version").unwrap_or("1".into());
        if v != version.to_string() {
            return Err(format!("source {} has digest version {v}, this process {version}", files[&source]));
        }
    }
    let srcrows: Vec<(Vec<u8>, Vec<u8>)> = src
        .prepare("SELECT datum, digest FROM node WHERE inH=1 AND id BETWEEN ?1 AND ?2")
        .map_err(|e| e.to_string())?
        .query_map([id_from, id_to], |r| Ok((r.get(0)?, r.get(1)?)))
        .map_err(|e| e.to_string())?
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    drop(src);
    let mut e = EngineA::new(g, version);
    e.collect_aut = true;
    let mut st = JobStats::default();
    let t0 = Instant::now();
    let tset = {
        let types: Vec<(i64, Digest, usize, Vec<(usize, usize)>)> = targets
            .iter()
            .map(|&t| (t, ty[&t].1.as_slice().try_into().unwrap(), nh, parse_edges(&ty[&t].2)))
            .collect();
        TypeSet::new(&mut cz, &types)?
    };
    let flush_target = |t: i64, tg: &mut Target, st: &mut JobStats| -> Result<(), String> {
        if tg.buf.is_empty() && tg.anoms.is_empty() {
            return Ok(());
        }
        let mut buf = std::mem::take(&mut tg.buf);
        // with control/sort_batch: insert in digest order, so that consecutive inserts walk the
        // digest index (UNIQUE on a random key) from left to right and rows that share an index page fill it together
        if Path::new(dir).join("control").join("sort_batch").exists() {
            buf.sort_unstable_by(|a, b| match (&a.0.values[0], &b.0.values[0]) {
                (rusqlite::types::Value::Blob(x), rusqlite::types::Value::Blob(y)) => x.cmp(y),
                _ => std::cmp::Ordering::Equal,
            });
        }
        let anoms = std::mem::take(&mut tg.anoms);
        let k = with_tx(&mut tg.db, |tx| {
            let mut k = 0i64;
            let mut s = BigUint::zero();
            {
                let mut ins = tx.prepare_cached("INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour, state)
                    VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,3) ON CONFLICT(digest) DO NOTHING RETURNING id").map_err(|e| e.to_string())?;
                let mut nc = tx.prepare_cached("INSERT OR REPLACE INTO nc(id, n) VALUES (?1, ?2)").map_err(|e| e.to_string())?;
                let mut nw = tx.prepare_cached("INSERT OR REPLACE INTO nwall(id, n) VALUES (?1, ?2)").map_err(|e| e.to_string())?;
                for (row, n, w, nb) in &buf {
                    let id: Option<i64> = ins.query_row(rusqlite::params_from_iter(row.values.iter()), |r| r.get(0)).optional()
                        .map_err(|e| e.to_string())?;
                    if let Some(id) = id {
                        nc.execute(params![id, *n as i64]).map_err(|e| e.to_string())?;
                        nw.execute(params![id, *nb as i64]).map_err(|e| e.to_string())?;
                        s += w;
                        k += 1;
                    }
                }
            }
            for a in &anoms {
                tx.execute("INSERT INTO anomaly(node, text) VALUES (0, ?1)", [a]).map_err(|e| e.to_string())?;
            }
            let old: Option<(i64, String)> = tx.query_row("SELECT n, v FROM vsum WHERE job=?1", [jid], |r| Ok((r.get(0)?, r.get(1)?)))
                .optional().map_err(|e| e.to_string())?;
            match old {
                None => tx.execute("INSERT INTO vsum(job, n, v) VALUES (?1,?2,?3)", params![jid, k, format_fp(&s)]),
                Some((n0, v0)) => tx.execute("UPDATE vsum SET n=?1, v=?2 WHERE job=?3",
                    params![n0 + k, format_fp(&(parse_decimal_fp(&v0)? + &s)), jid]),
            }
            .map_err(|e| e.to_string())?;
            Ok(k)
        })?;
        let _ = t;
        st.inserted += k;
        Ok(())
    };
    for (datum, digb) in &srcrows {
        let m = GluingDatum::decode(datum).map_err(|e| format!("{e:?}"))?;
        let dg: Digest = digb.as_slice().try_into().map_err(|_| "digest of the wrong size")?;
        let gg = GGraph::analyze(&m);
        let (n1, e1) = gg.h_edge_list();
        let c1 = cz.v1(&canon::multigraph(n1, &e1), false);
        if c1.digest != cref.digest {
            return Err(format!("source chamber of the wrong type in job {jid}"));
        }
        // ψ: canonical isomorphism H(source) → the reference H (`isomorphism_from`)
        let lab1 = cz.lab().to_vec();
        let mut psi = vec![0usize; lab1.len()];
        for k in 0..lab1.len() {
            psi[lab1[k] as usize] = ref_lab[k] as usize;
        }
        let r = row_numerators(&gg, m.ne, l);
        for i in 0..r.rows {
            let nzs: Vec<usize> = (0..r.cols).filter(|&j| r.get(i, j) != 0).collect();
            if nzs.len() != 1 {
                continue;
            }
            let col = nzs[0];
            let eref = psi[n1 + i] - nh + 1; // 1-based reference edge, as in the plan
            let Some(ptargets) = plan.get(&eref) else { continue };
            let mut res = deform_edge(&mut e, &m, col, &dg, SeenWalls::None, Want::TypeSet(&tset));
            if res.status != EdgeStatus::Ok {
                continue;
            }
            st.walls += 1;
            wrec.record(&mut e, &mut res, eref as i64);
            if !res.balanced {
                let t0 = ptargets[0];
                if !tdb.contains_key(&t0) {
                    tdb.insert(t0, open_target(t0)?);
                }
                tdb.get_mut(&t0).unwrap().anoms.push(format!("unbalanced wall from source shard {source}: {}", res.balance_detail));
            }
            for &ci in &res.uniq {
                let ch = &res.chambers[ci];
                let Some(cd) = ch.digest else { continue };
                let t = want[&ch.htype.expect("type computed with the digest")];
                st.found += 1;
                if !tdb.contains_key(&t) {
                    tdb.insert(t, open_target(t)?);
                }
                let tt = tdb.get_mut(&t).unwrap();
                if !tt.seen.insert(cd) {
                    continue;
                }
                let exists = tt.db.query_row("SELECT 1 FROM node WHERE digest=?1", [&cd[..]], |_| Ok(())).optional()
                    .map_err(|e| e.to_string())?.is_some();
                if exists {
                    continue;
                }
                let mn = crate::blowup::dtm_to_gluing(&ch.tp, &ch.gp, d)?;
                let (row, info) = node_row(&mn, g, &cd, 0, 1, 0)?;
                let viol = fd::fd_property_violations(&mn, &info);
                if !viol.is_empty() {
                    tt.anoms.push(format!("FD property violations {viol:?}"));
                    st.anomalies += 1;
                }
                let aut_e = ty[&t].3 as usize;
                let a = ch.aut_e.expect("aut collected with the digest");
                let n = if aut_e == 1 { 1 } else { assert_eq!(aut_e % a, 0, "|Aut_E(φ)| does not divide |Aut_E(H)|"); aut_e / a };
                let w = chamber_weight_fp(&info, n, l);
                tt.buf.push((row, n, w, fd::boundary_wall_count(&info)));
            }
        }
        st.scanned += 1;
        if st.scanned % flush_every == 0 {
            for (t, tt) in tdb.iter_mut() {
                flush_target(*t, tt, &mut st)?;
            }
            wait_while_paused(dir);
            if stop() {
                break;
            }
        }
    }
    for (t, tt) in tdb.iter_mut() {
        flush_target(*t, tt, &mut st)?;
    }
    drop(tdb);
    wrec.flush();
    st.complete = st.scanned == srcrows.len() as i64;
    st.seconds = t0.elapsed().as_secs_f64();
    Ok(st)
}

// ------------------------------------------------------------------------------------------------
// finishing a stalled target

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FinishStatus {
    Complete,
    Exhausted,
    Error,
    Stopped,
}

impl FinishStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            FinishStatus::Complete => "complete",
            FinishStatus::Exhausted => "exhausted",
            FinishStatus::Error => "error",
            FinishStatus::Stopped => "stopped",
        }
    }
}

pub struct FinishResult {
    pub status: FinishStatus,
    pub explored_new: i64,
    pub explored_entries: i64,
    pub found: i64,
    pub walls: i64,
    pub volume: f64,
    pub seconds: f64,
}

struct Xorshift(u64);
impl Xorshift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Whether a command line (`/proc/<pid>/cmdline`, NUL-separated) is a `tm-worker finish-shard` on this `dir` and
/// `shard`. A claim's pid may since have been reused, by a process whose command line names tm-worker too, and a
/// finisher waiting on such a pid would stall for hours.
fn is_finisher_cmdline(cmdline: &[u8], dir: &str, shard: i64) -> bool {
    let args: Vec<String> = cmdline.split(|&b| b == 0).map(|a| String::from_utf8_lossy(a).into_owned()).collect();
    let val = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1));
    args.iter().any(|a| a == "finish-shard")
        && val("--shard").and_then(|s| s.parse::<i64>().ok()) == Some(shard)
        && val("--dir").is_some_and(|d| {
            Path::new(d) == Path::new(dir)
                || matches!((std::fs::canonicalize(d), std::fs::canonicalize(dir)), (Ok(a), Ok(b)) if a == b)
        })
}

/// A finisher process on this shard, not just any process with that pid.
fn finisher_alive(pid: i64, dir: &str, shard: i64) -> bool {
    pid > 0 && std::fs::read(format!("/proc/{pid}/cmdline")).is_ok_and(|c| is_finisher_cmdline(&c, dir, shard))
}

/// Claims (state 1) of finishers that no longer run go back to state 0. Returns the number of claims released and
/// whether another live finisher holds claims on the shard.
fn release_dead_claims(db: &mut Connection, me: i64, dir: &str, shard: i64) -> Result<(usize, bool), String> {
    with_tx(db, |tx| {
        let pids: Vec<i64> = tx.prepare("SELECT DISTINCT worker FROM node WHERE state=1 AND state < 2").map_err(|e| e.to_string())?
            .query_map([], |r| r.get(0)).map_err(|e| e.to_string())?.collect::<Result<_, _>>().map_err(|e| e.to_string())?;
        let (mut n, mut live) = (0usize, false);
        for p in pids {
            if p == me {
                continue;
            }
            if finisher_alive(p, dir, shard) {
                live = true;
                continue;
            }
            n += tx.execute("UPDATE node SET state=0, worker=NULL WHERE state=1 AND state < 2 AND worker=?1", [p]).map_err(|e| e.to_string())?;
        }
        Ok((n, live))
    })
}

/// Adds `k` new chambers of total weight `s` to the finishers' row of `vsum` (job -1), inside the caller's write
/// transaction. Several finishers can work on one shard (helpers), so each one adds to the row as it stands: a
/// finisher that wrote its own running total would erase a helper's share.
fn add_finisher_vsum(tx: &rusqlite::Transaction, k: i64, s: &BigUint) -> Result<(), String> {
    if k == 0 {
        return Ok(());
    }
    let old: Option<(i64, String)> = tx.query_row("SELECT n, v FROM vsum WHERE job=-1", [], |r| Ok((r.get(0)?, r.get(1)?)))
        .optional().map_err(|e| e.to_string())?;
    let (n, v) = match old {
        None => (0i64, BigUint::zero()),
        Some((n, v)) => (n, parse_decimal_fp(&v)?),
    };
    tx.execute("INSERT OR REPLACE INTO vsum(job, n, v) VALUES (-1, ?1, ?2)", params![n + k, format_fp(&(&v + s))])
        .map_err(|e| e.to_string())?;
    Ok(())
}

/// Finish a transfer target whose volume stalled below Cat_{g/2} by exploring outward from its gap
/// (`finish_target!`): found chambers are explored first; the transferred chambers (state 3) enter the
/// frontier `entries` at a time, in a random order (`seed`), only when the frontier is empty. Every new
/// chamber is stored with its labelled versions (nc), boundary walls (nwall) and weight (vsum row -1); the
/// exploration stops as soon as the volume reaches Cat_{g/2}. `seeds` (datums, e.g. a fibre's points) are
/// stored first, as frontier. Several finishers may run on one shard at once: nodes are
/// claimed in atomic batches, inserts count only when the row is new, and each adds to vsum row -1.
#[allow(clippy::too_many_arguments)]
pub fn finish_target(dir: &str, shard_id: i64, version: u8, seed: u64, batch: i64, entries: usize, shared_cache: bool,
    seeds: &[GluingDatum], stop: &dyn Fn() -> bool, progress_every: f64) -> Result<FinishResult, String> {
    let cat = open_ro(&Path::new(dir).join("catalog.sqlite"))?;
    let (d, file, hdig): (i64, String, Vec<u8>) = cat
        .query_row("SELECT d, file, hdigest FROM shard WHERE id=?1", [shard_id], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
        .map_err(|e| format!("shard {shard_id}: {e}"))?;
    drop(cat);
    let d = d as usize;
    let g = 2 * d - 2;
    let l = lcm_upto(d);
    let cfp = BigUint::from(catalan((g / 2) as u64)) << FP_BITS;
    let tol = tolerance_fp();
    let hd: Digest = hdig.as_slice().try_into().map_err(|_| "hdigest of the wrong size")?;
    let tgdb = open_typegraph(dir)?;
    let (aut_e, tyid, tedges): (i64, i64, String) = tgdb
        .query_row("SELECT autE, id, edges FROM type WHERE hdigest=?1", [&hdig], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
        .map_err(|e| e.to_string())?;
    drop(tgdb);
    let aut_e = aut_e as usize;
    let mut db = open_shard(&Path::new(dir).join(&file), version)?;
    let mut e = EngineA::new(g, version);
    e.collect_aut = true;
    let tset = TypeSet::new(&mut e.canon, &[(tyid, hd, 2 * g - 2, parse_edges(&tedges))])?;
    if shared_cache {
        return Err("the shared /dev/shm wall cache is not ported: use --private-cache".into());
    }
    let mut cache = WallCache::new(22);
    let me = std::process::id() as i64;
    let mut wrec = WallRecorder::new(dir, d, tyid, version);
    let (mut v, _) = shard_volume(&db)?;
    let mut pool: Vec<i64> = db
        .prepare("SELECT id FROM node WHERE state=3")
        .map_err(|e| e.to_string())?
        .query_map([], |r| r.get(0))
        .map_err(|e| e.to_string())?
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    let mut rng = Xorshift(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    // a random order of blocks of BLOCK consecutive ids, not of single ids (for the SSD's wear):
    // an entry changes state three times (3 → 0 → 1 → 2), and in single-id random
    // order each change fell on a page of its own (~15 rows a page); a block's changes share a few pages
    const BLOCK: usize = 256;
    pool.sort_unstable();
    let nb = pool.len().div_ceil(BLOCK);
    let mut order: Vec<usize> = (0..nb).collect();
    for i in (1..nb).rev() {
        order.swap(i, (rng.next() % (i as u64 + 1)) as usize);
    }
    let pool: Vec<i64> = order.iter().flat_map(|&b| pool[b * BLOCK..((b + 1) * BLOCK).min(pool.len())].iter().copied()).collect();
    release_dead_claims(&mut db, me, dir, shard_id)?;
    let (mut pos, mut nent, mut nexp, mut found, mut walls) = (0usize, 0i64, 0i64, 0i64, 0i64);
    let mut seen: HashSet<Digest> = HashSet::new();
    let t0 = Instant::now();
    let mut tlast = Instant::now();
    let mut status = FinishStatus::Exhausted;
    let insert_rows = |tx: &rusqlite::Transaction, rows: &[(NodeRow, usize, BigUint, usize)], state3: bool| -> Result<(i64, BigUint), String> {
        let mut ins = tx.prepare_cached(if state3 {
            "INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour, state) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,3) ON CONFLICT(digest) DO NOTHING RETURNING id"
        } else {
            "INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10) ON CONFLICT(digest) DO NOTHING RETURNING id"
        }).map_err(|e| e.to_string())?;
        let mut nc = tx.prepare_cached("INSERT OR REPLACE INTO nc(id, n) VALUES (?1, ?2)").map_err(|e| e.to_string())?;
        let mut nw = tx.prepare_cached("INSERT OR REPLACE INTO nwall(id, n) VALUES (?1, ?2)").map_err(|e| e.to_string())?;
        let (mut k, mut s) = (0i64, BigUint::zero());
        for (row, n, w, nb) in rows {
            let id: Option<i64> = ins.query_row(rusqlite::params_from_iter(row.values.iter()), |r| r.get(0)).optional().map_err(|e| e.to_string())?;
            if let Some(id) = id {
                nc.execute(params![id, *n as i64]).map_err(|e| e.to_string())?;
                nw.execute(params![id, *nb as i64]).map_err(|e| e.to_string())?;
                s += w;
                k += 1;
            }
        }
        Ok((k, s))
    };
    let new_row = |e: &mut EngineA, mn: &GluingDatum, dg: &Digest, depth: i64, aut: Option<usize>| -> Result<((NodeRow, usize, BigUint, usize), Vec<String>), String> {
        let (row, info) = node_row(mn, g, dg, depth, 1, 0)?;
        let viol = fd::fd_property_violations(mn, &info);
        let a = match aut {
            Some(a) => a,
            None => fd::aut_edge_order(&mut e.canon, mn, &info.g, version),
        };
        let n = if aut_e == 1 { 1 } else { assert_eq!(aut_e % a, 0, "|Aut_E(φ)| does not divide |Aut_E(H)|"); aut_e / a };
        let w = chamber_weight_fp(&info, n, l);
        Ok(((row, n, w, fd::boundary_wall_count(&info)), viol))
    };
    if !seeds.is_empty() {
        let mut rows = Vec::new();
        for m in seeds {
            let dg = e.digest(m, &GGraph::analyze(m));
            let exists = db.query_row("SELECT 1 FROM node WHERE digest=?1", [&dg[..]], |_| Ok(())).optional().map_err(|e| e.to_string())?.is_some();
            if exists {
                continue;
            }
            rows.push(new_row(&mut e, m, &dg, 0, None)?.0);
        }
        let (k, s) = with_tx(&mut db, |tx| {
            let (k, s) = insert_rows(tx, &rows, false)?;
            add_finisher_vsum(tx, k, &s)?;
            Ok((k, s))
        })?;
        v += &s;
        found += k;
    }
    println!("{} finisher {me} on shard {shard_id}: volume {} % with {} transferred chambers as entries{}", stamp(),
        volume_f64(&v) / catalan((g / 2) as u64) as f64 * 100.0, pool.len(),
        if seeds.is_empty() { String::new() } else { format!(" and {} seed(s)", seeds.len()) });
    let close_to = |v: &BigUint| if v > &cfp { v - &cfp < tol } else { &cfp - v < tol };
    loop {
        wait_while_paused(dir);
        if stop() {
            status = FinishStatus::Stopped;
            break;
        }
        let claimed: Vec<(i64, Vec<u8>, Vec<u8>, i64)> = with_tx(&mut db, |tx| {
            let mut st = tx.prepare_cached("UPDATE node SET state=1, worker=?1 WHERE id IN
                (SELECT id FROM node WHERE state=0 AND state < 2 ORDER BY id LIMIT ?2) RETURNING id, digest, datum, depth")
                .map_err(|e| e.to_string())?;
            let r = st.query_map(params![me, batch], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))
                .map_err(|e| e.to_string())?
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| e.to_string())?;
            Ok(r)
        })?;
        if claimed.is_empty() {
            // transfer jobs may have added chambers meanwhile: the volume in the database is the reference
            v = shard_volume(&db)?.0;
            if close_to(&v) {
                status = FinishStatus::Complete;
                break;
            }
            if v > cfp {
                status = FinishStatus::Error;
                break;
            }
            if pos >= pool.len() {
                // every entry of this finisher's pool is out. Helpers on the shard may still
                // explore a batch, whose new chambers come back as state 0: wait for them. Claims of finishers that
                // no longer run go back to state 0 and are explored here.
                let (released, live) = release_dead_claims(&mut db, me, dir, shard_id)?;
                if released > 0 {
                    continue;
                }
                if live {
                    std::thread::sleep(Duration::from_secs(2));
                    continue;
                }
                break; // every transferred chamber explored
            }
            // the next `entries` entries; those another finisher on the shard has already released are passed over
            let mut released = 0;
            while released == 0 && pos < pool.len() {
                let k = pool.len().min(pos + entries);
                released = with_tx(&mut db, |tx| {
                    let mut n = 0;
                    for &id in &pool[pos..k] {
                        n += tx.execute("UPDATE node SET state=0 WHERE id=?1 AND state=3", [id]).map_err(|e| e.to_string())?;
                    }
                    Ok(n)
                })?;
                pos = k;
            }
            nent += released as i64;
            continue;
        }
        let mut newrows = Vec::new();
        let mut anomalies: Vec<(i64, String)> = Vec::new();
        for (id, digb, datum, depth) in &claimed {
            let m = GluingDatum::decode(datum).map_err(|e| format!("{e:?}"))?;
            let dg: Digest = digb.as_slice().try_into().map_err(|_| "digest of the wrong size")?;
            for t1 in 0..m.ne {
                let mut res = deform_edge(&mut e, &m, t1, &dg, SeenWalls::Cache(&mut cache), Want::TypeSet(&tset));
                if res.status != EdgeStatus::Ok {
                    continue;
                }
                walls += 1;
                wrec.record(&mut e, &mut res, t1 as i64 + 1);
                for a in &res.anomalies {
                    anomalies.push((*id, format!("edge {}: {a}", t1 + 1)));
                }
                for ch in &res.chambers {
                    let Some(cd) = ch.digest else { continue };
                    if !seen.insert(cd) {
                        continue;
                    }
                    let exists = db.query_row("SELECT 1 FROM node WHERE digest=?1", [&cd[..]], |_| Ok(())).optional()
                        .map_err(|e| e.to_string())?.is_some();
                    if exists {
                        continue;
                    }
                    let mn = crate::blowup::dtm_to_gluing(&ch.tp, &ch.gp, d)?;
                    let (row, viol) = new_row(&mut e, &mn, &cd, depth + 1, ch.aut_e)?;
                    if !viol.is_empty() {
                        anomalies.push((*id, format!("FD property violations {viol:?} in new node")));
                    }
                    newrows.push(row);
                }
            }
        }
        let (k, s) = with_tx(&mut db, |tx| {
            let (k, s) = insert_rows(tx, &newrows, false)?;
            for (id, _, _, _) in &claimed {
                tx.execute("UPDATE node SET state=2 WHERE id=?1", [id]).map_err(|e| e.to_string())?;
            }
            for (id, a) in &anomalies {
                tx.execute("INSERT INTO anomaly(node, text) VALUES (?1, ?2)", params![id, a]).map_err(|e| e.to_string())?;
            }
            add_finisher_vsum(tx, k, &s)?;
            Ok((k, s))
        })?;
        found += k;
        nexp += claimed.len() as i64;
        v += &s;
        if seen.len() > 5_000_000 {
            seen.clear();
        }
        if close_to(&v) {
            status = FinishStatus::Complete;
            break;
        } else if v > cfp {
            status = FinishStatus::Error;
            break;
        }
        if tlast.elapsed().as_secs_f64() > progress_every {
            tlast = Instant::now();
            v = shard_volume(&db)?.0; // includes chambers added by transfer meanwhile
            if close_to(&v) {
                status = FinishStatus::Complete;
                break;
            }
            if v > cfp {
                status = FinishStatus::Error;
                break;
            }
            println!("{} explored {} found + {nent} entries, {found} new chambers, {walls} walls, volume {:.5} %, {:.1} explored/s",
                stamp(), nexp - nent, volume_f64(&v) / catalan((g / 2) as u64) as f64 * 100.0, nexp as f64 / t0.elapsed().as_secs_f64());
        }
    }
    drop(db);
    wrec.flush();
    let r = FinishResult {
        status,
        explored_new: nexp - nent,
        explored_entries: nent,
        found,
        walls,
        volume: volume_f64(&v) / catalan((g / 2) as u64) as f64,
        seconds: t0.elapsed().as_secs_f64(),
    };
    println!("{} finisher on shard {shard_id}: {} — explored {} found chambers and {} entries, {} new chambers, volume {:.6} %, {:.1} min",
        stamp(), r.status.as_str(), r.explored_new, r.explored_entries, r.found, 100.0 * r.volume, r.seconds / 60.0);
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_point_round_trip() {
        assert_eq!(catalan(4), 14);
        assert_eq!(catalan(5), 42);
        for s in ["13.999999999999999999999999999999999999999999999999999999999999999999999", "1.5e-05", "0.0", "14", "2.25E+01"] {
            let x = parse_decimal_fp(s).unwrap();
            let y = parse_decimal_fp(&format_fp(&x)).unwrap();
            // formatting keeps 180 decimals: at most 2^600 / 10^180 units lost
            let diff = if x > y { &x - &y } else { &y - &x };
            assert!(diff <= (BigUint::from(1u8) << FP_BITS) / BigUint::from(10u8).pow(179), "{s}");
        }
        assert_eq!(parse_decimal_fp("14").unwrap(), BigUint::from(14u8) << FP_BITS);
        assert_eq!(parse_decimal_fp("1.5e-05").unwrap(), (BigUint::from(15u8) << FP_BITS) / BigUint::from(1_000_000u32));
    }

    #[test]
    fn finisher_cmdline_names_its_shard() {
        let c = |s: &str| s.replace(' ', "\0").into_bytes();
        let d = "/home/x/shards";
        assert!(is_finisher_cmdline(&c("/r/tm-worker finish-shard --dir /home/x/shards --shard 20439 --seed 5"), d, 20439));
        assert!(is_finisher_cmdline(&c("/r/tm-worker finish-shard --dir /home/x/shards/ --shard 20439"), d, 20439));
        assert!(!is_finisher_cmdline(&c("/r/tm-worker finish-shard --dir /home/x/shards --shard 2043"), d, 20439));
        assert!(!is_finisher_cmdline(&c("/r/tm-worker finish-shard --dir /tmp/test --shard 20439"), d, 20439));
        assert!(!is_finisher_cmdline(&c("/r/tm-worker derive --dir /home/x/shards --lane 0"), d, 20439));
        // a Julia build whose command line names tm-worker
        assert!(!is_finisher_cmdline(&c("julia build_type.jl --dir /home/x/shards --rust /r/tm-worker"), d, 20439));
    }

    #[test]
    fn claim_passes_over_young_jobs_on_parked_types() {
        let tg = Connection::open_in_memory().unwrap();
        tg.execute_batch("CREATE TABLE job(id INTEGER PRIMARY KEY, priority INTEGER, status TEXT, worker INTEGER,
                created REAL, started REAL, lane INTEGER DEFAULT 0);
            CREATE TABLE job_target(job INTEGER, type INTEGER, PRIMARY KEY(job, type));
            CREATE TABLE parked(type INTEGER PRIMARY KEY, shard INTEGER, t REAL);").unwrap();
        let t = now();
        // 1: young, on parked type 10 (first in the queue); 2: young, types 11 and 12 (12 parked); 3: old, on type 10;
        // 4: young, type 11 only; 5: young, no target row
        for (id, pr, cr) in [(1, 1, t - 10.0), (2, 2, t - 10.0), (3, 3, t - 4000.0), (4, 4, t - 10.0), (5, 5, t - 10.0)] {
            tg.execute("INSERT INTO job(id, priority, status, created) VALUES (?1, ?2, 'pending', ?3)", params![id, pr, cr]).unwrap();
        }
        for (j, ty) in [(1, 10), (2, 11), (2, 12), (3, 10), (4, 11)] {
            tg.execute("INSERT INTO job_target VALUES (?1, ?2)", params![j, ty]).unwrap();
        }
        tg.execute_batch("INSERT INTO parked VALUES (10, 100, 0), (12, 120, 0);").unwrap();
        assert_eq!(claim_job(&tg, 0, 1800.0).unwrap(), Some(3));
        assert_eq!(claim_job(&tg, 0, 1800.0).unwrap(), Some(4));
        assert_eq!(claim_job(&tg, 0, 1800.0).unwrap(), Some(5));
        assert_eq!(claim_job(&tg, 0, 1800.0).unwrap(), None);
        tg.execute("DELETE FROM parked WHERE type=12", []).unwrap();     // shard 120 back on the SSD
        assert_eq!(claim_job(&tg, 0, 1800.0).unwrap(), Some(2));
        assert_eq!(claim_job(&tg, 0, 5.0).unwrap(), Some(1));          // older than the hold: runs where it is
        let status: String = tg.query_row("SELECT status FROM job WHERE id=1", [], |r| r.get(0)).unwrap();
        assert_eq!(status, "running");
    }
}
