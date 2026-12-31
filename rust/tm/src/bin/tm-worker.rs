//! The Rust worker: a drop-in for the hot path of `scripts/derive_worker.jl` and
//! `scripts/finish_worker.jl`, on the same data directory, tables and job states.
//!
//!   tm-worker derive --dir SHARDS [--max-chambers 150000] [--max-minutes 20] [--lane 0|1|2] [--flush-every 200]
//!       export jobs from SHARDS/typegraph.sqlite until none is pending, a stop file appears or the budget is
//!       used up. Exit codes as derive_worker.jl: 0 budget used up, 3 no pending job, 4 stopped
//!       (control/stop_all or control/stop_<pid>); an interrupted job goes back to 'pending'.
//!
//!   tm-worker run-job --dir SHARDS --job ID [--flush-every 200] [--control-pid PID]
//!       one export job (`run_export_job`), leaving its job row to the caller (transfer_into! with
//!       `runner = run_export_job_rust`); last line `RESULT <scanned> <walls> <found> <inserted> <anomalies>
//!       <complete 0|1> <seconds>`.
//!
//!   tm-worker finish-shard --dir SHARDS --shard ID [--seed 1] [--batch 16] [--entries 16] [--seeds FILE]
//!         [--progress-every 60] [--control-pid PID] [--max-seconds S]
//!       finish_target! on one claimed shard, with a private wall cache; FILE: seed datums, one hex encoding per
//!       line (a fibre's points). The last line of the output is
//!       `RESULT <status> <explored_new> <explored_entries> <found> <walls> <volume> <seconds>`, which
//!       finish_worker.jl --rust reads; claiming the type and handing it back stay in Julia. Exit code 0
//!       whatever the status; 1 on an error (the caller hands the type back as stopped). --control-pid: obey
//!       control/stop_PID and control/pause_PID of that process (the Julia finisher the supervisor started).
//!       --max-seconds: stop (status `stopped`) after S seconds, at the end of a batch (build_type.jl looks
//!       for new transfer sources in between).
//!
//!   tm-worker features
//!       what this build can do, one word a line. `shared-finisher-vsum`: several finish-shard processes
//!       may run on one shard (helpers), each adding to vsum row -1 in its own transaction.
//!
//! The digest version is TM_DIGEST_VERSION if set, else SHARDS/DIGEST_VERSION (absent = 1); shards of
//! another version are refused.

use mimalloc::MiMalloc;
use std::collections::HashMap;
use std::io::Write;
use std::time::Instant;
use tm::worker::{self, stamp};
use tm::GluingDatum;

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

fn logline(s: &str) {
    println!("{} {s}", stamp());
    let _ = std::io::stdout().flush();
}

fn die(msg: &str) -> ! {
    eprintln!("{} ERROR {msg}", stamp());
    std::process::exit(1)
}

fn digest_version(dir: &str) -> u8 {
    let v = match std::env::var("TM_DIGEST_VERSION") {
        Ok(s) if !s.trim().is_empty() => s.trim().parse().unwrap_or_else(|_| die(&format!("TM_DIGEST_VERSION={s}"))),
        _ => worker::dir_digest_version(dir),
    };
    if v != 1 && v != 2 {
        die(&format!("unknown digest version {v}"));
    }
    v
}

fn derive(opts: &HashMap<String, String>) {
    let dir = abs(opts.get("dir").unwrap_or_else(|| die("--dir is required")));
    let get = |k: &str, d: &str| opts.get(k).cloned().unwrap_or_else(|| d.to_string());
    let maxc: i64 = get("max-chambers", "150000").parse().unwrap_or_else(|_| die("--max-chambers"));
    let maxm: f64 = get("max-minutes", "20").parse().unwrap_or_else(|_| die("--max-minutes"));
    let lane: i64 = get("lane", "0").parse().unwrap_or_else(|_| die("--lane"));
    let flush_every: i64 = get("flush-every", "200").parse().unwrap_or_else(|_| die("--flush-every"));
    let version = digest_version(&dir);
    let pid = std::process::id() as i64;
    let t0 = Instant::now();
    let mut total = 0i64;
    logline(&format!("derive worker {pid} started (Rust, digest v{version}, lane {lane}, budget {maxc} chambers or {maxm} min)"));
    loop {
        if worker::should_stop(&dir) {
            logline("stopped");
            std::process::exit(4);
        }
        // control/hold_claims (for experiments): finish the current job, then wait before claiming another,
        // so that a change of settings starts with no job half done under the old ones
        while std::path::Path::new(&dir).join("control").join("hold_claims").exists() && !worker::should_stop(&dir) {
            std::thread::sleep(std::time::Duration::from_secs(2));
        }
        let jid = {
            let tg = worker::open_typegraph(&dir).unwrap_or_else(|e| die(&e));
            worker::claim_job(&tg, lane, worker::parked_hold(&dir)).unwrap_or_else(|e| die(&e))
        };
        let Some(jid) = jid else {
            logline("no pending job");
            std::process::exit(3);
        };
        let stop = || worker::should_stop(&dir);
        // control/flush_every (for experiments): a number read before each job overrides --flush-every
        let fe: i64 = std::fs::read_to_string(std::path::Path::new(&dir).join("control").join("flush_every")).ok()
            .and_then(|v| v.trim().parse().ok()).filter(|&v: &i64| v > 0).unwrap_or(flush_every);
        let st = match worker::run_export_job(&dir, jid, version, &stop, fe) {
            Ok(st) => st,
            Err(e) => {
                // as a Julia worker that dies: the job stays 'running' until release_dead_jobs! sees the pid gone
                die(&format!("job {jid}: {e}"))
            }
        };
        {
            let tg = worker::open_typegraph(&dir).unwrap_or_else(|e| die(&e));
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs_f64();
            tg.execute("UPDATE job SET status=?1, worker=?2, finished=?3, scanned=?4, walls=?5, found=?6, inserted=?7,
                cpu=?8, anomalies=?9 WHERE id=?10",
                rusqlite::params![if st.complete { "done" } else { "pending" }, if st.complete { Some(pid) } else { None },
                    now, st.scanned, st.walls, st.found, st.inserted, st.seconds, st.anomalies, jid])
                .unwrap_or_else(|e| die(&e.to_string()));
        }
        logline(&format!("job {jid}: {} source chambers, {} walls, {} target chambers found, {} new, {:.1} s ({:.2} ms per new chamber){}",
            st.scanned, st.walls, st.found, st.inserted, st.seconds, 1000.0 * st.seconds / st.inserted.max(1) as f64,
            if st.complete { "" } else { " — interrupted, back to pending" }));
        total += st.scanned;
        if !st.complete {
            std::process::exit(4);
        }
        if total >= maxc || t0.elapsed().as_secs_f64() > 60.0 * maxm {
            logline("budget used up");
            std::process::exit(0);
        }
    }
}

/// One export job, without touching its job row (`run_export_job`; transfer_into! with a Rust runner updates it).
fn run_job(opts: &HashMap<String, String>) {
    let dir = abs(opts.get("dir").unwrap_or_else(|| die("--dir is required")));
    let jid: i64 = opts.get("job").unwrap_or_else(|| die("--job is required")).parse().unwrap_or_else(|_| die("--job"));
    // --flush-every, else TM_FLUSH_EVERY (build_type.jl does not pass the option), else 200
    let flush_every: i64 = opts.get("flush-every").cloned().or_else(|| std::env::var("TM_FLUSH_EVERY").ok())
        .map_or(Ok(200), |s| s.trim().parse()).unwrap_or_else(|_| die("--flush-every / TM_FLUSH_EVERY"));
    if let Some(p) = opts.get("control-pid") {
        worker::set_control_pid(p.parse().unwrap_or_else(|_| die("--control-pid")));
    }
    let version = digest_version(&dir);
    let stop = || worker::should_stop(&dir);
    match worker::run_export_job(&dir, jid, version, &stop, flush_every) {
        Ok(st) => {
            println!("RESULT {} {} {} {} {} {} {:.3}", st.scanned, st.walls, st.found, st.inserted, st.anomalies,
                st.complete as u8, st.seconds);
            let _ = std::io::stdout().flush();
        }
        Err(e) => die(&format!("job {jid}: {e}")),
    }
}

fn finish_shard(opts: &HashMap<String, String>) {
    let dir = abs(opts.get("dir").unwrap_or_else(|| die("--dir is required")));
    let get = |k: &str, d: &str| opts.get(k).cloned().unwrap_or_else(|| d.to_string());
    let shard: i64 = opts.get("shard").unwrap_or_else(|| die("--shard is required")).parse().unwrap_or_else(|_| die("--shard"));
    let seed: u64 = get("seed", "1").parse().unwrap_or_else(|_| die("--seed"));
    let batch: i64 = get("batch", "16").parse().unwrap_or_else(|_| die("--batch"));
    let entries: usize = get("entries", "16").parse().unwrap_or_else(|_| die("--entries"));
    let every: f64 = get("progress-every", "60").parse().unwrap_or_else(|_| die("--progress-every"));
    let mut seeds = Vec::new();
    if let Some(f) = opts.get("seeds") {
        let text = std::fs::read_to_string(f).unwrap_or_else(|e| die(&format!("{f}: {e}")));
        for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
            let bytes: Vec<u8> = (0..line.len() / 2)
                .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap_or_else(|_| die("seed file: not hex")))
                .collect();
            seeds.push(GluingDatum::decode(&bytes).unwrap_or_else(|e| die(&format!("seed file: {e:?}"))));
        }
    }
    if let Some(p) = opts.get("control-pid") {
        worker::set_control_pid(p.parse().unwrap_or_else(|_| die("--control-pid")));
    }
    let version = digest_version(&dir);
    let t0 = Instant::now();
    let max_s: f64 = get("max-seconds", "0").parse().unwrap_or_else(|_| die("--max-seconds"));
    let stop = || worker::should_stop(&dir) || (max_s > 0.0 && t0.elapsed().as_secs_f64() > max_s);
    match worker::finish_target(&dir, shard, version, seed, batch, entries, false, &seeds, &stop, every) {
        Ok(r) => {
            println!("RESULT {} {} {} {} {} {:.12} {:.1}", r.status.as_str(), r.explored_new, r.explored_entries, r.found,
                r.walls, r.volume, r.seconds);
            let _ = std::io::stdout().flush();
        }
        Err(e) => die(&format!("finisher on shard {shard}: {e}")),
    }
}

fn abs(p: &str) -> String {
    std::path::absolute(p).map(|x| x.to_string_lossy().into_owned()).unwrap_or_else(|_| p.to_string())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: tm-worker derive --dir SHARDS [...] | run-job --dir SHARDS --job ID | finish-shard --dir SHARDS --shard ID [...] | features";
    let cmd = args.first().unwrap_or_else(|| die(usage)).clone();
    let mut opts = HashMap::new();
    let mut i = 1;
    while i < args.len() {
        let k = args[i].trim_start_matches('-').to_string();
        let v = args.get(i + 1).unwrap_or_else(|| die(&format!("missing value for {}", args[i]))).clone();
        opts.insert(k, v);
        i += 2;
    }
    match cmd.as_str() {
        "derive" => derive(&opts),
        "run-job" => run_job(&opts),
        "finish-shard" => finish_shard(&opts),
        "features" => println!("shared-finisher-vsum"),
        _ => die(usage),
    }
}
