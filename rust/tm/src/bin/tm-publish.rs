//! The published form of the census lists (the files on Zenodo).
//!
//!   tm-publish G LIST.tsv OUT.parquet GRAPHS.tsv [--threads 4] [--level 19] [--ids]
//!      [--idmap FILE]                    with --ids: digest v2 (hex) and id of every morphism, for our own use
//!   tm-publish limits IN.csv OUT.csv [--threads 4]
//!                                       the limits M0 of walls: IN: number, datum (hex), digest v2 (hex); OUT: number, parents (hex), classes (hex)
//!   tm-publish trees OUT.tsv            the lists of trees with 10, 16 and 22 vertices (n, number, parents)
//!   tm-publish partitions OUT.tsv       the partitions of 3, 4 and 5 sheets (d, number, block of each sheet)
//!
//! LIST: one line per trivalent graph H: its number, a Parquet file with its morphisms (columns `datum`, `mult`, `nc`; the last two may be NULL), their number.
//! OUT: columns graph, tree (number in the list of trees), classes (blob, one byte per partition: vertex 0, then edge i and vertex i for i = 1, 2, ...), mult, nc;
//! in the order of LIST, within a graph sorted by tree and classes. With --ids a first column id = 1, 2, ...
//! GRAPHS: per graph its number, vertices, edges (canonical numbering), |Aut H| on the edges, morphisms, morphisms by multiplicity.
//!
//! For every morphism: the datum is renumbered (`canonical_datum`); the new datum must have the same digest v2, the same graph H and the same multiplicity (all computed again from the
//! new datum; H for one row in 16); a datum renumbered at random must give the same result (for one row in 64). For every graph: digests pairwise distinct, rows pairwise distinct, the number of
//! morphisms, and the volume test. At the end the file is read back and compared with what was written (SHA-256 of all rows). A file that fails is removed.
//! The files in LIST are only read.

use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use sha2::{Digest as _, Sha256};
use std::process::{Command, Stdio};
use std::time::Instant;
use tm::canon::{h_digest, hex, multigraph, Canonizer, Digest};
use tm::canonical_datum::{canonical_datum, trees};
use tm::fd::fd_analyze;
use tm::linalg::lcm_upto;
use tm::worker::{catalan, chamber_weight_fp, tolerance_fp, FP_BITS};
use tm::GluingDatum;

struct Row {
    tree: u32,
    /// v0, e1, v1, e2, v2, ... padded with zeros
    classes: [u8; 43],
    mult: u8,
    nc: u16,
    digest: Digest,
}

fn edge_aut_order(cz: &mut Canonizer, nh: usize, edges: &[(usize, usize)]) -> usize {
    cz.v1(&multigraph(nh, edges), true);
    let ne = edges.len();
    let gens: Vec<Vec<usize>> = cz.generators.iter().map(|g| (0..ne).map(|i| g[nh + i] as usize - nh).collect()).collect();
    let id: Vec<usize> = (0..ne).collect();
    let mut seen = std::collections::HashSet::from([id.clone()]);
    let mut todo = vec![id];
    while let Some(s) = todo.pop() {
        for g in &gens {
            let t: Vec<usize> = s.iter().map(|&i| g[i]).collect();
            if seen.insert(t.clone()) {
                todo.push(t);
            }
        }
    }
    seen.len()
}

struct Ctx<'a> {
    g: usize,
    trees: &'a HashMap<Vec<u8>, u32>,
}

struct State {
    cz: Canonizer,
    rng: u64,
    h: Option<(Digest, usize)>,
    edges: String,
    v: BigUint,
}

fn shuffled(n: usize, rng: &mut u64) -> Vec<usize> {
    let mut p: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        *rng ^= *rng << 13;
        *rng ^= *rng >> 7;
        *rng ^= *rng << 17;
        p.swap(i, (*rng % (i as u64 + 1)) as usize);
    }
    p
}

fn convert(c: &Ctx, s: &mut State, line: &str, i: usize) -> Result<Row, String> {
    let f: Vec<&str> = line.trim().split(',').collect();
    let b: Vec<u8> = (0..f[0].len()).step_by(2).map(|i| u8::from_str_radix(&f[0][i..i + 2], 16).map_err(|e| e.to_string())).collect::<Result<_, _>>()?;
    let m = GluingDatum::decode(&b).map_err(|e| format!("{e:?}"))?;
    let q = canonical_datum(&mut s.cz, &m)?;
    if i % 64 == 0 {
        let r = m.relabel(&shuffled(m.d, &mut s.rng), &shuffled(m.nv, &mut s.rng), &shuffled(m.ne, &mut s.rng));
        if canonical_datum(&mut s.cz, &r)?.datum != q.datum {
            return Err("another numbering gives another datum".into());
        }
    }
    // everything below is computed from the new datum
    let n = &q.datum;
    let info = fd_analyze(n, c.g).ok_or("the new datum is not full-dimensional")?;
    let (dg, aut) = tm::fd::digest_and_aut(&mut s.cz, n, &info.g, 2);
    if dg != q.digest || aut != q.aut_e {
        return Err("the new datum is another morphism".into());
    }
    // equal digests: the same morphism as in the input, so also the same H; that all H in the list agree is checked for one row in 16 (the volume test would fail otherwise)
    if s.h.is_none() {
        let hd = h_digest(&mut s.cz, &info.g);
        let (nh, e) = info.g.h_edge_list();
        s.h = Some((hd, edge_aut_order(&mut s.cz, nh, &e)));
        // the edges of H in its canonical numbering, vertices from 1
        s.cz.v1(&multigraph(nh, &e), false);
        let mut pos = vec![0; nh];
        for (k, &v) in s.cz.lab().iter().enumerate().filter(|x| (*x.1 as usize) < nh) {
            pos[v as usize] = k + 1;
        }
        let mut e: Vec<(usize, usize)> = e.iter().map(|&(a, b)| (pos[a].min(pos[b]), pos[a].max(pos[b]))).collect();
        e.sort_unstable();
        s.edges = e.iter().map(|(a, b)| format!("{a}-{b}")).collect::<Vec<_>>().join(" ");
    }
    let (h0, aut_h) = s.h.unwrap();
    if i % 16 == 0 && h_digest(&mut s.cz, &info.g) != h0 {
        return Err("two graphs H in one list".into());
    }
    if aut_h % aut != 0 {
        return Err("|Aut_phi H| does not divide |Aut H|".into());
    }
    let (mult, nc) = (info.mult.unsigned_abs() as u32, (aut_h / aut) as u32);
    for (x, y, what) in [(f.get(1), mult, "mult"), (f.get(2), nc, "nc")] {
        if x.is_some_and(|x| !x.is_empty() && *x != "NULL" && x.parse() != Ok(y)) {
            return Err(format!("{what}: {y} computed, {x:?} stored"));
        }
    }
    s.v += chamber_weight_fp(&info, nc as usize, lcm_upto(n.d));
    let parents: Vec<u8> = n.ends.iter().map(|e| e.0 as u8).collect();
    let tree = *c.trees.get(&parents).ok_or("tree not in the list")?;
    let mut classes = [0u8; 43];
    classes[0] = n.pv[0] as u8;
    for i in 0..n.ne {
        classes[2 * i + 1] = n.pe[i] as u8;
        classes[2 * i + 2] = n.pv[i + 1] as u8;
    }
    Ok(Row { tree, classes, mult: mult.try_into().map_err(|_| "mult > 255")?, nc: nc.try_into().map_err(|_| "nc > 65535")?, digest: q.digest })
}

fn die(m: &str) -> ! {
    eprintln!("STOPPED: {m}");
    std::process::exit(1)
}

/// All morphisms over one graph, converted, checked and sorted; the line for GRAPHS.
fn graph(c: &Ctx, threads: usize, number: u32, file: &str, count: usize) -> Result<(Vec<Row>, String), String> {
    let sql = format!("SET threads=1; SELECT hex(datum), mult, nc FROM '{file}'");
    let mut child = Command::new("duckdb").args(["-no-agent", "-csv", "-noheader", "-c", &sql]).stdout(Stdio::piped()).spawn().map_err(|e| e.to_string())?;
    let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, Vec<String>)>(4 * threads);
    let rx = std::sync::Mutex::new(rx);
    let mut rows: Vec<Row> = Vec::with_capacity(count);
    let mut v = BigUint::zero();
    let mut hs_all = Vec::new();
    std::thread::scope(|sc| -> Result<(), String> {
        let hs: Vec<_> = (0..threads).map(|k| {
            let rx = &rx;
            sc.spawn(move || -> Result<(Vec<Row>, State), String> {
                let mut s = State { cz: Canonizer::new(), rng: 0x9E37_79B9 + k as u64, h: None, edges: String::new(), v: BigUint::zero() };
                let mut out = Vec::new();
                let mut bad = None;
                loop {
                    let b = rx.lock().unwrap().recv();
                    let Ok((i0, b)) = b else { return bad.map_or(Ok((out, s)), Err) };
                    for (i, l) in b.iter().enumerate() {
                        if bad.is_none() {
                            match convert(c, &mut s, l, i0 + i) {
                                Ok(r) => out.push(r),
                                Err(e) => bad = Some(format!("{e} [{l}]")),
                            }
                        }
                    }
                }
            })
        }).collect();
        let mut n = 0;
        let mut batch = Vec::with_capacity(1000);
        for l in BufReader::with_capacity(1 << 20, child.stdout.take().unwrap()).lines() {
            batch.push(l.map_err(|e| e.to_string())?);
            if batch.len() == 1000 {
                tx.send((n, std::mem::replace(&mut batch, Vec::with_capacity(1000)))).unwrap();
                n += 1000;
            }
        }
        tx.send((n, batch)).unwrap();
        drop(tx);
        for h in hs {
            let (o, s) = h.join().map_err(|_| "a thread panicked".to_string())??;
            rows.extend(o);
            v += s.v;
            if let Some(h) = s.h {
                hs_all.push((h, s.edges));
            }
        }
        Ok(())
    })?;
    if !child.wait().map_err(|e| e.to_string())?.success() {
        return Err("reading failed".into());
    }
    if hs_all.windows(2).any(|w| w[0] != w[1]) {
        return Err("two graphs H in one list".into());
    }
    let mut d: Vec<Digest> = rows.iter().map(|r| r.digest).collect();
    d.sort_unstable();
    if d.windows(2).any(|w| w[0] == w[1]) {
        return Err("equal morphisms".into());
    }
    drop(d);
    if rows.len() != count {
        return Err(format!("{} morphisms, {count} expected", rows.len()));
    }
    let cat = BigUint::from(catalan(c.g as u64 / 2)) << FP_BITS;
    if v > cat || &cat - &v >= tolerance_fp() {
        return Err("volume test failed".into());
    }
    rows.sort_unstable_by(|x, y| (x.tree, &x.classes).cmp(&(y.tree, &y.classes)));
    if rows.windows(2).any(|w| (w[0].tree, &w[0].classes) == (w[1].tree, &w[1].classes)) {
        return Err("equal rows".into());
    }
    let mut hist = std::collections::BTreeMap::new();
    for r in &rows {
        *hist.entry(r.mult).or_insert(0u64) += 1;
    }
    let ((_, aut), edges) = hs_all.first().ok_or("empty list")?;
    let hist: Vec<String> = hist.iter().map(|(m, n)| format!("{m}:{n}")).collect();
    let line = format!("{number}\t{}\t{edges}\t{aut}\t{}\t{}", 2 * c.g - 2, rows.len(), hist.join(" "));
    Ok((rows, line))
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let opt = |k: &str| a.iter().position(|x| x == k).map(|i| a[i + 1].clone());
    if a.len() == 2 && a[0] == "trees" {
        let mut f = std::io::BufWriter::new(std::fs::File::create(&a[1]).expect("OUT"));
        for n in [10, 16, 22] {
            for (i, t) in trees(n).iter().enumerate() {
                writeln!(f, "{n}\t{i}\t{}", t.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",")).unwrap();
            }
        }
        return;
    }
    if a.len() == 2 && a[0] == "partitions" {
        let mut f = std::fs::File::create(&a[1]).expect("OUT");
        for d in 3..=5 {
            let pt = tm::PartTable::get(d);
            for p in 0..pt.n {
                writeln!(f, "{d}\t{p}\t{}", pt.unrank(p).iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",")).unwrap();
            }
        }
        return;
    }
    if a.len() >= 3 && a[0] == "limits" {
        let threads: usize = opt("--threads").map_or(4, |x| x.parse().unwrap());
        let text = std::fs::read_to_string(&a[1]).expect("IN");
        let lines: Vec<&str> = text.lines().collect();
        let parts: Vec<String> = std::thread::scope(|sc| {
            let hs: Vec<_> = lines.chunks(lines.len() / threads + 1).map(|c| sc.spawn(move || {
                let (mut cz, mut rng, mut out) = (Canonizer::new(), 0x9E37_79B9u64, String::new());
                for (i, l) in c.iter().enumerate() {
                    let f: Vec<&str> = l.trim().split(',').collect();
                    let b: Vec<u8> = (0..f[1].len()).step_by(2).map(|i| u8::from_str_radix(&f[1][i..i + 2], 16).expect("hex")).collect();
                    let m = GluingDatum::decode(&b).expect("datum");
                    let q = canonical_datum(&mut cz, &m).unwrap_or_else(|e| die(&format!("wall {}: {e}", f[0])));
                    let back = canonical_datum(&mut cz, &q.datum).unwrap_or_else(|e| die(&format!("wall {}: {e}", f[0])));
                    if hex(&q.digest) != f[2].to_lowercase() || back.digest != q.digest || back.datum != q.datum {
                        die(&format!("wall {}: another limit", f[0]));
                    }
                    if i % 64 == 0 {
                        let r = m.relabel(&shuffled(m.d, &mut rng), &shuffled(m.nv, &mut rng), &shuffled(m.ne, &mut rng));
                        if canonical_datum(&mut cz, &r).map(|x| x.datum) != Ok(q.datum.clone()) {
                            die(&format!("wall {}: another numbering gives another datum", f[0]));
                        }
                    }
                    let n = &q.datum;
                    let mut classes = vec![n.pv[0] as u8];
                    for i in 0..n.ne {
                        classes.push(n.pe[i] as u8);
                        classes.push(n.pv[i + 1] as u8);
                    }
                    let parents: Vec<u8> = n.ends.iter().map(|e| e.0 as u8).collect();
                    out += &format!("{},{},{}\n", f[0], hex(&parents), hex(&classes));
                }
                out
            })).collect();
            hs.into_iter().map(|h| h.join().expect("a thread panicked")).collect()
        });
        std::fs::write(&a[2], parts.concat()).expect("OUT");
        println!("{} limits, all checks passed", lines.len());
        return;
    }
    if a.len() < 4 {
        eprintln!("usage: tm-publish G LIST.tsv OUT.parquet GRAPHS.tsv [--threads 4] [--level 19] [--ids] | trees OUT.tsv | partitions OUT.tsv");
        std::process::exit(2);
    }
    let g: usize = a[0].parse().expect("G");
    let threads: usize = opt("--threads").map_or(4, |x| x.parse().unwrap());
    let level: u32 = opt("--level").map_or(19, |x| x.parse().unwrap());
    let ids = a.iter().any(|x| x == "--ids");
    let t0 = Instant::now();
    let list: HashMap<Vec<u8>, u32> = trees(3 * g - 2).into_iter().enumerate().map(|(i, t)| (t, i as u32)).collect();
    let c = Ctx { g, trees: &list };
    let part = format!("{}.part", a[2]);
    let (id_sql, id_col) = if ids { ("id, ", "'id':'UINTEGER',") } else { ("", "") };
    // the limit makes DuckDB wait instead of buffering everything when compression is slower than the rows come (it took 4 GB on 18 million rows, 31 Dec)
    let sql = format!("SET threads={threads}; SET memory_limit='1500MB'; SET temp_directory='{part}.tmp'; SET preserve_insertion_order=true; COPY (SELECT {id_sql}graph, tree, unhex(classes) AS classes, mult, nc FROM read_csv('/dev/stdin', header=false,
        columns={{{id_col}'graph':'USMALLINT','tree':'UINTEGER','classes':'VARCHAR','mult':'UTINYINT','nc':'USMALLINT'}})) TO '{part}' (FORMAT PARQUET, COMPRESSION ZSTD, COMPRESSION_LEVEL {level}, ROW_GROUP_SIZE 1000000)");
    let mut w = Command::new("duckdb").args(["-no-agent", "-c", &sql]).stdin(Stdio::piped()).stdout(Stdio::null()).spawn().expect("duckdb");
    let mut pipe = std::io::BufWriter::with_capacity(1 << 20, w.stdin.take().unwrap());
    let mut sha = Sha256::new();
    let mut graphs = String::new();
    let mut idmap = opt("--idmap").map(|f| std::io::BufWriter::new(std::fs::File::create(f).expect("--idmap")));
    let mut n = 0u64;
    let mut ng = 0;
    for l in std::fs::read_to_string(&a[1]).expect("LIST").lines() {
        let f: Vec<&str> = l.split('\t').collect();
        let (rows, line) = graph(&c, threads, f[0].parse().expect("number"), f[1], f[2].parse().expect("count")).unwrap_or_else(|e| {
            let _ = std::fs::remove_file(&part);
            die(&format!("graph {}: {e}", f[0]))
        });
        graphs += &line;
        graphs.push('\n');
        for r in &rows {
            n += 1;
            let id = if ids { format!("{n},") } else { String::new() };
            let l = format!("{id}{},{},{},{},{}\n", f[0], r.tree, hex(&r.classes[..6 * g - 5]), r.mult, r.nc);
            if let Some(f) = idmap.as_mut() {
                writeln!(f, "{},{n}", hex(&r.digest)).unwrap();
            }
            sha.update(l.as_bytes());
            pipe.write_all(l.as_bytes()).expect("writing to duckdb");
        }
        ng += 1;
    }
    drop(pipe.into_inner().expect("writing to duckdb"));
    if !w.wait().unwrap().success() {
        die("writing failed");
    }
    // read the file back
    let sql = format!("SET threads=1; SELECT {id_sql}graph, tree, lower(hex(classes)), mult, nc FROM read_parquet('{part}')");
    let mut r = Command::new("duckdb").args(["-no-agent", "-csv", "-noheader", "-c", &sql]).stdout(Stdio::piped()).spawn().expect("duckdb");
    let mut back = Sha256::new();
    let mut nb = 0;
    for l in BufReader::with_capacity(1 << 20, r.stdout.take().unwrap()).lines() {
        back.update(l.unwrap().trim_end().as_bytes());
        back.update(b"\n");
        nb += 1;
    }
    if !r.wait().unwrap().success() || nb != n || back.finalize() != sha.finalize() {
        let _ = std::fs::remove_file(&part);
        die("the file reads back differently");
    }
    let _ = std::fs::remove_dir_all(format!("{part}.tmp"));
    std::fs::rename(&part, &a[2]).expect("renaming");
    std::fs::write(&a[3], graphs).expect("GRAPHS");
    let size = std::fs::metadata(&a[2]).unwrap().len();
    println!("{ng} graphs, {n} morphisms, all checks passed, read back identical; {size} bytes, {:.3} per morphism; {:.0} s", size as f64 / n as f64, t0.elapsed().as_secs_f64());
}
