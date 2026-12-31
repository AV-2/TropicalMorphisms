//! Volume test of complete genus-8 types from their Parquet files (Part II, Lemma 6.1).
//!
//!   tm-volume TYPES.tsv PARQUET_DIR OUT.tsv [THREADS] [TYPE ...]
//!
//! TYPES.tsv: type, file, bytes, md5, chambers, hdigest (hex, v1 digest of H), |Aut_E(H)|; one line per type, no header.
//! For each type the program reads only `datum` (and `mult`, `nc` to compare) and recomputes everything else:
//!   * decode the gluing datum; H must be trivalent of genus 8 with the type's digest, and det A != 0 (`fd_analyze`);
//!   * |Mult| (compared with the stored value), |Aut_E(phi)| and the v2 digest, from one canonization;
//!   * n_c = |Aut_E(H)| / |Aut_E(phi)| (compared with the stored nc where there is one);
//!   * the weight w_c = |Mult| n_c |det A| / prod_j s_j(A), rounded down to a multiple of 2^-600.
//! The digests must be pairwise distinct. Then V = sum w_c <= 14, with equality exactly if the list is complete
//! (Part II, Section 6.1; every weight is >= 300^-21 > 9e-53). PASS needs 0 <= 14 - V < 1e-60: at most 2^-600 is lost
//! per chamber.
//! OUT.tsv is appended after each type; a type that is already there is skipped, so the run can be stopped and resumed.

use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::HashSet;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::{mpsc, Arc, Mutex};
use std::time::Instant;
use tm::canon::{h_digest, hex, multigraph, Canonizer};
use tm::fd::{digest_and_aut, fd_analyze};
use tm::gluing::GluingDatum;
use tm::linalg::lcm_upto;
use tm::worker::{chamber_weight_fp, format_fp, tolerance_fp};

const FP_BITS: usize = 600;

#[derive(Default)]
struct Part {
    v: BigUint,
    n: u64,
    digests: Vec<[u8; 16]>,
    nc_missing: u64,
    aut_h: usize,
    errors: Vec<String>,
}

/// |Aut_E(H)|: the order of the group of edge permutations induced by the automorphisms of H.
fn edge_aut_order(cz: &mut Canonizer, nh: usize, edges: &[(usize, usize)]) -> usize {
    cz.v1(&multigraph(nh, edges), true);
    let ne = edges.len();
    let gens: Vec<Vec<usize>> = cz.generators.iter().map(|g| (0..ne).map(|i| g[nh + i] as usize - nh).collect()).collect();
    let id: Vec<usize> = (0..ne).collect();
    let mut seen: HashSet<Vec<usize>> = HashSet::from([id.clone()]);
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

fn chamber(cz: &mut Canonizer, line: &str, hdig: &str, aut_h: usize, l: i64, p: &mut Part) -> Result<(), String> {
    let v: Vec<&str> = line.split(',').collect();
    if v.len() != 3 {
        return Err(format!("csv line with {} fields", v.len()));
    }
    let bytes: Vec<u8> = (0..v[0].len()).step_by(2).map(|i| u8::from_str_radix(&v[0][i..i + 2], 16).map_err(|e| e.to_string())).collect::<Result<_, _>>()?;
    let m = GluingDatum::decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    if m.d != 5 {
        return Err(format!("degree {}", m.d));
    }
    let info = fd_analyze(&m, 8).ok_or("not full-dimensional of genus 8")?;
    if hex(&h_digest(cz, &info.g)) != hdig {
        return Err("H is not the type's graph".into());
    }
    if p.aut_h == 0 {
        let (nh, e) = info.g.h_edge_list();
        p.aut_h = edge_aut_order(cz, nh, &e);
        if p.aut_h != aut_h {
            return Err(format!("|Aut_E(H)| = {} here, {aut_h} in the list", p.aut_h));
        }
    }
    let mult: u128 = v[1].trim().parse().map_err(|_| "mult")?;
    if info.mult.unsigned_abs() != mult {
        return Err(format!("|Mult| {} computed, {mult} stored", info.mult.unsigned_abs()));
    }
    let (dg, a) = digest_and_aut(cz, &m, &info.g, 2);
    if aut_h % a != 0 {
        return Err(format!("|Aut_E(phi)| = {a} does not divide {aut_h}"));
    }
    let nc = aut_h / a;
    match v[2].trim() {
        "" | "NULL" => p.nc_missing += 1,
        x if x.parse::<usize>() == Ok(nc) => {}
        x => return Err(format!("n_c {nc} computed, {x} stored")),
    }
    p.v += chamber_weight_fp(&info, nc, l);
    p.digests.push(dg);
    p.n += 1;
    Ok(())
}

fn run_type(file: &str, hdig: &str, aut_h: usize, threads: usize) -> Result<Part, String> {
    let sql = format!("SET threads=1; SET memory_limit='600MB'; SELECT hex(datum), mult, nc FROM '{file}'");
    let mut child = Command::new("duckdb").args(["-csv", "-noheader", "-c", &sql]).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().map_err(|e| format!("duckdb: {e}"))?;
    let (tx, rx) = mpsc::sync_channel::<Vec<String>>(4 * threads);
    let rx = Arc::new(Mutex::new(rx));
    let hdig = hdig.to_string();
    let hs: Vec<_> = (0..threads)
        .map(|_| {
            let (rx, hdig) = (rx.clone(), hdig.clone());
            std::thread::spawn(move || {
                let mut cz = Canonizer::new();
                let l = lcm_upto(5);
                let mut p = Part::default();
                loop {
                    let b = rx.lock().unwrap().recv();
                    let Ok(b) = b else { break };
                    for line in b {
                        if let Err(e) = chamber(&mut cz, &line, &hdig, aut_h, l, &mut p) {
                            if p.errors.len() < 5 {
                                p.errors.push(format!("{e} [{}]", &line[..line.len().min(60)]));
                            }
                        }
                    }
                }
                p
            })
        })
        .collect();
    let mut batch = Vec::with_capacity(2000);
    for line in BufReader::with_capacity(1 << 20, child.stdout.take().unwrap()).lines() {
        batch.push(line.map_err(|e| e.to_string())?);
        if batch.len() == 2000 {
            tx.send(std::mem::replace(&mut batch, Vec::with_capacity(2000))).unwrap();
        }
    }
    tx.send(batch).unwrap();
    drop(tx);
    let mut t = Part { v: BigUint::zero(), ..Default::default() };
    for h in hs {
        let p = h.join().map_err(|_| "a worker thread panicked".to_string())?;
        t.v += p.v;
        t.n += p.n;
        t.nc_missing += p.nc_missing;
        t.digests.extend(p.digests);
        t.errors.extend(p.errors);
    }
    if !child.wait().map_err(|e| e.to_string())?.success() {
        return Err("duckdb failed".into());
    }
    Ok(t)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 4 {
        eprintln!("usage: tm-volume TYPES.tsv PARQUET_DIR OUT.tsv [THREADS] [TYPE ...]");
        std::process::exit(2);
    }
    let threads: usize = a.get(4).map_or(4, |x| x.parse().expect("threads"));
    let only: HashSet<&str> = a.iter().skip(5).map(|s| s.as_str()).collect();
    let done: HashSet<String> = std::fs::read_to_string(&a[3]).unwrap_or_default().lines().filter_map(|l| l.split('\t').next().map(String::from)).collect();
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).expect("OUT.tsv");
    let four = BigUint::from(14u8) << FP_BITS;
    let (mut bad, mut n) = (0, 0);
    for l in std::fs::read_to_string(&a[1]).expect("TYPES.tsv").lines() {
        let f: Vec<&str> = l.split('\t').collect();
        assert!(f.len() >= 7, "TYPES.tsv: 7 fields expected: {l}");
        if done.contains(f[0]) || (!only.is_empty() && !only.contains(f[0])) {
            continue;
        }
        let path = format!("{}/{}", a[2], f[1]);
        if !std::path::Path::new(&path).exists() {
            println!("type {}: no file yet, skipped", f[0]);
            continue;
        }
        let t0 = Instant::now();
        n += 1;
        let line = match run_type(&path, f[5], f[6].parse().expect("autE"), threads) {
            Err(e) => {
                bad += 1;
                format!("{}\tERROR\t{e}", f[0])
            }
            Ok(mut p) => {
                p.digests.sort_unstable();
                p.digests.dedup();
                let want: u64 = f[4].parse().expect("chambers");
                let (sign, dev) = if p.v > four { ("+", &p.v - &four) } else { ("-", &four - &p.v) };
                let status = if !p.errors.is_empty() {
                    "ERROR"
                } else if p.digests.len() as u64 != p.n {
                    "DUPLICATES"
                } else if p.n != want {
                    "COUNT"
                } else if sign == "-" && dev < tolerance_fp() {
                    "PASS"
                } else if sign == "-" {
                    "INCOMPLETE"
                } else {
                    "ABOVE"
                };
                bad += (status != "PASS") as i32;
                format!("{}\t{status}\t{}\t{}\t{}\t{sign}{}\t{}\t{:.1}\t{}", f[0], p.n, p.digests.len(), p.nc_missing, &format_fp(&dev), &format_fp(&p.v)[..70], t0.elapsed().as_secs_f64(), p.errors.join(" ; "))
            }
        };
        writeln!(out, "{line}").unwrap();
        out.flush().unwrap();
        println!("{}", line.split('\t').take(5).collect::<Vec<_>>().join(" ") + &format!(" {:.1} s", t0.elapsed().as_secs_f64()));
    }
    println!("{n} types tested now, {bad} not PASS");
    std::process::exit((bad > 0) as i32);
}
