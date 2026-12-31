//! Equivalence of the Rust engine A with Julia's, on fixtures written by
//! `TropicalMorphisms/scripts/export_deform_fixtures.jl`.
//!
//!   tm-deform-check FIXTURES.jsonl [--version 1|2] [--max-errors 20]
//!
//! For every chamber and every edge it compares: status, valw, the wall's kind and label, the wall
//! digests (v1 and v2), the number of candidates, the chambers in the order found (digests v1 and v2,
//! resolution type, sign, |Mult|, split, new column, number of anomalies), the multiset of adjacent
//! chambers, the balance and the anomalies. Exit status 0 = identical.

use serde_json::Value;
use std::collections::HashMap;
use std::io::BufRead;
use tm::canon::{self, Canonizer};
use tm::engine::{deform_edge, EdgeStatus, EngineA, SeenWalls, Want};
use tm::gluing::TreeLike;
use tm::{GGraph, GluingDatum};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn both(c: &mut Canonizer, t: &impl TreeLike, g: &GGraph) -> (String, String) {
    (canon::hex(&canon::morphism_digest_v1(c, t, g).digest), canon::hex(&canon::morphism_digest_v2(c, t, g).digest))
}

fn opt(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).map(|i| args.get(i + 1).expect("missing option value").clone())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = args.first().expect("usage: tm-deform-check FIXTURES.jsonl").clone();
    let version: u8 = opt(&args, "--version").map_or(1, |s| s.parse().unwrap());
    let max_err: usize = opt(&args, "--max-errors").map_or(20, |s| s.parse().unwrap());
    let f = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut engines: HashMap<usize, EngineA> = HashMap::new();
    let mut c = Canonizer::new();
    let (mut nrec, mut nedges, mut nch) = (0usize, 0usize, 0usize);
    let (mut h_checked, mut h_t_bad, mut h_n_bad) = (0usize, 0usize, 0usize);
    let mut bad: HashMap<&'static str, usize> = HashMap::new();
    let mut examples: Vec<String> = Vec::new();
    let t0 = std::time::Instant::now();
    for line in std::io::BufReader::new(f).lines() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        let r: Value = serde_json::from_str(&line).expect("bad JSON line");
        nrec += 1;
        let g = r["g"].as_u64().unwrap() as usize;
        let datum = unhex(r["datum"].as_str().unwrap());
        let m = GluingDatum::decode(&datum).unwrap();
        let e = engines.entry(g).or_insert_with(|| EngineA::new(g, version));
        let mut mismatch = |what: &'static str, detail: String, examples: &mut Vec<String>| {
            *bad.entry(what).or_insert(0) += 1;
            if examples.len() < max_err {
                examples.push(format!("{} (datum {}): {}", what, r["datum"].as_str().unwrap(), detail));
            }
        };
        let gm = GGraph::analyze(&m);
        let (s1, s2) = both(&mut c, &m, &gm);
        if s1 != r["self_v1"].as_str().unwrap() || s2 != r["self_v2"].as_str().unwrap() {
            mismatch("self digest", format!("{s1} {s2}"), &mut examples);
        }
        let selfd: [u8; 16] = unhex(if version == 2 { &s2 } else { &s1 }).try_into().unwrap();
        for ed in r["edges"].as_array().unwrap() {
            nedges += 1;
            let t1 = ed["t1"].as_u64().unwrap() as usize;
            let res = deform_edge(e, &m, t1, &selfd, SeenWalls::None, Want::All);
            let st = match res.status {
                EdgeStatus::Ok => "ok",
                EdgeStatus::Drop => "drop",
                EdgeStatus::Skip => "skip",
            };
            if st != ed["status"].as_str().unwrap() || res.valw as u64 != ed["valw"].as_u64().unwrap() {
                mismatch("status/valw", format!("edge {t1}: {st} {}", res.valw), &mut examples);
                continue;
            }
            if res.status != EdgeStatus::Ok {
                continue;
            }
            let w = res.wall.as_ref().unwrap();
            if w.kind.as_str() != ed["kind"].as_str().unwrap() {
                mismatch("wall kind", format!("edge {t1}: {}", w.kind.as_str()), &mut examples);
            }
            let lab = &ed["label"];
            if (w.label.0 as u64, w.label.1.as_str(), w.label.2, w.label.3)
                != (lab[0].as_u64().unwrap(), lab[1].as_str().unwrap(), lab[2].as_i64().unwrap(), lab[3].as_i64().unwrap())
            {
                mismatch("wall label", format!("edge {t1}: {:?}", w.label), &mut examples);
            }
            let (w1, w2) = both(&mut c, &w.m0, &w.g0);
            if w1 != ed["wall_v1"].as_str().unwrap() || w2 != ed["wall_v2"].as_str().unwrap() {
                mismatch("wall digest", format!("edge {t1}"), &mut examples);
            }
            if res.ncand as u64 != ed["ncand"].as_u64().unwrap() {
                mismatch("ncand", format!("edge {t1}: {} vs {}", res.ncand, ed["ncand"]), &mut examples);
            }
            // chambers in the order found
            let mine: Vec<Value> = res
                .chambers
                .iter()
                .map(|ch| {
                    let (d1, d2) = both(&mut c, &ch.tp, &ch.gp);
                    serde_json::json!([d1, d2, ch.ctype, ch.sign, ch.mult as i64, ch.s, ch.newcol, ch.anomaly.len()])
                })
                .collect();
            nch += mine.len();
            // the datum a shard stores for each chamber (newer fixtures carry it as a 9th entry)
            let mut theirs: Vec<Value> = ed["chambers"].as_array().unwrap().clone();
            let stored: Vec<Option<String>> =
                theirs.iter_mut().map(|v| v.as_array_mut().and_then(|a| (a.len() > 8).then(|| a.pop().unwrap().as_str().unwrap().to_string()))).collect();
            if mine.len() == theirs.len() {
                for (ch, st) in res.chambers.iter().zip(&stored) {
                    let Some(st) = st else { continue };
                    let gl = tm::blowup::dtm_to_gluing(&ch.tp, &ch.gp, m.d).map(|x| canon::hex(&x.encode())).unwrap_or_default();
                    if &gl != st {
                        mismatch("stored datum", format!("edge {t1}: {gl} vs {st}"), &mut examples);
                        break;
                    }
                }
            }
            let theirs = &theirs;
            if mine != *theirs {
                let same_multiset = {
                    let mut a: Vec<String> = mine.iter().map(|v| v.to_string()).collect();
                    let mut b: Vec<String> = theirs.iter().map(|v| v.to_string()).collect();
                    a.sort();
                    b.sort();
                    a == b
                };
                mismatch(if same_multiset { "chambers (order only)" } else { "chambers" },
                    format!("edge {t1}: {} vs {} chambers", mine.len(), theirs.len()), &mut examples);
            }
            // adjacent chambers, as a multiset
            let key = |v: &Value| format!("{}:{}:{}:{}", v[0], v[2], v[3], v[4]);
            let mut u_mine: Vec<String> = res.uniq.iter().map(|&i| key(&mine[i])).collect();
            let mut u_theirs: Vec<String> =
                ed["uniq"].as_array().unwrap().iter().map(|i| key(&theirs[i.as_u64().unwrap() as usize])).collect();
            u_mine.sort();
            u_theirs.sort();
            if u_mine != u_theirs {
                mismatch("adjacent chambers", format!("edge {t1}"), &mut examples);
            }
            // item 3 of the nauty brainstorm: the H type of a regrown chamber is H(M0)'s at a T wall and depends
            // only on the resolution type at an N wall
            {
                let mut w0 = w.g0.clone();
                w0.compute_h();
                let h0 = canon::h_digest(&mut c, &w0);
                let mut by_type: HashMap<u8, String> = HashMap::new();
                for ch in &res.chambers {
                    let hd = canon::hex(&canon::h_digest(&mut c, &ch.gp));
                    match w.kind {
                        tm::engine::WallKind::T => {
                            if hd != canon::hex(&h0) {
                                h_t_bad += 1;
                            }
                        }
                        tm::engine::WallKind::N if ch.ctype != 0 => {
                            if by_type.entry(ch.ctype).or_insert_with(|| hd.clone()) != &hd {
                                h_n_bad += 1;
                            }
                        }
                        _ => {}
                    }
                    h_checked += 1;
                }
            }
            if res.balanced != ed["balanced"].as_bool().unwrap() {
                mismatch("balance", format!("edge {t1}: {}", res.balance_detail), &mut examples);
            }
            let mut a_mine = res.anomalies.clone();
            let mut a_theirs: Vec<String> = ed["anomalies"].as_array().unwrap().iter().map(|s| s.as_str().unwrap().to_string()).collect();
            a_mine.sort();
            a_theirs.sort();
            if a_mine != a_theirs {
                mismatch("anomalies", format!("edge {t1}: {a_mine:?} vs {a_theirs:?}"), &mut examples);
            }
        }
    }
    println!("{path}: {nrec} chambers, {nedges} edges, {nch} regrown chambers compared in {:.1} s (engine version {version})",
        t0.elapsed().as_secs_f64());
    println!("  H type of regrown chambers ({h_checked} checked): {h_t_bad} differ from H(M0) at T walls, {h_n_bad} differ within a resolution type at N walls");
    let mut kinds: Vec<_> = bad.iter().collect();
    kinds.sort();
    for (k, n) in &kinds {
        println!("  MISMATCH {k}: {n}");
    }
    for x in &examples {
        println!("    {x}");
    }
    let ok = bad.is_empty();
    println!("{}", if ok { "PASS: identical to Julia" } else { "FAIL" });
    std::process::exit(if ok { 0 } else { 1 });
}
