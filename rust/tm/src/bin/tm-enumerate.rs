//! All full-dimensional morphisms of one genus (4 or 6), from scratch and in memory (the times in Part II, Section 6.2).
//!
//!   tm-enumerate G [--threads 12] [--digest 2] [--volume] [--dump DIR]
//!
//! Starts from the caterpillar-of-loops seeds (Part II; port of `src/seeds.jl`), deforms every edge of every morphism found and repeats until nothing
//! new appears. The deformation step, the canonical forms and the checks on a new chamber are those of `tm-worker`, called unchanged from the library:
//! `deform_edge`, `EngineA::digest`, `dtm_to_gluing`, `fd_analyze`, `fd_property_violations`, `h_digest`. New here is only the driver: the threads share one
//! queue, one set of chamber digests and one set of wall digests. Each wall is computed once, by the first thread that reaches it.
//! No database is written. `--dump DIR` writes the digests (hex, sorted) to DIR/chambers_gG.txt and DIR/walls_gG.txt, for comparison with another census.
//!
//! `--volume` then runs the volume test for every type of H (as in `tm-volume`), timed separately: V = sum of the weights, PASS if 0 <= C - V < 1e-60.
//!
//! Exit status 0: no anomaly, no unbalanced wall, no violated property (and every type passes, with --volume); 1 otherwise. The counts are printed, not judged.

use mimalloc::MiMalloc;
use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::Instant;
use tm::blowup::dtm_to_gluing;
use tm::canon::{h_digest, hex, multigraph, Canonizer, Digest};
use tm::engine::{deform_edge, limit, EdgeStatus, EngineA, SeenWalls, Want};
use tm::fd::{digest_and_aut, fd_analyze, fd_property_violations};
use tm::linalg::lcm_upto;
use tm::worker::{catalan, chamber_weight_fp, tolerance_fp, FP_BITS};
use tm::{GGraph, GluingDatum, PartTable};

#[global_allocator]
static GLOBAL: MiMalloc = MiMalloc;

// ------------------------------------------------------------------------------------------------
// seeds

/// All b in {+1, -1}^g with total 0 and nonnegative partial sums (`ballot_sequences`).
fn ballot_sequences(g: usize) -> Vec<Vec<i64>> {
    fn rec(g: usize, s: i64, seq: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
        if seq.len() == g {
            if s == 0 {
                out.push(seq.clone());
            }
            return;
        }
        let rem = (g - seq.len()) as i64;
        for b in [1, -1] {
            let s2 = s + b;
            if s2 < 0 || s2 > rem - 1 {
                continue;
            }
            seq.push(b);
            rec(g, s2, seq, out);
            seq.pop();
        }
    }
    let mut out = Vec::new();
    rec(g, 0, &mut Vec::new(), &mut out);
    out
}

/// The caterpillar-of-loops morphism of a ballot sequence (`caterpillar_seed`). Sheets are 0-based here; i runs from 1 to g as in Julia.
fn caterpillar_seed(g: usize, b: &[i64]) -> GluingDatum {
    let d = g / 2 + 1;
    let pt = PartTable::get(d);
    let mut s = vec![0i64; g + 1];
    let mut run = 0;
    for i in 1..g {
        run += b[i - 1];
        s[i] = 1 + run;
    }
    assert!(s[1] == 2 && s[g - 1] == 2, "not a ballot sequence");
    let mut sh: Vec<Vec<usize>> = vec![Vec::new(); g + 1]; // sheets over the spine edge i
    let mut bset: Vec<Vec<usize>> = vec![Vec::new(); g + 1];
    sh[1] = vec![0, 1];
    let mut nxt = 2;
    for i in 2..g {
        bset[i] = sh[i - 1].clone();
        if s[i] == s[i - 1] + 1 {
            bset[i].push(nxt);
            nxt += 1;
            sh[i] = bset[i].clone();
        } else {
            sh[i] = bset[i][..bset[i].len() - 1].to_vec();
        }
    }
    assert_eq!(nxt, d, "wrong degree");
    let mut lp: Vec<Vec<usize>> = vec![Vec::new(); g + 1];
    lp[1] = sh[1].clone();
    lp[g] = sh[g - 1].clone();
    for i in 2..g {
        let mut x = bset[i].clone();
        x.sort();
        lp[i] = x[..2].to_vec();
    }
    // tree vertices: b_2 .. b_{g-1}, then u_1, v_1, u_2, v_2, ...
    let vb = |i: usize| i - 2;
    let vu = |i: usize| g - 2 + 2 * (i - 1);
    let vv = |i: usize| g - 2 + 2 * (i - 1) + 1;
    let discrete = pt.from_blocks(&[]);
    let one = |x: &Vec<usize>| pt.from_blocks(&[x]);
    let (mut ends, mut pe) = (Vec::new(), Vec::new());
    for i in 2..g - 1 {
        ends.push((vb(i), vb(i + 1)));
        pe.push(one(&sh[i]));
    }
    for i in 1..=g {
        let anchor = if i == 1 { 2 } else if i == g { g - 1 } else { i };
        ends.push((vb(anchor), vu(i)));
        pe.push(one(&lp[i]));
        ends.push((vu(i), vv(i)));
        pe.push(discrete);
    }
    let nv = 3 * g - 2;
    let mut pv = vec![discrete; nv];
    for i in 2..g {
        pv[vb(i)] = one(&bset[i]);
    }
    for i in 1..=g {
        pv[vu(i)] = one(&lp[i]);
        pv[vv(i)] = one(&lp[i]);
    }
    assert_eq!(ends.len(), 3 * g - 3);
    GluingDatum { d, nv, ne: ends.len(), ends, pv, pe }
}

// ------------------------------------------------------------------------------------------------
// shared state

/// The digests are SHA-256 output already: their first 8 bytes serve as the hash.
#[derive(Default)]
struct First8(u64);
impl Hasher for First8 {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, b: &[u8]) {
        if b.len() >= 16 {
            self.0 = u64::from_le_bytes(b[..8].try_into().unwrap());
        }
    }
    fn write_usize(&mut self, _: usize) {} // the length prefix of the array
}
type DigestSet = HashSet<Digest, BuildHasherDefault<First8>>;

struct SharedSet(Vec<Mutex<DigestSet>>);
impl SharedSet {
    fn new() -> Self {
        SharedSet((0..1024).map(|_| Mutex::new(DigestSet::default())).collect())
    }
    /// True if the digest is new.
    fn insert(&self, d: &Digest) -> bool {
        let k = u16::from_le_bytes([d[14], d[15]]) as usize % self.0.len();
        self.0[k].lock().unwrap().insert(*d)
    }
    fn sorted(&self) -> Vec<Digest> {
        let mut v: Vec<Digest> = self.0.iter().flat_map(|s| s.lock().unwrap().iter().copied().collect::<Vec<_>>()).collect();
        v.sort_unstable();
        v
    }
}

struct Queue {
    todo: VecDeque<(GluingDatum, Digest)>,
    busy: usize,
}

struct Node {
    digest: Digest,
    datum: Vec<u8>,
    mult: u128,
    h: Digest,
}

#[derive(Default)]
struct Out {
    nodes: Vec<Node>,
    processed: u64,
    walls: u64,
    skipped: u64,
    drops: u64,
    unbalanced: u64,
    problems: Vec<String>,
    nproblems: u64,
}
impl Out {
    fn problem(&mut self, s: String) {
        self.nproblems += 1;
        if self.problems.len() < 5 {
            self.problems.push(s);
        }
    }
}

/// A new chamber: analysed again from its gluing datum and checked, as `run_export_job` does before it stores one.
fn new_node(cz: &mut Canonizer, g: usize, m: &GluingDatum, digest: Digest, mult: Option<i128>, out: &mut Out) {
    let Some(info) = fd_analyze(m, g) else {
        out.problem(format!("not full-dimensional: {m:?}"));
        return;
    };
    if mult.is_some_and(|x| x != info.mult.abs()) {
        out.problem(format!("|Mult| {mult:?} at the wall, {} from the datum", info.mult.abs()));
    }
    let viol = fd_property_violations(m, &info);
    if !viol.is_empty() {
        out.problem(format!("FD property violations {viol:?}"));
    }
    out.nodes.push(Node { digest, datum: m.encode(), mult: info.mult.unsigned_abs(), h: h_digest(cz, &info.g) });
}

fn work(g: usize, version: u8, q: &Mutex<Queue>, cv: &Condvar, nodes: &SharedSet, walls: &SharedSet) -> Out {
    const BATCH: usize = 8;
    let mut e = EngineA::new(g, version);
    let mut cz = Canonizer::new();
    let mut out = Out::default();
    let mut found: Vec<(GluingDatum, Digest)> = Vec::new();
    let mut batch: Vec<(GluingDatum, Digest)> = Vec::new();
    loop {
        {
            let mut s = q.lock().unwrap();
            if !batch.is_empty() {
                s.busy -= 1;
                batch.clear();
                s.todo.extend(found.drain(..));
                cv.notify_all();
            }
            while s.todo.is_empty() && s.busy > 0 {
                s = cv.wait(s).unwrap();
            }
            if s.todo.is_empty() {
                cv.notify_all();
                return out;
            }
            let k = s.todo.len().min(BATCH);
            batch.extend(s.todo.drain(..k));
            s.busy += 1;
        }
        for (m, dg) in &batch {
            out.processed += 1;
            for t1 in 0..m.ne {
                // the wall's digest, exactly as deform_edge computes it when it keeps the record of seen walls itself
                let (m0, _) = limit(m, t1);
                if m0.genus() < g as i64 {
                    out.drops += 1;
                    continue;
                }
                let mut g0 = GGraph::build(&m0);
                g0.compute_core();
                if !walls.insert(&e.digest(&m0, &g0)) {
                    out.skipped += 1;
                    continue;
                }
                let res = deform_edge(&mut e, m, t1, dg, SeenWalls::None, Want::All);
                out.walls += 1;
                if res.status != EdgeStatus::Ok {
                    out.problem(format!("unexpected status {:?}", res.status));
                }
                if !res.balanced {
                    out.unbalanced += 1;
                    out.problem(format!("unbalanced wall: {}", res.balance_detail));
                }
                if !res.anomalies.is_empty() {
                    out.problem(res.anomalies.join("; "));
                }
                for ch in &res.chambers {
                    let cd = ch.digest.expect("Want::All");
                    if !nodes.insert(&cd) {
                        continue;
                    }
                    match dtm_to_gluing(&ch.tp, &ch.gp, g / 2 + 1) {
                        Err(x) => out.problem(x),
                        Ok(mn) => {
                            new_node(&mut cz, g, &mn, cd, Some(ch.mult), &mut out);
                            found.push((mn, cd));
                        }
                    }
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// volume test

/// |Aut_E(H)|: the order of the group of edge permutations induced by the automorphisms of H (as in `tm-volume`).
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

/// The sum of the weights per type of H, every chamber analysed again from its datum.
fn volumes(g: usize, version: u8, threads: usize, nodes: &[Node]) -> (HashMap<Digest, BigUint>, Vec<String>) {
    let next = AtomicUsize::new(0);
    let parts: Vec<_> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                sc.spawn(|| {
                    let mut cz = Canonizer::new();
                    let l = lcm_upto(g / 2 + 1);
                    let mut v: HashMap<Digest, (usize, BigUint)> = HashMap::new();
                    let mut bad = Vec::new();
                    loop {
                        let i = next.fetch_add(256, Ordering::Relaxed);
                        if i >= nodes.len() {
                            return (v, bad);
                        }
                        for x in &nodes[i..(i + 256).min(nodes.len())] {
                            let m = GluingDatum::decode(&x.datum).expect("own encoding");
                            let info = fd_analyze(&m, g).expect("full-dimensional");
                            let e = v.entry(x.h).or_insert_with(|| {
                                let (nh, ed) = info.g.h_edge_list();
                                (edge_aut_order(&mut cz, nh, &ed), BigUint::zero())
                            });
                            let (dg, a) = digest_and_aut(&mut cz, &m, &info.g, version);
                            if dg != x.digest {
                                bad.push(format!("digest {} recomputed as {}", hex(&x.digest), hex(&dg)));
                            }
                            if e.0 % a != 0 {
                                bad.push(format!("|Aut_E(phi)| = {a} does not divide {}", e.0));
                            }
                            e.1 += chamber_weight_fp(&info, e.0 / a, l);
                        }
                    }
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().expect("a thread panicked")).collect()
    });
    let mut v: HashMap<Digest, BigUint> = HashMap::new();
    let mut bad = Vec::new();
    for (p, b) in parts {
        for (h, (_, x)) in p {
            *v.entry(h).or_insert_with(BigUint::zero) += x;
        }
        bad.extend(b);
    }
    (v, bad)
}

fn main() {
    let t0 = Instant::now();
    let a: Vec<String> = std::env::args().skip(1).collect();
    let opt = |k: &str| a.iter().position(|x| x == k).map(|i| a.get(i + 1).unwrap_or_else(|| panic!("{k} needs a value")).clone());
    let g: usize = a.first().and_then(|x| x.parse().ok()).unwrap_or_else(|| {
        eprintln!("usage: tm-enumerate G [--threads 12] [--digest 2] [--volume] [--dump DIR]   (G = 4 or 6)");
        std::process::exit(2);
    });
    assert!(g == 4 || g == 6, "G must be 4 or 6: genus 8 has 24,252,959,821 classes and does not fit in memory");
    let threads: usize = opt("--threads").map_or(12, |x| x.parse().expect("--threads"));
    let version: u8 = opt("--digest").map_or(2, |x| x.parse().expect("--digest"));

    let (nodes, walls) = (SharedSet::new(), SharedSet::new());
    let mut out = Out::default();
    let mut todo = VecDeque::new();
    let seqs = ballot_sequences(g);
    {
        let mut e = EngineA::new(g, version);
        let mut cz = Canonizer::new();
        for b in &seqs {
            let m = caterpillar_seed(g, b);
            let dg = e.digest(&m, &GGraph::analyze(&m));
            if nodes.insert(&dg) {
                new_node(&mut cz, g, &m, dg, None, &mut out);
                todo.push_back((m, dg));
            }
        }
    }
    println!("genus {g}, degree {}, {} seeds from {} ballot sequences, {threads} threads, digest v{version}", g / 2 + 1, todo.len(), seqs.len());
    let (q, cv) = (Mutex::new(Queue { todo, busy: 0 }), Condvar::new());
    let parts: Vec<Out> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(|| work(g, version, &q, &cv, &nodes, &walls))).collect();
        hs.into_iter().map(|h| h.join().expect("a thread panicked")).collect()
    });
    for p in parts {
        out.nodes.extend(p.nodes);
        out.processed += p.processed;
        out.walls += p.walls;
        out.skipped += p.skipped;
        out.drops += p.drops;
        out.unbalanced += p.unbalanced;
        out.nproblems += p.nproblems;
        out.problems.extend(p.problems);
    }
    let mut mults: BTreeMap<u128, u64> = BTreeMap::new();
    let mut types: HashSet<Digest> = HashSet::new();
    for n in &out.nodes {
        *mults.entry(n.mult).or_insert(0) += 1;
        types.insert(n.h);
    }
    let secs = t0.elapsed().as_secs_f64();
    println!("classes {}  processed {}  types {}  walls {}  (skipped {}, genus drops {})", out.nodes.len(), out.processed, types.len(), out.walls, out.skipped, out.drops);
    println!("multiplicities {mults:?}");
    println!("problems {}  unbalanced walls {}", out.nproblems, out.unbalanced);
    for p in out.problems.iter().take(10) {
        println!("  {p}");
    }
    println!("ENUMERATED in {secs:.4} s");
    let mut ok = out.nproblems == 0 && out.processed == out.nodes.len() as u64;

    if a.iter().any(|x| x == "--volume") {
        let t1 = Instant::now();
        let (v, bad) = volumes(g, version, threads, &out.nodes);
        let c = BigUint::from(catalan(g as u64 / 2)) << FP_BITS;
        let pass = v.values().filter(|&x| *x <= c && &c - x < tolerance_fp()).count();
        for b in bad.iter().take(10) {
            println!("  {b}");
        }
        println!("VOLUME: {pass} of {} types PASS (sum {}, tolerance 1e-60), {} problems, in {:.4} s", v.len(), catalan(g as u64 / 2), bad.len(), t1.elapsed().as_secs_f64());
        ok &= pass == v.len() && bad.is_empty();
    }
    if let Some(dir) = opt("--dump") {
        for (name, set) in [("chambers", &nodes), ("walls", &walls)] {
            let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{dir}/{name}_g{g}.txt")).expect("--dump"));
            for d in set.sorted() {
                writeln!(f, "{}", hex(&d)).unwrap();
            }
        }
    }
    std::process::exit(!ok as i32);
}
