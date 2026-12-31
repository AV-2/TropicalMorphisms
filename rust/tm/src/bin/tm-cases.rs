//! All full-dimensional morphisms of one genus, as `tm-enumerate`, with a choice of the engine: the general one (every regrowth is tried) or the case analysis of
//! the papers (`tm::cases`), or both at every wall, to compare them.
//!
//! Walls that are done are skipped without a canonical form of the wall: a wall, when it is computed, gives all its neighbours, each with the edge that leads back to
//! the wall, and that edge is marked as done at that neighbour. The marks belong to the isomorphism class and cover the whole orbit of the edge under Aut(phi).
//!
//!   tm-cases G [--engine cases|general|both] [--threads 12] [--volume] [--dump DIR] [--limit N [--seed S]]
//!
//! `both`: at every wall the neighbours of the two engines are compared as multisets of digests (v2). The first differences are printed, smallest index first.
//! `--limit N` (any even G from 4 to 12): stop after about N chambers, taken in random order from those found, so that the sample goes deep into the space.
//! `--inside --seeds FILE` (engine `cases`): stay over one trivalent graph H. Only walls with trivalent limit are crossed; an edge whose limit has a 4-valent vertex is passed over.
//! FILE: gluing data, one hex line each, all of the same H. The chambers reached are all those over H exactly if the seeds meet every component, for instance if they contain the
//! fibre over one general point; the volume test decides.
//! The checks on a new chamber and the volume test are those of `tm-enumerate`. With `cases` the balancing condition is not checked at the walls, because the
//! multiplicities are not computed there; every new chamber is analysed and checked as before.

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
use tm::canon::{h_digest, hex, morphism_graph_v2, multigraph, Canonizer, Digest};
use tm::cases::{star, CASES};
use tm::engine::{deform_edge, limit, EdgeStatus, EngineA, SeenWalls, Want};
use tm::fd::{digest_and_aut, fd_analyze, fd_property_violations};
use tm::linalg::lcm_upto;
use tm::worker::{catalan, chamber_weight_fp, tolerance_fp, FP_BITS};
use tm::{GGraph, GluingDatum, PartTable, TreeLike};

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

/// The orbit of every edge of T under Aut(phi), as bits at the canonical positions of its edges.
type Orbits = [u64; 40];

/// The digest (v2) of a morphism and the orbits of the edges of T, from one canonization.
fn digest_and_orbits(cz: &mut Canonizer, t: &impl TreeLike, g: &GGraph) -> (Digest, Orbits) {
    let digest = cz.v2(&morphism_graph_v2(t, g).x, true).digest;
    let (nv, ne) = (t.nv(), t.ne());
    assert!(nv <= 40 && ne <= 40);
    // canonical numbers of the T-vertices, which are the nodes 0..nv of the graph
    let mut pos = [0usize; 40];
    for (k, &v) in cz.lab().iter().enumerate() {
        if (v as usize) < nv {
            pos[v as usize] = k;
        }
    }
    let code = |a: usize, b: usize| if a < b { a * 1024 + b } else { b * 1024 + a };
    let mut order: [(usize, usize); 40] = [(usize::MAX, 0); 40];
    for (i, &(a, b)) in t.ends().iter().enumerate() {
        order[i] = (code(pos[a], pos[b]), i);
    }
    order[..ne].sort_unstable();
    let mut orb = [0u64; 40];
    for (k, &(_, i)) in order[..ne].iter().enumerate() {
        orb[i] = 1 << k;
    }
    // merge along the generators, until nothing changes (they are few and small)
    if !cz.generators.is_empty() {
        let ends = t.ends();
        let mut image = Vec::with_capacity(cz.generators.len() * ne);
        for gamma in &cz.generators {
            for (i, &(a, b)) in ends.iter().enumerate() {
                let c = code(gamma[a] as usize, gamma[b] as usize);
                let j = ends.iter().position(|&(x, y)| code(x, y) == c).expect("an automorphism permutes the edges of T");
                if j != i {
                    image.push((i, j));
                }
            }
        }
        loop {
            let mut changed = false;
            for &(i, j) in &image {
                let u = orb[i] | orb[j];
                if orb[i] != u || orb[j] != u {
                    orb[i] = u;
                    orb[j] = u;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    (digest, orb)
}

/// The classes found, each with the marks of its edges.
struct Marks(Vec<Mutex<HashMap<Digest, u64, BuildHasherDefault<First8>>>>);
impl Marks {
    fn new() -> Self {
        Marks((0..1024).map(|_| Mutex::new(HashMap::default())).collect())
    }
    fn shard(&self, d: &Digest) -> &Mutex<HashMap<Digest, u64, BuildHasherDefault<First8>>> {
        &self.0[u16::from_le_bytes([d[14], d[15]]) as usize % self.0.len()]
    }
    /// Marks the edges `bits` of a class; true if the class is new.
    fn mark(&self, d: &Digest, bits: u64) -> bool {
        let mut new = false;
        *self.shard(d).lock().unwrap().entry(*d).or_insert_with(|| {
            new = true;
            0
        }) |= bits;
        new
    }
    /// True if the orbit is not marked yet; it is marked now, and the caller must compute the wall.
    fn claim(&self, d: &Digest, orbit: u64) -> bool {
        let mut s = self.shard(d).lock().unwrap();
        let m = s.get_mut(d).expect("a class in the queue is known");
        let free = *m & orbit == 0;
        *m |= orbit;
        free
    }
    fn sorted(&self) -> Vec<Digest> {
        let mut v: Vec<Digest> = self.0.iter().flat_map(|s| s.lock().unwrap().keys().copied().collect::<Vec<_>>()).collect();
        v.sort_unstable();
        v
    }
}

type Item = (GluingDatum, Digest, Orbits);

#[derive(Clone, Copy, PartialEq)]
enum Engine {
    General,
    Cases,
    Both,
}

struct Settings {
    g: usize,
    engine: Engine,
    limit: u64,
    inside: bool,
}

struct Queue {
    todo: VecDeque<Item>,
    rng: u64,
    started: u64,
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
    /// edges passed over because H changes there (`--inside`)
    passed: u64,
    /// nanoseconds spent on new chambers (datum, analysis, checks), all threads
    new_ns: u64,
    /// per case: walls, neighbours, morphisms of the list with det A = 0
    cases: [[u64; 3]; 22],
    problems: Vec<String>,
    nproblems: u64,
    differ: u64,
    differences: Vec<(Vec<u8>, String)>,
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

fn work(set: &Settings, q: &Mutex<Queue>, cv: &Condvar, nodes: &Marks) -> Out {
    const BATCH: usize = 8;
    let g = set.g;
    let mut e = EngineA::new(g, 2);
    let mut cz = Canonizer::new();
    let mut out = Out::default();
    let mut found: Vec<Item> = Vec::new();
    let mut batch: Vec<Item> = Vec::new();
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
            if set.limit > 0 {
                if s.started >= set.limit {
                    s.todo.clear();
                    cv.notify_all();
                    continue;
                }
                // a sample: random chambers of the queue, which is kept at a bounded size
                for _ in 0..BATCH {
                    if s.todo.is_empty() {
                        break;
                    }
                    s.rng ^= s.rng << 13;
                    s.rng ^= s.rng >> 7;
                    s.rng ^= s.rng << 17;
                    let i = (s.rng % s.todo.len() as u64) as usize;
                    batch.push(s.todo.swap_remove_back(i).unwrap());
                }
                if s.todo.len() > 200_000 {
                    s.todo.truncate(100_000);
                }
            } else {
                let k = s.todo.len().min(BATCH);
                batch.extend(s.todo.drain(..k));
            }
            s.started += batch.len() as u64;
            s.busy += 1;
        }
        for (m, dg, orb) in &batch {
            out.processed += 1;
            for t1 in 0..m.ne {
                if !nodes.claim(dg, orb[t1]) {
                    out.skipped += 1;
                    continue;
                }
                let mut back = false;
                let mut take = |tp: &tm::Tree, gp: &GGraph, mult: Option<i128>, out: &mut Out, cz: &mut Canonizer| {
                    let (cd, o) = digest_and_orbits(cz, tp, gp);
                    let t = tp.ne - 1; // the new edge t1'
                    back |= cd == *dg && o[t] == orb[t1];
                    if nodes.mark(&cd, o[t]) {
                        let t0 = Instant::now();
                        match dtm_to_gluing(tp, gp, g / 2 + 1) {
                            Err(x) => out.problem(x),
                            Ok(mn) => {
                                assert_eq!(mn.ends, tp.ends); // same tree, same numbering: the orbits hold for the datum too
                                new_node(cz, g, &mn, cd, mult, out);
                                found.push((mn, cd, o));
                            }
                        }
                        out.new_ns += t0.elapsed().as_nanos() as u64;
                    }
                    cd
                };
                let mut by_cases: Vec<Digest> = Vec::new();
                let mut case = usize::MAX;
                if set.engine != Engine::General {
                    let (m0, iw) = limit(m, t1);
                    if m0.genus() < g as i64 {
                        out.drops += orb[t1].count_ones() as u64;
                        continue;
                    }
                    let mut g0 = GGraph::build(&m0);
                    g0.compute_core();
                    if set.inside && (0..g0.nvg).any(|x| g0.vt[x] == iw && g0.alive_v[x] && g0.cd[x] == 4) {
                        out.passed += 1;
                        continue;
                    }
                    match star(g, e.l, &m0, iw, &mut g0) {
                        Err(x) => out.problem(format!("cases: {x}; chamber {} edge {t1}", hex(&m.encode()))),
                        Ok(st) => {
                            case = st.case;
                            let c = &mut out.cases[case];
                            c[0] += 1;
                            c[1] += st.neighbours.len() as u64;
                            c[2] += st.rank_deficient as u64;
                            for n in &st.neighbours {
                                let cd = take(&n.tp, &n.gp, None, &mut out, &mut cz);
                                by_cases.push(cd);
                            }
                        }
                    }
                }
                out.walls += 1;
                if set.engine != Engine::Cases {
                    // no digests from the engine: they are computed in `take`, together with the orbits
                    let res = deform_edge(&mut e, m, t1, dg, SeenWalls::None, Want::Chamber(&|_| false));
                    if res.status == EdgeStatus::Drop {
                        out.walls -= 1;
                        out.drops += orb[t1].count_ones() as u64;
                        continue;
                    }
                    if !res.balanced {
                        out.unbalanced += 1;
                        out.problem(format!("unbalanced wall: {}", res.balance_detail));
                    }
                    // the engine misses the source because it computed no digest; the check is done below
                    for a in res.anomalies.iter().filter(|a| *a != "the original morphism was not regrown") {
                        out.problem(a.clone());
                    }
                    let mut general: Vec<Digest> = Vec::new();
                    for (i, ch) in res.chambers.iter().enumerate() {
                        if !ch.anomaly.is_empty() {
                            out.problem(format!("chamber anomaly: {}", ch.anomaly.join("; ")));
                        }
                        let cd = take(&ch.tp, &ch.gp, Some(ch.mult), &mut out, &mut cz);
                        if res.uniq.contains(&i) {
                            general.push(cd);
                        }
                    }
                    if set.engine == Engine::Both {
                        general.sort_unstable();
                        by_cases.sort_unstable();
                        if general != by_cases {
                            out.differ += 1;
                            let w = res.wall.as_ref().unwrap();
                            out.differences.push((m.encode(), format!("case {}: {} neighbours by cases, {} in general; label {:?}; chamber {} edge {t1}; limit {}",
                                CASES.get(case).unwrap_or(&"?"), by_cases.len(), general.len(), w.label, hex(&m.encode()), hex(&w.m0.encode()))));
                            out.differences.sort();
                            out.differences.truncate(3);
                        }
                    }
                }
                if !back {
                    out.problem("the source was not regrown at an edge of the orbit".into());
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
fn volumes(g: usize, threads: usize, nodes: &[Node]) -> (HashMap<Digest, BigUint>, Vec<String>) {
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
                            let (dg, a) = digest_and_aut(&mut cz, &m, &info.g, 2);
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
        eprintln!("usage: tm-cases G [--engine cases|general|both] [--threads 12] [--volume] [--dump DIR] [--limit N [--seed S]]");
        std::process::exit(2);
    });
    let limit: u64 = opt("--limit").map_or(0, |x| x.parse().expect("--limit"));
    let seed: u64 = opt("--seed").map_or(1, |x| x.parse().expect("--seed"));
    let engine = match opt("--engine").as_deref() {
        None | Some("cases") => Engine::Cases,
        Some("general") => Engine::General,
        Some("both") => Engine::Both,
        Some(x) => panic!("--engine {x}"),
    };
    assert!(g == 4 || g == 6 || a.iter().any(|x| x == "--inside") || (limit > 0 && g % 2 == 0 && g <= 12), "G must be 4 or 6, or even up to 12 with --limit");
    let inside = a.iter().any(|x| x == "--inside");
    assert!(!inside || engine == Engine::Cases, "--inside works with the case engine");
    let set = Settings { g, engine, limit, inside };
    let threads: usize = opt("--threads").map_or(12, |x| x.parse().expect("--threads"));

    let nodes = Marks::new();
    let mut out = Out::default();
    let mut todo = VecDeque::new();
    let seqs = ballot_sequences(g);
    {
        let mut cz = Canonizer::new();
        let seeds: Vec<GluingDatum> = match opt("--seeds") {
            None => seqs.iter().map(|b| caterpillar_seed(g, b)).collect(),
            Some(f) => std::fs::read_to_string(&f).expect("--seeds").lines().map(|l| {
                let l = l.trim();
                let b: Vec<u8> = (0..l.len()).step_by(2).map(|i| u8::from_str_radix(&l[i..i + 2], 16).expect("hex")).collect();
                GluingDatum::decode(&b).expect("gluing datum")
            }).collect(),
        };
        for m in seeds {
            let (dg, orb) = digest_and_orbits(&mut cz, &m, &GGraph::analyze(&m));
            if nodes.mark(&dg, 0) {
                new_node(&mut cz, g, &m, dg, None, &mut out);
                todo.push_back((m, dg, orb));
            }
        }
    }
    println!("genus {g}, degree {}, {} seeds from {} ballot sequences, {threads} threads, digest v2, marks, engine {}", g / 2 + 1, todo.len(), seqs.len(), match engine { Engine::General => "general", Engine::Cases => "cases", Engine::Both => "both" });
    let (q, cv) = (Mutex::new(Queue { todo, busy: 0, started: 0, rng: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1 }), Condvar::new());
    let parts: Vec<Out> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads).map(|_| sc.spawn(|| work(&set, &q, &cv, &nodes))).collect();
        hs.into_iter().map(|h| h.join().expect("a thread panicked")).collect()
    });
    for p in parts {
        out.nodes.extend(p.nodes);
        out.processed += p.processed;
        out.walls += p.walls;
        out.skipped += p.skipped;
        out.drops += p.drops;
        out.unbalanced += p.unbalanced;
        out.passed += p.passed;
        out.new_ns += p.new_ns;
        out.differ += p.differ;
        out.differences.extend(p.differences);
        for (x, y) in out.cases.iter_mut().zip(&p.cases) {
            for i in 0..3 {
                x[i] += y[i];
            }
        }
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
    println!("classes {}  processed {}  types {}  walls computed {}  (edges skipped {}, genus drops {})", out.nodes.len(), out.processed, types.len(), out.walls, out.skipped, out.drops);
    if engine != Engine::General {
        println!("{:<24} {:>10} {:>11} {:>8}", "case", "walls", "neighbours", "det = 0");
        for (n, c) in CASES.iter().zip(&out.cases).take(21) {
            println!("{n:<24} {:>10} {:>11} {:>8}", c[0], c[1], c[2]);
        }
    }
    if engine == Engine::Both {
        println!("WALLS WHERE THE ENGINES DIFFER: {}", out.differ);
        out.differences.sort();
        for (_, x) in out.differences.iter().take(3) {
            println!("  {x}");
        }
    }
    let full = (1u64 << (3 * g - 3)) - 1;
    let open: usize = nodes.0.iter().map(|s| s.lock().unwrap().values().filter(|&&m| m != full).count()).sum();
    if open > 0 && limit == 0 {
        out.problem(format!("{open} classes with an unmarked edge"));
    }
    println!("multiplicities {mults:?}");
    println!("problems {}  unbalanced walls {}", out.nproblems, out.unbalanced);
    for p in out.problems.iter().take(10) {
        println!("  {p}");
    }
    let cpu = {
        let mut u: libc::rusage = unsafe { std::mem::zeroed() };
        unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut u) };
        u.ru_utime.tv_sec as f64 + u.ru_utime.tv_usec as f64 / 1e6 + u.ru_stime.tv_sec as f64 + u.ru_stime.tv_usec as f64 / 1e6
    };
    println!("ENUMERATED in {secs:.4} s");
    println!("CPU {cpu:.1} s: {:.4} ms per class found, {:.4} ms per wall computed; new chambers {:.4} ms each; edges passed over {}", 1e3 * cpu / out.nodes.len() as f64,
        1e3 * cpu / out.walls.max(1) as f64, out.new_ns as f64 / 1e6 / out.nodes.len() as f64, out.passed);
    let mut ok = out.nproblems == 0 && out.differ == 0 && (limit > 0 || out.processed == out.nodes.len() as u64);

    if a.iter().any(|x| x == "--volume") {
        let t1 = Instant::now();
        let (v, bad) = volumes(g, threads, &out.nodes);
        let c = BigUint::from(catalan(g as u64 / 2)) << FP_BITS;
        let pass = v.values().filter(|&x| *x <= c && &c - x < tolerance_fp()).count();
        for b in bad.iter().take(10) {
            println!("  {b}");
        }
        println!("VOLUME: {pass} of {} types PASS (sum {}, tolerance 1e-60), {} problems, in {:.4} s", v.len(), catalan(g as u64 / 2), bad.len(), t1.elapsed().as_secs_f64());
        ok &= pass == v.len() && bad.is_empty();
    }
    if let Some(dir) = opt("--dump") {
        for (name, set) in [("chambers", nodes.sorted())] {
            let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{dir}/{name}_g{g}.txt")).expect("--dump"));
            for d in set {
                writeln!(f, "{}", hex(&d)).unwrap();
            }
        }
    }
    std::process::exit(!ok as i32);
}
