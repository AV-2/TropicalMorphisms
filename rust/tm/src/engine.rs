//! Engine A: the deformation step at a codimension-one wall (port of `src/engine_a.jl`).
//!
//! For a full-dimensional gluing datum M and an edge t1 = {u, v} of T:
//!   1. limit M0: contract t1, ~_{w0} = join(~_u, ~_v); if the genus drops this is a boundary face;
//!   2. classify the wall: H(M0) trivalent ("T") or with exactly one 4-valent vertex ("N");
//!   3. enumerate ALL regrowths of w0 into an edge t1′ = {u′, v′} (sheet-free, blowup.rs);
//!   4. keep the full-dimensional candidates (H trivalent of genus g, det A ≠ 0);
//!   5. identify the adjacent chambers and check balancing (T: Σ sign·|Mult| = 0; N: equal |Mult|,
//!      equal numbers of resolution types I, II, III).
//! Indices are 0-based; H-rows in `row_of_edge` and `amap` stay 1-based as in Julia (0 = none).

use crate::blowup::{graph_from_lists, local_options, LocalMemoKey, LocalOpt};
use crate::canon::{self, Canonizer, Digest};
use crate::gluing::{GluingDatum, Tree, TreeLike};
use crate::graph::GGraph;
use crate::linalg::{exact_det, lcm_upto, row_numerators, scale_rows, Mat};
use crate::partitions::PartTable;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Settings and caches of engine A for one genus.
pub struct EngineA {
    pub g: usize,
    pub d: usize,
    pub l: i64,
    /// prune by change-minimality at u′
    pub prune_cm: bool,
    /// dangling bins and edges have index 1
    pub dng: bool,
    /// canonical form on T and the 2-core of G only
    pub reduced: bool,
    /// digest version of node and wall digests (1 or 2)
    pub version: u8,
    pub memo: HashMap<LocalMemoKey, Arc<Vec<LocalOpt>>>,
    pub counters: HashMap<&'static str, u64>,
    pub canon: Canonizer,
    /// compute |Aut_E| of every chamber that gets a digest, from the same canonization (the workers' n)
    pub collect_aut: bool,
}

impl EngineA {
    pub fn new(g: usize, version: u8) -> EngineA {
        let d = g / 2 + 1;
        assert!(d < 8, "the path method of local options (d ≥ 8) is not ported");
        assert!(version == 1 || version == 2);
        EngineA {
            g,
            d,
            l: lcm_upto(d),
            prune_cm: true,
            dng: true,
            reduced: true,
            version,
            memo: HashMap::new(),
            counters: HashMap::new(),
            canon: Canonizer::new(),
            collect_aut: false,
        }
    }

    fn count(&mut self, k: &'static str) {
        *self.counters.entry(k).or_insert(0) += 1;
    }

    /// Node or wall digest of a morphism in this engine's version (`morphism_digest`, reduced).
    pub fn digest(&mut self, t: &impl TreeLike, g: &GGraph) -> Digest {
        assert!(self.reduced, "only reduced digests are supported");
        if self.version == 2 {
            canon::morphism_digest_v2(&mut self.canon, t, g).digest
        } else {
            canon::morphism_digest_v1(&mut self.canon, t, g).digest
        }
    }
}

/// The limit of M when the edge t1 shrinks to length 0 (`limit`): t1's second end is merged into the
/// first, which becomes w0 with partition join(~_u, ~_v). Vertex and edge order is otherwise kept.
pub fn limit(m: &GluingDatum, t1: usize) -> (GluingDatum, usize) {
    let pt = PartTable::get(m.d);
    let (a, b) = m.ends[t1];
    let mut vmap = vec![0usize; m.nv];
    let mut k = 0;
    for v in 0..m.nv {
        if v == b {
            continue;
        }
        vmap[v] = k;
        k += 1;
    }
    vmap[b] = vmap[a];
    let iw = vmap[a];
    let mut ends0 = Vec::with_capacity(m.ne - 1);
    let mut pe0 = Vec::with_capacity(m.ne - 1);
    for t in 0..m.ne {
        if t == t1 {
            continue;
        }
        let (x, y) = m.ends[t];
        ends0.push((vmap[x], vmap[y]));
        pe0.push(m.pe[t]);
    }
    let mut pv0 = vec![0usize; m.nv - 1];
    for v in 0..m.nv {
        if v != b {
            pv0[vmap[v]] = m.pv[v];
        }
    }
    pv0[iw] = pt.join(m.pv[a], m.pv[b]);
    (GluingDatum { d: m.d, nv: m.nv - 1, ne: m.ne - 1, ends: ends0, pv: pv0, pe: pe0 }, iw)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum WallKind {
    /// H(M0) trivalent
    T,
    /// one 4-valent vertex (a boundary face)
    N,
    /// unexpected
    X,
}

impl WallKind {
    pub fn as_str(self) -> &'static str {
        match self {
            WallKind::T => "T",
            WallKind::N => "N",
            WallKind::X => "X",
        }
    }
}

/// A codimension-one wall: the limit M0 with its special vertex w0 and the limit matrix.
pub struct Wall {
    pub m0: GluingDatum,
    pub g0: GGraph,
    pub iw: usize,
    /// edges of T0 at w0
    pub inc_w: Vec<usize>,
    pub valw: usize,
    pub kind: WallKind,
    /// number of edges of H(M0)
    pub r0: usize,
    /// L · (limit edge-length matrix)
    pub rows_l0: Mat,
    /// H(M0)-edge (1-based) of each G0-edge, 0 = dangling
    pub row_of_edge: Vec<usize>,
    pub r_vals: Vec<i64>,
    /// G0-vertices above w0
    pub a_list: Vec<usize>,
    /// (valw, kind, best r, best core degree)
    pub label: (usize, WallKind, i64, i64),
    /// the four core edges at the 4-valent vertex (N walls)
    pub a4edges: Vec<usize>,
}

fn wall_stage1(m0: GluingDatum, iw: usize) -> Wall {
    let mut g0 = GGraph::build(&m0);
    g0.compute_core();
    let inc_w = m0.incidence()[iw].clone();
    let valw = inc_w.len();
    Wall {
        m0,
        g0,
        iw,
        inc_w,
        valw,
        kind: WallKind::X,
        r0: 0,
        rows_l0: Mat::zeros(0, 0),
        row_of_edge: Vec::new(),
        r_vals: Vec::new(),
        a_list: Vec::new(),
        label: (0, WallKind::X, 0, 0),
        a4edges: Vec::new(),
    }
}

fn wall_stage2(e: &EngineA, w: &mut Wall) {
    let g = e.g;
    w.g0.compute_h();
    let g0 = &w.g0;
    let ne = g0.hedges.len();
    let nvh = g0.hv.len();
    let cds: Vec<usize> = g0.hv.iter().map(|&x| g0.cd[x]).collect();
    w.kind = if ne == 3 * g - 3 && nvh == 2 * g - 2 && cds.iter().all(|&c| c == 3) {
        WallKind::T
    } else if ne == 3 * g - 4 && nvh == 2 * g - 3 && cds.iter().filter(|&&c| c == 4).count() == 1 && cds.iter().all(|&c| c == 3 || c == 4) {
        WallKind::N
    } else {
        WallKind::X
    };
    w.r0 = ne;
    w.rows_l0 = row_numerators(g0, w.m0.ne, e.l);
    let mut roe = vec![0usize; g0.neg];
    for (i, h) in g0.hedges.iter().enumerate() {
        for &ed in &h.path {
            roe[ed] = i + 1;
        }
    }
    w.row_of_edge = roe;
    let r = g0.r_values();
    let mut best = (-1i64, -1i64);
    let mut a4 = None;
    w.a_list = (0..g0.nvg).filter(|&x| g0.vt[x] == w.iw).collect();
    for &x in &w.a_list {
        let nd = if g0.alive_v[x] { g0.cd[x] as i64 } else { 0 };
        if g0.alive_v[x] && (r[x], nd) > best {
            best = (r[x], nd);
        }
        if g0.alive_v[x] && nd == 4 {
            a4 = Some(x);
        }
    }
    w.r_vals = r;
    w.label = (w.valw, w.kind, best.0, best.1);
    if w.kind == WallKind::N {
        match a4 {
            None => w.kind = WallKind::X,
            Some(x) => {
                let mut es: Vec<usize> = g0.adj[x].iter().copied().filter(|&ed| g0.alive_e[ed]).collect();
                es.sort();
                w.a4edges = es;
            }
        }
    }
}

/// Unordered splits of the k edges at w0 into (S, S′) with |S| ≤ |S′| ≤ 2 (S contains the first edge
/// if |S| = |S′|): S stays at u′, S′ moves to v′ (`splits`).
pub fn splits(k: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for bits in 0..(1usize << k) {
        let s: Vec<usize> = (0..k).filter(|&i| (bits >> i) & 1 == 1).collect();
        let sp: Vec<usize> = (0..k).filter(|&i| (bits >> i) & 1 == 0).collect();
        if s.len() > sp.len() || (s.len() == sp.len() && bits & 1 == 0) || sp.len() > 2 {
            continue;
        }
        out.push((s, sp));
    }
    out
}

/// Items of a vertex A for a split: non-dangling and dangling G0-edges per position (`AItems`).
pub struct AItems {
    pub usig: Vec<Vec<usize>>,
    pub vsig: Vec<Vec<usize>>,
    pub nd_u: Vec<Vec<usize>>,
    pub nd_v: Vec<Vec<usize>>,
    pub dg_u: Vec<Vec<usize>>,
    pub dg_v: Vec<Vec<usize>>,
}

fn a_items(w: &Wall, a: usize, s: &[usize], sp: &[usize]) -> AItems {
    let g0 = &w.g0;
    let k = w.valw;
    let mut nd = vec![Vec::new(); k];
    let mut dg = vec![Vec::new(); k];
    let mut es = g0.adj[a].clone();
    es.sort();
    for e in es {
        let i = w.inc_w.iter().position(|&t| t == g0.et[e]).expect("edge at A not over an edge at w0");
        if g0.alive_e[e] {
            nd[i].push(e)
        } else {
            dg[i].push(e)
        }
    }
    let sig = |idx: &[usize]| idx.iter().map(|&i| nd[i].iter().map(|&e| g0.em[e]).collect()).collect();
    let pick = |v: &Vec<Vec<usize>>, idx: &[usize]| idx.iter().map(|&i| v[i].clone()).collect();
    AItems { usig: sig(s), vsig: sig(sp), nd_u: pick(&nd, s), nd_v: pick(&nd, sp), dg_u: pick(&dg, s), dg_v: pick(&dg, sp) }
}

/// All choices of one option per vertex with Σ rU == target (change-minimality at u′) (`gen_combos`).
pub fn gen_combos(optlists: &[Arc<Vec<LocalOpt>>], target: Option<i64>) -> Vec<Vec<usize>> {
    let n = optlists.len();
    let mut out = Vec::new();
    match target {
        None => {
            // Iterators.product: the first vertex varies fastest
            if optlists.iter().any(|o| o.is_empty()) {
                return out;
            }
            let mut idx = vec![0usize; n];
            loop {
                out.push(idx.clone());
                let mut p = 0;
                loop {
                    if p == n {
                        return out;
                    }
                    idx[p] += 1;
                    if idx[p] < optlists[p].len() {
                        break;
                    }
                    idx[p] = 0;
                    p += 1;
                }
            }
        }
        Some(target) => {
            let mut sufmin = vec![0i64; n + 1];
            let mut sufmax = vec![0i64; n + 1];
            for i in (0..n).rev() {
                sufmin[i] = sufmin[i + 1] + optlists[i].iter().map(|o| o.r_u).min().unwrap();
                sufmax[i] = sufmax[i + 1] + optlists[i].iter().map(|o| o.r_u).max().unwrap();
            }
            fn rec(i: usize, s: i64, n: usize, target: i64, ol: &[Arc<Vec<LocalOpt>>], sufmin: &[i64], sufmax: &[i64],
                cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
                if i >= n {
                    if s == target {
                        out.push(cur.clone());
                    }
                    return;
                }
                for (k, o) in ol[i].iter().enumerate() {
                    let s2 = s + o.r_u;
                    if s2 + sufmin[i + 1] > target || s2 + sufmax[i + 1] < target {
                        continue;
                    }
                    cur.push(k);
                    rec(i + 1, s2, n, target, ol, sufmin, sufmax, cur, out);
                    cur.pop();
                }
            }
            rec(0, 0, n, target, optlists, &sufmin, &sufmax, &mut Vec::new(), &mut out);
            out
        }
    }
}

/// The regrown tree T′ (new vertex v′ = nv0, new edge t1′ = ne0 from w0 = u′ to v′) and the graph G′
/// for a split and a local option per vertex above w0 (`build_regrown`). `att` maps the non-dangling
/// G0-edges at those vertices to the bin (G′-vertex) they are re-attached to.
fn build_regrown(w: &Wall, s: &[usize], items: &[AItems], opts: &[&LocalOpt]) -> (Tree, GGraph, HashMap<usize, usize>) {
    let (g0, m0, iw) = (&w.g0, &w.m0, w.iw);
    let (nv0, ne0) = (m0.nv, m0.ne);
    let (mut vt, mut vm) = (g0.vt.clone(), g0.vm.clone());
    let (mut ex, mut ey, mut et, mut em) = (g0.ex.clone(), g0.ey.clone(), g0.et.clone(), g0.em.clone());
    let mut att = HashMap::new();
    let sedges: HashSet<usize> = s.iter().map(|&i| w.inc_w[i]).collect();
    let mut ends = m0.ends.clone();
    let vnew = nv0;
    for &e in &w.inc_w {
        if sedges.contains(&e) {
            continue;
        }
        let (a, b) = ends[e];
        ends[e] = (if a == iw { vnew } else { a }, if b == iw { vnew } else { b });
    }
    ends.push((iw, vnew));
    let tp = Tree { nv: nv0 + 1, ne: ne0 + 1, ends };
    fn reattach(ex: &mut [usize], ey: &mut [usize], e: usize, a: usize, bin: usize) {
        if ex[e] == a {
            ex[e] = bin
        } else {
            ey[e] = bin
        }
    }
    for ((&a, o), it) in w.a_list.iter().zip(opts).zip(items) {
        let th = &o.theta;
        let (nu, nvb) = (th.nu, th.nv);
        let mut ids = vec![0usize; nu + nvb];
        for b in 0..nu + nvb {
            if b == 0 {
                ids[0] = a;
                vm[a] = th.mu_u[0];
            } else {
                vt.push(if b < nu { iw } else { vnew });
                vm.push(if b < nu { th.mu_u[b] } else { th.mu_v[b - nu] });
                ids[b] = vt.len() - 1;
            }
        }
        for (side_nd, side_dg, assign, mu, off) in
            [(&it.nd_u, &it.dg_u, &o.uassign, &th.mu_u, 0), (&it.nd_v, &it.dg_v, &o.vassign, &th.mu_v, nu)]
        {
            let mut j = 0;
            for (pi, lst) in side_nd.iter().enumerate() {
                let mut caps: Vec<i64> = mu.iter().map(|&x| x as i64).collect();
                for &e in lst {
                    let b = assign[j];
                    j += 1;
                    caps[b] -= em[e] as i64;
                    att.insert(e, ids[off + b]);
                    reattach(&mut ex, &mut ey, e, a, ids[off + b]);
                }
                let dl = &side_dg[pi];
                let mut k = 0;
                for (b, &c) in caps.iter().enumerate() {
                    for _ in 0..c.max(0) {
                        reattach(&mut ex, &mut ey, dl[k], a, ids[off + b]);
                        k += 1;
                    }
                }
                assert_eq!(k, dl.len(), "dangling filler count mismatch");
            }
        }
        for &(iu, iv, wt) in &th.edges {
            ex.push(ids[iu]);
            ey.push(ids[nu + iv]);
            et.push(ne0);
            em.push(wt);
        }
    }
    (tp, graph_from_lists(vt, vm, ex, ey, et, em), att)
}

/// A full-dimensional regrowth adjacent to a wall.
pub struct Chamber {
    pub tp: Tree,
    pub gp: GGraph,
    pub att: HashMap<usize, usize>,
    pub s: Vec<usize>,
    /// resolution type 1/2/3 at N walls (0 at T walls)
    pub ctype: u8,
    /// L · (column of t1′) in the fixed row order of H(M0)
    pub newcol: Vec<i64>,
    /// in fixed coordinates (rows: H(M0) order [+ h1], columns: t1′, then E(T0))
    pub det_b: i128,
    pub ds: Vec<i64>,
    pub lt: usize,
    /// |Mult|
    pub mult: i128,
    pub sign: i8,
    /// H(M0)-row (1-based) of each H′-edge (R0 + 1 for the new edge at N walls)
    pub amap: Vec<usize>,
    pub anomaly: Vec<String>,
    pub digest: Option<Digest>,
    pub relcert: Option<Digest>,
    /// its H type (H digest, v1), when a type filter computed it
    pub htype: Option<Digest>,
    /// |Aut_E(φ)|, when the engine collects it (`collect_aut`)
    pub aut_e: Option<usize>,
}

fn tree_leaves(t: &Tree) -> usize {
    let mut val = vec![0; t.nv];
    for &(a, b) in &t.ends {
        val[a] += 1;
        val[b] += 1;
    }
    val.iter().filter(|&&v| v == 1).count()
}

/// At an N wall: the pairing of the four core G0-edges at the 4-valent vertex according to the
/// H′-vertex where they end: type 1/2/3 if the first edge is paired with the 2nd/3rd/4th; 0 if
/// undetermined (`resolution_type`).
fn resolution_type(w: &Wall, gp: &GGraph, att: &HashMap<usize, usize>) -> u8 {
    let neg0 = w.g0.neg;
    let four = &w.a4edges;
    let abins: Vec<usize> = four.iter().map(|e| att[e]).collect();
    let mut adjn: HashMap<usize, Vec<usize>> = HashMap::new();
    for e in neg0..gp.neg {
        adjn.entry(gp.ex[e]).or_default().push(gp.ey[e]);
        adjn.entry(gp.ey[e]).or_default().push(gp.ex[e]);
    }
    let mut comp: HashSet<usize> = HashSet::new();
    let mut stack = abins;
    while let Some(x) = stack.pop() {
        if !comp.insert(x) {
            continue;
        }
        if let Some(n) = adjn.get(&x) {
            stack.extend(n.iter().copied());
        }
    }
    let mut ends: HashMap<usize, usize> = HashMap::new();
    for h in &gp.hedges {
        let orig: Vec<usize> = h.path.iter().enumerate().filter(|(_, &e)| e < neg0).map(|(k, _)| k).collect();
        if orig.is_empty() {
            continue;
        }
        let (first, last) = (orig[0], *orig.last().unwrap());
        for &e in four {
            let Some(k) = h.path.iter().position(|&x| x == e) else { continue };
            if k == first && comp.contains(&h.x) && (k != last || !comp.contains(&h.y)) {
                ends.insert(e, h.x);
            } else if k == last && comp.contains(&h.y) {
                ends.insert(e, h.y);
            } else if k == first && comp.contains(&h.x) {
                ends.insert(e, h.x);
            }
        }
    }
    if ends.len() != 4 {
        return 0;
    }
    let vs: Vec<usize> = four.iter().map(|e| ends[e]).collect();
    let mut uniq = vs.clone();
    uniq.sort();
    uniq.dedup();
    if !(uniq.len() == 2 && vs.iter().filter(|&&x| x == vs[0]).count() == 2) {
        return 0;
    }
    for (j, &v) in vs.iter().enumerate().skip(1) {
        if v == vs[0] {
            return j as u8;
        }
    }
    0
}

/// The chamber of a regrowth if it is full-dimensional (`eval_candidate`); rows in the fixed order of
/// H(M0) (the new H-edge last at N walls), columns (t1′, E(T0)), so signs compare across one wall.
fn eval_candidate(e: &mut EngineA, w: &Wall, s: &[usize], tp: Tree, mut gp: GGraph, att: HashMap<usize, usize>) -> Option<Chamber> {
    let (g, l) = (e.g, e.l);
    gp.compute_core();
    gp.compute_h();
    if !gp.is_trivalent_h(g) {
        e.count("not_trivalent");
        return None;
    }
    let ne0 = tp.ne - 1;
    let nrows = 3 * g - 3;
    let neg0 = w.g0.neg;
    let r0 = w.r0;
    let native = row_numerators(&gp, tp.ne, l);
    let mut amap = vec![0usize; nrows];
    let mut anomaly = Vec::new();
    let mut h1 = 0usize;
    let mut used = vec![false; r0 + 2];
    for (i, h) in gp.hedges.iter().enumerate() {
        let mut r = 0usize;
        let mut anyold = false;
        for &ed in &h.path {
            if ed >= neg0 {
                continue;
            }
            anyold = true;
            let rr = w.row_of_edge[ed];
            if rr == 0 {
                anomaly.push("H'-edge contains a G-edge dangling in G0".to_string());
            } else if r == 0 {
                r = rr;
            } else if r != rr {
                anomaly.push("H'-edge maps to two H0-edges".to_string());
            }
        }
        if !anyold {
            if w.kind == WallKind::N && h1 == 0 {
                r = r0 + 1;
                h1 = i + 1;
            } else {
                anomaly.push("H'-edge entirely above t1'".to_string());
            }
        }
        amap[i] = r;
        if r > 0 {
            if used[r] {
                anomaly.push("two H'-edges map to the same H0-edge".to_string());
            }
            used[r] = true;
        }
    }
    let expected = r0 + if w.kind == WallKind::N { 1 } else { 0 };
    if !(1..=expected).all(|r| used[r]) {
        anomaly.push("H'-edges do not cover H0-edges".to_string());
    }
    let mut fixed = Mat::zeros(nrows, ne0 + 1);
    if anomaly.is_empty() {
        for i in 0..nrows {
            let row = amap[i] - 1;
            fixed.set(row, 0, native.get(i, ne0));
            for j in 0..ne0 {
                fixed.set(row, j + 1, native.get(i, j));
            }
        }
        for r in 0..r0 {
            if fixed.row(r)[1..] != *w.rows_l0.row(r) {
                anomaly.push(format!("limit-matrix mismatch row {}", r + 1));
                break;
            }
        }
        if w.kind == WallKind::N && fixed.row(r0)[1..].iter().any(|&x| x != 0) {
            anomaly.push("h1 row has entries outside t1'".to_string());
        }
    } else {
        for i in 0..nrows {
            fixed.set(i, 0, native.get(i, ne0));
            for j in 0..ne0 {
                fixed.set(i, j + 1, native.get(i, j));
            }
        }
    }
    let (b, ds) = scale_rows(&fixed, l);
    e.count("det");
    let det_b = exact_det(&b);
    if det_b == 0 {
        e.count("det_zero");
        return None;
    }
    let lt = tree_leaves(&tp);
    let (q, rem) = (det_b.abs() >> lt, det_b.abs() & ((1i128 << lt) - 1));
    if rem != 0 {
        anomaly.push(format!("Mult not an integer (det B = {det_b}, l(T) = {lt})"));
    }
    let newcol = (0..nrows).map(|i| fixed.get(i, 0)).collect();
    let mut ch = Chamber {
        tp,
        gp,
        att,
        s: s.to_vec(),
        ctype: 0,
        newcol,
        det_b,
        ds,
        lt,
        mult: q,
        sign: if det_b > 0 { 1 } else { -1 },
        amap,
        anomaly,
        digest: None,
        relcert: None,
        htype: None,
        aut_e: None,
    };
    if w.kind == WallKind::N && ch.anomaly.is_empty() {
        ch.ctype = resolution_type(w, &ch.gp, &ch.att);
        if ch.ctype == 0 {
            ch.anomaly.push("resolution type undetermined".to_string());
        }
    }
    Some(ch)
}

/// Canonical form of a regrowth relative to the labelled T′ (edges individually coloured) and the rows
/// of H(M0) (core G′-edges coloured by the row of their H′-edge) (`relative_digest`; always the full
/// v1 graph: never stored).
fn relative_digest(c: &mut Canonizer, ch: &Chamber) -> Digest {
    let gp = &ch.gp;
    let mut erow = vec![0usize; gp.neg];
    for (i, h) in gp.hedges.iter().enumerate() {
        for &ed in &h.path {
            erow[ed] = ch.amap[i];
        }
    }
    let tcol: Vec<usize> = (1..=ch.tp.ne).collect();
    c.v1(&canon::morphism_graph(&ch.tp, gp, false, Some(&tcol), Some(&erow)).x, false).digest
}

/// Lossy table of 64-bit wall fingerprints, as `WallCache` in shards.jl: false negatives only cause
/// redundant work.
pub struct WallCache {
    pub tab: Vec<u64>,
}

impl WallCache {
    pub fn new(bits: u32) -> WallCache {
        WallCache { tab: vec![0; 1 << bits] }
    }

    /// True if `h` was present; otherwise inserts it (possibly evicting) (`seen_before!`).
    pub fn seen_before(&mut self, h: &Digest) -> bool {
        // UInt128 h % UInt64: the low 64 bits = the first 8 bytes, little-endian
        let key = u64::from_le_bytes(h[..8].try_into().unwrap()) | 1;
        let mask = (self.tab.len() - 1) as u64;
        let mut i = key & mask;
        for _ in 0..16 {
            let v = self.tab[i as usize];
            if v == key {
                return true;
            }
            if v == 0 {
                self.tab[i as usize] = key;
                return false;
            }
            i = (i + 1) & mask;
        }
        self.tab[(key & mask) as usize] = key;
        false
    }
}

/// Wall de-duplication (`seen_walls`).
pub enum SeenWalls<'a> {
    None,
    Set(&'a mut HashSet<Digest>),
    Cache(&'a mut WallCache),
}

impl SeenWalls<'_> {
    fn seen_before(&mut self, h: &Digest) -> bool {
        match self {
            SeenWalls::None => false,
            SeenWalls::Set(s) => !s.insert(*h),
            SeenWalls::Cache(c) => c.seen_before(h),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeStatus {
    /// the genus drops
    Drop,
    /// the wall was seen before
    Skip,
    Ok,
}

impl EdgeResult {
    /// The wall's digest (in the engine's version), computed now if `deform_edge` ran without seen walls.
    pub fn wall_digest(&mut self, e: &mut EngineA) -> Digest {
        if let Some(d) = self.wall_digest {
            return d;
        }
        let w = self.wall.as_ref().expect("no wall: the genus dropped");
        let d = e.digest(&w.m0, &w.g0);
        self.wall_digest = Some(d);
        d
    }
}

/// Result of deforming one edge of a full-dimensional morphism.
pub struct EdgeResult {
    pub status: EdgeStatus,
    pub valw: usize,
    pub wall: Option<Wall>,
    pub wall_digest: Option<Digest>,
    /// all FD regrowths found
    pub chambers: Vec<Chamber>,
    /// the multiset of adjacent chambers (indices into `chambers`)
    pub uniq: Vec<usize>,
    pub ncand: usize,
    pub self_found: usize,
    pub balanced: bool,
    pub balance_detail: String,
    pub anomalies: Vec<String>,
}

/// T walls: Σ sign·|Mult| = 0. N walls: all |Mult| equal and the three resolution types equally
/// often, at least once (`wall_balance`).
pub fn wall_balance(kind: WallKind, chs: &[&Chamber]) -> (bool, String) {
    match kind {
        WallKind::T => {
            let s: i128 = chs.iter().map(|c| c.sign as i128 * c.mult).sum();
            (s == 0, format!("sum {s}"))
        }
        WallKind::N => {
            let mut mults: Vec<i128> = chs.iter().map(|c| c.mult).collect();
            mults.sort();
            mults.dedup();
            let tc: Vec<usize> = (1..=3).map(|j| chs.iter().filter(|c| c.ctype == j).count()).collect();
            let ok = mults.len() == 1 && tc[0] == tc[1] && tc[1] == tc[2] && tc[0] > 0;
            (ok, format!("mults {mults:?} types {tc:?}"))
        }
        WallKind::X => (false, "unexpected wall".to_string()),
    }
}

/// A set of H types (H digests, v1) to keep, with their closed-walk invariants: a chamber whose H has an
/// invariant outside the set is not of these types and is ruled out without canonizing its H. Exact: a chamber
/// that passes is canonized and kept only if its H digest is in the set.
pub struct TypeSet {
    inv: HashSet<canon::HInv>,
    ids: HashMap<Digest, i64>,
}

impl TypeSet {
    /// From (type id, H digest, edge list on 0-based vertices of H); each edge list must give its digest.
    pub fn new(c: &mut canon::Canonizer, types: &[(i64, Digest, usize, Vec<(usize, usize)>)]) -> Result<TypeSet, String> {
        let mut ts = TypeSet { inv: HashSet::new(), ids: HashMap::new() };
        for (id, hd, nh, edges) in types {
            if c.v1(&canon::multigraph(*nh, edges), false).digest != *hd {
                return Err(format!("type {id}: its edge list does not give its H digest"));
            }
            ts.inv.insert(canon::h_invariant(*nh, edges));
            ts.ids.insert(*hd, *id);
        }
        Ok(ts)
    }

    /// The type of `g`'s H (its H digest and id) if it is one of the set.
    pub fn type_of(&self, c: &mut canon::Canonizer, g: &GGraph) -> Option<(Digest, i64)> {
        let (nh, edges) = g.h_edge_list();
        if !self.inv.contains(&canon::h_invariant(nh, &edges)) {
            return None;
        }
        let h = c.v1(&canon::multigraph(nh, &edges), false).digest;
        self.ids.get(&h).map(|&t| (h, t))
    }

    pub fn id(&self, h: &Digest) -> Option<i64> {
        self.ids.get(h).copied()
    }
}

/// Which regrown chambers get their digest (`want_digest` in Julia).
pub enum Want<'a> {
    /// all of them
    All,
    /// those a predicate accepts
    Chamber(&'a dyn Fn(&Chamber) -> bool),
    /// those whose H type (H digest, v1) the predicate accepts. The H digest is computed once per wall
    /// at T walls (H(M0) is the type of every adjacent chamber) and once per resolution type at N walls
    /// (item 3 of the nauty brainstorm; checked on 22,929 regrown chambers of the fixtures); per chamber
    /// only for anomalous ones.
    Types(&'a dyn Fn(&Digest) -> bool),
    /// those of the types of a `TypeSet` (the same H digest per wall and resolution type as `Types`, and an
    /// invariant before each canonization); `htype` is set for the chambers kept
    TypeSet(&'a TypeSet),
}

/// The deformation step for the edge `t1` of the full-dimensional `m`, whose canonical digest (in the
/// engine's version) is `self_digest` (`deform_edge`). A wall seen before according to `seen` is
/// skipped. Only the chambers `want` selects get their digest (the others keep None).
pub fn deform_edge(e: &mut EngineA, m: &GluingDatum, t1: usize, self_digest: &Digest, mut seen: SeenWalls,
    want: Want) -> EdgeResult {
    let g = e.g;
    let mut res = EdgeResult {
        status: EdgeStatus::Ok,
        valw: 0,
        wall: None,
        wall_digest: None,
        chambers: Vec::new(),
        uniq: Vec::new(),
        ncand: 0,
        self_found: 0,
        balanced: false,
        balance_detail: String::new(),
        anomalies: Vec::new(),
    };
    let (m0, iw) = limit(m, t1);
    if m0.genus() < g as i64 {
        res.status = EdgeStatus::Drop;
        res.valw = m0.incidence()[iw].len();
        return res;
    }
    let mut w = wall_stage1(m0, iw);
    res.valw = w.valw;
    // without a record of seen walls the wall's digest is computed only on demand (`EdgeResult::wall_digest`):
    // an export job needs it only for its rare notable walls
    if !matches!(seen, SeenWalls::None) {
        let wd = e.digest(&w.m0, &w.g0);
        res.wall_digest = Some(wd);
        if seen.seen_before(&wd) {
            res.status = EdgeStatus::Skip;
            res.wall = Some(w);
            return res;
        }
    }
    wall_stage2(e, &mut w);
    if w.kind == WallKind::X {
        res.anomalies.push(format!("unexpected wall type: |E(H0)| = {}, |V(H0)| = {}", w.r0, w.g0.hv.len()));
    }
    for (s, sp) in splits(w.valw) {
        let lu = s.len() as i64 + 1;
        let mut items = Vec::new();
        let mut optlists = Vec::new();
        let mut ok = true;
        for &a in &w.a_list {
            let it = a_items(&w, a, &s, &sp);
            if e.dng && w.g0.adj[a].iter().any(|&ed| !w.g0.alive_e[ed] && w.g0.em[ed] != 1) {
                res.anomalies.push("limit violates dangling-no-glue".to_string());
                ok = false;
            }
            let opts = local_options(&mut e.memo, w.g0.vm[a], &it.usig, &it.vsig, e.dng);
            items.push(it);
            if opts.is_empty() {
                ok = false;
                break;
            }
            optlists.push(opts);
        }
        if !ok {
            continue;
        }
        let target = if e.prune_cm { Some(3 - lu) } else { None };
        for combo in gen_combos(&optlists, target) {
            res.ncand += 1;
            let opts: Vec<&LocalOpt> = combo.iter().enumerate().map(|(i, &c)| &optlists[i][c]).collect();
            let (tp, gp, att) = build_regrown(&w, &s, &items, &opts);
            if let Some(ch) = eval_candidate(e, &w, &s, tp, gp, att) {
                res.chambers.push(ch);
            }
        }
    }
    let mut wall_h: Option<Digest> = None;
    let mut type_h: [Option<Digest>; 4] = [None; 4];
    let mut wall_t: Option<Option<Digest>> = None;
    let mut type_t: [Option<Option<Digest>>; 4] = [None; 4];
    for i in 0..res.chambers.len() {
        let wanted = match &want {
            Want::TypeSet(ts) => {
                let ct = res.chambers[i].ctype as usize;
                let h = match w.kind {
                    WallKind::T => *wall_t.get_or_insert_with(|| ts.type_of(&mut e.canon, &w.g0).map(|x| x.0)),
                    WallKind::N if ct != 0 => match type_t[ct] {
                        Some(h) => h,
                        None => {
                            let h = ts.type_of(&mut e.canon, &res.chambers[i].gp).map(|x| x.0);
                            type_t[ct] = Some(h);
                            h
                        }
                    },
                    _ => ts.type_of(&mut e.canon, &res.chambers[i].gp).map(|x| x.0),
                };
                res.chambers[i].htype = h;
                h.is_some()
            }
            Want::All => true,
            Want::Chamber(f) => f(&res.chambers[i]),
            Want::Types(f) => {
                let ct = res.chambers[i].ctype as usize;
                let h = match w.kind {
                    WallKind::T => *wall_h.get_or_insert_with(|| canon::h_digest(&mut e.canon, &w.g0)),
                    WallKind::N if ct != 0 => match type_h[ct] {
                        Some(h) => h,
                        None => {
                            let h = canon::h_digest(&mut e.canon, &res.chambers[i].gp);
                            type_h[ct] = Some(h);
                            h
                        }
                    },
                    _ => canon::h_digest(&mut e.canon, &res.chambers[i].gp),
                };
                res.chambers[i].htype = Some(h);
                f(&h)
            }
        };
        if !wanted {
            continue;
        }
        let (d, aut) = {
            let ch = &res.chambers[i];
            if e.collect_aut {
                let (d, a) = crate::fd::digest_and_aut(&mut e.canon, &ch.tp, &ch.gp, e.version);
                (d, Some(a))
            } else {
                (e.digest(&ch.tp, &ch.gp), None)
            }
        };
        let ch = &mut res.chambers[i];
        ch.digest = Some(d);
        ch.aut_e = aut;
        if d == *self_digest {
            res.self_found += 1;
        }
        if !ch.anomaly.is_empty() {
            res.anomalies.push(format!("chamber anomaly: {}", ch.anomaly.join("; ")));
        }
    }
    if res.self_found < 1 {
        res.anomalies.push("the original morphism was not regrown".to_string());
    }
    // chambers keyed by (split, type, new column), in order of first appearance
    let mut keys: Vec<(Vec<usize>, u8, Vec<i64>)> = Vec::new();
    let mut groups: HashMap<(Vec<usize>, u8, Vec<i64>), Vec<usize>> = HashMap::new();
    for (i, ch) in res.chambers.iter().enumerate() {
        let k = (ch.s.clone(), ch.ctype, ch.newcol.clone());
        match groups.get_mut(&k) {
            Some(v) => v.push(i),
            None => {
                keys.push(k.clone());
                groups.insert(k, vec![i]);
            }
        }
    }
    for k in &keys {
        let lst = &groups[k];
        if lst.len() == 1 {
            res.uniq.push(lst[0]);
            continue;
        }
        let mut sub: Vec<(Digest, usize)> = Vec::new();
        for &i in lst {
            let rc = relative_digest(&mut e.canon, &res.chambers[i]);
            res.chambers[i].relcert = Some(rc);
            if !sub.iter().any(|(d, _)| *d == rc) {
                sub.push((rc, i));
            }
        }
        if sub.len() > 1 {
            e.count("same_cone_distinct_chambers");
            res.anomalies.push(format!(
                "same cone (split, type, column) realised by {} relatively non-isomorphic regrowths", sub.len()));
        }
        res.uniq.extend(sub.iter().map(|&(_, i)| i));
    }
    let kind = w.kind;
    let uniq: Vec<&Chamber> = res.uniq.iter().map(|&i| &res.chambers[i]).collect();
    let (ok, detail) = wall_balance(kind, &uniq);
    res.balanced = ok;
    res.balance_detail = detail;
    res.wall = Some(w);
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_match_julia() {
        // Julia (1-based): splits(1) = [([], [1])], splits(2) = [([], [1, 2]), ([1], [2])],
        // splits(3) = [([1], [2, 3]), ([2], [1, 3]), ([3], [1, 2])],
        // splits(4) = [([1, 2], [3, 4]), ([1, 3], [2, 4]), ([1, 4], [2, 3])]
        let v = |a: &[usize], b: &[usize]| (a.to_vec(), b.to_vec());
        assert_eq!(splits(1), vec![v(&[], &[0])]);
        assert_eq!(splits(2), vec![v(&[], &[0, 1]), v(&[0], &[1])]);
        assert_eq!(splits(3), vec![v(&[0], &[1, 2]), v(&[1], &[0, 2]), v(&[2], &[0, 1])]);
        assert_eq!(splits(4), vec![v(&[0, 1], &[2, 3]), v(&[0, 2], &[1, 3]), v(&[0, 3], &[1, 2])]);
    }
}
