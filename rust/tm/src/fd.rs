//! Full-dimensional DT-morphisms: analysis of a gluing datum (port of `src/fd.jl`) and the node data
//! that shards store (`node_row` in shards.jl).

use crate::gluing::GluingDatum;
use crate::graph::GGraph;
use crate::linalg::{exact_det, lcm_upto, row_numerators, scale_rows, Mat};
use num_bigint::BigInt;

/// Analysis of a full-dimensional gluing datum: H trivalent of genus g and det A ≠ 0. `b` is the
/// row-scaled edge-length matrix (rows = `g.hedges`, columns = edges of T) with row scalings `ds`;
/// `det_b = D · det A`; `mult = det_b / 2^lT` (signed: the sign depends on the row and column orders).
pub struct FdInfo {
    pub g: GGraph,
    pub b: Mat,
    pub ds: Vec<i64>,
    pub det_b: i128,
    pub lt: usize,
    pub mult: i128,
}

/// `FdInfo` if `m` is full-dimensional of genus `genus`, else None (`fd_analyze`). Panics if 2^{l(T)}
/// does not divide det B (that would contradict Part I).
pub fn fd_analyze(m: &GluingDatum, genus: usize) -> Option<FdInfo> {
    fd_analyze_with(m, genus, GGraph::analyze(m))
}

pub fn fd_analyze_with(m: &GluingDatum, genus: usize, g: GGraph) -> Option<FdInfo> {
    if !g.is_trivalent_h(genus) {
        return None;
    }
    let l = lcm_upto(m.d);
    let (b, ds) = scale_rows(&row_numerators(&g, m.ne, l), l);
    let det_b = exact_det(&b);
    if det_b == 0 {
        return None;
    }
    let lt = m.nleaves();
    // Julia's divrem truncates toward zero: the quotient keeps det B's sign
    let (q, r) = (det_b / (1i128 << lt), det_b % (1i128 << lt));
    assert!(r == 0, "2^l(T) does not divide det B for {m:?}");
    Some(FdInfo { g, b, ds, det_b, lt, mult: q })
}

/// D, the product of the row scalings: an i128 when it fits, otherwise a big integer (`row_scaling`).
pub enum Scaling {
    Small(i128),
    Big(BigInt),
}

pub fn row_scaling(info: &FdInfo) -> Scaling {
    let mut d: i128 = 1;
    for &x in &info.ds {
        match d.checked_mul(x as i128) {
            Some(v) => d = v,
            None => return Scaling::Big(info.ds.iter().fold(BigInt::from(1), |a, &x| a * x)),
        }
    }
    Scaling::Small(d)
}

/// Number of generalized tripod blocks (`tripod_blocks`).
pub fn tripod_blocks(m: &GluingDatum, info: &FdInfo) -> usize {
    let inc = m.incidence();
    let b = &info.b;
    let mut nblocks = 0;
    for v in 0..m.nv {
        if inc[v].len() != 3 {
            continue;
        }
        let (ti, tj, tk) = (inc[v][0], inc[v][1], inc[v][2]);
        let mut found = 0;
        for (p0, p1) in [(ti, tj), (ti, tk), (tj, tk)] {
            for i in 0..b.rows {
                let supp: Vec<usize> = (0..b.cols).filter(|&j| b.get(i, j) != 0).collect();
                let set_eq = supp.len() == 2 && ((supp[0] == p0 && supp[1] == p1) || (supp[0] == p1 && supp[1] == p0));
                if set_eq && b.get(i, p0) == b.get(i, p1) {
                    found += 1;
                    break;
                }
            }
        }
        if found == 3 {
            nblocks += 1;
        }
    }
    nblocks
}

/// Which edges of a multigraph are bridges (loops and parallel edges never are) (`H_bridges`).
pub fn h_bridges(nh: usize, edges: &[(usize, usize)]) -> Vec<bool> {
    let mut out = vec![false; edges.len()];
    for (i, &(a, b)) in edges.iter().enumerate() {
        if a == b {
            continue;
        }
        let mut seen = vec![false; nh];
        seen[a] = true;
        let mut stack = vec![a];
        while let Some(x) = stack.pop() {
            for (j, &(u, v)) in edges.iter().enumerate() {
                if j == i {
                    continue;
                }
                if u == x && !seen[v] {
                    seen[v] = true;
                    stack.push(v);
                } else if v == x && !seen[u] {
                    seen[u] = true;
                    stack.push(u);
                }
            }
        }
        out[i] = !seen[b];
    }
    out
}

/// For every edge of H: contains a G-edge of index ≥ 2, and lies on a cycle (`cycle_dilation`).
pub fn cycle_dilation(info: &FdInfo) -> (Vec<bool>, Vec<bool>) {
    let g = &info.g;
    let (nh, edges) = g.h_edge_list();
    let bridge = h_bridges(nh, &edges);
    let dilated = g.hedges.iter().map(|h| h.path.iter().any(|&e| g.em[e] >= 2)).collect();
    (dilated, bridge.iter().map(|&b| !b).collect())
}

pub fn has_cycle_dilation(info: &FdInfo) -> bool {
    let (d, c) = cycle_dilation(info);
    d.iter().zip(&c).any(|(&a, &b)| a && b)
}

/// |Aut_E(φ)|: the order of the group of permutations of the edges of H induced by the automorphisms of
/// the morphism (`aut_edge_order` in derive.jl), from the generators of the canonization of X(φ) in the
/// given digest version (nauty on X(φ), or Traces on X(φ) without T-edge nodes). In the port the
/// generators come from the digest call itself (item 1 of the nauty brainstorm): `digest_and_aut`.
pub fn aut_edge_order(c: &mut crate::canon::Canonizer, t: &impl crate::gluing::TreeLike, g: &GGraph, version: u8) -> usize {
    digest_and_aut(c, t, g, version).1
}

/// The node digest of a morphism and |Aut_E(φ)|, from one canonization.
pub fn digest_and_aut(c: &mut crate::canon::Canonizer, t: &impl crate::gluing::TreeLike, g: &GGraph, version: u8)
    -> (crate::canon::Digest, usize) {
    let mg = if version == 2 {
        crate::canon::morphism_graph_v2(t, g)
    } else {
        crate::canon::morphism_graph(t, g, true, None, None)
    };
    let digest = if version == 2 { c.v2(&mg.x, true).digest } else { c.v1(&mg.x, true).digest };
    if c.generators.is_empty() {
        return (digest, 1);
    }
    let mut roe = vec![0usize; g.neg];
    for (i, h) in g.hedges.iter().enumerate() {
        for &e in &h.path {
            roe[e] = i + 1;
        }
    }
    let ne = g.hedges.len();
    let b2 = mg.b2;
    let mut gens: Vec<Vec<u8>> = Vec::new();
    for gamma in &c.generators {
        let mut sigma = vec![u8::MAX; ne];
        for (k, &e) in mg.ge.iter().enumerate() {
            let r = roe[e];
            if r == 0 {
                continue;
            }
            let e2 = mg.ge[gamma[b2 + k] as usize - b2];
            sigma[r - 1] = (roe[e2] - 1) as u8;
        }
        let mut chk = sigma.clone();
        chk.sort();
        assert!(chk.iter().enumerate().all(|(i, &x)| x as usize == i), "automorphism does not permute the edges of H");
        gens.push(sigma);
    }
    let id: Vec<u8> = (0..ne as u8).collect();
    let mut group: std::collections::HashSet<Vec<u8>> = std::collections::HashSet::new();
    group.insert(id.clone());
    let mut frontier = vec![id];
    while let Some(s) = frontier.pop() {
        for gm in &gens {
            let t: Vec<u8> = s.iter().map(|&i| gm[i as usize]).collect();
            if group.insert(t.clone()) {
                frontier.push(t);
            }
        }
    }
    (digest, group.len())
}

/// Walls of the chamber on boundary faces: rows of its edge-length matrix (non-loop edges of H) with a
/// single nonzero entry (`boundary_wall_count` in derive.jl).
pub fn boundary_wall_count(info: &FdInfo) -> usize {
    let mut k = 0;
    for (i, h) in info.g.hedges.iter().enumerate() {
        if h.x == h.y {
            continue;
        }
        if (0..info.b.cols).filter(|&j| info.b.get(i, j) != 0).count() == 1 {
            k += 1;
        }
    }
    k
}

/// The consequences of full-dimensionality proved in Parts I/II (`fd_property_violations`); empty for
/// every FD morphism.
pub fn fd_property_violations(m: &GluingDatum, info: &FdInfo) -> Vec<String> {
    let g = &info.g;
    let mut viol = Vec::new();
    let inc = m.incidence();
    let r = g.r_values();
    let mut ch = vec![0i64; m.nv];
    for x in 0..g.nvg {
        ch[g.vt[x]] += r[x];
    }
    for v in 0..m.nv {
        if ch[v] + inc[v].len() as i64 != 3 {
            viol.push(format!("change-minimal at vertex {}", v + 1));
        }
        if inc[v].len() > 3 {
            viol.push(format!("valency > 3 at vertex {}", v + 1));
        }
    }
    if r.iter().any(|&x| x < 0) {
        viol.push("negative local Riemann-Hurwitz number".into());
    }
    for x in 0..g.nvg {
        if !g.alive_v[x] && g.vm[x] != 1 {
            viol.push("dangling-no-glue (vertex)".into());
        }
    }
    for e in 0..g.neg {
        if !g.alive_e[e] && g.em[e] != 1 {
            viol.push("dangling-no-glue (edge)".into());
        }
    }
    for x in 0..g.nvg {
        if g.alive_v[x] && inc[g.vt[x]].len() != 1 {
            let mut ts: Vec<usize> = g.adj[x].iter().filter(|&&e| g.alive_e[e]).map(|&e| g.et[e]).collect();
            ts.sort();
            ts.dedup();
            if ts.len() < 2 {
                viol.push("no-return".into());
            }
        }
    }
    let leafedge: Vec<bool> = m.ends.iter().map(|&(a, b)| inc[a].len() == 1 || inc[b].len() == 1).collect();
    for (i, h) in g.hedges.iter().enumerate() {
        let mut seen = std::collections::HashSet::new();
        for &e in &h.path {
            let t = g.et[e];
            if leafedge[t] {
                continue;
            }
            if !seen.insert(t) {
                viol.push("pass-once".into());
                break;
            }
        }
        let ms: Vec<usize> = h.path.iter().map(|&e| g.em[e]).collect();
        let di = info.ds[i];
        if h.path.iter().any(|&e| leafedge[g.et[e]]) {
            if !(di == 1 && ms.iter().all(|&x| x == 1)) {
                viol.push("edge denominators (a)".into());
            }
        } else {
            let mut vals = ms.clone();
            vals.sort();
            vals.dedup();
            match vals.len() {
                1 => {
                    if di != vals[0] as i64 {
                        viol.push("edge denominators (b)".into());
                    }
                }
                2 => {
                    let k = vals[0] as i64;
                    if !(vals[1] as i64 == k + 1 && di == k * (k + 1)) {
                        viol.push("edge denominators (c)".into());
                    }
                }
                _ => viol.push("edge denominators (> 2 indices)".into()),
            }
        }
    }
    viol
}
