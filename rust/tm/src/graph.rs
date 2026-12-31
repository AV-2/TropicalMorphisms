//! The source graph G = G(M) of a gluing datum, its 2-core and the graph H(M) (port of `src/graph.jl`).
//!
//! G has a vertex (v, B) for every vertex v of T and block B of pv[v], and an edge (t, B) for every
//! edge t = (a, b) of T and block B of pe[t]; it joins the blocks of pv[a] and pv[b] containing B.
//! The index of a vertex or edge is m = |B|. G may have parallel edges but no loops. Dangling = not in
//! the 2-core. H(M) has as vertices the 2-core vertices of core degree ≥ 3 and as edges the maximal
//! 2-core paths through core-degree-2 vertices. All indices are 0-based and in Julia's order.

use crate::gluing::GluingDatum;
use crate::partitions::PartTable;

/// An edge of H: endpoints `x`, `y` (G-vertices) and the path of G-edges from `x` to `y`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HEdge {
    pub x: usize,
    pub y: usize,
    pub path: Vec<usize>,
}

/// G(M). G-vertices over the T-vertex `v` are `voff[v] + b` for the blocks `b` of `pv[v]`; G-edges
/// over the T-edge `t` are `eoff[t] + b` for the blocks `b` of `pe[t]`.
#[derive(Clone, Debug, Default)]
pub struct GGraph {
    pub nvg: usize,
    pub neg: usize,
    pub voff: Vec<usize>,
    pub eoff: Vec<usize>,
    /// index of each G-vertex
    pub vm: Vec<usize>,
    /// T-vertex under each G-vertex
    pub vt: Vec<usize>,
    /// G-edge e joins ex[e] (over the first end of T-edge et[e]) and ey[e] (over the second)
    pub ex: Vec<usize>,
    pub ey: Vec<usize>,
    pub et: Vec<usize>,
    /// index of each G-edge
    pub em: Vec<usize>,
    /// sheets of each G-edge
    pub emk: Vec<u16>,
    pub adj: Vec<Vec<usize>>,
    /// in the 2-core (after `compute_core`)
    pub alive_v: Vec<bool>,
    pub alive_e: Vec<bool>,
    /// core degree
    pub cd: Vec<usize>,
    /// vertices and edges of H (after `compute_h`)
    pub hv: Vec<usize>,
    pub hedges: Vec<HEdge>,
}

impl GGraph {
    /// Vertices, edges and adjacency of G(M), without the 2-core (`build_graph`).
    pub fn build(m: &GluingDatum) -> GGraph {
        let pt = PartTable::get(m.d);
        let mut g = GGraph { voff: vec![0; m.nv], eoff: vec![0; m.ne], ..Default::default() };
        for v in 0..m.nv {
            g.voff[v] = g.nvg;
            let p = m.pv[v];
            let nb = pt.nblocks(p);
            g.nvg += nb;
            g.vm.extend(pt.sizes(p).iter().map(|&s| s as usize));
            g.vt.extend(std::iter::repeat_n(v, nb));
        }
        for t in 0..m.ne {
            let (a, b) = m.ends[t];
            let (ra, rb) = (pt.rgs(m.pv[a]), pt.rgs(m.pv[b]));
            g.eoff[t] = g.ex.len();
            for &mk in pt.masks(m.pe[t]).iter() {
                let s = mk.trailing_zeros() as usize;
                g.ex.push(g.voff[a] + ra[s] as usize);
                g.ey.push(g.voff[b] + rb[s] as usize);
                g.et.push(t);
                g.em.push(mk.count_ones() as usize);
                g.emk.push(mk);
            }
        }
        g.neg = g.ex.len();
        g.adj = vec![Vec::new(); g.nvg];
        for e in 0..g.neg {
            g.adj[g.ex[e]].push(e);
            g.adj[g.ey[e]].push(e);
        }
        g
    }

    /// G(M) with its 2-core and H (`analyze_graph`).
    pub fn analyze(m: &GluingDatum) -> GGraph {
        let mut g = GGraph::build(m);
        g.compute_core();
        g.compute_h();
        g
    }

    #[inline]
    pub fn other_end(&self, e: usize, x: usize) -> usize {
        if self.ex[e] == x { self.ey[e] } else { self.ex[e] }
    }

    pub fn is_connected(&self) -> bool {
        if self.nvg == 0 {
            return true;
        }
        let mut seen = vec![false; self.nvg];
        seen[0] = true;
        let mut stack = vec![0];
        while let Some(x) = stack.pop() {
            for &e in &self.adj[x] {
                let y = self.other_end(e, x);
                if !seen[y] {
                    seen[y] = true;
                    stack.push(y);
                }
            }
        }
        seen.iter().all(|&s| s)
    }

    /// Local Riemann–Hurwitz numbers r(A) = 2(m(A) − 1) − Σ_{e ∋ A} (m(e) − 1).
    pub fn r_values(&self) -> Vec<i64> {
        let mut r: Vec<i64> = self.vm.iter().map(|&m| 2 * (m as i64 - 1)).collect();
        for e in 0..self.neg {
            let c = self.em[e] as i64 - 1;
            r[self.ex[e]] -= c;
            r[self.ey[e]] -= c;
        }
        r
    }

    /// The 2-core by peeling leaves: `alive_v`, `alive_e` and the core degrees `cd`.
    pub fn compute_core(&mut self) {
        let mut deg: Vec<usize> = self.adj.iter().map(|a| a.len()).collect();
        let mut alive_v = vec![true; self.nvg];
        let mut alive_e = vec![true; self.neg];
        let mut stack: Vec<usize> = (0..self.nvg).filter(|&x| deg[x] <= 1).collect();
        while let Some(x) = stack.pop() {
            if !alive_v[x] {
                continue;
            }
            alive_v[x] = false;
            for &e in &self.adj[x] {
                if alive_e[e] {
                    alive_e[e] = false;
                    let y = self.other_end(e, x);
                    deg[y] -= 1;
                    deg[x] -= 1;
                    if deg[y] == 1 {
                        stack.push(y);
                    }
                }
            }
        }
        self.alive_v = alive_v;
        self.alive_e = alive_e;
        self.cd = deg;
    }

    /// Vertices (core degree ≥ 3) and edges (maximal core paths) of H, in Julia's order.
    /// Requires [`compute_core`](Self::compute_core).
    pub fn compute_h(&mut self) {
        let hv: Vec<usize> = (0..self.nvg).filter(|&x| self.alive_v[x] && self.cd[x] >= 3).collect();
        let mut is_h = vec![false; self.nvg];
        for &x in &hv {
            is_h[x] = true;
        }
        let mut used = vec![false; self.neg];
        let mut hedges = Vec::new();
        for &x in &hv {
            for &e in &self.adj[x] {
                if !self.alive_e[e] || used[e] {
                    continue;
                }
                let mut path = vec![e];
                used[e] = true;
                let mut cur = self.other_end(e, x);
                let mut prev = e;
                while !is_h[cur] {
                    let e2 = *self.adj[cur]
                        .iter()
                        .find(|&&e3| self.alive_e[e3] && e3 != prev)
                        .expect("a core vertex of degree 2 has a second core edge");
                    path.push(e2);
                    used[e2] = true;
                    prev = e2;
                    cur = self.other_end(e2, cur);
                }
                hedges.push(HEdge { x, y: cur, path });
            }
        }
        self.hv = hv;
        self.hedges = hedges;
    }

    /// Whether H is trivalent of genus g (2g − 2 vertices, 3g − 3 edges).
    pub fn is_trivalent_h(&self, g: usize) -> bool {
        self.hedges.len() == 3 * g - 3 && self.hv.len() == 2 * g - 2 && self.hv.iter().all(|&x| self.cd[x] == 3)
    }

    /// H as an abstract multigraph on `0..nH` (loops allowed), edges in the order of `hedges`.
    pub fn h_edge_list(&self) -> (usize, Vec<(usize, usize)>) {
        let mut idx = vec![usize::MAX; self.nvg];
        for (i, &x) in self.hv.iter().enumerate() {
            idx[x] = i;
        }
        (self.hv.len(), self.hedges.iter().map(|h| (idx[h.x], idx[h.y])).collect())
    }
}
