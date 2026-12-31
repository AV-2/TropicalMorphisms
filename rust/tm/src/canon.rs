//! Canonical forms and digests (port of `src/canonical.jl`).
//!
//! * **v1** (the first digest, bit-compatible with Julia): densenauty on X(φ) with T-edge nodes, the
//!   options of canonical.jl, and the first 16 bytes of SHA-256(Int64 n ‖ labels in canonical order
//!   as Int64 ‖ the canonical graph's rows as UInt64), little-endian.
//! * **v2** (the one in the lists of genus 8): Traces on X(φ) without T-edge nodes, hashed compactly
//!   (see [`v2_bytes`]). Only node and wall digests change; H digests (shard names, catalogue,
//!   type graph) stay v1.
//!
//! Labels: `kind << 40 | a << 20 | b` with kinds TV = 1, TE = 2, GV = 3, GE = 4.

use crate::gluing::TreeLike;
use crate::graph::GGraph;
use nauty::{DenseGraph, SparseGraph, Stats};
use sha2::{Digest as _, Sha256};

pub const KIND_TV: i64 = 1;
pub const KIND_TE: i64 = 2;
pub const KIND_GV: i64 = 3;
pub const KIND_GE: i64 = 4;

#[inline]
pub fn label(kind: i64, a: usize, b: usize) -> i64 {
    assert!(a < 1 << 20 && b < 1 << 20, "label fields out of range");
    (kind << 40) | ((a as i64) << 20) | b as i64
}

/// A labelled simple graph: vertex labels and an edge list (0-based, each edge once).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LabelledGraph {
    pub labels: Vec<i64>,
    pub edges: Vec<(u32, u32)>,
}

impl LabelledGraph {
    pub fn n(&self) -> usize {
        self.labels.len()
    }
}

/// X(φ) and the node order of its G part.
pub struct MorphismGraph {
    pub x: LabelledGraph,
    /// G-vertices in node order (the 2-core when reduced)
    pub gv: Vec<usize>,
    /// G-edges in node order
    pub ge: Vec<usize>,
    /// index of the first G-vertex node and of the first G-edge node
    pub b1: usize,
    pub b2: usize,
}

/// X(φ) as canonical.jl builds it (`morphism_graph`): nodes T-vertices, T-edges, G-vertices,
/// G-edges; every G-node joined to its image; `tcol`/`gcol` are the extra colours of relative digests.
pub fn morphism_graph(t: &impl TreeLike, g: &GGraph, reduced: bool, tcol: Option<&[usize]>, gcol: Option<&[usize]>) -> MorphismGraph {
    let gv: Vec<usize> = (0..g.nvg).filter(|&x| !reduced || g.alive_v[x]).collect();
    let ge: Vec<usize> = (0..g.neg).filter(|&e| !reduced || g.alive_e[e]).collect();
    let (nv, ne) = (t.nv(), t.ne());
    let b1 = nv + ne;
    let b2 = b1 + gv.len();
    let n = b2 + ge.len();
    let mut node = vec![usize::MAX; g.nvg];
    for (i, &x) in gv.iter().enumerate() {
        node[x] = b1 + i;
    }
    let mut labels = vec![0i64; n];
    let mut edges = Vec::with_capacity(2 * ne + gv.len() + 3 * ge.len());
    for v in 0..nv {
        labels[v] = label(KIND_TV, 0, 0);
    }
    for (k, &(a, b)) in t.ends().iter().enumerate() {
        labels[nv + k] = label(KIND_TE, tcol.map_or(0, |c| c[k]), 0);
        edges.push(((nv + k) as u32, a as u32));
        edges.push(((nv + k) as u32, b as u32));
    }
    for (i, &x) in gv.iter().enumerate() {
        labels[b1 + i] = label(KIND_GV, g.vm[x], 0);
        edges.push(((b1 + i) as u32, g.vt[x] as u32));
    }
    for (k, &e) in ge.iter().enumerate() {
        labels[b2 + k] = label(KIND_GE, g.em[e], gcol.map_or(0, |c| c[e]));
        edges.push(((b2 + k) as u32, node[g.ex[e]] as u32));
        edges.push(((b2 + k) as u32, node[g.ey[e]] as u32));
        edges.push(((b2 + k) as u32, (nv + g.et[e]) as u32));
    }
    MorphismGraph { x: LabelledGraph { labels, edges }, gv, ge, b1, b2 }
}

/// X(φ) for digest v2: the reduced graph without T-edge nodes. T is a simple tree, so a T-edge is
/// the pair of its ends, joined directly, and the T-edge under a G-edge is the one between the
/// T-vertices under its ends. Nodes: T-vertices, 2-core G-vertices, 2-core G-edges.
pub fn morphism_graph_v2(t: &impl TreeLike, g: &GGraph) -> MorphismGraph {
    let gv: Vec<usize> = (0..g.nvg).filter(|&x| g.alive_v[x]).collect();
    let ge: Vec<usize> = (0..g.neg).filter(|&e| g.alive_e[e]).collect();
    let nv = t.nv();
    let b1 = nv;
    let b2 = b1 + gv.len();
    let n = b2 + ge.len();
    let mut node = vec![usize::MAX; g.nvg];
    for (i, &x) in gv.iter().enumerate() {
        node[x] = b1 + i;
    }
    let mut labels = vec![0i64; n];
    let mut edges = Vec::with_capacity(t.ne() + gv.len() + 2 * ge.len());
    for v in 0..nv {
        labels[v] = label(KIND_TV, 0, 0);
    }
    for &(a, b) in t.ends() {
        edges.push((a as u32, b as u32));
    }
    for (i, &x) in gv.iter().enumerate() {
        labels[b1 + i] = label(KIND_GV, g.vm[x], 0);
        edges.push(((b1 + i) as u32, g.vt[x] as u32));
    }
    for (k, &e) in ge.iter().enumerate() {
        labels[b2 + k] = label(KIND_GE, g.em[e], 0);
        edges.push(((b2 + k) as u32, node[g.ex[e]] as u32));
        edges.push(((b2 + k) as u32, node[g.ey[e]] as u32));
    }
    MorphismGraph { x: LabelledGraph { labels, edges }, gv, ge, b1, b2 }
}

/// A multigraph with loops as a labelled simple graph (`multigraph` in canonical.jl): vertices
/// `0..nh` and one subdivision node per edge; a loop's node is joined to its vertex only.
pub fn multigraph(nh: usize, edges: &[(usize, usize)]) -> LabelledGraph {
    let mut labels = vec![label(KIND_TV, 0, 0); nh];
    let mut es = Vec::with_capacity(2 * edges.len());
    for (i, &(a, b)) in edges.iter().enumerate() {
        labels.push(label(KIND_TE, 0, 0));
        es.push(((nh + i) as u32, a as u32));
        if a != b {
            es.push(((nh + i) as u32, b as u32));
        }
    }
    LabelledGraph { labels, edges: es }
}

pub type Digest = [u8; 16];

/// Result of a canonization.
#[derive(Clone, Debug)]
pub struct Canon {
    pub digest: Digest,
    /// |Aut| (float, as canonical.jl)
    pub grpsize: f64,
    pub stats: Stats,
}

/// Canonizes labelled graphs, reusing its buffers from call to call. Not shared between threads
/// (nauty's own workspace is thread-local).
#[derive(Default)]
pub struct Canonizer {
    order: Vec<u32>,
    lab: Vec<i32>,
    ptn: Vec<i32>,
    orbits: Vec<i32>,
    dense: Option<DenseGraph>,
    canon: Option<DenseGraph>,
    sparse: Option<SparseGraph>,
    sout: Option<SparseGraph>,
    bytes: Vec<u8>,
    /// generators of Aut from the last call that asked for them (0-based permutations)
    pub generators: Vec<Vec<i32>>,
}

impl Canonizer {
    pub fn new() -> Self {
        Self::default()
    }

    /// The canonical labelling of the last call: canonical position k holds vertex `lab()[k]`.
    pub fn lab(&self) -> &[i32] {
        &self.lab
    }

    /// Initial partition: the label classes in increasing label order, ties by vertex number.
    fn partition(&mut self, labels: &[i64]) {
        let n = labels.len();
        self.order.clear();
        self.order.extend(0..n as u32);
        self.order.sort_by_key(|&v| (labels[v as usize], v));
        self.lab.clear();
        self.lab.extend(self.order.iter().map(|&v| v as i32));
        self.ptn.clear();
        for k in 0..n {
            let same = k + 1 < n && labels[self.order[k] as usize] == labels[self.order[k + 1] as usize];
            self.ptn.push(same as i32);
        }
        self.orbits.resize(n, 0);
    }

    fn sparse_input(&mut self, x: &LabelledGraph) {
        let n = x.n();
        let s = self.sparse.get_or_insert_with(|| SparseGraph { n: 0, v: Vec::new(), d: Vec::new(), e: Vec::new() });
        s.n = n;
        s.d.clear();
        s.d.resize(n, 0);
        for &(a, b) in &x.edges {
            s.d[a as usize] += 1;
            s.d[b as usize] += 1;
        }
        s.v.clear();
        let mut off = 0usize;
        for i in 0..n {
            s.v.push(off);
            off += s.d[i] as usize;
        }
        s.e.clear();
        s.e.resize(off, 0);
        // fill using v as cursors, then restore v
        for &(a, b) in &x.edges {
            let (a, b) = (a as usize, b as usize);
            s.e[s.v[a]] = b as i32;
            s.v[a] += 1;
            s.e[s.v[b]] = a as i32;
            s.v[b] += 1;
        }
        for i in 0..n {
            s.v[i] -= s.d[i] as usize;
            s.e[s.v[i]..s.v[i] + s.d[i] as usize].sort_unstable();
        }
        let o = self.sout.get_or_insert_with(|| SparseGraph { n: 0, v: Vec::new(), d: Vec::new(), e: Vec::new() });
        o.n = n;
        o.v.resize(n, 0);
        o.d.resize(n, 0);
        o.e.resize(off, 0);
    }

    /// Digest v1: densenauty, bit-compatible with canonical.jl's `canonize(X).digest`.
    pub fn v1(&mut self, x: &LabelledGraph, want_generators: bool) -> Canon {
        let n = x.n();
        self.partition(&x.labels);
        let m = nauty::words_per_row(n);
        let dg = self.dense.get_or_insert_with(|| DenseGraph::new(0));
        dg.n = n;
        dg.m = m;
        dg.words.clear();
        dg.words.resize(n * m, 0);
        for &(a, b) in &x.edges {
            dg.add_edge(a as usize, b as usize);
        }
        let cg = self.canon.get_or_insert_with(|| DenseGraph::new(0));
        cg.n = n;
        cg.m = m;
        cg.words.resize(n * m, 0);
        self.generators.clear();
        let gens = if want_generators { Some(&mut self.generators) } else { None };
        let stats = if n == 0 {
            Stats::default()
        } else {
            nauty::dense(dg, &mut self.lab, &mut self.ptn, &mut self.orbits, &mut cg.words, gens).expect("densenauty")
        };
        let b = &mut self.bytes;
        b.clear();
        b.extend_from_slice(&(n as i64).to_le_bytes());
        for &v in &self.lab {
            b.extend_from_slice(&x.labels[v as usize].to_le_bytes());
        }
        for w in &cg.words {
            b.extend_from_slice(&w.to_le_bytes());
        }
        let digest = Sha256::digest(&b[..])[..16].try_into().unwrap();
        Canon { digest, grpsize: if n == 0 { 1.0 } else { stats.grpsize() }, stats }
    }

    /// Digest v2: Traces, hashed by [`v2_bytes`]. Generators, if asked for, come from the same call.
    pub fn v2(&mut self, x: &LabelledGraph, want_generators: bool) -> Canon {
        let n = x.n();
        assert!(n < 1 << 16, "digest v2 needs fewer than 65536 vertices");
        self.partition(&x.labels);
        self.sparse_input(x);
        self.generators.clear();
        let gens = if want_generators { Some(&mut self.generators) } else { None };
        let (s, o) = (self.sparse.as_mut().unwrap(), self.sout.as_mut().unwrap());
        let stats = if n == 0 {
            Stats::default()
        } else {
            nauty::traces(s, &mut self.lab, &mut self.ptn, &mut self.orbits, o, gens).expect("Traces")
        };
        v2_bytes(&mut self.bytes, &x.labels, &self.lab, o);
        let digest = Sha256::digest(&self.bytes[..])[..16].try_into().unwrap();
        Canon { digest, grpsize: if n == 0 { 1.0 } else { stats.grpsize() }, stats }
    }
}

/// The bytes digest v2 hashes, from a canonical labelling `lab` and the canonical sparse graph
/// `canon` (sorted adjacency lists), all little-endian:
/// * UInt32 n;
/// * the labels in canonical order, as runs (Int64 label, UInt32 run length). The canonical
///   labelling refines the ordered initial partition, so these are the label classes and their sizes;
/// * for each canonical vertex i, UInt16 the number of its neighbours j > i, then those j ascending
///   as UInt16: each edge once.
pub fn v2_bytes(out: &mut Vec<u8>, labels: &[i64], lab: &[i32], canon: &SparseGraph) {
    let n = lab.len();
    out.clear();
    out.extend_from_slice(&(n as u32).to_le_bytes());
    let mut k = 0;
    while k < n {
        let l = labels[lab[k] as usize];
        let mut j = k + 1;
        while j < n && labels[lab[j] as usize] == l {
            j += 1;
        }
        out.extend_from_slice(&l.to_le_bytes());
        out.extend_from_slice(&((j - k) as u32).to_le_bytes());
        k = j;
    }
    for i in 0..n {
        let nb = &canon.e[canon.v[i]..canon.v[i] + canon.d[i] as usize];
        let up = nb.partition_point(|&j| (j as usize) <= i);
        out.extend_from_slice(&((nb.len() - up) as u16).to_le_bytes());
        for &j in &nb[up..] {
            out.extend_from_slice(&(j as u16).to_le_bytes());
        }
    }
}

/// Digest of a morphism, today's form (`morphism_digest(M, G)` with reduced = true).
pub fn morphism_digest_v1(c: &mut Canonizer, t: &impl TreeLike, g: &GGraph) -> Canon {
    c.v1(&morphism_graph(t, g, true, None, None).x, false)
}

/// Digest of a morphism, proposed form v2.
pub fn morphism_digest_v2(c: &mut Canonizer, t: &impl TreeLike, g: &GGraph) -> Canon {
    c.v2(&morphism_graph_v2(t, g).x, false)
}

/// Digest of H(M) as an abstract multigraph (`H_digest`; v1, unchanged by the switch).
pub fn h_digest(c: &mut Canonizer, g: &GGraph) -> Digest {
    let (nh, edges) = g.h_edge_list();
    c.v1(&multigraph(nh, &edges), false).digest
}

/// Closed-walk counts of H as a multigraph: [|V(H)|, tr A, tr A², …, tr A⁸] (A the adjacency matrix, a loop
/// counting 2 on the diagonal). An isomorphism invariant, several times cheaper than `h_digest`: a graph whose
/// invariant differs from a type's is not of that type (`TypeSet`).
pub type HInv = [u64; 9];

pub fn h_invariant(nh: usize, edges: &[(usize, usize)]) -> HInv {
    if nh <= 16 {
        walks::<16>(nh, edges)
    } else if nh <= 32 {
        walks::<32>(nh, edges)
    } else {
        walks_dyn(nh, edges)
    }
}

/// tr A^k by columns of fixed width N (vectorized): column b of A^{k+1} is Σ_a A[a][b] · column a of A^k.
fn walks<const N: usize>(nh: usize, edges: &[(usize, usize)]) -> HInv {
    let mut out = [0u64; 9];
    out[0] = nh as u64;
    let mut p = [[0u32; N]; N];
    for &(x, y) in edges {
        if x == y {
            p[x][x] += 2;
        } else {
            p[y][x] += 1;
            p[x][y] += 1;
        }
    }
    out[1] = (0..nh).map(|i| p[i][i] as u64).sum();
    for k in 2..9 {
        let mut q = [[0u32; N]; N];
        for &(x, y) in edges {
            if x == y {
                for i in 0..N {
                    q[x][i] += 2 * p[x][i];
                }
            } else {
                for i in 0..N {
                    q[y][i] += p[x][i];
                    q[x][i] += p[y][i];
                }
            }
        }
        p = q;
        out[k] = (0..nh).map(|i| p[i][i] as u64).sum();
    }
    out
}

fn walks_dyn(nh: usize, edges: &[(usize, usize)]) -> HInv {
    let mut out = [0u64; 9];
    out[0] = nh as u64;
    let mut p = vec![vec![0u64; nh]; nh];
    for &(x, y) in edges {
        if x == y {
            p[x][x] += 2;
        } else {
            p[y][x] += 1;
            p[x][y] += 1;
        }
    }
    out[1] = (0..nh).map(|i| p[i][i]).sum();
    for k in 2..9 {
        let mut q = vec![vec![0u64; nh]; nh];
        for &(x, y) in edges {
            for i in 0..nh {
                if x == y {
                    q[x][i] += 2 * p[x][i];
                } else {
                    q[y][i] += p[x][i];
                    q[x][i] += p[y][i];
                }
            }
        }
        p = q;
        out[k] = (0..nh).map(|i| p[i][i]).sum();
    }
    out
}

#[cfg(test)]
mod inv_tests {
    use super::*;

    #[test]
    fn invariant_is_label_free_and_matches_the_dynamic_version() {
        // the genus-8 H of a test shard, and a relabelling of it
        let e: Vec<(usize, usize)> = vec![(0, 1), (0, 3), (0, 4), (1, 10), (1, 8), (2, 11), (2, 12), (2, 13), (3, 3), (4, 4),
            (5, 10), (5, 5), (6, 11), (6, 6), (7, 9), (7, 7), (8, 12), (8, 10), (9, 12), (9, 13), (11, 13)];
        let perm: Vec<usize> = vec![5, 9, 0, 13, 2, 7, 11, 1, 12, 3, 8, 6, 4, 10];
        let f: Vec<(usize, usize)> = e.iter().rev().map(|&(a, b)| (perm[b], perm[a])).collect();
        assert_eq!(h_invariant(14, &e), h_invariant(14, &f));
        assert_eq!(h_invariant(14, &e), walks_dyn(14, &e));
        assert_eq!(walks::<32>(14, &e), walks_dyn(14, &e));
        // tr A = 2 · loops, tr A^2 = Σ_v (row sums of squares) = 2 |E| + 2 · loops (a loop counts 2, squared 4)
        let inv = h_invariant(14, &e);
        assert_eq!(inv[1], 2 * 5);
        assert_eq!(inv[2], 2 * 16 + 4 * 5);
    }
}

pub fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}
