//! nauty 2.8.9, vendored and compiled together with the program for the CPU that builds it (see
//! `build.rs`), behind the C shim `shim/tmshim.c`, which fills nauty's option blocks so that no
//! nauty struct is mirrored here.
//!
//! Three canonizers on the same coloured graph (colours given by `lab`/`ptn`, as in nauty):
//! [`dense`] (`densenauty`, exactly the call of `TropicalMorphisms/src/canonical.jl`), [`sparse`]
//! (`sparsenauty`) and [`traces`] (`Traces`). Vertices are 0-based. All three are thread-safe (TLS
//! build); the generator callback is per call.

use std::ffi::CStr;
use std::os::raw::{c_char, c_int, c_ulong, c_void};

/// nauty's statistics of one call (`statsblk` / `TracesStats`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub grpsize1: f64,
    pub grpsize2: c_int,
    pub numorbits: c_int,
    pub numgenerators: c_int,
    pub errstatus: c_int,
    /// nodes of the search tree; 1 means the refinement alone gave a discrete partition
    pub numnodes: c_ulong,
    /// nauty only (0 for Traces)
    pub numbadleaves: c_ulong,
    /// nauty: `maxlevel`; Traces: `treedepth`
    pub maxlevel: c_int,
}

impl Stats {
    /// |Aut| as a float, as `canonical.jl` computes it.
    pub fn grpsize(&self) -> f64 {
        self.grpsize1 * 10f64.powi(self.grpsize2)
    }
}

type GenCb = extern "C" fn(ctx: *mut c_void, perm: *const c_int, n: c_int);

extern "C" {
    fn tm_wordsize() -> c_int;
    fn tm_nautyversion() -> *const c_char;
    fn tm_dense(g: *mut u64, lab: *mut c_int, ptn: *mut c_int, orbits: *mut c_int, m: c_int, n: c_int,
        canong: *mut u64, cb: Option<GenCb>, ctx: *mut c_void, st: *mut Stats) -> c_int;
    fn tm_sparse(v: *mut usize, d: *mut c_int, e: *mut c_int, n: c_int, nde: usize, lab: *mut c_int,
        ptn: *mut c_int, orbits: *mut c_int, cv: *mut usize, cd: *mut c_int, ce: *mut c_int,
        cb: Option<GenCb>, ctx: *mut c_void, st: *mut Stats) -> c_int;
    fn tm_traces(v: *mut usize, d: *mut c_int, e: *mut c_int, n: c_int, nde: usize, lab: *mut c_int,
        ptn: *mut c_int, orbits: *mut c_int, cv: *mut usize, cd: *mut c_int, ce: *mut c_int,
        cb: Option<GenCb>, ctx: *mut c_void, st: *mut Stats) -> c_int;
}

/// nauty's WORDSIZE in this build (64).
pub fn wordsize() -> usize {
    unsafe { tm_wordsize() as usize }
}

/// nauty's version string, e.g. "2.8.9 (64 bits)".
pub fn version() -> String {
    unsafe { CStr::from_ptr(tm_nautyversion()) }.to_string_lossy().into_owned()
}

/// How nauty was configured (`NAUTY_BUILD` at build time): "generic" (nauty_jll's flags, the
/// default), "popcnt" or "native" (see build.rs).
pub const BUILD: &str = env!("NAUTY_BUILD");
/// The C compiler flags configure chose for nauty.
pub const CFLAGS: &str = env!("NAUTY_CFLAGS");

/// Words per row of a dense graph on `n` vertices.
pub fn words_per_row(n: usize) -> usize {
    n.div_ceil(64).max(1)
}

/// Bit of vertex `j` (0-based) in its word: nauty's bit order, most significant bit first.
#[inline]
pub fn bit(j: usize) -> u64 {
    1u64 << (63 - (j % 64))
}

/// A dense graph in nauty's layout: row `i` is `words[i*m .. (i+1)*m]`.
#[derive(Clone, Debug)]
pub struct DenseGraph {
    pub n: usize,
    pub m: usize,
    pub words: Vec<u64>,
}

impl DenseGraph {
    pub fn new(n: usize) -> Self {
        let m = words_per_row(n);
        DenseGraph { n, m, words: vec![0; n * m] }
    }

    pub fn add_edge(&mut self, i: usize, j: usize) {
        assert!(i != j, "loops are not allowed");
        self.words[i * self.m + j / 64] |= bit(j);
        self.words[j * self.m + i / 64] |= bit(i);
    }
}

/// A sparse graph in nauty's layout: the neighbours of `i` are `e[v[i] .. v[i] + d[i]]`; every
/// edge appears in both lists.
#[derive(Clone, Debug)]
pub struct SparseGraph {
    pub n: usize,
    pub v: Vec<usize>,
    pub d: Vec<c_int>,
    pub e: Vec<c_int>,
}

impl SparseGraph {
    /// From an edge list (no loops, no repeated edges); adjacency lists sorted.
    pub fn from_edges(n: usize, edges: &[(u32, u32)]) -> Self {
        let mut adj = vec![Vec::new(); n];
        for &(a, b) in edges {
            adj[a as usize].push(b as c_int);
            adj[b as usize].push(a as c_int);
        }
        let mut v = Vec::with_capacity(n);
        let mut d = Vec::with_capacity(n);
        let mut e = Vec::with_capacity(2 * edges.len());
        for mut a in adj {
            a.sort_unstable();
            v.push(e.len());
            d.push(a.len() as c_int);
            e.extend(a);
        }
        SparseGraph { n, v, d, e }
    }

    /// Canonical output buffers of the right size for this graph.
    pub fn output_like(&self) -> SparseGraph {
        SparseGraph { n: self.n, v: vec![0; self.n], d: vec![0; self.n], e: vec![0; self.e.len()] }
    }

    /// The same graph in dense form.
    pub fn to_dense(&self, out: &mut DenseGraph) {
        out.words.iter_mut().for_each(|w| *w = 0);
        for i in 0..self.n {
            let row = &mut out.words[i * out.m..(i + 1) * out.m];
            for &j in &self.e[self.v[i]..self.v[i] + self.d[i] as usize] {
                row[j as usize / 64] |= bit(j as usize);
            }
        }
    }
}

/// Collects the generators of Aut that nauty or Traces report (0-based permutations).
extern "C" fn push_generator(ctx: *mut c_void, perm: *const c_int, n: c_int) {
    let gens = unsafe { &mut *(ctx as *mut Vec<Vec<c_int>>) };
    gens.push(unsafe { std::slice::from_raw_parts(perm, n as usize) }.to_vec());
}

fn callback(gens: Option<&mut Vec<Vec<c_int>>>) -> (Option<GenCb>, *mut c_void) {
    match gens {
        Some(g) => (Some(push_generator as GenCb), g as *mut Vec<Vec<c_int>> as *mut c_void),
        None => (None, std::ptr::null_mut()),
    }
}

fn check(status: c_int, st: Stats, what: &str) -> Result<Stats, String> {
    if status == 0 && st.errstatus == 0 {
        Ok(st)
    } else {
        Err(format!("{what}: status {status}, errstatus {}", st.errstatus))
    }
}

/// `densenauty` with the options of `canonical.jl`. On entry `lab`/`ptn` hold the initial
/// partition; on exit `lab` is the canonical labelling (canonical position k holds vertex lab[k])
/// and `canong` (n·m words) the canonical graph. `gens`, if given, receives generators of Aut.
pub fn dense(g: &DenseGraph, lab: &mut [c_int], ptn: &mut [c_int], orbits: &mut [c_int], canong: &mut [u64],
    gens: Option<&mut Vec<Vec<c_int>>>) -> Result<Stats, String> {
    let n = g.n;
    assert!(lab.len() >= n && ptn.len() >= n && orbits.len() >= n && canong.len() >= n * g.m);
    let mut st = Stats::default();
    let (cb, ctx) = callback(gens);
    let status = unsafe {
        tm_dense(g.words.as_ptr() as *mut u64, lab.as_mut_ptr(), ptn.as_mut_ptr(), orbits.as_mut_ptr(),
            g.m as c_int, n as c_int, canong.as_mut_ptr(), cb, ctx, &mut st)
    };
    check(status, st, "densenauty")
}

/// `sparsenauty`, same conventions as [`dense`]; `canong` (from [`SparseGraph::output_like`])
/// receives the canonical graph with sorted adjacency lists.
pub fn sparse(g: &mut SparseGraph, lab: &mut [c_int], ptn: &mut [c_int], orbits: &mut [c_int],
    canong: &mut SparseGraph, gens: Option<&mut Vec<Vec<c_int>>>) -> Result<Stats, String> {
    sparse_like(tm_sparse, "sparsenauty", g, lab, ptn, orbits, canong, gens)
}

/// `Traces`, same conventions as [`sparse`].
pub fn traces(g: &mut SparseGraph, lab: &mut [c_int], ptn: &mut [c_int], orbits: &mut [c_int],
    canong: &mut SparseGraph, gens: Option<&mut Vec<Vec<c_int>>>) -> Result<Stats, String> {
    sparse_like(tm_traces, "Traces", g, lab, ptn, orbits, canong, gens)
}

type SparseFn = unsafe extern "C" fn(*mut usize, *mut c_int, *mut c_int, c_int, usize, *mut c_int, *mut c_int,
    *mut c_int, *mut usize, *mut c_int, *mut c_int, Option<GenCb>, *mut c_void, *mut Stats) -> c_int;

#[allow(clippy::too_many_arguments)]
fn sparse_like(f: SparseFn, what: &str, g: &mut SparseGraph, lab: &mut [c_int], ptn: &mut [c_int],
    orbits: &mut [c_int], canong: &mut SparseGraph, gens: Option<&mut Vec<Vec<c_int>>>) -> Result<Stats, String> {
    let n = g.n;
    assert!(lab.len() >= n && ptn.len() >= n && orbits.len() >= n);
    assert!(canong.n == n && canong.v.len() == n && canong.d.len() == n && canong.e.len() == g.e.len());
    let mut st = Stats::default();
    let (cb, ctx) = callback(gens);
    let status = unsafe {
        f(g.v.as_mut_ptr(), g.d.as_mut_ptr(), g.e.as_mut_ptr(), n as c_int, g.e.len(), lab.as_mut_ptr(),
            ptn.as_mut_ptr(), orbits.as_mut_ptr(), canong.v.as_mut_ptr(), canong.d.as_mut_ptr(),
            canong.e.as_mut_ptr(), cb, ctx, &mut st)
    };
    check(status, st, what)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A 6-cycle with two colour classes alternating: |Aut| = 6 (rotations by 2 and reflections).
    fn hexagon() -> (usize, Vec<(u32, u32)>, Vec<c_int>, Vec<c_int>) {
        let edges: Vec<(u32, u32)> = (0..6).map(|i| (i, (i + 1) % 6)).collect();
        // colours: even vertices first, then odd
        let lab = vec![0, 2, 4, 1, 3, 5];
        let ptn = vec![1, 1, 0, 1, 1, 0];
        (6, edges, lab, ptn)
    }

    #[test]
    fn three_canonizers_agree_on_the_group() {
        let (n, edges, lab0, ptn0) = hexagon();
        let mut dg = DenseGraph::new(n);
        for &(a, b) in &edges {
            dg.add_edge(a as usize, b as usize);
        }
        let mut sg = SparseGraph::from_edges(n, &edges);
        let mut orbits = vec![0; n];
        let mut canon = vec![0u64; n * dg.m];
        let (mut lab, mut ptn) = (lab0.clone(), ptn0.clone());
        let mut gens = Vec::new();
        let st = dense(&dg, &mut lab, &mut ptn, &mut orbits, &mut canon, Some(&mut gens)).unwrap();
        assert_eq!(st.grpsize(), 6.0);
        assert_eq!(gens.len(), st.numgenerators as usize);
        for f in [sparse, traces] {
            let (mut lab, mut ptn) = (lab0.clone(), ptn0.clone());
            let mut out = sg.output_like();
            let st = f(&mut sg, &mut lab, &mut ptn, &mut orbits, &mut out, None).unwrap();
            assert_eq!(st.grpsize(), 6.0);
        }
        assert_eq!(wordsize(), 64);
        assert!(version().starts_with("2.8.9"));
    }
}
