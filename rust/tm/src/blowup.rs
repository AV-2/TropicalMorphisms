//! Sheet-free regrowth of a vertex of the tree at a codimension-one limit (port of `src/blowup.jl`,
//! the table method `local_options`; the path method for d ≥ 8 is not ported yet).
//!
//! Every vertex A of G0 above w0 is replaced by a weighted bipartite tree Θ_A, with bins above u′ and
//! above v′ (the new G-vertices) and weighted edges above t1′, and every G0-edge at A is re-attached to
//! a bin on its side. Indices are 0-based; all enumerations follow Julia's order.

use crate::gluing::{GluingDatum, Tree};
use crate::graph::GGraph;
use crate::partitions::PartTable;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

/// A weighted bipartite tree: bins `0..nu` (above u′) with margins `mu_u`, bins `0..nv` (above v′)
/// with margins `mu_v`, edges `(iu, iv, w)`. `adj` is on the combined bins (V bin `iv` is `nu + iv`).
/// `base_*` are the local Riemann–Hurwitz numbers before items are attached; `auts` are the
/// automorphisms as pairs of bin permutations.
#[derive(Debug)]
pub struct Theta {
    pub mu_u: Vec<usize>,
    pub mu_v: Vec<usize>,
    pub edges: Vec<(usize, usize, usize)>,
    pub nu: usize,
    pub nv: usize,
    pub adj: Vec<Vec<usize>>,
    pub base_u: Vec<i64>,
    pub base_v: Vec<i64>,
    pub auts: Vec<(Vec<usize>, Vec<usize>)>,
    pub allones: bool,
}

/// All permutations of 0..n in lexicographic order (`permutations_of`, cached).
pub fn permutations_of(n: usize) -> Arc<Vec<Vec<usize>>> {
    static CACHE: OnceLock<Mutex<HashMap<usize, Arc<Vec<Vec<usize>>>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(p) = cache.lock().unwrap().get(&n) {
        return p.clone();
    }
    let mut out = Vec::new();
    let mut p: Vec<usize> = (0..n).collect();
    fn rec(k: usize, p: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k >= p.len() {
            out.push(p.clone());
            return;
        }
        for i in k..p.len() {
            p.swap(k, i);
            rec(k + 1, p, out);
            p.swap(k, i);
        }
    }
    rec(0, &mut p, &mut out);
    out.sort();
    let a = Arc::new(out);
    cache.lock().unwrap().insert(n, a.clone());
    a
}

type ThetaKey = (Vec<usize>, Vec<usize>, Vec<(usize, usize, usize)>);

fn invperm(p: &[usize]) -> Vec<usize> {
    let mut q = vec![0; p.len()];
    for (i, &x) in p.iter().enumerate() {
        q[x] = i;
    }
    q
}

fn canon_theta(mu_u: &[usize], mu_v: &[usize], edges: &[(usize, usize, usize)]) -> ThetaKey {
    let mut best: Option<ThetaKey> = None;
    for pu in permutations_of(mu_u.len()).iter() {
        let ipu = invperm(pu);
        let mu_ = ipu.iter().map(|&o| mu_u[o]).collect::<Vec<_>>();
        for pv in permutations_of(mu_v.len()).iter() {
            let ipv = invperm(pv);
            let mv_ = ipv.iter().map(|&o| mu_v[o]).collect::<Vec<_>>();
            let mut es: Vec<_> = edges.iter().map(|&(iu, iv, w)| (pu[iu], pv[iv], w)).collect();
            es.sort();
            let key = (mu_.clone(), mv_, es);
            if best.as_ref().is_none_or(|b| key < *b) {
                best = Some(key);
            }
        }
    }
    best.unwrap()
}

/// All weighted bipartite trees with margins summing to `m` on each side, up to relabelling of bins
/// (`thetas`, cached; m ≤ 8).
pub fn thetas(m: usize) -> Arc<Vec<Arc<Theta>>> {
    static CACHE: OnceLock<Mutex<HashMap<usize, Arc<Vec<Arc<Theta>>>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(t) = cache.lock().unwrap().get(&m) {
        return t.clone();
    }
    let pt = PartTable::get(m);
    let mut seen: HashSet<ThetaKey> = HashSet::new();
    let mut out = Vec::new();
    for pu in 0..pt.n {
        for pv in 0..pt.n {
            if pt.join(pu, pv) != pt.single {
                continue;
            }
            let ptm = pt.meet(pu, pv);
            if pt.nblocks(ptm) != pt.nblocks(pu) + pt.nblocks(pv) - 1 {
                continue;
            }
            let (ru, rv) = (pt.rgs(pu), pt.rgs(pv));
            let edges: Vec<(usize, usize, usize)> = pt
                .masks(ptm)
                .iter()
                .map(|&mk| {
                    let s = mk.trailing_zeros() as usize;
                    (ru[s] as usize, rv[s] as usize, mk.count_ones() as usize)
                })
                .collect();
            let su: Vec<usize> = pt.sizes(pu).iter().map(|&x| x as usize).collect();
            let sv: Vec<usize> = pt.sizes(pv).iter().map(|&x| x as usize).collect();
            let key = canon_theta(&su, &sv, &edges);
            if !seen.insert(key.clone()) {
                continue;
            }
            let (mu_u, mu_v, es) = key;
            let (nu, nv) = (mu_u.len(), mu_v.len());
            let mut adj = vec![Vec::new(); nu + nv];
            let mut fs_u = vec![0i64; nu];
            let mut fs_v = vec![0i64; nv];
            for &(iu, iv, w) in &es {
                adj[iu].push(nu + iv);
                adj[nu + iv].push(iu);
                fs_u[iu] += w as i64 - 1;
                fs_v[iv] += w as i64 - 1;
            }
            let base_u = (0..nu).map(|i| 2 * (mu_u[i] as i64 - 1) - fs_u[i]).collect();
            let base_v = (0..nv).map(|i| 2 * (mu_v[i] as i64 - 1) - fs_v[i]).collect();
            let mut eset = es.clone();
            eset.sort();
            let mut auts = Vec::new();
            for qu in permutations_of(nu).iter() {
                if !(0..nu).all(|i| mu_u[qu[i]] == mu_u[i]) {
                    continue;
                }
                for qv in permutations_of(nv).iter() {
                    if !(0..nv).all(|i| mu_v[qv[i]] == mu_v[i]) {
                        continue;
                    }
                    let mut mapped: Vec<_> = es.iter().map(|&(iu, iv, w)| (qu[iu], qv[iv], w)).collect();
                    mapped.sort();
                    if mapped == eset {
                        auts.push((qu.clone(), qv.clone()));
                    }
                }
            }
            let allones = mu_u.iter().all(|&x| x == 1) && mu_v.iter().all(|&x| x == 1);
            out.push(Arc::new(Theta { mu_u, mu_v, edges: es, nu, nv, adj, base_u, base_v, auts, allones }));
        }
    }
    let a = Arc::new(out);
    cache.lock().unwrap().insert(m, a.clone());
    a
}

/// One admissible blow-up of a vertex A: a Θ and an assignment of A's non-dangling items to bins.
#[derive(Clone, Debug)]
pub struct LocalOpt {
    pub theta: Arc<Theta>,
    /// bin (0..nu) of each non-dangling item on the u′ side, flattened by position
    pub uassign: Vec<usize>,
    /// bin (0..nv) of each item on the v′ side
    pub vassign: Vec<usize>,
    /// Σ of the local RH numbers of the bins above u′ (`rU`), above v′ (`rV`)
    pub r_u: i64,
    pub r_v: i64,
    /// bins in the Steiner tree of the item-carrying bins
    pub alive: Vec<bool>,
}

/// Assignments of one side's items to bins: at every position (T-edge) the item sizes at a bin sum
/// to at most its margin. Returns (flat assignment, r per bin, item count per bin).
fn side_assign(mu: &[usize], base: &[i64], sig: &[Vec<usize>]) -> Vec<(Vec<usize>, Vec<i64>, Vec<usize>)> {
    let nb = mu.len();
    let mut per_pos: Vec<Vec<Vec<usize>>> = Vec::new();
    for sizes in sig {
        let mut opts = Vec::new();
        let mut cap = mu.to_vec();
        let mut cur = Vec::new();
        fn rec(j: usize, sizes: &[usize], nb: usize, cap: &mut Vec<usize>, cur: &mut Vec<usize>, opts: &mut Vec<Vec<usize>>) {
            if j >= sizes.len() {
                opts.push(cur.clone());
                return;
            }
            let s = sizes[j];
            for b in 0..nb {
                if cap[b] >= s {
                    cap[b] -= s;
                    cur.push(b);
                    rec(j + 1, sizes, nb, cap, cur, opts);
                    cur.pop();
                    cap[b] += s;
                }
            }
        }
        rec(0, sizes, nb, &mut cap, &mut cur, &mut opts);
        per_pos.push(opts);
    }
    let flat_sizes: Vec<usize> = sig.iter().flatten().copied().collect();
    let mut res = Vec::new();
    if per_pos.iter().any(|o| o.is_empty()) {
        return res;
    }
    // Iterators.product: the first position varies fastest
    let mut idx = vec![0usize; per_pos.len()];
    loop {
        let flat: Vec<usize> = idx.iter().enumerate().flat_map(|(p, &k)| per_pos[p][k].iter().copied()).collect();
        let mut r = base.to_vec();
        let mut cnt = vec![0usize; nb];
        for (j, &b) in flat.iter().enumerate() {
            r[b] -= flat_sizes[j] as i64 - 1;
            cnt[b] += 1;
        }
        if r.iter().copied().min().unwrap_or(0) >= 0 {
            res.push((flat, r, cnt));
        }
        // next
        let mut p = 0;
        loop {
            if p == idx.len() {
                return res;
            }
            idx[p] += 1;
            if idx[p] < per_pos[p].len() {
                break;
            }
            idx[p] = 0;
            p += 1;
        }
    }
}

pub type LocalMemoKey = (usize, Vec<Vec<usize>>, Vec<Vec<usize>>, bool);

/// All admissible blow-ups of a vertex of index `ma` whose non-dangling items have sizes `usig[i]` at
/// the i-th position attached to u′ (`vsig` for v′) (`local_options`). Options satisfy local RH at
/// every bin; every non-dangling bin has non-dangling degree 2 or 3; with `dng`, dangling bins and
/// edges have index 1. Options are taken up to automorphisms of Θ.
pub fn local_options(memo: &mut HashMap<LocalMemoKey, Arc<Vec<LocalOpt>>>, ma: usize, usig: &[Vec<usize>],
    vsig: &[Vec<usize>], dng: bool) -> Arc<Vec<LocalOpt>> {
    let key = (ma, usig.to_vec(), vsig.to_vec(), dng);
    if let Some(v) = memo.get(&key) {
        return v.clone();
    }
    let nitems: usize = usig.iter().map(|v| v.len()).sum::<usize>() + vsig.iter().map(|v| v.len()).sum::<usize>();
    let mut out = Vec::new();
    let mut seen: HashSet<(usize, Vec<usize>, Vec<usize>)> = HashSet::new();
    for (ti, th) in thetas(ma).iter().enumerate() {
        let (nu, nbins) = (th.nu, th.nu + th.nv);
        if nitems == 0 && dng && !th.allones {
            continue;
        }
        let uopts = side_assign(&th.mu_u, &th.base_u, usig);
        if uopts.is_empty() {
            continue;
        }
        let vopts = side_assign(&th.mu_v, &th.base_v, vsig);
        if vopts.is_empty() {
            continue;
        }
        let mus: Vec<usize> = th.mu_u.iter().chain(&th.mu_v).copied().collect();
        for (ua, ur, ucnt) in &uopts {
            for (va, vr, vcnt) in &vopts {
                let cnt: Vec<usize> = ucnt.iter().chain(vcnt).copied().collect();
                let mut alive = vec![false; nbins];
                if nitems > 0 {
                    // Steiner subtree of the bins carrying non-dangling items
                    let mut deg: Vec<usize> = th.adj.iter().map(|a| a.len()).collect();
                    alive.iter_mut().for_each(|a| *a = true);
                    let mut stack: Vec<usize> = (0..nbins).filter(|&x| deg[x] <= 1 && cnt[x] == 0).collect();
                    while let Some(x) = stack.pop() {
                        if !alive[x] {
                            continue;
                        }
                        alive[x] = false;
                        for &y in &th.adj[x] {
                            if alive[y] {
                                deg[y] -= 1;
                                if deg[y] <= 1 && cnt[y] == 0 {
                                    stack.push(y);
                                }
                            }
                        }
                    }
                    let ok = (0..nbins).all(|x| {
                        !alive[x] || {
                            let ndd = cnt[x] + th.adj[x].iter().filter(|&&y| alive[y]).count();
                            (2..=3).contains(&ndd)
                        }
                    });
                    if !ok {
                        continue;
                    }
                    if dng {
                        if (0..nbins).any(|x| !alive[x] && mus[x] != 1) {
                            continue;
                        }
                        if th.edges.iter().any(|&(iu, iv, w)| w != 1 && !(alive[iu] && alive[nu + iv])) {
                            continue;
                        }
                    }
                }
                // canonical representative under the automorphisms of Θ
                let mut best = (ua.clone(), va.clone());
                for (qu, qv) in &th.auts {
                    let cand = (ua.iter().map(|&b| qu[b]).collect::<Vec<_>>(), va.iter().map(|&b| qv[b]).collect::<Vec<_>>());
                    if cand < best {
                        best = cand;
                    }
                }
                if !seen.insert((ti, best.0, best.1)) {
                    continue;
                }
                out.push(LocalOpt {
                    theta: th.clone(),
                    uassign: ua.clone(),
                    vassign: va.clone(),
                    r_u: ur.iter().sum(),
                    r_v: vr.iter().sum(),
                    alive,
                });
            }
        }
    }
    let out = Arc::new(out);
    memo.insert(key, out.clone());
    out
}

/// A G-graph given by explicit lists (no gluing datum), with adjacency built (`graph_from_lists`).
pub fn graph_from_lists(vt: Vec<usize>, vm: Vec<usize>, ex: Vec<usize>, ey: Vec<usize>, et: Vec<usize>, em: Vec<usize>) -> GGraph {
    let (n, ne) = (vt.len(), ex.len());
    let mut adj = vec![Vec::new(); n];
    for e in 0..ne {
        adj[ex[e]].push(e);
        adj[ey[e]].push(e);
    }
    GGraph { nvg: n, neg: ne, vm, vt, ex, ey, et, em, adj, ..Default::default() }
}

/// A gluing datum of the DT-morphism G → T (`dtm_to_gluing`): sheets are assigned from the fibre over
/// vertex 0 of T and pushed along T, splitting each G-vertex's sheet set among its edges above each
/// T-edge (lowest sheets first, in adjacency order).
pub fn dtm_to_gluing(t: &Tree, g: &GGraph, d: usize) -> Result<GluingDatum, String> {
    let pt = PartTable::get(d);
    let mut vcls = vec![Vec::new(); t.nv];
    for x in 0..g.nvg {
        vcls[g.vt[x]].push(x);
    }
    let mut ecls = vec![Vec::new(); t.ne];
    for e in 0..g.neg {
        ecls[g.et[e]].push(e);
    }
    let mut chi_v = vec![0u16; g.nvg];
    let mut chi_e = vec![0u16; g.neg];
    let mut nxt = 0;
    for &x in &vcls[0] {
        chi_v[x] = ((1u16 << g.vm[x]) - 1) << nxt;
        nxt += g.vm[x];
    }
    if nxt != d {
        return Err("fibre over the root does not have degree d".into());
    }
    let mut inc = vec![Vec::new(); t.nv];
    for (k, &(a, b)) in t.ends.iter().enumerate() {
        inc[a].push(k);
        inc[b].push(k);
    }
    let mut visited = vec![false; t.nv];
    visited[0] = true;
    let mut stack = vec![0];
    while let Some(x) = stack.pop() {
        for &k in &inc[x] {
            let (a, b) = t.ends[k];
            let y = if a == x { b } else { a };
            if visited[y] {
                continue;
            }
            visited[y] = true;
            for &xx in &vcls[x] {
                let mut avail = chi_v[xx];
                for &e in &g.adj[xx] {
                    if g.et[e] != k {
                        continue;
                    }
                    let mut take = 0u16;
                    for _ in 0..g.em[e] {
                        let low = avail & avail.wrapping_neg();
                        take |= low;
                        avail ^= low;
                    }
                    chi_e[e] = take;
                }
                if avail != 0 {
                    return Err("balancing violated".into());
                }
            }
            for &yy in &vcls[y] {
                chi_v[yy] = 0;
            }
            for &e in &ecls[k] {
                let yy = if g.vt[g.ex[e]] == y { g.ex[e] } else { g.ey[e] };
                chi_v[yy] |= chi_e[e];
            }
            for &yy in &vcls[y] {
                if chi_v[yy].count_ones() as usize != g.vm[yy] {
                    return Err("vertex index mismatch".into());
                }
            }
            stack.push(y);
        }
    }
    let part = |cls: &[usize], chi: &[u16]| -> Result<usize, String> {
        let mut lab = vec![usize::MAX; d];
        for (k, &x) in cls.iter().enumerate() {
            for (s, l) in lab.iter_mut().enumerate() {
                if (chi[x] >> s) & 1 == 1 {
                    *l = k;
                }
            }
        }
        if lab.contains(&usize::MAX) {
            return Err("sheet not covered".into());
        }
        Ok(pt.index_of(&lab))
    };
    let pv = (0..t.nv).map(|v| part(&vcls[v], &chi_v)).collect::<Result<Vec<_>, _>>()?;
    let pe = (0..t.ne).map(|k| part(&ecls[k], &chi_e)).collect::<Result<Vec<_>, _>>()?;
    Ok(GluingDatum { d, nv: t.nv, ne: t.ne, ends: t.ends.clone(), pv, pe })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn theta_counts() {
        // trees with one bin per side for m = 1; the number of Θs grows with m
        assert_eq!(thetas(1).len(), 1);
        for m in 1..=5 {
            let ts = thetas(m);
            assert!(!ts.is_empty());
            for th in ts.iter() {
                assert_eq!(th.mu_u.iter().sum::<usize>(), m);
                assert_eq!(th.mu_v.iter().sum::<usize>(), m);
                assert_eq!(th.edges.len(), th.nu + th.nv - 1); // a tree
                assert!(!th.auts.is_empty()); // the identity
            }
        }
    }
}
