//! A gluing datum with a canonical numbering of the tree and of the sheets, for the published lists.
//!
//! The lists of the census store each morphism with the numbering it happened to be found with. Here the same morphism always gets the same datum:
//! * **Tree.** T is rooted at its centre; if it has two, at the one that gives the smaller code. Children are ordered by the shape of their subtrees, then by the sizes of the
//!   classes above them, then by the canonical labelling of the morphism (Traces, as for digest v2). Vertices are numbered in preorder, so T is given by the parents of
//!   the vertices 1, 2, ...; edge i joins vertex i + 1 to its parent. Trees of the same shape get the same parent list.
//! * **Sheets.** The classes above the root are taken by size (largest first), non-dangling ones first, then by the canonical labelling (dangling ones by the core vertex they
//!   hang on); they get the sheets 0, 1, ... in this order. Going outwards, the classes above each edge take the lowest free sheets of their vertex, in the same order (`dtm_to_gluing`).
//! Whatever is left open by these rules is an automorphism of the morphism and does not change the datum.

use crate::blowup::{dtm_to_gluing, graph_from_lists};
use crate::canon::{Canonizer, Digest};
use crate::fd::digest_and_aut;
use crate::gluing::{GluingDatum, Tree};
use crate::graph::GGraph;
use std::cmp::Ordering;
use std::collections::BTreeSet;

pub struct Canonical {
    /// ends[i] = (parent of vertex i + 1, i + 1)
    pub datum: GluingDatum,
    pub digest: Digest,
    /// |Aut_E(phi)|
    pub aut_e: usize,
    /// the graph of the datum that was given
    pub graph: GGraph,
}

/// Vertices with the smallest eccentricity (one or two).
fn centres(nv: usize, adj: &[Vec<usize>]) -> Vec<usize> {
    let mut deg: Vec<usize> = adj.iter().map(|a| a.len()).collect();
    let mut layer: Vec<usize> = (0..nv).filter(|&v| deg[v] <= 1).collect();
    let mut left = nv;
    while left > 2 {
        left -= layer.len();
        let mut next = Vec::new();
        for &v in &layer {
            deg[v] = 0;
            for &w in &adj[v] {
                if deg[w] > 0 {
                    deg[w] -= 1;
                    if deg[w] == 1 {
                        next.push(w);
                    }
                }
            }
        }
        layer = next;
    }
    layer
}

struct Rooted<'a> {
    adj: &'a [Vec<usize>],
    /// what lies above a vertex and the edge to its parent, as far as sizes go
    above: &'a dyn Fn(usize, usize) -> Vec<u8>,
    pos: &'a [usize],
}

/// Preorder of the subtree at v (children in canonical order), its shape and the sizes above it.
struct Sub {
    order: Vec<(usize, usize)>,
    shape: Vec<u8>,
    sizes: Vec<u8>,
    pos: usize,
}

impl Rooted<'_> {
    fn sub(&self, v: usize, parent: usize) -> Sub {
        let mut ch: Vec<Sub> = self.adj[v].iter().filter(|&&w| w != parent).map(|&w| self.sub(w, v)).collect();
        // larger subtrees first, so that the parent lists of different trees begin alike
        ch.sort_by(|a, b| Self::cmp(a, b).then(a.pos.cmp(&b.pos)));
        let mut s = Sub { order: vec![(v, parent)], shape: vec![ch.len() as u8], sizes: (self.above)(v, parent), pos: self.pos[v] };
        for c in ch {
            s.order.extend(c.order);
            s.shape.extend(c.shape);
            s.sizes.extend(c.sizes);
        }
        s
    }
    fn cmp(a: &Sub, b: &Sub) -> Ordering {
        b.shape.len().cmp(&a.shape.len()).then_with(|| b.shape.cmp(&a.shape)).then_with(|| b.sizes.cmp(&a.sizes))
    }
}

/// The preorder numbering of a tree from its centre: (vertex, parent) in order.
fn numbering(nv: usize, ends: &[(usize, usize)], above: &dyn Fn(usize, usize) -> Vec<u8>, pos: &[usize]) -> Vec<(usize, usize)> {
    let mut adj = vec![Vec::new(); nv];
    for &(a, b) in ends {
        adj[a].push(b);
        adj[b].push(a);
    }
    let r = Rooted { adj: &adj, above, pos };
    let mut best: Option<Sub> = None;
    for c in centres(nv, &adj) {
        let s = r.sub(c, usize::MAX);
        if best.as_ref().is_none_or(|b| b.shape.cmp(&s.shape).then_with(|| b.sizes.cmp(&s.sizes)).then(s.pos.cmp(&b.pos)) == Ordering::Less) {
            best = Some(s);
        }
    }
    best.unwrap().order
}

pub fn canonical_datum(cz: &mut Canonizer, m: &GluingDatum) -> Result<Canonical, String> {
    let g = GGraph::analyze(m);
    let (digest, aut_e) = digest_and_aut(cz, m, &g, 2);
    // canonical numbers of the nodes of X(phi): T-vertices, core vertices of G, core edges of G
    let mut pos = vec![0usize; cz.lab().len()];
    for (k, &v) in cz.lab().iter().enumerate() {
        pos[v as usize] = k;
    }
    let mut vpos = vec![usize::MAX; g.nvg];
    let mut epos = vec![usize::MAX; g.neg];
    let mut n = m.nv;
    for x in (0..g.nvg).filter(|&x| g.alive_v[x]) {
        vpos[x] = pos[n];
        n += 1;
    }
    for e in (0..g.neg).filter(|&e| g.alive_e[e]) {
        epos[e] = pos[n];
        n += 1;
    }
    // a dangling class takes the number of the core vertex that its dangling tree hangs on, after all core classes; dangling classes above the same place with the same
    // core vertex are exchanged by automorphisms (dangling edges have index 1, dangling trees are copies of the branch of T)
    let far = pos.len();
    let mut stack: Vec<usize> = (0..g.nvg).filter(|&x| g.alive_v[x]).collect();
    while let Some(x) = stack.pop() {
        for &e in &g.adj[x] {
            if g.alive_e[e] || epos[e] != usize::MAX {
                continue;
            }
            let k = if g.alive_v[x] { far + vpos[x] } else { vpos[x] };
            epos[e] = k;
            let y = g.other_end(e, x);
            vpos[y] = k;
            stack.push(y);
        }
    }
    let mut over_v = vec![Vec::new(); m.nv];
    for x in 0..g.nvg {
        over_v[g.vt[x]].push((g.vm[x] as u8) << 1 | g.alive_v[x] as u8);
    }
    let mut over_e = vec![Vec::new(); m.ne];
    for e in 0..g.neg {
        over_e[g.et[e]].push((g.em[e] as u8) << 1 | g.alive_e[e] as u8);
    }
    for l in over_v.iter_mut().chain(over_e.iter_mut()) {
        l.sort_unstable_by(|a, b| b.cmp(a));
        l.push(0);
    }
    let edge = |a: usize, b: usize| m.ends.iter().position(|&(x, y)| (x, y) == (a, b) || (y, x) == (a, b)).unwrap();
    let above = |v: usize, p: usize| {
        let mut s = if p == usize::MAX { Vec::new() } else { over_e[edge(v, p)].clone() };
        s.extend_from_slice(&over_v[v]);
        s
    };
    let order = numbering(m.nv, &m.ends, &above, &pos);
    let mut num = vec![0usize; m.nv];
    for (i, &(v, _)) in order.iter().enumerate() {
        num[v] = i;
    }
    let mut enew = vec![0usize; m.ne];
    let mut ends = Vec::with_capacity(m.ne);
    for (i, &(v, p)) in order.iter().enumerate().skip(1) {
        enew[edge(v, p)] = i - 1;
        ends.push((num[p], i));
    }
    // G with its classes in canonical order above the renumbered tree
    let mut vs: Vec<usize> = (0..g.nvg).collect();
    vs.sort_by_key(|&x| (num[g.vt[x]], usize::MAX - g.vm[x], vpos[x]));
    let mut vnew = vec![0usize; g.nvg];
    for (i, &x) in vs.iter().enumerate() {
        vnew[x] = i;
    }
    let mut es: Vec<usize> = (0..g.neg).collect();
    es.sort_by_key(|&e| (enew[g.et[e]], usize::MAX - g.em[e], epos[e]));
    let parent_first = |e: usize| {
        let (a, b) = (g.ex[e], g.ey[e]);
        if num[g.vt[a]] < num[g.vt[b]] { (vnew[a], vnew[b]) } else { (vnew[b], vnew[a]) }
    };
    let g2 = graph_from_lists(vs.iter().map(|&x| num[g.vt[x]]).collect(), vs.iter().map(|&x| g.vm[x]).collect(), es.iter().map(|&e| parent_first(e).0).collect(),
        es.iter().map(|&e| parent_first(e).1).collect(), es.iter().map(|&e| enew[g.et[e]]).collect(), es.iter().map(|&e| g.em[e]).collect());
    let datum = dtm_to_gluing(&Tree { nv: m.nv, ne: m.ne, ends }, &g2, m.d)?;
    Ok(Canonical { datum, digest, aut_e, graph: g })
}

/// The parent lists of all trees with n vertices of degree at most 3, in the numbering above, in lexicographic order.
pub fn trees(n: usize) -> Vec<Vec<u8>> {
    let mut level: BTreeSet<Vec<u8>> = BTreeSet::from([vec![]]);
    for k in 1..n {
        let mut next = BTreeSet::new();
        for t in &level {
            let mut deg = vec![0; k];
            for (i, &p) in t.iter().enumerate() {
                deg[i + 1] += 1;
                deg[p as usize] += 1;
            }
            for v in (0..k).filter(|&v| deg[v] < 3) {
                let mut ends: Vec<(usize, usize)> = t.iter().enumerate().map(|(i, &p)| (p as usize, i + 1)).collect();
                ends.push((v, k));
                let pos: Vec<usize> = (0..=k).collect();
                let order = numbering(k + 1, &ends, &|_, _| Vec::new(), &pos);
                let mut num = vec![0u8; k + 1];
                for (i, &(x, _)) in order.iter().enumerate() {
                    num[x] = i as u8;
                }
                next.insert(order.iter().skip(1).map(|&(_, p)| num[p]).collect());
            }
        }
        level = next;
    }
    level.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn number_of_trees() {
        // trees with n vertices of degree at most 3 (OEIS A000672): n = 1, 2, ...
        let want = [1, 1, 1, 2, 2, 4, 6, 11, 18, 37, 66, 135, 265, 552];
        for (i, &w) in want.iter().enumerate() {
            assert_eq!(trees(i + 1).len(), w, "n = {}", i + 1);
        }
    }
}
