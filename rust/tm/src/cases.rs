//! Engine B: the neighbours of a codimension-one wall case by case, from the case analysis of the papers.
//!
//! Sources: for walls with H0 trivalent, the last section of Part I (Draisma-Vargas) as reviewed in Appendix A of Part II (Vargas);
//! for walls with a 4-valent vertex, Section 5 of Part II. Names of cases as there. Nothing is searched: the case and the indices k_i give every neighbour.
//!
//! Notation. The edge t1 = {u, v} of T was contracted to w0, which has the edges of T at the positions 0..val. A base tree is the set of positions that go to u (`mask`).
//! A vertex X of G0 above w0 becomes a tree: vertices above u and v ("bins"), joined by edges above t1. A `Skel` gives its non-dangling part; the dangling part is
//! forced (dangling edges have index 1): each bin is filled up with them on both sides.
//!
//! A neighbour needs det A != 0. At walls with a 4-valent vertex that is automatic (Lemma 5.2). At trivalent walls some of the morphisms of the papers' lists may have
//! determinant 0; they are left out, and the determinant is computed from the limit matrix and the column of t1 alone, without H of the neighbour.

use crate::blowup::graph_from_lists;
use crate::gluing::{GluingDatum, Tree};
use crate::graph::GGraph;
use crate::linalg::{exact_det, row_numerators, scale_rows, Mat};

pub const CASES: [&str; 22] = [
    "w4", "w3-r1-nd3-t2-(a=k4)", "w3-r1-nd3-t2-(a>k4)", "w3-r1-nd3-t3", "w3-r1-nd2",
    "w2-r2-nd3-M-11", "w2-r2-nd3-M-1k", "w2-r2-nd3-M-kk", "w2-r2-nd3-P", "w2-r2-nd2",
    "w2-r1 (nd3,nd3)", "w2-r1 (nd3,nd2)", "w2-r1 (nd2,nd2)",
    "v4-nd4-1", "v4-nd4-2", "v3-nd4-1", "v3-nd4-2",
    "v2-nd4-t3-k2=k4", "v2-nd4-t3-k2=k3", "v2-nd4-t3-k2<k3", "v2-nd4-t2", "v2-nd4-t2 (unused)",
];

const U: usize = 0;
const V: usize = 1;

/// A non-dangling edge of G0 at a vertex above w0: the edge, its index k, its position at w0, its row (edge of H0; only at trivalent walls).
#[derive(Clone, Copy, Debug)]
struct Item {
    e: usize,
    k: usize,
    pos: usize,
    row: usize,
}

/// The non-dangling part of a blown-up vertex: bins (side, size), edges above t1 between them (index), and the bin of every item.
#[derive(Clone, Copy, Debug)]
struct Skel {
    bins: [(usize, usize); 4],
    nb: usize,
    edges: [(usize, usize, usize); 3],
    ne: usize,
    at: [usize; 4],
}

impl Skel {
    fn new() -> Skel {
        Skel { bins: [(U, 0); 4], nb: 0, edges: [(0, 0, 0); 3], ne: 0, at: [usize::MAX; 4] }
    }
    /// A bin on `side` of the given size that carries the items `items`; returns its number.
    fn bin(&mut self, side: usize, size: usize, items: &[usize]) -> usize {
        self.bins[self.nb] = (side, size);
        for &i in items {
            self.at[i] = self.nb;
        }
        self.nb += 1;
        self.nb - 1
    }
    fn edge(&mut self, a: usize, b: usize, k: usize) {
        self.edges[self.ne] = if self.bins[a].0 == U { (a, b, k) } else { (b, a, k) };
        self.ne += 1;
    }
}

/// A vertex above w0.
struct Above {
    x: usize,
    m: usize,
    r: i64,
    items: Vec<Item>,
}

/// One neighbour in the papers' lists: the base tree and the special vertices' trees; all other vertices follow Case {aux-r0}.
struct Morphism {
    mask: usize,
    special: Vec<(usize, Skel)>,
}

pub struct Neighbour {
    pub tp: Tree,
    /// G' with its 2-core
    pub gp: GGraph,
}

pub struct Star {
    /// index in `CASES`
    pub case: usize,
    pub neighbours: Vec<Neighbour>,
    /// morphisms of the list with det A = 0
    pub rank_deficient: usize,
}

macro_rules! ensure {
    ($c:expr, $($m:tt)*) => { if !$c { return Err(format!($($m)*)); } };
}

/// Case {aux-r0}: a vertex with r0 = 0 has exactly one tree over each base tree.
fn aux_r0(a: &Above, mask: usize) -> Result<Skel, String> {
    let side = |i: usize| if (mask >> a.items[i].pos) & 1 == 1 { U } else { V };
    let mut s = Skel::new();
    match a.items.len() {
        0 => {
            ensure!(a.m == 1, "aux-r0: dangling vertex of index {}", a.m);
            s.bin(U, 1, &[]);
        }
        2 => {
            ensure!(a.items[0].k == a.m && a.items[1].k == a.m, "aux-r0-nd2: indices differ from |A| = {}", a.m);
            if side(0) == side(1) {
                s.bin(side(0), a.m, &[0, 1]);
            } else {
                let p = s.bin(side(0), a.m, &[0]);
                let q = s.bin(side(1), a.m, &[1]);
                s.edge(p, q, a.m);
            }
        }
        3 => {
            // two of the three edges on one side, the third alone on the other
            let c = (0..3).find(|&c| side((c + 1) % 3) == side((c + 2) % 3) && side(c) != side((c + 1) % 3));
            let c = c.ok_or("aux-r0-nd3: three edges on one side")?;
            let p = s.bin(side((c + 1) % 3), a.m, &[(c + 1) % 3, (c + 2) % 3]);
            let q = s.bin(side(c), a.items[c].k, &[c]);
            s.edge(p, q, a.items[c].k);
        }
        n => return Err(format!("aux-r0: {n} non-dangling edges")),
    }
    Ok(s)
}

/// The case of a wall and its list of morphisms.
fn list(val: usize, above: &[Above]) -> Result<(usize, Vec<Morphism>), String> {
    let one = |mask: usize, i: usize, s: Skel| Morphism { mask, special: vec![(i, s)] };
    let mut out = Vec::new();
    if let Some(i) = above.iter().position(|a| a.items.len() == 4) {
        let a = &above[i];
        let m = a.m;
        ensure!(a.r == 4 - val as i64, "Lemma 5.1: r0(A) = {} at valency {val}", a.r);
        ensure!(above.iter().enumerate().all(|(j, b)| j == i || b.r == 0), "Lemma 5.1: another vertex with r0 != 0");
        let k = |j: usize| a.items[j].k;
        match val {
            4 => {
                // {v4-nd4}: the four edges lie above distinct edges of T0; k2 = min, k5 = max
                let mut at = [usize::MAX; 4];
                for (j, it) in a.items.iter().enumerate() {
                    at[it.pos] = j;
                }
                ensure!(!at.contains(&usize::MAX), "v4-nd4: two edges above one edge of T0");
                let (k2, k5) = ((0..4).map(k).min().unwrap(), (0..4).map(k).max().unwrap());
                let case = if k5 + k2 <= m + 1 { 13 } else { 14 };
                for q in 1..4 {
                    let mask = 1 | 1 << q;
                    let (us, vs): (Vec<usize>, Vec<usize>) = (0..4).partition(|p| mask >> p & 1 == 1);
                    let (us, vs) = ([at[us[0]], at[us[1]]], [at[vs[0]], at[vs[1]]]);
                    let (su, sv) = (k(us[0]) + k(us[1]), k(vs[0]) + k(vs[1]));
                    // A_- carries the pair with the smaller sum
                    let (minus, plus, sm, side) = if su <= sv { (us, vs, su, U) } else { (vs, us, sv, V) };
                    for kk in 0..=(k2 - 1).min(m - k5) {
                        let mut s = Skel::new();
                        let p = s.bin(side, sm - 1 - kk, &minus);
                        let q = s.bin(1 - side, m - kk, &plus);
                        s.edge(p, q, sm - 1 - 2 * kk);
                        out.push(one(mask, i, s));
                    }
                }
                return Ok((case, out));
            }
            3 => {
                // {v3-nd4}: e2, e5 above the same edge (k2 <= k5), e3 and e4 above the two others (k3 <= k4)
                let (x, y) = pairs(4).find(|&(x, y)| a.items[x].pos == a.items[y].pos).ok_or("v3-nd4: no two edges above one edge of T0")?;
                let (e2, e5) = if k(x) <= k(y) { (x, y) } else { (y, x) };
                let rest: Vec<usize> = (0..4).filter(|&j| j != x && j != y).collect();
                let (e3, e4) = if k(rest[0]) <= k(rest[1]) { (rest[0], rest[1]) } else { (rest[1], rest[0]) };
                ensure!(a.items[e3].pos != a.items[e4].pos && a.items[e3].pos != a.items[e2].pos && a.items[e4].pos != a.items[e2].pos, "v3-nd4: positions");
                // base tree T2: type III
                let mut s = Skel::new();
                let p = s.bin(U, k(e2) + k(e5), &[e2, e5]);
                let q = s.bin(V, m, &[e3, e4]);
                s.edge(p, q, k(e2) + k(e5));
                out.push(one(1 << a.items[e2].pos, i, s));
                // the pairs (alpha, delta): (4,2) is type II, always; type I is (3,2) or (4,5)
                let first = k(e4) + k(e2) <= m;
                for (al, be, ga, de) in [(e4, e3, e5, e2), if first { (e3, e4, e5, e2) } else { (e4, e3, e2, e5) }] {
                    let mut s = Skel::new();
                    let p = s.bin(U, k(al), &[al]);
                    let q = s.bin(V, m - k(de), &[be, ga]);
                    let q2 = s.bin(V, k(de), &[de]);
                    ensure!(k(al) > k(de), "v3-nd4: k_alpha <= k_delta");
                    s.edge(p, q, k(al) - k(de));
                    s.edge(p, q2, k(de));
                    out.push(one(1 << a.items[al].pos, i, s));
                }
                return Ok((if first { 15 } else { 16 }, out));
            }
            2 => {
                let n0 = a.items.iter().filter(|it| it.pos == 0).count();
                let sd = |j: usize| if a.items[j].pos == 0 { U } else { V }; // Base II puts position 0 on u
                if n0 == 2 {
                    // {v2-nd4-t3}: k2 is the minimum; e2, e5 on its side, e3, e4 on the other (k3 <= k4)
                    let e2 = (0..4).min_by_key(|&j| k(j)).unwrap();
                    let e5 = (0..4).find(|&j| j != e2 && a.items[j].pos == a.items[e2].pos).unwrap();
                    let o: Vec<usize> = (0..4).filter(|&j| a.items[j].pos != a.items[e2].pos).collect();
                    let (e3, e4) = if k(o[0]) <= k(o[1]) { (o[0], o[1]) } else { (o[1], o[0]) };
                    ensure!(k(e3) + k(e4) == m && k(e2) + k(e5) == m, "v2-nd4-t3: sums differ from |A|");
                    let case = if k(e2) == k(e4) { 17 } else if k(e2) == k(e3) { 18 } else { 19 };
                    // Base I: [e3, e2; e4, e5] and [e3, e5; e4, e2]
                    for (a1, a2, b1, b2) in [(e3, e2, e4, e5), (e3, e5, e4, e2)] {
                        if k(a1) == k(a2) && k(b1) == k(b2) {
                            let mut s = Skel::new();
                            let p = s.bin(U, 2, &[]);
                            let q = s.bin(V, k(a1), &[a1, a2]);
                            let q2 = s.bin(V, k(b1), &[b1, b2]);
                            s.edge(p, q, 1);
                            s.edge(p, q2, 1);
                            out.push(one(0, i, s));
                        }
                    }
                    // Base II: e3 or e4 splits, if larger than k2
                    for (x, y) in [(e3, e4), (e4, e3)] {
                        if k(x) > k(e2) {
                            let mut s = Skel::new();
                            let bx = s.bin(sd(x), k(x), &[x]);
                            let by = s.bin(sd(x), k(y), &[y]);
                            let b2 = s.bin(sd(e2), k(e2), &[e2]);
                            let b5 = s.bin(sd(e2), k(e5), &[e5]);
                            s.edge(bx, b2, k(e2));
                            s.edge(bx, b5, k(x) - k(e2));
                            s.edge(by, b5, k(y));
                            out.push(one(1, i, s));
                        }
                    }
                    // Base II: two classes merge
                    let mut s = Skel::new();
                    let p = s.bin(sd(e3), m, &[e3, e4]);
                    let q = s.bin(sd(e2), m, &[e2, e5]);
                    s.edge(p, q, m);
                    out.push(one(1, i, s));
                    return Ok((case, out));
                }
                // {v2-nd4-t2}: three edges above one edge of T0, the fourth alone
                ensure!(n0 == 1 || n0 == 3, "v2-nd4: all edges above one edge of T0");
                let e5 = (0..4).find(|&j| (a.items[j].pos == 0) == (n0 == 1)).unwrap();
                let t: Vec<usize> = (0..4).filter(|&j| j != e5).collect();
                ensure!(k(e5) == m && k(t[0]) + k(t[1]) + k(t[2]) == m, "v2-nd4-t2: sums differ from |A|");
                for z in 0..3 {
                    let (x, y, z) = (t[(z + 1) % 3], t[(z + 2) % 3], t[z]);
                    let mut s = Skel::new();
                    let p = s.bin(sd(x), k(x) + k(y), &[x, y]);
                    let p2 = s.bin(sd(x), k(z), &[z]);
                    let q = s.bin(sd(e5), m, &[e5]);
                    s.edge(p, q, k(x) + k(y));
                    s.edge(p2, q, k(z));
                    out.push(one(1, i, s));
                }
                return Ok((20, out));
            }
            _ => return Err(format!("4-valent vertex at a w0 of valency {val}")),
        }
    }
    // trivalent walls
    let sp: Vec<usize> = (0..above.len()).filter(|&j| above[j].r != 0).collect();
    ensure!(sp.iter().map(|&j| above[j].r).sum::<i64>() == 4 - val as i64, "change-minimality of w0");
    match val {
        4 => {
            for q in 1..4 {
                out.push(Morphism { mask: 1 | 1 << q, special: vec![] });
            }
            Ok((0, out))
        }
        3 => {
            let i = sp[0];
            let a = &above[i];
            let m = a.m;
            let k = |j: usize| a.items[j].k;
            let bit = |j: usize| 1usize << a.items[j].pos;
            if a.items.len() == 2 {
                // {w3-r1-nd2}: indices k and k + 1 = |A|
                let (e, f) = if k(0) <= k(1) { (0, 1) } else { (1, 0) };
                ensure!(k(e) + 1 == m && k(f) == m && a.items[e].pos != a.items[f].pos, "w3-r1-nd2: indices");
                for (x, y, kk) in [(e, f, m), (f, e, k(e))] {
                    let mut s = Skel::new();
                    let p = s.bin(U, m, &[x]);
                    let q = s.bin(V, kk, &[y]);
                    s.edge(p, q, kk);
                    out.push(one(bit(x), i, s));
                }
                return Ok((4, out));
            }
            ensure!(a.items.len() == 3 && k(0) + k(1) + k(2) == 2 * m, "w3-r1-nd3: indices");
            if let Some((x, y)) = pairs(3).find(|&(x, y)| a.items[x].pos == a.items[y].pos) {
                // {w3-r1-nd3-t3}
                let z = 3 - x - y;
                ensure!(k(z) == m && k(x) + k(y) == m, "w3-r1-nd3-t3: indices");
                let mut s = Skel::new();
                let p = s.bin(U, m, &[x, y]);
                let q = s.bin(V, m, &[z]);
                s.edge(p, q, m);
                out.push(one(bit(x), i, s));
                let mut s = Skel::new();
                let p = s.bin(U, m, &[z]);
                for w in [x, y] {
                    let q = s.bin(V, k(w), &[w]);
                    s.edge(p, q, k(w));
                }
                out.push(one(bit(z), i, s));
                return Ok((3, out));
            }
            let e4 = (0..3).max_by_key(|&j| k(j)).unwrap();
            let others = |j: usize| [(j + 1) % 3, (j + 2) % 3];
            // u at t_j, the edge above t1 has index k_j + 1 (merge) or k_j - 1 (split)
            let merge = |j: usize| {
                let mut s = Skel::new();
                let p = s.bin(U, k(j) + 1, &[j]);
                let q = s.bin(V, m, &others(j));
                s.edge(p, q, k(j) + 1);
                one(bit(j), i, s)
            };
            let split = |j: usize| {
                let mut s = Skel::new();
                let p = s.bin(U, k(j), &[j]);
                let q = s.bin(V, m - 1, &others(j));
                s.edge(p, q, k(j) - 1);
                one(bit(j), i, s)
            };
            if k(e4) == m {
                // {w3-r1-nd3-t2-(a=k4)}: four morphisms
                let mut s = Skel::new();
                let p = s.bin(U, m, &[e4]);
                for w in others(e4) {
                    let q = s.bin(V, k(w), &[w]);
                    s.edge(p, q, k(w));
                }
                out.push(one(bit(e4), i, s));
                out.push(split(e4));
                for w in others(e4) {
                    out.push(merge(w));
                }
                Ok((1, out))
            } else {
                // {w3-r1-nd3-t2-(a>k4)}: two for each of the three edges
                for j in 0..3 {
                    out.push(split(j));
                    out.push(merge(j));
                }
                Ok((2, out))
            }
        }
        2 => {
            let sd = |it: &Item| if it.pos == 0 { U } else { V };
            if sp.len() == 2 {
                // {w2-r1}: the vertex with r = 1 lies above u for one special vertex and above v for the other
                let tree = |a: &Above, over: usize| -> Result<Skel, String> {
                    let k = |j: usize| a.items[j].k;
                    let mut s = Skel::new();
                    if a.items.len() == 2 {
                        // {w2-r1-nd2}: e2 of index |A| - 1 and e3 of index |A|
                        let (x, y) = if k(0) < k(1) { (0, 1) } else { (1, 0) };
                        ensure!(k(x) + 1 == a.m && k(y) == a.m && a.items[x].pos != a.items[y].pos, "w2-r1-nd2: indices");
                        let kk = if sd(&a.items[x]) == over { a.m } else { a.m - 1 };
                        let p = s.bin(sd(&a.items[x]), kk, &[x]);
                        let q = s.bin(sd(&a.items[y]), a.m, &[y]);
                        s.edge(p, q, kk);
                    } else {
                        // {w2-r1-nd3}: e1, e2 above one edge, e3 above the other, k1 + k2 = |A| = k3
                        ensure!(a.items.len() == 3, "w2-r1: {} non-dangling edges", a.items.len());
                        let (x, y) = pairs(3).find(|&(x, y)| a.items[x].pos == a.items[y].pos).unwrap();
                        let z = 3 - x - y;
                        ensure!(k(z) == a.m && k(x) + k(y) == a.m && a.items[z].pos != a.items[x].pos, "w2-r1-nd3: indices");
                        let q = s.bin(sd(&a.items[z]), a.m, &[z]);
                        if sd(&a.items[x]) == over {
                            let p = s.bin(over, a.m, &[x, y]);
                            s.edge(p, q, a.m);
                        } else {
                            for w in [x, y] {
                                let p = s.bin(sd(&a.items[w]), k(w), &[w]);
                                s.edge(p, q, k(w));
                            }
                        }
                    }
                    Ok(s)
                };
                let (a, b) = (&above[sp[0]], &above[sp[1]]);
                ensure!(a.r == 1 && b.r == 1, "w2-r1: r0 = {}, {}", a.r, b.r);
                for (x, y) in [(U, V), (V, U)] {
                    out.push(Morphism { mask: 1, special: vec![(sp[0], tree(a, x)?), (sp[1], tree(b, y)?)] });
                }
                let nd3 = (a.items.len() == 3) as usize + (b.items.len() == 3) as usize;
                return Ok((12 - nd3, out));
            }
            ensure!(sp.len() == 1, "w2: {} special vertices", sp.len());
            let i = sp[0];
            let a = &above[i];
            let m = a.m;
            let k = |j: usize| a.items[j].k;
            if a.items.len() == 2 {
                return Ok((9, out)); // {w2-r2-nd2}: no full-rank morphism
            }
            ensure!(a.items.len() == 3, "w2-r2: {} non-dangling edges", a.items.len());
            let (e1, e2) = pairs(3).find(|&(x, y)| a.items[x].pos == a.items[y].pos).unwrap();
            let e3 = 3 - e1 - e2;
            let (p, q) = (sd(&a.items[e1]), sd(&a.items[e3]));
            ensure!(p != q, "w2-r2-nd3: three edges above one edge of T0");
            // Base II, e_x becomes an edge of index kx' above t1 (size of its bin: the larger of the two), e_y goes straight on
            let change = |x: usize, y: usize, kx: usize, big: usize| {
                let mut s = Skel::new();
                let bx = s.bin(p, k(x).max(kx), &[x]);
                let by = s.bin(p, k(y), &[y]);
                let b3 = s.bin(q, big, &[e3]);
                s.edge(bx, b3, kx);
                s.edge(by, b3, k(y));
                one(1, i, s)
            };
            let merge = || {
                let mut s = Skel::new();
                let b = s.bin(p, k(e1) + k(e2), &[e1, e2]);
                let b3 = s.bin(q, m, &[e3]);
                s.edge(b, b3, k(e1) + k(e2));
                one(1, i, s)
            };
            if k(e3) == m {
                // {w2-r2-nd3-P}: k3 = k1 + k2 + 1
                ensure!(k(e1) + k(e2) + 1 == m, "w2-r2-nd3-P: indices");
                out.push(change(e1, e2, k(e1) + 1, m));
                out.push(change(e2, e1, k(e2) + 1, m));
                out.push(merge());
                return Ok((8, out));
            }
            // {w2-r2-nd3-M}: k3 = k1 + k2 - 1 = |A| - 1
            ensure!(k(e1) + k(e2) == m && k(e3) + 1 == m, "w2-r2-nd3-M: indices");
            for (x, y) in [(e1, e2), (e2, e1)] {
                if k(x) == 1 {
                    // Base I: the edge of H through e_x turns back at the leaf u
                    let mut s = Skel::new();
                    let b = s.bin(U, 2, &[]);
                    let bx = s.bin(V, 1, &[x]);
                    let by = s.bin(V, m - 1, &[y, e3]);
                    s.edge(b, bx, 1);
                    s.edge(b, by, 1);
                    out.push(one(0, i, s));
                } else {
                    out.push(change(x, y, k(x) - 1, m - 1));
                }
            }
            out.push(merge());
            Ok((5 + (k(e1) > 1) as usize + (k(e2) > 1) as usize, out))
        }
        _ => Err(format!("w0 of valency {val}")),
    }
}

fn pairs(n: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..n).flat_map(move |x| (x + 1..n).map(move |y| (x, y)))
}

/// The star of the wall M0 with special vertex w0 = `iw`; `g0` is its graph with the 2-core computed (H is computed here where it is needed).
pub fn star(g: usize, l: i64, m0: &GluingDatum, iw: usize, g0: &mut GGraph) -> Result<Star, String> {
    let mut pos_of = [usize::MAX; 64];
    let mut inc = [0usize; 4];
    let mut val = 0;
    for (t, &(a, b)) in m0.ends.iter().enumerate() {
        if a == iw || b == iw {
            ensure!(val < 4, "w0 of valency > 4");
            pos_of[t] = val;
            inc[val] = t;
            val += 1;
        }
    }
    let four = (0..g0.nvg).any(|x| g0.vt[x] == iw && g0.alive_v[x] && g0.cd[x] == 4);
    // the limit matrix and the edges of H0 are needed for the determinants only
    let mut row = Vec::new();
    let mut rows = None;
    if !four {
        g0.compute_h();
        ensure!(g0.is_trivalent_h(g), "H0 is neither trivalent nor has a 4-valent vertex above w0");
        rows = Some(row_numerators(g0, m0.ne, l));
        row = vec![usize::MAX; g0.neg];
        for (i, h) in g0.hedges.iter().enumerate() {
            for &e in &h.path {
                row[e] = i;
            }
        }
    }
    let g0 = &*g0;
    let mut above = Vec::new();
    for x in (0..g0.nvg).filter(|&x| g0.vt[x] == iw) {
        let mut a = Above { x, m: g0.vm[x], r: 2 * (g0.vm[x] as i64 - 1), items: Vec::new() };
        for &e in &g0.adj[x] {
            a.r -= g0.em[e] as i64 - 1;
            if g0.alive_e[e] {
                a.items.push(Item { e, k: g0.em[e], pos: pos_of[g0.et[e]], row: if four { 0 } else { row[e] } });
            }
        }
        above.push(a);
    }
    let (case, morphisms) = list(val, &above)?;
    let mut st = Star { case, neighbours: Vec::with_capacity(morphisms.len()), rank_deficient: 0 };
    for q in &morphisms {
        let (tp, mut gp, col) = build(m0, iw, g0, &inc[..val], &above, q, l, !four, 3 * g - 3).map_err(|x| format!("{}: {x}", CASES[case]))?;
        if let Some(r0) = &rows {
            let n = r0.rows;
            let mut a = Mat::zeros(n, n);
            for i in 0..n {
                a.set(i, 0, col[i]);
                for j in 0..n - 1 {
                    a.set(i, j + 1, r0.get(i, j));
                }
            }
            if exact_det(&scale_rows(&a, l).0) == 0 {
                st.rank_deficient += 1;
                continue;
            }
        }
        gp.compute_core();
        st.neighbours.push(Neighbour { tp, gp });
    }
    Ok(st)
}

/// T', G' and (at trivalent walls) L times the column of t1 for one morphism of the list.
#[allow(clippy::too_many_arguments)]
fn build(m0: &GluingDatum, iw: usize, g0: &GGraph, inc: &[usize], above: &[Above], q: &Morphism, l: i64, want_col: bool, nrows: usize)
    -> Result<(Tree, GGraph, Vec<i64>), String> {
    let vnew = m0.nv;
    let t1 = m0.ne;
    let mut ends = Vec::with_capacity(m0.ne + 1);
    ends.extend_from_slice(&m0.ends);
    for (p, &t) in inc.iter().enumerate() {
        if q.mask >> p & 1 == 0 {
            let (a, b) = ends[t];
            ends[t] = (if a == iw { vnew } else { a }, if b == iw { vnew } else { b });
        }
    }
    ends.push((iw, vnew));
    let grow = |v: &Vec<usize>| {
        let mut w = Vec::with_capacity(v.len() + 8);
        w.extend_from_slice(v);
        w
    };
    let (mut vt, mut vm) = (grow(&g0.vt), grow(&g0.vm));
    let (mut ex, mut ey, mut et, mut em) = (grow(&g0.ex), grow(&g0.ey), grow(&g0.et), grow(&g0.em));
    let mut col = if want_col { vec![0i64; nrows] } else { Vec::new() };
    for (i, a) in above.iter().enumerate() {
        let s = match q.special.iter().find(|x| x.0 == i) {
            Some(x) => x.1,
            None => aux_r0(a, q.mask)?,
        };
        // bins of the skeleton, then the dangling bins; the first one keeps the number of the old vertex
        let mut bins: Vec<(usize, usize)> = s.bins[..s.nb].to_vec();
        let mut edges: Vec<(usize, usize, usize)> = s.edges[..s.ne].to_vec();
        for b in 0..s.nb {
            let used: usize = s.edges[..s.ne].iter().filter(|e| e.0 == b || e.1 == b).map(|e| e.2).sum();
            ensure!(used <= s.bins[b].1, "bin too small above t1");
            for _ in used..s.bins[b].1 {
                bins.push((1 - s.bins[b].0, 1));
                let n = bins.len() - 1;
                edges.push(if s.bins[b].0 == U { (b, n, 1) } else { (n, b, 1) });
            }
        }
        for side in [U, V] {
            ensure!(bins.iter().filter(|b| b.0 == side).map(|b| b.1).sum::<usize>() == a.m, "sizes above one end of t1 do not add up to |A|");
        }
        let ids: Vec<usize> = (0..bins.len()).map(|n| if n == 0 { a.x } else { vt.len() + n - 1 }).collect();
        for (n, &(side, size)) in bins.iter().enumerate() {
            let t = if side == U { iw } else { vnew };
            if n == 0 {
                vt[a.x] = t;
                vm[a.x] = size;
            } else {
                vt.push(t);
                vm.push(size);
            }
        }
        let mut attach = |e: usize, b: usize| if ex[e] == a.x && g0.ex[e] == a.x { ex[e] = ids[b] } else { ey[e] = ids[b] };
        for (j, it) in a.items.iter().enumerate() {
            ensure!(bins[s.at[j]].0 == if q.mask >> it.pos & 1 == 1 { U } else { V }, "edge on the wrong side");
            attach(it.e, s.at[j]);
        }
        // dangling edges of index 1 fill every bin above every edge of T on its side
        for (p, &t) in inc.iter().enumerate() {
            let side = if q.mask >> p & 1 == 1 { U } else { V };
            let mut free = g0.adj[a.x].iter().copied().filter(|&e| g0.et[e] == t && !g0.alive_e[e]);
            for (b, &(sb, size)) in bins.iter().enumerate() {
                if sb != side {
                    continue;
                }
                let used: usize = a.items.iter().enumerate().filter(|(j, it)| it.pos == p && s.at[*j] == b).map(|(_, it)| it.k).sum();
                ensure!(used <= size, "bin smaller than its edges");
                for _ in used..size {
                    let e = free.next().ok_or("not enough dangling edges")?;
                    ensure!(g0.em[e] == 1, "dangling edge of index {}", g0.em[e]);
                    attach(e, b);
                }
            }
            ensure!(free.next().is_none(), "dangling edges left over");
        }
        for &(x, y, k) in &edges {
            ex.push(ids[x]);
            ey.push(ids[y]);
            et.push(t1);
            em.push(k);
        }
        if want_col && s.ne > 0 {
            // the edge of H0 of each edge above t1: through a bin with two non-dangling edges
            let mut r = [usize::MAX; 3];
            for _ in 0..s.ne {
                for x in 0..s.ne {
                    for b in [s.edges[x].0, s.edges[x].1] {
                        let it: Vec<usize> = (0..a.items.len()).filter(|&j| s.at[j] == b).collect();
                        let ed: Vec<usize> = (0..s.ne).filter(|&y| y != x && (s.edges[y].0 == b || s.edges[y].1 == b)).collect();
                        if r[x] == usize::MAX && it.len() + ed.len() == 1 {
                            r[x] = if it.len() == 1 { a.items[it[0]].row } else { r[ed[0]] };
                        }
                    }
                }
            }
            for x in 0..s.ne {
                ensure!(r[x] != usize::MAX, "edge above t1 without an edge of H0");
                col[r[x]] += l / s.edges[x].2 as i64;
            }
        }
    }
    Ok((Tree { nv: m0.nv + 1, ne: m0.ne + 1, ends }, graph_from_lists(vt, vm, ex, ey, et, em), col))
}
