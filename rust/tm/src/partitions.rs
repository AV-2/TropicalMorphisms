//! Set partitions of the sheets 0..d (port of `src/partitions.jl`).
//!
//! A partition is referred to by its index `p` in `0..B_d`: its rank in the lexicographic order of
//! restricted growth strings (Julia's index minus one, which is also the value stored in a datum).
//! Block `b` (0-based) is the b-th block in order of first appearance, so block 0 contains sheet 0.
//! Sheet `s` is bit `s` of a block mask.
//!
//! For d ≤ 8 the restricted growth strings, masks and sizes are tabulated; refinement, join and meet
//! are tabulated on first use. For d ≥ 9 everything is computed by unranking.

use std::sync::OnceLock;

/// The set partitions of `0..d`.
pub struct PartTable {
    pub d: usize,
    /// Bell number B_d
    pub n: usize,
    tables: bool,
    rgs: Vec<Vec<u8>>,    // rgs[p][s] = block of sheet s (0-based), tables only
    masks: Vec<Vec<u16>>, // masks[p][b] = sheets of block b, tables only
    sizes: Vec<Vec<u8>>,  // sizes[p][b] = |block b|, tables only
    /// cnt[i][m]: completions of positions i..d (1-based) of an RGS whose first i-1 entries have max m
    cnt: Vec<Vec<u64>>,
    /// {0}|{1}|...|{d-1}
    pub discrete: usize,
    /// {0..d-1}
    pub single: usize,
    ops: OnceLock<Ops>,
}

struct Ops {
    refines: Vec<bool>, // [i * n + j]: i finer than or equal to j
    join: Vec<u16>,
    meet: Vec<u16>,
}

/// One partition, unpacked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Partition {
    pub rgs: Vec<u8>,
    pub masks: Vec<u16>,
    pub sizes: Vec<u8>,
}

fn masks_of(r: &[u8]) -> Vec<u16> {
    let nb = r.iter().copied().max().map_or(0, |m| m as usize + 1);
    let mut mk = vec![0u16; nb];
    for (s, &b) in r.iter().enumerate() {
        mk[b as usize] |= 1 << s;
    }
    mk
}

/// Relabels arbitrary block labels into a restricted growth string (blocks numbered by first appearance).
fn normalize<T: PartialEq>(labels: &[T]) -> Vec<u8> {
    let mut out = vec![0u8; labels.len()];
    let mut nb = 0u8;
    for s in 0..labels.len() {
        match (0..s).find(|&t| labels[t] == labels[s]) {
            Some(t) => out[s] = out[t],
            None => {
                out[s] = nb;
                nb += 1;
            }
        }
    }
    out
}

impl PartTable {
    pub fn new(d: usize) -> PartTable {
        assert!((1..=16).contains(&d), "d must be in 1..=16, got {d}");
        let mut cnt = vec![vec![0u64; d + 2]; d + 2];
        for m in 0..=d + 1 {
            cnt[d + 1][m] = 1;
        }
        for i in (1..=d).rev() {
            for m in 0..=d {
                cnt[i][m] = m as u64 * cnt[i + 1][m] + cnt[i + 1][m + 1];
            }
        }
        let n = cnt[1][0] as usize;
        let mut pt = PartTable {
            d,
            n,
            tables: d <= 8,
            rgs: Vec::new(),
            masks: Vec::new(),
            sizes: Vec::new(),
            cnt,
            discrete: 0,
            single: 0,
            ops: OnceLock::new(),
        };
        if pt.tables {
            for p in 0..n {
                let r = pt.unrank(p);
                let mk = masks_of(&r);
                pt.sizes.push(mk.iter().map(|m| m.count_ones() as u8).collect());
                pt.masks.push(mk);
                pt.rgs.push(r);
            }
        }
        pt.discrete = pt.rank(&(0..d as u8).collect::<Vec<_>>());
        pt.single = 0;
        pt
    }

    /// The table for `d`, shared (built on first use).
    pub fn get(d: usize) -> &'static PartTable {
        static TABLES: [OnceLock<PartTable>; 17] = [const { OnceLock::new() }; 17];
        TABLES[d].get_or_init(|| PartTable::new(d))
    }

    /// Rank (0-based, lexicographic) of a restricted growth string with 0-based blocks.
    pub fn rank(&self, r: &[u8]) -> usize {
        let mut k = 0u64;
        let mut m = 0usize; // number of blocks used so far
        for i in 1..=self.d {
            let ri = r[i - 1] as usize + 1; // 1-based block
            for b in 1..ri {
                k += self.cnt[i + 1][m.max(b)];
            }
            m = m.max(ri);
        }
        k as usize
    }

    /// The restricted growth string (0-based blocks) of rank `p`.
    pub fn unrank(&self, p: usize) -> Vec<u8> {
        assert!(p < self.n, "partition index {p} out of range for d = {}", self.d);
        let mut r = vec![0u8; self.d];
        let mut k = p as u64;
        let mut m = 0usize;
        for i in 1..=self.d {
            for b in 1..=m + 1 {
                let c = self.cnt[i + 1][m.max(b)];
                if k < c {
                    r[i - 1] = (b - 1) as u8;
                    break;
                }
                k -= c;
            }
            m = m.max(r[i - 1] as usize + 1);
        }
        r
    }

    /// Block of each sheet.
    pub fn rgs(&self, p: usize) -> std::borrow::Cow<'_, [u8]> {
        if self.tables { self.rgs[p][..].into() } else { self.unrank(p).into() }
    }

    /// Sheet masks of the blocks, in block order.
    pub fn masks(&self, p: usize) -> std::borrow::Cow<'_, [u16]> {
        if self.tables { self.masks[p][..].into() } else { masks_of(&self.unrank(p)).into() }
    }

    /// Sizes of the blocks, in block order.
    pub fn sizes(&self, p: usize) -> std::borrow::Cow<'_, [u8]> {
        if self.tables {
            self.sizes[p][..].into()
        } else {
            self.masks(p).iter().map(|m| m.count_ones() as u8).collect::<Vec<_>>().into()
        }
    }

    pub fn nblocks(&self, p: usize) -> usize {
        if self.tables { self.masks[p].len() } else { self.masks(p).len() }
    }

    pub fn partition(&self, p: usize) -> Partition {
        Partition { rgs: self.rgs(p).into_owned(), masks: self.masks(p).into_owned(), sizes: self.sizes(p).into_owned() }
    }

    /// Index of the partition in which sheets s and t share a block iff labels[s] == labels[t].
    pub fn index_of<T: PartialEq>(&self, labels: &[T]) -> usize {
        self.rank(&normalize(labels))
    }

    /// Index of the partition with the given blocks (sheets not mentioned are singletons).
    pub fn from_blocks(&self, blocks: &[&[usize]]) -> usize {
        let mut lab: Vec<usize> = (0..self.d).collect();
        for b in blocks {
            if let Some(&m) = b.iter().min() {
                for &s in b.iter() {
                    lab[s] = m;
                }
            }
        }
        self.index_of(&lab)
    }

    fn refines_rgs(&self, p: usize, q: usize) -> bool {
        let rq = self.rgs(q);
        self.masks(p).iter().all(|&mk| {
            let b = rq[mk.trailing_zeros() as usize];
            (0..self.d).all(|s| (mk >> s) & 1 == 0 || rq[s] == b)
        })
    }

    fn join_rgs(&self, p: usize, q: usize) -> usize {
        let d = self.d;
        let mut par: Vec<usize> = (0..d).collect();
        fn find(par: &mut [usize], mut x: usize) -> usize {
            while par[x] != x {
                par[x] = par[par[x]];
                x = par[x];
            }
            x
        }
        for r in [self.rgs(p), self.rgs(q)] {
            for s in 1..d {
                for t in 0..s {
                    if r[s] == r[t] {
                        let (a, b) = (find(&mut par, s), find(&mut par, t));
                        if a != b {
                            par[a] = b;
                        }
                    }
                }
            }
        }
        let roots: Vec<usize> = (0..d).map(|s| find(&mut par, s)).collect();
        self.index_of(&roots)
    }

    fn meet_rgs(&self, p: usize, q: usize) -> usize {
        let (rp, rq) = (self.rgs(p), self.rgs(q));
        let pairs: Vec<(u8, u8)> = (0..self.d).map(|s| (rp[s], rq[s])).collect();
        self.index_of(&pairs)
    }

    fn ops(&self) -> &Ops {
        self.ops.get_or_init(|| {
            let n = self.n;
            let mut o = Ops { refines: vec![false; n * n], join: vec![0; n * n], meet: vec![0; n * n] };
            for i in 0..n {
                for j in 0..n {
                    o.refines[i * n + j] = self.refines_rgs(i, j);
                    if j >= i {
                        let (jn, mt) = (self.join_rgs(i, j) as u16, self.meet_rgs(i, j) as u16);
                        o.join[i * n + j] = jn;
                        o.join[j * n + i] = jn;
                        o.meet[i * n + j] = mt;
                        o.meet[j * n + i] = mt;
                    }
                }
            }
            o
        })
    }

    /// Whether `p` is finer than or equal to `q`.
    pub fn refines(&self, p: usize, q: usize) -> bool {
        if self.tables { self.ops().refines[p * self.n + q] } else { self.refines_rgs(p, q) }
    }

    /// Join (finest common coarsening).
    pub fn join(&self, p: usize, q: usize) -> usize {
        if self.tables { self.ops().join[p * self.n + q] as usize } else { self.join_rgs(p, q) }
    }

    /// Meet (coarsest common refinement).
    pub fn meet(&self, p: usize, q: usize) -> usize {
        if self.tables { self.ops().meet[p * self.n + q] as usize } else { self.meet_rgs(p, q) }
    }

    /// Bytes per partition index in the compact encoding of a datum (`index_width` in gluing.jl).
    pub fn index_width(&self) -> usize {
        match self.n {
            n if n <= 256 => 1,
            n if n <= 65536 => 2,
            n if n <= 1 << 24 => 3,
            _ => 4,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bell_numbers_and_ranks() {
        for (d, bell) in [(1, 1), (2, 2), (3, 5), (4, 15), (5, 52), (6, 203), (7, 877), (8, 4140), (9, 21147)] {
            let pt = PartTable::new(d);
            assert_eq!(pt.n, bell);
            assert_eq!(pt.nblocks(pt.discrete), d);
            assert_eq!(pt.nblocks(pt.single), 1);
            for p in (0..pt.n).step_by(1 + pt.n / 500) {
                assert_eq!(pt.rank(&pt.unrank(p)), p);
            }
        }
    }

    #[test]
    fn lattice_d4() {
        let pt = PartTable::new(4);
        for p in 0..pt.n {
            assert!(pt.refines(pt.discrete, p) && pt.refines(p, pt.single));
            assert_eq!(pt.join(p, pt.discrete), p);
            assert_eq!(pt.meet(p, pt.single), p);
            for q in 0..pt.n {
                let (j, m) = (pt.join(p, q), pt.meet(p, q));
                assert!(pt.refines(p, j) && pt.refines(q, j) && pt.refines(m, p) && pt.refines(m, q));
            }
        }
        // {0,1}|{2}|{3} joined with {0}|{1}|{2,3} is {0,1}|{2,3}
        let a = pt.from_blocks(&[&[0, 1]]);
        let b = pt.from_blocks(&[&[2, 3]]);
        assert_eq!(pt.join(a, b), pt.from_blocks(&[&[0, 1], &[2, 3]]));
        assert_eq!(pt.meet(a, b), pt.discrete);
    }
}
