//! Gluing data M = (T, d, ~) (port of `src/gluing.jl`): a tree T with a set partition of the sheets at
//! every vertex and edge. Vertices, edges and partition indices are 0-based.

use crate::partitions::PartTable;

/// A plain tree: vertices `0..nv`, edges `0..ne`, `ends[t] = (a, b)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Tree {
    pub nv: usize,
    pub ne: usize,
    pub ends: Vec<(usize, usize)>,
}

/// A tree with partition indices (into `PartTable::get(d)`) at every vertex (`pv`) and edge (`pe`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GluingDatum {
    pub d: usize,
    pub nv: usize,
    pub ne: usize,
    pub ends: Vec<(usize, usize)>,
    pub pv: Vec<usize>,
    pub pe: Vec<usize>,
}

/// What `morphism_graph` needs of T: a `Tree` or a `GluingDatum`.
pub trait TreeLike {
    fn nv(&self) -> usize;
    fn ne(&self) -> usize;
    fn ends(&self) -> &[(usize, usize)];
}

impl TreeLike for Tree {
    fn nv(&self) -> usize { self.nv }
    fn ne(&self) -> usize { self.ne }
    fn ends(&self) -> &[(usize, usize)] { &self.ends }
}

impl TreeLike for GluingDatum {
    fn nv(&self) -> usize { self.nv }
    fn ne(&self) -> usize { self.ne }
    fn ends(&self) -> &[(usize, usize)] { &self.ends }
}

#[derive(Debug, PartialEq, Eq)]
pub enum DecodeError {
    Short,
    BadDegree(usize),
    BadPartition(usize),
    BadVertex,
    Trailing(usize),
}

impl GluingDatum {
    pub fn tree(&self) -> Tree {
        Tree { nv: self.nv, ne: self.ne, ends: self.ends.clone() }
    }

    /// Compact encoding `[d, nv, ne, ends..., pv..., pe...]`, all 0-based; partition indices take
    /// `index_width` bytes, little-endian (gluing.jl `encode`).
    pub fn encode(&self) -> Vec<u8> {
        let w = PartTable::get(self.d).index_width();
        let mut b = vec![self.d as u8, self.nv as u8, self.ne as u8];
        for &(a, c) in &self.ends {
            b.push(a as u8);
            b.push(c as u8);
        }
        for &p in self.pv.iter().chain(&self.pe) {
            for k in 0..w {
                b.push(((p >> (8 * k)) & 0xff) as u8);
            }
        }
        b
    }

    /// Inverse of [`encode`](Self::encode) (gluing.jl `decode`; also the Python prototype's blobs).
    pub fn decode(b: &[u8]) -> Result<GluingDatum, DecodeError> {
        if b.len() < 3 {
            return Err(DecodeError::Short);
        }
        let (d, nv, ne) = (b[0] as usize, b[1] as usize, b[2] as usize);
        if !(1..=16).contains(&d) {
            return Err(DecodeError::BadDegree(d));
        }
        let pt = PartTable::get(d);
        let w = pt.index_width();
        let need = 3 + 2 * ne + w * (nv + ne);
        if b.len() < need {
            return Err(DecodeError::Short);
        }
        if b.len() > need {
            return Err(DecodeError::Trailing(b.len() - need));
        }
        let ends: Vec<(usize, usize)> = (0..ne).map(|i| (b[3 + 2 * i] as usize, b[4 + 2 * i] as usize)).collect();
        if ends.iter().any(|&(a, c)| a >= nv || c >= nv) {
            return Err(DecodeError::BadVertex);
        }
        let o = 3 + 2 * ne;
        let mut vals = Vec::with_capacity(nv + ne);
        for i in 0..nv + ne {
            let p = (0..w).fold(0usize, |acc, k| acc | (b[o + w * i + k] as usize) << (8 * k));
            if p >= pt.n {
                return Err(DecodeError::BadPartition(p));
            }
            vals.push(p);
        }
        let pe = vals.split_off(nv);
        Ok(GluingDatum { d, nv, ne, ends, pv: vals, pe })
    }

    /// The same morphism with sheets renamed by the permutation `sigma` (sheet s becomes sigma[s]),
    /// tree vertices by `pi` (v becomes pi[v]) and tree edges by `tau` (t becomes tau[t])
    /// (`relabel` and `permute_edges` of the Julia tests).
    pub fn relabel(&self, sigma: &[usize], pi: &[usize], tau: &[usize]) -> GluingDatum {
        let pt = PartTable::get(self.d);
        let rp = |p: usize| {
            let r = pt.rgs(p);
            let mut lab = vec![0u8; self.d];
            for s in 0..self.d {
                lab[sigma[s]] = r[s];
            }
            pt.index_of(&lab)
        };
        let mut pv = vec![0; self.nv];
        for v in 0..self.nv {
            pv[pi[v]] = rp(self.pv[v]);
        }
        let mut ends = vec![(0, 0); self.ne];
        let mut pe = vec![0; self.ne];
        for t in 0..self.ne {
            let (a, b) = self.ends[t];
            ends[tau[t]] = (pi[a], pi[b]);
            pe[tau[t]] = rp(self.pe[t]);
        }
        GluingDatum { d: self.d, nv: self.nv, ne: self.ne, ends, pv, pe }
    }

    /// The edges of T at each vertex.
    pub fn incidence(&self) -> Vec<Vec<usize>> {
        let mut inc = vec![Vec::new(); self.nv];
        for (t, &(a, b)) in self.ends.iter().enumerate() {
            inc[a].push(t);
            inc[b].push(t);
        }
        inc
    }

    pub fn valencies(&self) -> Vec<usize> {
        let mut val = vec![0; self.nv];
        for &(a, b) in &self.ends {
            val[a] += 1;
            val[b] += 1;
        }
        val
    }

    /// Number of leaves l(T).
    pub fn nleaves(&self) -> usize {
        self.valencies().iter().filter(|&&v| v == 1).count()
    }

    /// Genus of G(M): |E(G)| − |V(G)| + 1.
    pub fn genus(&self) -> i64 {
        let pt = PartTable::get(self.d);
        self.pe.iter().map(|&p| pt.nblocks(p) as i64).sum::<i64>() - self.pv.iter().map(|&p| pt.nblocks(p) as i64).sum::<i64>()
            + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_decode_round_trip() {
        let pt = PartTable::get(5);
        let m = GluingDatum {
            d: 5,
            nv: 3,
            ne: 2,
            ends: vec![(0, 1), (1, 2)],
            pv: vec![pt.single, pt.from_blocks(&[&[0, 1]]), pt.discrete],
            pe: vec![pt.from_blocks(&[&[0, 1]]), pt.discrete],
        };
        let b = m.encode();
        assert_eq!(b.len(), 3 + 4 + 5);
        assert_eq!(GluingDatum::decode(&b).unwrap(), m);
        assert_eq!(GluingDatum::decode(&b[..b.len() - 1]), Err(DecodeError::Short));
    }
}
