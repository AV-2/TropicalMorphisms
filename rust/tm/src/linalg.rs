//! Edge-length matrix, row scaling and exact determinants (port of `src/linalg.jl`).
//!
//! The edge-length matrix A has a row for every edge h of H and a column for every edge t of T:
//! a_{h,t} = Σ_{e ∈ h, φ(e) = t} 1 / m(e). We work with the integer matrix L·A, L = lcm(1..d), and the
//! row-scaled integer matrix B (row h of A times the least d_h making it integral): det B = D · det A,
//! D = Π d_h, and Mult = det B / 2^{l(T)}. No floating point anywhere.

use crate::graph::GGraph;
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};

/// A small dense integer matrix, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat {
    pub rows: usize,
    pub cols: usize,
    pub a: Vec<i64>,
}

impl Mat {
    pub fn zeros(rows: usize, cols: usize) -> Mat {
        Mat { rows, cols, a: vec![0; rows * cols] }
    }
    #[inline]
    pub fn get(&self, i: usize, j: usize) -> i64 {
        self.a[i * self.cols + j]
    }
    #[inline]
    pub fn set(&mut self, i: usize, j: usize, v: i64) {
        self.a[i * self.cols + j] = v;
    }
    #[inline]
    pub fn add(&mut self, i: usize, j: usize, v: i64) {
        self.a[i * self.cols + j] += v;
    }
    pub fn row(&self, i: usize) -> &[i64] {
        &self.a[i * self.cols..(i + 1) * self.cols]
    }
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// lcm(1..d).
pub fn lcm_upto(d: usize) -> i64 {
    (1..=d as i64).fold(1, |l, k| l / gcd(l, k) * k)
}

/// L·A: rows = edges of H in the order of `g.hedges`, columns = the `ne` edges of T.
pub fn row_numerators(g: &GGraph, ne: usize, l: i64) -> Mat {
    let mut r = Mat::zeros(g.hedges.len(), ne);
    for (i, h) in g.hedges.iter().enumerate() {
        for &e in &h.path {
            r.add(i, g.et[e], l / g.em[e] as i64);
        }
    }
    r
}

/// Row-scaled integer matrix B (row i of A = R/L times d_i) and the row scalings d_i.
pub fn scale_rows(r: &Mat, l: i64) -> (Mat, Vec<i64>) {
    let mut b = Mat::zeros(r.rows, r.cols);
    let mut ds = vec![0; r.rows];
    for i in 0..r.rows {
        let mut g = l;
        for &x in r.row(i) {
            if x != 0 {
                g = gcd(g, x);
            }
        }
        ds[i] = l / g;
        for j in 0..r.cols {
            b.set(i, j, r.get(i, j) / g);
        }
    }
    (b, ds)
}

/// Exact determinant: Laplace expansion along rows and columns with a single nonzero entry, then
/// fraction-free elimination (Bareiss) in i128 with overflow checks, falling back to big integers.
/// Panics if the result does not fit in i128 (as Julia's `exact_det`).
pub fn exact_det(b: &Mat) -> i128 {
    let n = b.rows;
    assert_eq!(n, b.cols, "matrix is not square");
    if n == 0 {
        return 1;
    }
    let (factor, core) = strip_singletons(b);
    if factor == 0 {
        return 0;
    }
    if core.rows == 0 {
        return factor;
    }
    let small: Vec<i128> = core.a.iter().map(|&x| x as i128).collect();
    if let Some(r) = bareiss_i128(small, core.rows) {
        return factor.checked_mul(r).expect("determinant overflows Int128");
    }
    let big: Vec<BigInt> = core.a.iter().map(|&x| BigInt::from(x)).collect();
    let r = bareiss_big(big, core.rows).to_i128().expect("determinant overflows Int128");
    factor.checked_mul(r).expect("determinant overflows Int128")
}

/// (factor, core) with det(B) = factor · det(core); factor = 0 means det(B) = 0. Same order of
/// eliminations as linalg.jl (the factor's sign depends on it only through the positions).
fn strip_singletons(b: &Mat) -> (i128, Mat) {
    let n = b.rows;
    let mut rows: Vec<usize> = (0..n).collect();
    let mut cols: Vec<usize> = (0..n).collect();
    let mut factor: i128 = 1;
    let mut changed = true;
    while changed && !rows.is_empty() {
        changed = false;
        // a row with exactly one nonzero entry among the active columns
        let mut hit = None;
        for (ip, &i) in rows.iter().enumerate() {
            let (mut nz, mut jp) = (0, 0);
            for (k, &j) in cols.iter().enumerate() {
                if b.get(i, j) != 0 {
                    nz += 1;
                    jp = k;
                    if nz > 1 {
                        break;
                    }
                }
            }
            if nz == 0 {
                return (0, Mat::zeros(0, 0));
            }
            if nz == 1 {
                hit = Some((ip, jp));
                break;
            }
        }
        if let Some((ip, jp)) = hit {
            // Julia's positions are 1-based: (ip+1) + (jp+1) has the parity of ip + jp
            let s: i128 = if (ip + jp) % 2 == 0 { 1 } else { -1 };
            factor = factor.checked_mul(s * b.get(rows[ip], cols[jp]) as i128).expect("overflow");
            rows.remove(ip);
            cols.remove(jp);
            changed = true;
            continue;
        }
        for (jp, &j) in cols.iter().enumerate() {
            let (mut nz, mut ip) = (0, 0);
            for (k, &i) in rows.iter().enumerate() {
                if b.get(i, j) != 0 {
                    nz += 1;
                    ip = k;
                    if nz > 1 {
                        break;
                    }
                }
            }
            if nz == 0 {
                return (0, Mat::zeros(0, 0));
            }
            if nz == 1 {
                hit = Some((ip, jp));
                break;
            }
        }
        if let Some((ip, jp)) = hit {
            let s: i128 = if (ip + jp) % 2 == 0 { 1 } else { -1 };
            factor = factor.checked_mul(s * b.get(rows[ip], cols[jp]) as i128).expect("overflow");
            rows.remove(ip);
            cols.remove(jp);
            changed = true;
        }
    }
    let mut core = Mat::zeros(rows.len(), cols.len());
    for (a, &i) in rows.iter().enumerate() {
        for (c, &j) in cols.iter().enumerate() {
            core.set(a, c, b.get(i, j));
        }
    }
    (factor, core)
}

fn bareiss_i128(mut a: Vec<i128>, n: usize) -> Option<i128> {
    let mut sgn = 1;
    let mut prev: i128 = 1;
    for k in 0..n.saturating_sub(1) {
        if a[k * n + k] == 0 {
            let Some(piv) = (k + 1..n).find(|&i| a[i * n + k] != 0) else { return Some(0) };
            for j in k..n {
                a.swap(k * n + j, piv * n + j);
            }
            sgn = -sgn;
        }
        let akk = a[k * n + k];
        for i in k + 1..n {
            let aik = a[i * n + k];
            for j in k + 1..n {
                let p1 = a[i * n + j].checked_mul(akk)?;
                let p2 = aik.checked_mul(a[k * n + j])?;
                let s = p1.checked_sub(p2)?;
                a[i * n + j] = s / prev; // exact division (Bareiss); Julia's div truncates, so does `/`
            }
            a[i * n + k] = 0;
        }
        prev = akk;
    }
    let d = a[n * n - 1];
    Some(if sgn > 0 { d } else { -d })
}

fn bareiss_big(mut a: Vec<BigInt>, n: usize) -> BigInt {
    let mut sgn = 1;
    let mut prev = BigInt::from(1);
    for k in 0..n.saturating_sub(1) {
        if a[k * n + k].is_zero() {
            let Some(piv) = (k + 1..n).find(|&i| !a[i * n + k].is_zero()) else { return BigInt::zero() };
            for j in k..n {
                a.swap(k * n + j, piv * n + j);
            }
            sgn = -sgn;
        }
        let akk = a[k * n + k].clone();
        for i in k + 1..n {
            let aik = a[i * n + k].clone();
            for j in k + 1..n {
                let v = (&a[i * n + j] * &akk - &aik * &a[k * n + j]) / &prev;
                a[i * n + j] = v;
            }
            a[i * n + k] = BigInt::zero();
        }
        prev = akk;
    }
    let d = a[n * n - 1].clone();
    if sgn > 0 { d } else { -d }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_det(m: &Mat) -> i128 {
        let n = m.rows;
        if n == 0 {
            return 1;
        }
        (0..n)
            .map(|j| {
                let mut minor = Mat::zeros(n - 1, n - 1);
                for i in 1..n {
                    for (c, jj) in (0..n).filter(|&x| x != j).enumerate() {
                        minor.set(i - 1, c, m.get(i, jj));
                    }
                }
                let s = if j % 2 == 0 { 1 } else { -1 };
                s * m.get(0, j) as i128 * naive_det(&minor)
            })
            .sum()
    }

    #[test]
    fn determinants_agree_with_expansion() {
        let mut seed: u64 = 12345;
        let mut rnd = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for n in 0..7 {
            for _ in 0..200 {
                let mut m = Mat::zeros(n, n);
                for x in m.a.iter_mut() {
                    // sparse, like edge-length matrices
                    *x = if rnd() % 3 == 0 { (rnd() % 9) as i64 - 4 } else { 0 };
                }
                assert_eq!(exact_det(&m), naive_det(&m), "{m:?}");
            }
        }
        assert_eq!(lcm_upto(5), 60);
    }
}
