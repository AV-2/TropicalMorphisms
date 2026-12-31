"""Fibre census machinery (tasks 3 and 4): cones C_phi inside R^{E(H)} in canonical coordinates,
the group P(H), fibre point counts N_phi(y) = #{sigma in P(H): sigma.y in C_phi} / |P_phi|."""
from __future__ import annotations

import pickle
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np


class HFamily:
    """All FD_4 classes with a given H, with numpy data for fast fibre computations."""

    def __init__(self, hid, name, recs):
        self.hid = hid
        self.name = name
        self.recs = recs
        P = recs[0]["hP"]
        for r in recs:
            assert r["hP"] == P, "P(H) must be identical in canonical coordinates"
        self.Plist = sorted(P)
        self.Pm = np.array(self.Plist, dtype=np.int64)       # (nP, 9): sigma(h) = Pm[s][h]
        self.nP = len(self.Plist)
        self.n = len(recs[0]["Acan"])
        n = self.n
        self.A = [np.array([[float(x) for x in row] for row in r["Acan"]]) for r in recs]
        self.Aex = [r["Acan"] for r in recs]
        self.Ainv = [np.linalg.inv(a) for a in self.A]
        self.Ainv_ex = [exact_inverse(r["Acan"]) for r in recs]
        self.mult = [abs(r["mult"]) for r in recs]
        self.Pphi = [r["P_phi_order"] for r in recs]
        for r in recs:
            assert set(r["P_phi"]) <= set(P), "P_phi must be a subgroup of P(H)"
        # stack inverses for batched products
        self.AinvS = np.stack(self.Ainv)         # (nrec, 9, 9)

    def permuted(self, Y):
        """Y: (N, n) -> array (nP, N, n) with row s equal to sigma_s . y (coordinates permuted)."""
        out = np.empty((self.nP, Y.shape[0], self.n), dtype=Y.dtype)
        for s in range(self.nP):
            out[s][:, self.Pm[s]] = Y
        return out

    def fibre_counts(self, Y, tol=1e-9, return_margin=False):
        """For each sample y (rows of Y) and each record phi: the number of points N_phi(y) in the fibre
        (integer), computed with float arithmetic and exactly re-checked when close to a wall.
        Returns array (N, nrec) of ints.  Raises if divisibility by |P_phi| fails."""
        Ys = self.permuted(Y)                      # (nP, N, n)
        N = Y.shape[0]
        nrec = len(self.recs)
        counts = np.zeros((N, nrec), dtype=np.int64)
        flagged = 0
        scale = np.abs(Y).max(axis=1)              # (N,)
        for k in range(nrec):
            Z = Ys @ self.Ainv[k].T                # (nP, N, n)
            ins = (Z > 0).all(axis=2)              # (nP, N)
            marg = np.abs(Z).min(axis=2) / scale[None, :]
            close = marg < tol
            if close.any():
                s_idx, y_idx = np.nonzero(close)
                for s, yi in zip(s_idx, y_idx):
                    flagged += 1
                    yv = [Fraction(float(v)) for v in Ys[s, yi]]
                    zv = [sum(self.Ainv_ex[k][i][j] * yv[j] for j in range(self.n)) for i in range(self.n)]
                    ins[s, yi] = all(x > 0 for x in zv)
            c = ins.sum(axis=0)
            if (c % self.Pphi[k]).any():
                bad = np.nonzero(c % self.Pphi[k])[0][:3]
                raise AssertionError(f"count not divisible by |P_phi|: H{self.hid} rec {k}, samples {bad}, "
                                     f"counts {c[bad]}, |P_phi|={self.Pphi[k]}")
            counts[:, k] = c // self.Pphi[k]
        self.flagged = getattr(self, "flagged", 0) + flagged
        return counts


def exact_inverse(A):
    """Exact inverse of a matrix of Fractions (Gauss-Jordan)."""
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def load_families(path="fd4_records.pkl"):
    data = pickle.load(open(path, "rb"))
    by = defaultdict(list)
    for r in data["records"]:
        by[r["hid"]].append(r)
    fams = {}
    for hid, recs in sorted(by.items()):
        fams[hid] = HFamily(hid, data["names"][hid], recs)
    return fams, data


def simplex_samples(rng, N, n):
    Y = rng.exponential(1.0, size=(N, n))
    return Y / Y.sum(axis=1, keepdims=True)
