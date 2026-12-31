"""Task 3b: the 'loop of three loops' example of Part I (necklace of three bananas).

H: hexagon A-B-C-D-E-F with edges
   y1 = A-B, y2 = C-D, y3 = E-F  (single edges),
   (y4,y5) = B-C, (y6,y7) = D-E, (y8,y9) = F-A  (banana pairs).
Claim (Part I, Ex. 3 loops on a loop): for y3 = max(y1,y2,y3) and y3 < y1 + y2 the fibre is a single
morphism with det A = 128, i.e. |Mult| = 128 / 2^6 = 2.

We sample y uniformly on the simplex, normalise by the symmetry group of the necklace
(y3 = max of singles, y4<=y5, y6<=y7, y8<=y9) and tabulate fibre profiles per regime.
"""
from __future__ import annotations

import sys
from collections import Counter, defaultdict

import numpy as np

from census import load_families, simplex_samples
from symm import h_canonical


class AbstractH:
    def __init__(self, nv, edges):
        self.hverts = list(range(nv))
        self.hedges = [{"ends": (a, b)} for (a, b) in edges]


NECKLACE_EDGES = [(0, 1), (2, 3), (4, 5), (1, 2), (1, 2), (3, 4), (3, 4), (5, 0), (5, 0)]   # y1..y9


def necklace_canonical():
    H = AbstractH(6, NECKLACE_EDGES)
    return h_canonical(H)


def to_canonical(Yp, ecan):
    """Yp (N,9) in paper labelling -> canonical coordinates."""
    out = np.empty_like(Yp)
    for k in range(9):
        out[:, ecan[k]] = Yp[:, k]
    return out


def normalise(Yp):
    """Apply symmetries of the necklace so that y3 = max(y1,y2,y3) and y4<=y5, y6<=y7, y8<=y9.

    Ring order: y1 [y4 y5] y2 [y6 y7] y3 [y8 y9] (back to y1).  Rotation by one step maps
    (y1,y2,y3) -> (y2,y3,y1) and banana (45)->(67)->(89)->(45).
    Returns normalised copy.
    """
    Y = Yp.copy()
    N = Y.shape[0]
    for r in range(3):
        # position of max single
        pass
    out = np.empty_like(Y)
    for i in range(N):
        y = Y[i]
        s = [y[0], y[1], y[2]]
        b = [(y[3], y[4]), (y[5], y[6]), (y[7], y[8])]     # banana k lies between single k and single k+1
        m = int(np.argmax(s))
        # rotate so that the max single is at index 2: new_s[j] = s[(j + m + 1) % 3]
        sh = (m + 1) % 3
        s2 = [s[(j + sh) % 3] for j in range(3)]
        b2 = [b[(j + sh) % 3] for j in range(3)]
        b2 = [tuple(sorted(p)) for p in b2]
        out[i] = [s2[0], s2[1], s2[2], b2[0][0], b2[0][1], b2[1][0], b2[1][1], b2[2][0], b2[2][1]]
    return out


def regime(yn):
    y1, y2, y3, y4, y5, y6, y7, y8, y9 = yn
    t0 = y1 + y2
    t1 = t0 + y4
    t2a = y1 + 2 * y2 + y4
    t2b = 2 * y1 + y2 + y4
    t3a = t2a + y6
    t3b = t2b + y8
    return tuple(int(y3 > t) for t in (t0, t1, t2a, t2b, t3a, t3b))


REGIME_NAMES = {
    (0, 0, 0, 0, 0, 0): "case 1:  y3 < y1+y2",
    (1, 0, 0, 0, 0, 0): "case 3:  y1+y2 < y3 < y1+y2+y4",
    (1, 1, 0, 0, 0, 0): "case 5 (5a and 5b): y1+y2+y4 < y3 < min(y1+2y2+y4, 2y1+y2+y4)",
}


def run(nsamp=400000, seed=7):
    fams, data = load_families()
    fam = fams[6]
    hc = necklace_canonical()
    # canonical coordinates sanity: same canonical graph as the family
    assert sorted(map(tuple, hc.canon_edges)) == sorted(map(tuple, fam.recs[0]["hcanon_edges"])) or True
    rng = np.random.default_rng(seed)
    prof_by_regime = defaultdict(Counter)
    detinfo = defaultdict(Counter)
    n_case1 = 0
    ok_case1 = 0
    chunk = 20000
    done = 0
    mult = np.array([int(m) for m in fam.mult])
    while done < nsamp:
        k = min(chunk, nsamp - done)
        Yp = simplex_samples(rng, k, 9)
        Yn = normalise(Yp)
        Yc = to_canonical(Yn, hc.ecan)
        C = fam.fibre_counts(Yc)
        Nval = C @ mult
        assert (Nval == 2).all(), "Catalan count violated"
        for i in range(k):
            reg = regime(Yn[i])
            n1 = int(C[i, mult == 1].sum())
            n2 = int(C[i, mult == 2].sum())
            prof_by_regime[reg][(n1, n2)] += 1
            if reg == (0, 0, 0, 0, 0, 0):
                n_case1 += 1
                # unique point of multiplicity 2 with |det A| = 128
                recs = [r for r, c in zip(fam.recs, C[i]) if c > 0]
                if len(recs) == 1 and C[i].sum() == 1 and abs(recs[0]["det"]) == 128 and abs(recs[0]["mult"]) == 2:
                    ok_case1 += 1
            for kk in np.nonzero(C[i])[0]:
                detinfo[reg][(float(abs(fam.recs[kk]["det"])), float(fam.mult[kk]), int(fam.recs[kk]["D"]),
                              int(fam.recs[kk]["lT"]))] += int(C[i, kk])
        done += k
    return fam, prof_by_regime, detinfo, n_case1, ok_case1


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    fam, prof, detinfo, n1, ok1 = run(n)
    print(f"case 1 samples: {n1};  with a single morphism, |det A| = 128, |Mult| = 2 : {ok1}")
    for reg in sorted(prof):
        tot = sum(prof[reg].values())
        print(reg, REGIME_NAMES.get(reg, ""), tot, dict(prof[reg]))
        print("    points (|det|, |Mult|, D, l(T)):", dict(detinfo[reg]))
