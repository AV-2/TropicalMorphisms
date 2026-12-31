"""Task 3: fibre-sum validation of FD_4 against the Catalan count, profiles and volume fractions.

Usage: python validate.py [nsamples_per_H] [outfile.pkl]
"""
from __future__ import annotations

import pickle
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np

from census import load_families, simplex_samples


def run(nsamp=200000, chunk=20000, seed=2026, outfile="validate_results.pkl"):
    fams, data = load_families()
    rng = np.random.default_rng(seed)
    results = {}
    t0 = time.time()
    for hid, fam in fams.items():
        nrec = len(fam.recs)
        prof = Counter()
        Ncount = Counter()
        n_used = Counter()               # how many samples have each record contributing
        profile_by_rec = Counter()
        done = 0
        bad = []
        while done < nsamp:
            k = min(chunk, nsamp - done)
            Y = simplex_samples(rng, k, fam.n)
            C = fam.fibre_counts(Y)              # (k, nrec)
            mult = np.array([int(m) for m in fam.mult])
            Nval = C @ mult
            for v, c in zip(*np.unique(Nval, return_counts=True)):
                Ncount[int(v)] += int(c)
            # profile: (n_mult1, n_mult2) of points
            n1 = C[:, mult == 1].sum(axis=1)
            n2 = C[:, mult == 2].sum(axis=1)
            keys = n1 * 100 + n2
            for v, c in zip(*np.unique(keys, return_counts=True)):
                prof[(int(v // 100), int(v % 100))] += int(c)
            for kk in range(nrec):
                n_used[kk] += int((C[:, kk] > 0).sum())
            badidx = np.nonzero(Nval != 2)[0]
            for bi in badidx[:5]:
                bad.append((Y[bi].tolist(), C[bi].tolist()))
            done += k
        results[hid] = {"name": fam.name, "nrec": nrec, "nP": fam.nP, "N": dict(Ncount), "profile": dict(prof),
                        "n_used": dict(n_used), "bad": bad, "nsamp": nsamp, "flagged": getattr(fam, "flagged", 0)}
        print(f"H{hid:2d} {fam.name:12s} nrec={nrec:3d} |P(H)|={fam.nP:4d}  N(y) distribution {dict(Ncount)}  "
              f"profiles {dict(prof)}  [{time.time() - t0:.0f}s]", flush=True)
    with open(outfile, "wb") as f:
        pickle.dump(results, f)
    return results


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    out = sys.argv[2] if len(sys.argv) > 2 else "validate_results.pkl"
    run(n, outfile=out)
