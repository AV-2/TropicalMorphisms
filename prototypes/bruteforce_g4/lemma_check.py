"""Exhaustive check of the lemma used in task 2c on small instances:

  (L1) dimension formula: |E(T)| + sum_v (ch v + val v - 3) = 2g + 2d - 5            (every connected datum)
  (L2) if the edge-length matrix A is square (|E(H)| = |E(T)|) and det A != 0 then
       ch(v) + val(v) >= 3 for every vertex v of T.                                   (full rank => combinatorial type)

Run over ALL connected labelled gluing data on all trees with nv vertices, for given d.
Usage: python lemma_check.py d nv [nv ...]
"""
from __future__ import annotations

import sys
import time
from collections import Counter
from multiprocessing import Pool

from core import Datum, build_G, build_H, full_dim_info
from dp import TreeDP
from trees import all_trees


def work(args):
    d, nv, ti = args
    T = all_trees(nv)[ti]
    dp = TreeDP(T, d, "rh", track_join=False)
    out = Counter()
    for vp, ep in dp.enumerate():
        M = Datum(T, d, vp, ep)
        G = build_G(M)
        if G.ncomp != 1:
            continue
        out["connected"] += 1
        g = G.genus
        ch = G.ch()
        terms = [ch[v] + T.deg[v] - 3 for v in range(T.n)]
        if T.m + sum(terms) != 2 * g + 2 * d - 5:
            out["L1_violations"] += 1
        if g < 2:
            continue
        H = build_H(G)
        if H.kind != "ok" or len(H.hedges) != T.m:
            continue
        out["square"] += 1
        G2, H2, info = full_dim_info(M, G, H)
        if info.det != 0:
            out["square_det_nonzero"] += 1
            if min(terms) < 0:
                out["L2_violations"] += 1
            if H.trivalent:
                out["square_det_nonzero_trivalent"] += 1
                out[f"trivalent_genus_{g}"] += 1
                if any(t != 0 for t in terms):
                    out["trivalent_det_nonzero_not_cm"] += 1
        else:
            out["square_det_zero"] += 1
            if min(terms) >= 0 and all(t == 0 for t in terms):
                out["square_det_zero_but_cm"] += 1
    return (d, nv, ti, dict(out))


if __name__ == "__main__":
    d = int(sys.argv[1])
    nvs = [int(x) for x in sys.argv[2:]]
    tasks = []
    for nv in nvs:
        for ti in range(len(all_trees(nv))):
            tasks.append((d, nv, ti))
    t0 = time.time()
    with Pool(16) as pool:
        results = pool.map(work, tasks, chunksize=1)
    tot = {}
    for (dd, nv, ti, out) in results:
        key = (dd, nv)
        c = tot.setdefault(key, Counter())
        c.update(out)
    for key, c in sorted(tot.items()):
        print(key, dict(c))
    print("time", time.time() - t0)
