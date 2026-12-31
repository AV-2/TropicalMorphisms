"""Task 2b: explicit enumeration of ALL labelled change-minimal gluing data for d=3 on the
10-vertex trees (only max degree <= 3 trees can occur), with the filter ladder.

Usage:  python enumerate_cm.py [out.pkl]
"""
from __future__ import annotations

import pickle
import sys
import time
from collections import Counter, defaultdict
from multiprocessing import Pool

from analysis import analyze
from core import Datum, canonical_data, labelling_count
from dp import TreeDP
from trees import all_trees

D = 3
NV = 10
LEVELS = ["change-minimal", "connected", "genus 4", "DNG", "no-return", "square A (H trivalent, 9 edges)",
          "det != 0 (full-dimensional)"]


def level_of(rec):
    lv = 0
    if not rec["conn"]:
        return lv
    lv = 1
    if rec["genus"] != 4:
        return lv
    lv = 2
    if not rec["dng"]:
        return lv
    lv = 3
    if not rec["nr"]:
        return lv
    lv = 4
    if not (rec["square"] and rec["Htriv"]):
        return lv
    lv = 5
    if not rec["fd"]:
        return lv
    return 6


def work(ti):
    T = all_trees(NV)[ti]
    dp = TreeDP(T, D, "cm", track_join=False)
    out = {"ti": ti, "n_cm": 0, "lab": Counter(), "class_level": {}, "class_info": {}, "genus_hist": Counter(),
           "n_cm_mismatch": 0, "po_fail_fd": 0, "extra": Counter(), "fd_rep": {}}
    aut_T = T.aut_order()
    for vp, ep in dp.enumerate():
        M = Datum(T, D, vp, ep)
        rec = analyze(M)
        out["n_cm"] += 1
        if not rec["cm"]:
            out["n_cm_mismatch"] += 1
        lv = level_of(rec)
        out["lab"][lv] += 1
        key = rec["key"]
        out["genus_hist"][(rec["conn"], rec["ncomp"], rec["genus_raw"], rec["genus"])] += 1
        if key not in out["class_level"]:
            out["class_level"][key] = lv
            G = rec["_G"]
            cd = canonical_data(M, G)
            L = labelling_count(M, G)
            num = L * aut_T
            assert num % cd["aut_order"] == 0
            out["class_info"][key] = (num // cd["aut_order"], cd["aut_order"], L, rec["conn"])
            if lv == 6:
                out["fd_rep"][key] = (vp, ep)
        else:
            assert out["class_level"][key] == lv
        if lv == 6 and not rec["po"]:
            out["po_fail_fd"] += 1
        # extra stats among connected genus-4 cm data
        if rec["conn"] and rec["genus"] == 4:
            out["extra"][("dng", rec["dng"])] += 1
            out["extra"][("nr", rec["nr"])] += 1
            out["extra"][("dng&nr", rec["dng"] and rec["nr"])] += 1
            out["extra"][("square", bool(rec["square"]))] += 1
            out["extra"][("Htriv", bool(rec["Htriv"]))] += 1
    return out


def main(outfile="cm_enum.pkl"):
    t0 = time.time()
    trees = all_trees(NV)
    todo = [i for i, T in enumerate(trees) if T.max_degree() <= 3]
    print("trees with max degree <= 3:", len(todo))
    with Pool(16) as pool:
        results = pool.map(work, todo, chunksize=1)
    print("enumeration time", time.time() - t0)
    with open(outfile, "wb") as f:
        pickle.dump(results, f)
    return results


if __name__ == "__main__":
    main(*(sys.argv[1:2]))
