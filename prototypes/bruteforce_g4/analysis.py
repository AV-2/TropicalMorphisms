"""Per-datum analysis shared by the enumeration, sampling and validation scripts."""
from __future__ import annotations

from fractions import Fraction

from core import (Datum, build_G, build_H, full_dim_info, is_connected_datum, pass_once,
                  canonical_key, canonical_data, labelling_count, check_refinement, check_RH,
                  is_change_minimal)


def analyze(M: Datum, want_key: bool = True, want_aut: bool = False):
    """Full analysis of one labelled gluing datum.  Returns a dict."""
    G = build_G(M)
    rec = {}
    conn = (G.ncomp == 1)
    assert conn == is_connected_datum(M), "connectivity mismatch between join and graph"
    rec["conn"] = conn
    rec["ncomp"] = G.ncomp
    rec["genus_raw"] = G.genus                      # |E|-|V|+1
    rec["genus"] = G.genus if conn else None         # b1 when connected
    ch = G.ch()
    T = M.tree
    rec["cm"] = all(ch[v] + T.deg[v] == 3 for v in range(T.n))
    rec["dng"] = G.dng()
    rec["nr"] = G.no_return()
    rec["square"] = False
    rec["det"] = None
    rec["mult"] = None
    rec["fd"] = False
    rec["po"] = None
    rec["Htriv"] = None
    rec["nHe"] = None
    if conn and G.genus >= 2:
        H = build_H(G)
        rec["nHe"] = len(H.hedges)
        rec["Htriv"] = H.trivalent
        if H.kind == "ok" and len(H.hedges) == T.m:
            G2, H2, info = full_dim_info(M, G, H)
            rec["square"] = info.square
            rec["det"] = info.det
            rec["mult"] = info.mult
            rec["po"] = pass_once(G, H)
            g = H.genus
            rec["fd"] = bool(H.trivalent and g % 2 == 0 and M.d == g // 2 + 1 and T.m == 3 * g - 3
                             and info.det != 0)
        else:
            rec["po"] = pass_once(G, H) if H.kind == "ok" else None
    if want_key:
        rec["key"] = canonical_key(M, G)
    rec["_G"] = G
    return rec
