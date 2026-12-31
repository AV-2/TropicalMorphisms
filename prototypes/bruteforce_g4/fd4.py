"""Build the FD_4 table (full-dimensional classes) from the change-minimal enumeration,
with H canonical ids, exact edge-length matrices, multiplicities, symmetry groups, and
write fd4.jsonl.

Usage: python fd4.py [cm_enum.pkl]
"""
from __future__ import annotations

import itertools
import json
import pickle
import sys
from collections import Counter, defaultdict
from fractions import Fraction

import pynauty

from core import (Datum, build_G, build_H, full_dim_info, pass_once, canonical_data, canonical_key,
                  edge_length_matrix_int, lcm_upto, labelling_count)
from partitions import PartLattice
from symm import h_canonical, h_description, canonical_datum, P_phi_group
from trees import Tree, all_trees


# ----------------------------------------------------------------------
# the 17 trivalent genus-4 graphs (connected cubic multigraphs with loops, 6 vertices)
# ----------------------------------------------------------------------
def trivalent_graphs(nv=6):
    """All connected trivalent multigraphs (loops, multi-edges allowed) with nv vertices, up to
    isomorphism.  Returns list of edge lists (pairs (a,b), loops as (a,a))."""
    found = {}
    # symmetric matrix m[i][j], i<=j; row i: sum_{j != i} m[i][j] + 2 m[i][i] = 3
    def rec(i, rem, mat):
        if i == nv:
            yield [row[:] for row in mat]
            return
        # choose loops at i
        for loops in (0, 1):
            need = 3 - 2 * loops - sum(mat[j][i] for j in range(i))   # remaining degree to distribute to j>i
            if need < 0:
                continue
            others = list(range(i + 1, nv))

            def dist(k, left, cur):
                if k == len(others):
                    if left == 0:
                        yield list(cur)
                    return
                for x in range(left + 1):
                    cur.append(x)
                    yield from dist(k + 1, left - x, cur)
                    cur.pop()
            for assign in dist(0, need, []):
                mat[i][i] = loops
                for j, x in zip(others, assign):
                    mat[i][j] = x
                    mat[j][i] = x
                yield from rec(i + 1, rem, mat)
                for j in others:
                    mat[i][j] = 0
                    mat[j][i] = 0
                mat[i][i] = 0
    mat = [[0] * nv for _ in range(nv)]
    graphs = []
    for m in rec(0, None, mat):
        edges = []
        for i in range(nv):
            for j in range(i, nv):
                edges += [(i, j)] * m[i][j]
        # connected?
        parent = list(range(nv))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for a, b in edges:
            parent[find(a)] = find(b)
        if len({find(i) for i in range(nv)}) != 1:
            continue
        # canonical key via subdivision graph
        nE = len(edges)
        adj = {i: [] for i in range(nv + nE)}
        for k, (a, b) in enumerate(edges):
            adj[nv + k].append(a)
            if a != b:
                adj[nv + k].append(b)
        g = pynauty.Graph(nv + nE, directed=False, adjacency_dict=adj,
                          vertex_coloring=[set(range(nv)), set(range(nv, nv + nE))])
        cert = pynauty.certificate(g)
        if cert not in found:
            found[cert] = edges
    return list(found.values())


def graph_name(edges):
    """Descriptive invariant name for a trivalent multigraph (for reports)."""
    nv = 1 + max(max(e) for e in edges)
    loops = sum(1 for a, b in edges if a == b)
    cnt = Counter(tuple(sorted(e)) for e in edges if e[0] != e[1])
    dbl = sum(1 for c in cnt.values() if c == 2)
    trip = sum(1 for c in cnt.values() if c == 3)
    # bridges
    import networkx as nx
    G = nx.MultiGraph()
    G.add_nodes_from(range(nv))
    for a, b in edges:
        G.add_edge(a, b)
    S = nx.Graph(G)
    bridges = 0
    # a bridge in a multigraph: edge not in a cycle; multi-edges and loops are never bridges
    for (a, b) in S.edges():
        if a == b:
            continue
        if G.number_of_edges(a, b) > 1:
            continue
        S2 = S.copy()
        S2.remove_edge(a, b)
        if not nx.is_connected(S2):
            bridges += 1
    return f"L{loops}D{dbl}T{trip}B{bridges}"


def build_fd_records(pkl="cm_enum.pkl"):
    res = pickle.load(open(pkl, "rb"))
    trees = all_trees(10)
    records = []
    for r in res:
        T = trees[r["ti"]]
        for key, (vp, ep) in r["fd_rep"].items():
            M = Datum(T, 3, vp, ep)
            G = build_G(M)
            H = build_H(G)
            G2, H2, info = full_dim_info(M, G, H)
            assert info.det != 0 and H.trivalent and H.genus == 4
            cd = canonical_data(M, G)
            hc = h_canonical(H)
            cdm = canonical_datum(M, G, cd)
            aut_phi, pgens, P = P_phi_group(M, G, H, hc, cd)
            L = labelling_count(M, G)
            orbit = L * T.aut_order() // aut_phi
            assert (L * T.aut_order()) % aut_phi == 0
            # A in canonical coordinates (rows: canonical H-edge order, cols: canonical T-edge order)
            sc = lcm_upto(3)
            rows = edge_length_matrix_int(H, sc)       # rows in H.hedges order, cols in T edge order
            ten = {t: k for k, t in enumerate(cdm["te"])}
            nT = T.m
            Acan = [[None] * nT for _ in range(nT)]
            for k in range(len(H.hedges)):
                for t in range(nT):
                    Acan[hc.ecan[k]][ten[t]] = Fraction(rows[k][t], sc)
            records.append({
                "key": key, "ti": r["ti"], "vp": vp, "ep": ep, "T": T, "M": M, "G": G, "H": H, "hc": hc,
                "cd": cd, "cdm": cdm, "info": info, "aut_phi": aut_phi, "P_phi": P, "P_phi_order": len(P),
                "orbit": orbit, "Acan": Acan, "L": L, "ten": ten,
                "po": pass_once(G, H), "dng": G.dng(), "nr": G.no_return(), "cm": G.is_change_minimal(),
            })
    return records


def frac_str(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def assign_hids(records):
    """Identify H(phi) among the 17 trivalent graphs; attach hid (1..17), name, graph edge lists."""
    graphs = trivalent_graphs()
    gkeys = {}
    for i, edges in enumerate(graphs):
        nv = 6
        nE = len(edges)
        adj = {j: [] for j in range(nv + nE)}
        for k, (a, b) in enumerate(edges):
            adj[nv + k].append(a)
            if a != b:
                adj[nv + k].append(b)
        g = pynauty.Graph(nv + nE, directed=False, adjacency_dict=adj,
                          vertex_coloring=[set(range(nv)), set(range(nv, nv + nE))])
        gkeys[pynauty.certificate(g)] = i
    order = sorted(range(len(graphs)), key=lambda i: (graph_name(graphs[i]), sorted(graphs[i])))
    gid = {i: n + 1 for n, i in enumerate(order)}
    names = {gid[i]: graph_name(graphs[i]) for i in range(len(graphs))}
    for rec in records:
        cert = rec["hc"].cert
        assert cert in gkeys, "H(phi) not among trivalent graphs"
        rec["hid"] = gid[gkeys[cert]]
        rec["hname"] = names[rec["hid"]]
    return graphs, gid, names


def build_all(pkl="cm_enum.pkl"):
    records = build_fd_records(pkl)
    graphs, gid, names = assign_hids(records)
    # sort for a stable order: by H id, then |Mult|, then tree aut/shape key
    records.sort(key=lambda r: (r["hid"], r["key"]))
    for i, r in enumerate(records):
        r["id"] = i
    return graphs, gid, names, records


def write_jsonl(records, path="fd4.jsonl"):
    with open(path, "w") as f:
        for r in records:
            cdm = r["cdm"]
            hc = r["hc"]
            info = r["info"]
            Acan = r["Acan"]
            line = {
                "id": r["id"],
                "cert_hex": cdm["cert"].hex(),
                "cert_colours": [[list(c), n] for c, n in cdm["sig"]],
                "key_hex": r["key"].hex(),
                "tree_edges": [list(e) for e in cdm["tree_edges"]],
                "d": 3,
                "vertex_partitions": cdm["vblocks"],
                "edge_partitions": cdm["eblocks"],
                "H_id": r["hid"],
                "H_name": r["hname"],
                "H_key_hex": hc.key.hex(),
                "H_edges": [list(e) for e in hc.canon_edges],
                "genus": 4,
                "A": [[frac_str(x) for x in row] for row in Acan],
                "det": frac_str(info.det),
                "abs_det": frac_str(abs(info.det)),
                "D": info.D,
                "l_T": info.lT,
                "Mult": frac_str(info.mult),
                "abs_Mult": frac_str(abs(info.mult)),
                "P_phi_order": r["P_phi_order"],
                "aut_phi_order": r["aut_phi"],
                "tree_aut_order": r["T"].aut_order(),
                "labelled_orbit_size": r["orbit"],
                "H_aut_edge_group_order": len(hc.P),
                "tree_degree_sequence": sorted(r["T"].deg, reverse=True),
                "dng": r["dng"], "no_return": r["nr"], "pass_once": r["po"], "change_minimal": r["cm"],
            }
            f.write(json.dumps(line) + "\n")


def main(pkl="cm_enum.pkl"):
    graphs, gid, names, records = build_all(pkl)
    print("number of connected trivalent multigraphs (6 vertices):", len(graphs))
    print("FD_4 classes:", len(records))
    cnt = Counter(r["hid"] for r in records)
    print("H distribution:", sorted(cnt.items()))
    print("number of distinct H:", len(cnt))
    mc = Counter(abs(r["info"].mult) for r in records)
    print("|Mult| distribution:", sorted(mc.items()))
    assert all(r["dng"] and r["nr"] and r["po"] and r["cm"] for r in records)
    write_jsonl(records)
    slim = [{k: v for k, v in r.items() if k in ("id", "key", "hid", "hname", "Acan", "P_phi", "P_phi_order",
                                                 "aut_phi", "orbit", "ti", "vp", "ep", "ten")}
            | {"mult": r["info"].mult, "det": r["info"].det, "D": r["info"].D, "lT": r["info"].lT,
               "hP": r["hc"].P, "hcanon_edges": r["hc"].canon_edges, "tree_deg": sorted(r["T"].deg, reverse=True)}
            for r in records]
    with open("fd4_records.pkl", "wb") as f:
        pickle.dump({"records": slim, "names": names, "graphs": graphs, "gid": gid}, f)
    return graphs, gid, names, records


if __name__ == "__main__":
    main(*(sys.argv[1:2]))
