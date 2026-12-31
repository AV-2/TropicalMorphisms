"""
make_jsonl.py g [db] [out]  -- dump every FD isomorphism class of fd_g{g}.sqlite as one JSON line:
canonical certificate (full coloured graph: T-vertices, T-edges, G-vertices, G-edges; pynauty), tree edge list,
partitions, H canonical id, A as rational strings, det, Mult, D, l(T).
"""
import sys
import os
import json
import sqlite3
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from tmcore import (PartTable, GD, analyze_graph, canon_morphism, canon_H, fd_analyze, lcm_upto, row_numerators,
                    scale_rows, int_det)


def main():
    g = int(sys.argv[1])
    db = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "fd_g%d.sqlite" % g)
    out = sys.argv[3] if len(sys.argv) > 3 else os.path.join(HERE, "fd%d.jsonl" % g)
    d = g // 2 + 1
    PT = PartTable.get(d)
    L = lcm_upto(d)
    con = sqlite3.connect(db)
    n = 0
    seen = set()
    with open(out, "w") as f:
        for (nid, blob) in con.execute("SELECT id, datum FROM fd ORDER BY id"):
            M = GD.from_blob(blob)
            info = fd_analyze(M, PT, g)
            assert info is not None
            G = info.G
            dg, cert, sig = canon_morphism(M, G, want_cert=True)
            assert dg not in seen, "duplicate isomorphism class"
            seen.add(dg)
            hd, hcert, hsig = canon_H(G, want_cert=True)
            hv = {v: i for i, v in enumerate(G.hv)}
            H_edges = [[hv[x], hv[y]] for (x, y, path) in G.hedges]
            rows = info.rowsL
            A = [[str(Fraction(x, L)) for x in r] for r in rows]
            det = Fraction(info.detB, info.D)
            rec = {
                "id": nid, "g": g, "d": d,
                "cert": cert.hex(), "cert_sig": json.dumps(sig), "digest": dg.hex(),
                "tree_edges": [list(e) for e in M.ends],
                "n_tree_vertices": M.nv,
                "vertex_partitions": [[[s for s in range(d) if mk >> s & 1] for mk in PT.masks[p]] for p in M.pv],
                "edge_partitions": [[[s for s in range(d) if mk >> s & 1] for mk in PT.masks[p]] for p in M.pe],
                "H_digest": hd.hex(), "H_cert": hcert.hex(), "H_sig": json.dumps(hsig),
                "H_n_vertices": len(G.hv), "H_edges": H_edges,
                "A": A, "det": str(det), "mult": abs(info.mult), "D": info.D, "lT": info.lT,
                "violations": info.viol,
            }
            f.write(json.dumps(rec) + "\n")
            n += 1
    print("wrote", n, "lines to", out)


if __name__ == "__main__":
    main()
