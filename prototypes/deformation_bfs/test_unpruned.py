"""test_unpruned.py g nnodes -- compare the pruned enumeration (change-minimality + dangling-no-glue pruning) with
the unpruned one (only RH, tree condition and the FD test) on every wall of the first nnodes BFS nodes."""
import sys, time
from collections import deque, Counter
from tmcore import *
from seeds import *
import deform as D
from blowup import dtm_to_gd
g = int(sys.argv[1]); nn = int(sys.argv[2])
cp = D.Ctx(g, prune_cm=True, dng=True); cu = D.Ctx(g, prune_cm=False, dng=False)
PT = cp.PT
known = {}; queue = deque()
for b in ballot_sequences(g):
    M = caterpillar_seed(g, b); info = fd_analyze(M, PT, g); dg = cp.canon(M, info.G)
    if dg not in known: known[dg] = M.blob(); queue.append(dg)
n = 0; walls = 0; bad = 0; extra_cands = Counter()
t0 = time.time()
while queue and n < nn:
    dg = queue.popleft(); M = GD.from_blob(known[dg]); n += 1
    for t1 in range(M.ne):
        r1 = D.deform_edge(cp, M, t1, dg)
        if r1.status != 'ok': continue
        r2 = D.deform_edge(cu, M, t1, dg)
        walls += 1
        s1 = sorted(c.digest for c in r1.chambers); s2 = sorted(c.digest for c in r2.chambers)
        extra_cands[r2.ncand - r1.ncand] += 1
        if s1 != s2:
            bad += 1; print("MISMATCH", dg.hex()[:8], t1, r1.label, len(s1), len(s2))
        for ch in r1.chambers:
            if ch.digest not in known:
                Mn = dtm_to_gd(ch.Tp, ch.Gp, cp.d, PT, GD); known[ch.digest] = Mn.blob(); queue.append(ch.digest)
print("g=%d: %d nodes, %d walls compared; pruned vs unpruned chamber multisets differ in %d walls (%.0fs)" % (g, n, walls, bad, time.time()-t0))
print("extra candidates examined by the unpruned enumeration (per wall):", dict(sorted(extra_cands.items())))
