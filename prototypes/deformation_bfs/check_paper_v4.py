"""check_paper_v4.py g nnodes -- compare, at every non-trivalent wall with val(w0)=4, the observed number of adjacent cones of each
type I/II/III with the formula of Part II (Valency-4 limits): min(k_2 - 1, |A| - k_5) + 1 where k_2<=k_3<=k_4<=k_5 are the
multiplicities of the four non-dangling edges at the 4-valent vertex A and |A| = m(A)."""
import sys
from collections import deque, Counter, defaultdict
from tmcore import *
from seeds import *
import deform as D
from blowup import dtm_to_gd
g = int(sys.argv[1]); nn = int(sys.argv[2])
ctx = D.Ctx(g); PT = ctx.PT
known = {}; queue = deque()
for b in ballot_sequences(g):
    M = caterpillar_seed(g, b); info = fd_analyze(M, PT, g); dg = ctx.canon(M, info.G)
    if dg not in known: known[dg] = M.blob(); queue.append(dg)
n = 0; tot = 0; ok = 0; bad = 0; hist = Counter(); other = Counter(); ex = []
while queue and n < nn:
    dg = queue.popleft(); M = GD.from_blob(known[dg]); n += 1
    for t1 in range(M.ne):
        res = D.deform_edge(ctx, M, t1, dg)
        if res.status != 'ok': continue
        for ch in res.chambers:
            if ch.digest not in known:
                Mn = dtm_to_gd(ch.Tp, ch.Gp, ctx.d, PT, GD); known[ch.digest] = Mn.blob(); queue.append(ch.digest)
        W = res.W
        if res.kind == 'N' and W.valw == 4:
            G0 = W.G0
            A = [x for x in W.A_list if G0.alive_v[x] and G0.cd[x] == 4][0]
            ks = sorted(G0.em[e] for e in W.A4edges)
            # the four nd edges must lie above four distinct edges of T_0 (case {v4-nd4}, r_0(A) = 0)
            ts = set(G0.et[e] for e in W.A4edges)
            tc = Counter(c.ctype for c in res.uniq)
            pred = min(ks[0] - 1, G0.vm[A] - ks[3]) + 1
            tot += 1
            if len(ts) == 4 and tc[1] == tc[2] == tc[3] == pred: ok += 1
            else:
                bad += 1
                if len(ex) < 5: ex.append((ks, G0.vm[A], dict(tc), pred, len(ts)))
            hist[(tuple(ks), G0.vm[A], pred)] += 1
print("g=%d, %d nodes: %d non-trivalent walls with val(w0)=4; formula min(k2-1,|A|-k5)+1 per type matches observed in %d, mismatches %d" % (g, n, tot, ok, bad))
for k, v in sorted(hist.items()): print("  (k2..k5)=%s |A|=%d predicted per type %d : %d walls" % (k[0], k[1], k[2], v))
print(ex)
