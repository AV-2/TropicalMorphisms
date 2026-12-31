"""
Cross-check of the sheet-free blow-up enumeration (deform.py) against an independent brute force:
for every wall M_0 of every FD morphism at g=4 (and optionally sampled at g=6), enumerate ALL gluing data M'
on all regrown trees T' with limit isomorphic to M_0 by applying every sheet relabelling to every branch at w0
(branch swaps) and then enumerating all literal regrowths (partitions pu,pv,pt with all conditions of the task
description, WITHOUT any change-minimality / dangling pruning), keep those with H trivalent genus g and det != 0,
and compare the sets of isomorphism classes with the blow-up enumeration.
"""
import sys, time, itertools, random
from collections import defaultdict, deque
sys.path.insert(0, 'old')
from tmcore import *
from seeds import *
import deform as D
import deform_literal as L0
from blowup import dtm_to_gd

g = int(sys.argv[1]) if len(sys.argv) > 1 else 4
sample = int(sys.argv[2]) if len(sys.argv) > 2 else 0
maxnodes = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
maxsec = float(sys.argv[4]) if len(sys.argv) > 4 else 10**9
ctx = D.Ctx(g, reduced=False)
lctx = L0.Ctx(g, prune_cm=False)       # literal enumeration without change-minimality pruning
PT = ctx.PT; d = ctx.d

def branch(M0, iw, e):
    inc = M0.inc()
    verts=set(); edges={e}
    a,b = M0.ends[e]
    start = b if a==iw else a
    stack=[start]; verts.add(start)
    while stack:
        v=stack.pop()
        for t in inc[v]:
            if t in edges: continue
            edges.add(t)
            x,y = M0.ends[t]
            o = y if x==v else x
            if o not in verts:
                verts.add(o); stack.append(o)
    return verts, edges

def permute_part(p, perm):
    rg = PT.rgs[p]
    lab = [0]*d
    for s in range(d): lab[perm[s]] = rg[s]
    return PT.norm(lab)

def twisted_variants(M0, iw, e):
    """all distinct versions of the branch at edge e under sheet relabellings"""
    verts, edges = branch(M0, iw, e)
    seen = {}
    wr = PT.rgs[M0.pv[iw]]
    for perm in itertools.permutations(range(d)):
        if any(wr[perm[s_]] != wr[s_] for s_ in range(d)):
            continue     # only relabellings preserving every block of ~_{w0} (branch swaps) give isomorphic data
        pv = {v: permute_part(M0.pv[v], perm) for v in verts}
        pe = {t: permute_part(M0.pe[t], perm) for t in edges}
        # relabelling must preserve incidence with w0: the edge partition must refine the w0 partition
        key = (tuple(sorted(pv.items())), tuple(sorted(pe.items())))
        if key in seen: continue
        if not PT.refines[pe[e]][M0.pv[iw]]:
            continue
        seen[key] = (pv, pe)
    return list(seen.values())

def literal_chambers(M0, iw):
    inc_w = M0.inc()[iw]
    branches = [branch(M0, iw, e) for e in inc_w]
    variants = [twisted_variants(M0, iw, e) for e in inc_w]
    digs = {}
    # first branch fixed to identity (global relabelling is an isomorphism)
    variants[0] = [(None, None)]
    for combo in itertools.product(*variants):
        pv = list(M0.pv); pe = list(M0.pe)
        for (vp, ep) in combo:
            if vp is None: continue
            for v, p in vp.items(): pv[v] = p
            for t, p in ep.items(): pe[t] = p
        M0t = GD(M0.d, M0.nv, M0.ne, list(M0.ends), pv, pe)
        qs = tuple(M0t.pe[x] for x in inc_w)
        for cand in L0.enum_regrowths(lctx, M0t.pv[iw], qs):
            Mp = L0.regrow(M0t, iw, cand)
            G = analyze_graph(Mp, PT)
            if not is_trivalent_H(G, g): continue
            fd = fd_analyze(Mp, PT, g, G=G, want_checks=False)
            if fd is None: continue
            digs[canon_morphism(Mp, G)] = 1
    return set(digs)

# BFS (BU) to collect FD nodes
bs = ballot_sequences(g)
known = {}
queue = deque()
for b in bs:
    M = caterpillar_seed(g, b)
    info = fd_analyze(M, PT, g)
    dg = canon_morphism(M, info.G)
    known[dg] = M.blob(); queue.append(dg)
walls = {}   # wall digest -> (M0, iw, set of BU digests)
nproc = 0
while queue and nproc < maxnodes:
    dg = queue.popleft(); nproc += 1
    M = GD.from_blob(known[dg])
    for t1 in range(M.ne):
        res = D.deform_edge(ctx, M, t1, dg)
        if res.status == "drop": continue
        for ch in res.chambers:
            if ch.digest not in known:
                Mn = dtm_to_gd(ch.Tp, ch.Gp, ctx.d, PT, GD)
                known[ch.digest] = Mn.blob(); queue.append(ch.digest)
        if res.wall_digest not in walls:
            walls[res.wall_digest] = (res.W.M0, res.W.iw, set(c.digest for c in res.chambers), res.label)
print("FD nodes", len(known), "distinct walls", len(walls))
items = list(walls.items())
if sample:
    random.seed(1); random.shuffle(items)
    perlab = defaultdict(int); sel = []
    for it in items:
        lab = it[1][3]
        if perlab[lab] < sample:
            perlab[lab] += 1; sel.append(it)
    items = sel
    print("stratified sample: up to %d walls per label:" % sample, dict(perlab))
bad = 0; t0 = time.time()
for k, (wd, (M0, iw, bu, lab)) in enumerate(items):
    if time.time() - t0 > maxsec: break
    lit = literal_chambers(M0, iw)
    if lit != bu:
        bad += 1
        print("MISMATCH wall", wd.hex()[:8], "BU", len(bu), "literal-twisted", len(lit), "BU-only", len(bu-lit), "lit-only", len(lit-bu))
    if k % 5 == 0: print(k, len(items), "bad", bad, "%.0fs" % (time.time()-t0), flush=True)
print("walls checked", k + 1, "of", len(items), "mismatches", bad)
