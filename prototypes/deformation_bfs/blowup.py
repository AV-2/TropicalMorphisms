"""
blowup.py -- sheet-free regrowth of a vertex of the tree at a codimension-1 limit.

WHY SHEET-FREE.  Regrowing w0 -> t1'={u',v'} by choosing new partitions ~_{u'}, ~_{v'}, ~_{t1'}
of a FIXED literal gluing datum M_0 (all other partitions unchanged) misses regrowths whose
realisation needs the sheets of a branch at w0 to be relabelled (a "branch swap", which gives an
isomorphic gluing datum M_0).  Example (g=4, seed (+,+,-,-), edge t1=1): the literal enumeration
finds 1 adjacent cone, the full set has 3.  Isomorphism classes of gluing data = isomorphism
classes of DT-morphisms, so we regrow at the level of the DT-morphism G_0 -> T_0:

   every vertex A of G_0 above w0 is replaced by a tree Theta_A (bipartite: bins above u' and bins
   above v', bin = vertex of G', edges = edges of G' above t1' ) with multiplicities (flows), and
   every G_0-edge e at A (above an edge t of T_0 at w0) is re-attached to a bin above u' (if
   t is on the u'-side) or above v'.  Harmonicity: for each bin C and each T'-edge at its
   T'-vertex, the multiplicities of the edges at C above that T'-edge sum to m(C).

This is equivalent to enumerating all (~_{u'},~_{v'},~_{t1'}) over all sheet relabellings of the
branches, without the redundancy.  Non-dangling edges ("items") are labelled; dangling edges are
interchangeable fillers (dangling-no-glue: m=1, and all dangling subtrees above an edge are copies
of the branch).
"""
from collections import defaultdict
from itertools import permutations, product
from tmcore import PartTable

# --------------------------------------------------------------------------
# weighted bipartite trees (Theta) with total weight m
# --------------------------------------------------------------------------


def _canon_theta(muU, muV, edges):
    nU, nV = len(muU), len(muV)
    best = None
    for pu in permutations(range(nU)):
        mu_ = tuple(muU[pu.index(i)] for i in range(nU))   # new index i holds old pu.index(i)
        for pv in permutations(range(nV)):
            mv_ = tuple(muV[pv.index(i)] for i in range(nV))
            es = tuple(sorted((pu[iu], pv[iv], w) for (iu, iv, w) in edges))
            key = (mu_, mv_, es)
            if best is None or key < best:
                best = key
    return best


class Theta:
    __slots__ = ("muU", "muV", "edges", "nU", "nV", "adj", "baseU", "baseV", "auts", "allones")


_THETA_CACHE = {}


def thetas(m):
    """all weighted bipartite trees (U-side bins, V-side bins, edges with positive integer weights)
    with margins summing to m on each side, up to relabelling of bins"""
    r = _THETA_CACHE.get(m)
    if r is not None:
        return r
    PT = PartTable.get(m)
    seen = {}
    out = []
    for pu in range(PT.n):
        for pv in range(PT.n):
            if PT.join[pu][pv] != PT.single:
                continue
            pt = PT.meet[pu][pv]
            if PT.nb[pt] != PT.nb[pu] + PT.nb[pv] - 1:
                continue
            muU = PT.sizes[pu]
            muV = PT.sizes[pv]
            edges = []
            for mask in PT.masks[pt]:
                s = PT.low[mask]
                edges.append((PT.rgs[pu][s], PT.rgs[pv][s], PT.pc[mask]))
            key = _canon_theta(muU, muV, edges)
            if key in seen:
                continue
            seen[key] = True
            th = Theta()
            th.muU, th.muV, th.edges = key
            th.nU, th.nV = len(th.muU), len(th.muV)
            nb = th.nU + th.nV
            adj = [[] for _ in range(nb)]
            fsU = [0] * th.nU
            fsV = [0] * th.nV
            for (iu, iv, w) in th.edges:
                adj[iu].append(th.nU + iv)
                adj[th.nU + iv].append(iu)
                fsU[iu] += w - 1
                fsV[iv] += w - 1
            th.adj = adj
            th.baseU = [2 * (th.muU[i] - 1) - fsU[i] for i in range(th.nU)]
            th.baseV = [2 * (th.muV[i] - 1) - fsV[i] for i in range(th.nV)]
            th.allones = all(x == 1 for x in th.muU) and all(x == 1 for x in th.muV)
            # automorphisms (as permutations of U-bins and V-bins)
            auts = []
            eset = sorted(th.edges)
            for pu_ in permutations(range(th.nU)):
                if any(th.muU[pu_[i]] != th.muU[i] for i in range(th.nU)):
                    continue
                for pv_ in permutations(range(th.nV)):
                    if any(th.muV[pv_[i]] != th.muV[i] for i in range(th.nV)):
                        continue
                    if sorted((pu_[iu], pv_[iv], w) for (iu, iv, w) in th.edges) == eset:
                        auts.append((pu_, pv_))
            th.auts = auts
            out.append(th)
    _THETA_CACHE[m] = out
    return out


# --------------------------------------------------------------------------
# local options for one vertex A of G_0 above w0
# --------------------------------------------------------------------------
class LocalOpt:
    __slots__ = ("theta", "ubins", "vbins", "uassign", "vassign", "rU", "rV", "cntU", "cntV", "alive")


def _side_assign(mu, base, sig):
    """sig: tuple (per position on this side) of tuples of nd item sizes.  Enumerate all assignments of
    the items to bins such that for each position the item sizes at a bin sum to <= margin.
    Returns list of (flat assignment tuple, r-values per bin, item count per bin)."""
    nb = len(mu)
    per_pos = []
    for sizes in sig:
        opts = []
        k = len(sizes)

        def rec(j, cap, cur):
            if j == k:
                opts.append(tuple(cur))
                return
            s = sizes[j]
            for b in range(nb):
                if cap[b] >= s:
                    cap[b] -= s
                    cur.append(b)
                    rec(j + 1, cap, cur)
                    cur.pop()
                    cap[b] += s

        rec(0, list(mu), [])
        per_pos.append(opts)
    res = []
    flat_sizes = [s for sizes in sig for s in sizes]
    for combo in product(*per_pos) if per_pos else [()]:
        flat = tuple(b for part in combo for b in part)
        r = list(base)
        cnt = [0] * nb
        for j, b in enumerate(flat):
            r[b] -= flat_sizes[j] - 1
            cnt[b] += 1
        if min(r) < 0:
            continue
        res.append((flat, tuple(r), tuple(cnt)))
    if not sig:
        r = tuple(base)
        if min(r) >= 0:
            res = [((), r, tuple([0] * nb))]
        else:
            res = []
    return res


def local_options(memo, mA, usig, vsig, dng=True):
    """all admissible blow-ups of a vertex with multiplicity mA.
    usig / vsig: tuple over the positions attached to u' / v' of tuples of nd-item sizes.
    Options satisfy: RH at every bin, every non-dangling bin has non-dangling degree 2 or 3
    (so that the resulting H is trivalent), and (dng) dangling bins/edges have multiplicity 1."""
    key = (mA, usig, vsig, dng)
    r = memo.get(key)
    if r is not None:
        return r
    nitems = sum(len(s) for s in usig) + sum(len(s) for s in vsig)
    out = []
    seen = set()
    for ti, th in enumerate(thetas(mA)):
        nU, nV = th.nU, th.nV
        nbins = nU + nV
        if nitems == 0 and dng and not th.allones:
            continue
        Uopts = _side_assign(th.muU, th.baseU, usig)
        if not Uopts:
            continue
        Vopts = _side_assign(th.muV, th.baseV, vsig)
        if not Vopts:
            continue
        mus = th.muU + th.muV
        adj = th.adj
        for (ua, ur, ucnt) in Uopts:
            for (va, vr, vcnt) in Vopts:
                cnt = ucnt + vcnt
                # Steiner subtree of bins carrying non-dangling items
                if nitems:
                    deg = [len(a) for a in adj]
                    alive = [True] * nbins
                    stack = [x for x in range(nbins) if deg[x] <= 1 and cnt[x] == 0]
                    while stack:
                        x = stack.pop()
                        if not alive[x]:
                            continue
                        alive[x] = False
                        for y in adj[x]:
                            if alive[y]:
                                deg[y] -= 1
                                if deg[y] <= 1 and cnt[y] == 0:
                                    stack.append(y)
                    ok = True
                    for x in range(nbins):
                        if alive[x]:
                            ndd = cnt[x] + sum(1 for y in adj[x] if alive[y])
                            if ndd < 2 or ndd > 3:
                                ok = False
                                break
                    if not ok:
                        continue
                    if dng:
                        for x in range(nbins):
                            if not alive[x] and mus[x] != 1:
                                ok = False
                                break
                        if ok:
                            for (iu, iv, w) in th.edges:
                                if w != 1 and not (alive[iu] and alive[nU + iv]):
                                    ok = False
                                    break
                        if not ok:
                            continue
                    al = tuple(alive)
                else:
                    al = tuple([False] * nbins)
                # canonical form under automorphisms of theta
                best = (ua, va)
                for (pu_, pv_) in th.auts:
                    ua2 = tuple(pu_[b] for b in ua)
                    va2 = tuple(pv_[b] for b in va)
                    if (ua2, va2) < best:
                        best = (ua2, va2)
                k2 = (ti, best)
                if k2 in seen:
                    continue
                seen.add(k2)
                o = LocalOpt()
                o.theta = th
                o.ubins = th.muU
                o.vbins = th.muV
                o.uassign = ua
                o.vassign = va
                o.rU = sum(ur)
                o.rV = sum(vr)
                o.cntU = ucnt
                o.cntV = vcnt
                o.alive = al
                out.append(o)
    memo[key] = out
    return out


# --------------------------------------------------------------------------
# DT-morphism -> gluing datum (Construction cons-dtmor-to-gd)
# --------------------------------------------------------------------------
def dtm_to_gd(T, G, d, PT, GDcls):
    nv, ne = T.nv, T.ne
    nvG, nEG = G.nvG, G.nEG
    vcls = [[] for _ in range(nv)]
    for x in range(nvG):
        vcls[G.vt[x]].append(x)
    ecls = [[] for _ in range(ne)]
    for e in range(nEG):
        ecls[G.et[e]].append(e)
    adjG = [[] for _ in range(nvG)]
    for e in range(nEG):
        adjG[G.ex[e]].append(e)
        adjG[G.ey[e]].append(e)
    chiV = [0] * nvG
    chiE = [0] * nEG
    root = 0
    nxt = 0
    for x in vcls[root]:
        chiV[x] = ((1 << G.vm[x]) - 1) << nxt
        nxt += G.vm[x]
    assert nxt == d, "root fibre does not have degree d"
    visited = {root}
    stack = [root]
    inc = T.inc()
    ends = T.ends
    while stack:
        x = stack.pop()
        for t in inc[x]:
            a, b = ends[t]
            y = b if a == x else a
            if y in visited:
                continue
            visited.add(y)
            for X in vcls[x]:
                avail = chiV[X]
                for e in adjG[X]:
                    if G.et[e] != t:
                        continue
                    sz = G.em[e]
                    take = 0
                    for _ in range(sz):
                        low = avail & -avail
                        take |= low
                        avail ^= low
                    chiE[e] = take
                assert avail == 0, "balancing violated"
            for Y in vcls[y]:
                chiV[Y] = 0
            for e in ecls[t]:
                Y = G.ex[e] if G.vt[G.ex[e]] == y else G.ey[e]
                chiV[Y] |= chiE[e]
            for Y in vcls[y]:
                assert bin(chiV[Y]).count("1") == G.vm[Y], "vertex multiplicity mismatch"
            stack.append(y)
    pv = []
    for x in range(nv):
        lab = [None] * d
        for k, X in enumerate(vcls[x]):
            m = chiV[X]
            for s in range(d):
                if m >> s & 1:
                    lab[s] = k
        assert None not in lab
        pv.append(PT.norm(lab))
    pe = []
    for t in range(ne):
        lab = [None] * d
        for k, e in enumerate(ecls[t]):
            m = chiE[e]
            for s in range(d):
                if m >> s & 1:
                    lab[s] = k
        assert None not in lab
        pe.append(PT.norm(lab))
    return GDcls(d, nv, ne, list(ends), pv, pe)
