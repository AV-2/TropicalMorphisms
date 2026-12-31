"""
deform.py -- the generic deformation step (limit -> classify -> regrow -> FD filter -> cones -> balancing)

For a full-dimensional gluing datum M and an edge t1={u,v} of T:
  1. limit M_0 (contract t1, ~_{w0} = join(~_u,~_v));  genus drop -> boundary face, skipped
  2. classify the wall (H(M_0) trivalent, or exactly one 4-valent vertex)
  3. enumerate ALL regrowths of w0 into an edge t1'={u',v'} (sheet-free blow-ups, see blowup.py)
  4. keep the full-dimensional candidates (H trivalent of genus g, det A != 0)
  5. record the adjacent cones in fixed coordinates and check the balancing conditions.
"""
import os
import time
from collections import defaultdict
from itertools import product

import random
from math import gcd
from flint import fmpz_mat
from tmcore import (PartTable, GD, GG, build_graph, compute_core, compute_H, analyze_graph, genus_of,
                    is_trivalent_H, row_numerators, scale_rows, int_det, int_rank, canon_morphism, canon_reduced,
                    canon_H, r_values, check_properties, lcm_upto)
from blowup import local_options, dtm_to_gd, thetas


def claim_wall(tab, h):
    """lock-free 'seen' table of 64-bit fingerprints (races only cause redundant work).  Returns True if the
    wall was already present, else inserts it and returns False."""
    size = len(tab)
    key = int.from_bytes(h[:8], "little") or 1
    mask = size - 1
    i = key & mask
    for _ in range(64):
        v = tab[i]
        if v == key:
            return True
        if v == 0:
            tab[i] = key
            return False
        i = (i + 1) & mask
    return False


_clock = time.process_time if os.environ.get('TM_CPU') else time.perf_counter


class TT:
    """plain tree (used for regrown trees)"""
    __slots__ = ("nv", "ne", "ends", "_inc")

    def __init__(self, nv, ne, ends):
        self.nv = nv
        self.ne = ne
        self.ends = ends
        self._inc = None

    def inc(self):
        if self._inc is None:
            inc = [[] for _ in range(self.nv)]
            for t, (a, b) in enumerate(self.ends):
                inc[a].append(t)
                inc[b].append(t)
            self._inc = inc
        return self._inc

    def leaves(self):
        return sum(1 for l in self.inc() if len(l) == 1)


class Ctx:
    def __init__(self, g, prune_cm=True, dng=True, diag=False, reduced=True, walltab=None, recheck=0.0):
        self.g = g
        self.d = g // 2 + 1
        self.PT = PartTable.get(self.d)
        self.L = lcm_upto(self.d)
        self.prune_cm = prune_cm        # prune by change-minimality at u', v'
        self.dng = dng                  # prune by dangling-no-glue (dangling bins/edges have m=1)
        self.diag = diag
        self.reduced = reduced          # canonical form on T and the 2-core only (valid under dangling-no-glue)
        self.walltab = walltab          # shared table (memoryview of uint64) of already processed walls, or None
        self.recheck = recheck          # probability of re-processing an already processed wall (consistency check)
        self.rng = random.Random(12345)
        self.memo = {}
        self.seen = set()               # digests already reported by this worker
        self.seen_wall = set()
        self.tm = defaultdict(float)    # timing breakdown
        self.cnt = defaultdict(int)     # counters

    def canon(self, T, G):
        return canon_reduced(T, G) if self.reduced else canon_morphism(T, G)


# --------------------------------------------------------------------------
# step 1: limit (contract t1, join the partitions above u and v)
# --------------------------------------------------------------------------
def limit(M, t1, PT):
    a, b = M.ends[t1]
    nv, ne = M.nv, M.ne
    vmap = [None] * nv
    k = 0
    for v in range(nv):
        if v == b:
            continue
        vmap[v] = k
        k += 1
    vmap[b] = vmap[a]
    iw = vmap[a]
    ends0 = []
    pe0 = []
    for t in range(ne):
        if t == t1:
            continue
        x, y = M.ends[t]
        ends0.append((vmap[x], vmap[y]))
        pe0.append(M.pe[t])
    pv0 = [None] * (nv - 1)
    for v in range(nv):
        if v == b:
            continue
        pv0[vmap[v]] = M.pv[v]
    pv0[iw] = PT.join[M.pv[a]][M.pv[b]]
    M0 = GD(M.d, nv - 1, ne - 1, ends0, pv0, pe0)
    return M0, iw


# --------------------------------------------------------------------------
# step 2: wall analysis
# --------------------------------------------------------------------------
class Wall:
    __slots__ = ("M0", "G0", "iw", "inc_w", "valw", "kind", "rowsL0", "row_of_edge", "R0", "label", "A4edges",
                 "A_list", "chw", "special", "fine", "r0", "dd")


def wall_stage1(ctx, M0, iw):
    """cheap part of the wall analysis: the graph G_0 and its 2-core (enough for the canonical form)"""
    W = Wall()
    W.M0 = M0
    W.iw = iw
    G0 = build_graph(M0, ctx.PT)
    compute_core(G0)
    W.G0 = G0
    W.inc_w = M0.inc()[iw]
    W.valw = len(W.inc_w)
    return W


def wall_stage2(ctx, W):
    """H(M_0), classification, rows of the limit matrix, special vertex label"""
    g = ctx.g
    G0 = W.G0
    M0 = W.M0
    iw = W.iw
    compute_H(G0)
    nE = len(G0.hedges)
    cd = G0.cd
    nvH = len(G0.hv)
    if nE == 3 * g - 3 and nvH == 2 * g - 2 and all(cd[v] == 3 for v in G0.hv):
        W.kind = "T"
    elif nE == 3 * g - 4 and nvH == 2 * g - 3 and sum(1 for v in G0.hv if cd[v] == 4) == 1 \
            and all(cd[v] in (3, 4) for v in G0.hv):
        W.kind = "N"
    else:
        W.kind = "X"
    W.R0 = nE
    W.rowsL0 = row_numerators(G0, M0, ctx.L)
    roe = [-1] * G0.nEG
    for i, (x, y, path) in enumerate(G0.hedges):
        for e in path:
            roe[e] = i
    W.row_of_edge = roe
    r = r_values(M0, G0)
    W.r0 = r
    best = (-1, -1)
    fine = []
    A_list = []
    A4 = None
    for x in range(G0.nvG):
        if G0.vt[x] == iw:
            A_list.append(x)
            nd = cd[x] if G0.alive_v[x] else 0
            if nd > 0:
                fine.append((r[x], nd))
            if G0.alive_v[x] and (r[x], nd) > best:
                best = (r[x], nd)
            if G0.alive_v[x] and nd == 4:
                A4 = x
    W.A_list = A_list
    W.chw = sum(r[x] for x in A_list)
    W.special = best
    W.fine = tuple(sorted(fine, reverse=True))
    W.label = (W.valw, W.kind, best[0], best[1])
    W.A4edges = None
    if W.kind == "N":
        if A4 is None:
            W.kind = "X"
        else:
            es = [e for e in G0.adj[A4] if G0.alive_e[e]]
            es.sort()
            W.A4edges = es
    W.dd = None
    return W


def wall_det_data(ctx, W):
    """per-wall data for computing det A' of every regrowth by a dot product (no 3g-3 sized determinants)"""
    L = ctx.L
    N0 = W.rowsL0
    R0 = W.R0
    ne0 = W.M0.ne
    g0 = []
    for row in N0:
        gg = L
        for x in row:
            if x:
                gg = gcd(gg, x)
        g0.append(gg)
    dd = None
    if W.kind == "T" and R0 == ne0 + 1:
        NT = fmpz_mat(ne0, R0, [N0[i][j] for j in range(ne0) for i in range(R0)])
        X, nullity = NT.nullspace()
        if nullity == 1:
            kappa = [int(X[i, 0]) for i in range(R0)]
            i0 = next(i for i in range(R0) if kappa[i] != 0)
            minor = int_det([N0[i] for i in range(R0) if i != i0])
            cof = -minor if (i0 & 1) else minor
            dd = ("T", kappa, cof, kappa[i0])
    elif W.kind == "N" and R0 == ne0:
        dd = ("N", int_det(N0))
    W.dd = (dd, g0)


# --------------------------------------------------------------------------
# step 3: enumerate regrowths (sheet-free blow-ups)
# --------------------------------------------------------------------------
def splits(k):
    """unordered splits of k positions into (S,S'), |S|<=|S'|<=2, S contains position 0 if |S|=|S'|"""
    out = []
    for Sbits in range(1 << k):
        S = [i for i in range(k) if Sbits >> i & 1]
        Sp = [i for i in range(k) if not (Sbits >> i & 1)]
        if len(S) > len(Sp):
            continue
        if len(S) == len(Sp) and not (Sbits & 1):
            continue
        if len(Sp) > 2:
            continue
        out.append((tuple(S), tuple(Sp)))
    return out


def a_items(W, A, S, Sp):
    """items of vertex A for the split: nd edges (flattened in U order, V order) and dangling edges per position"""
    G0 = W.G0
    pos = {t: i for i, t in enumerate(W.inc_w)}
    nd = defaultdict(list)
    dg = defaultdict(list)
    for e in sorted(G0.adj[A]):
        i = pos[G0.et[e]]
        (nd if G0.alive_e[e] else dg)[i].append(e)
    usig = tuple(tuple(G0.em[e] for e in nd[i]) for i in S)
    vsig = tuple(tuple(G0.em[e] for e in nd[i]) for i in Sp)
    ndU = [[e for e in nd[i]] for i in S]
    ndV = [[e for e in nd[i]] for i in Sp]
    dgU = [[e for e in dg[i]] for i in S]
    dgV = [[e for e in dg[i]] for i in Sp]
    return usig, vsig, ndU, ndV, dgU, dgV


def gen_combos(optlists, target):
    """all choices of one option per vertex with total rU == target (target None: all)"""
    n = len(optlists)
    if target is None:
        for c in product(*[range(len(o)) for o in optlists]):
            yield c
        return
    rng = []
    for ol in optlists:
        vals = [o.rU for o in ol]
        rng.append((min(vals), max(vals)))
    sufmin = [0] * (n + 1)
    sufmax = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        sufmin[i] = sufmin[i + 1] + rng[i][0]
        sufmax[i] = sufmax[i + 1] + rng[i][1]
    cur = []

    def rec(i, s):
        if i == n:
            if s == target:
                yield tuple(cur)
            return
        for k, o in enumerate(optlists[i]):
            s2 = s + o.rU
            if s2 + sufmin[i + 1] > target or s2 + sufmax[i + 1] < target:
                continue
            cur.append(k)
            yield from rec(i + 1, s2)
            cur.pop()

    yield from rec(0, 0)


def build_regrown(ctx, W, S, Sp, items, combo_opts):
    """build the regrown tree T' and graph G' for a split and a choice of local option per vertex A.
    Returns (Tp, Gp, att) where att maps G_0-edge ids at vertices above w0 to the bin (G'-vertex) they attach to."""
    G0 = W.G0
    M0 = W.M0
    iw = W.iw
    nv0 = M0.nv
    ne0 = M0.ne
    vt = list(G0.vt)
    vm = list(G0.vm)
    ex = list(G0.ex)
    ey = list(G0.ey)
    et = list(G0.et)
    em = list(G0.em)
    att = {}
    inc_w = W.inc_w
    # tree
    Sedges = set(inc_w[i] for i in S)
    ends = list(M0.ends)
    vnew = nv0
    for e in inc_w:
        if e in Sedges:
            continue
        a, b = ends[e]
        ends[e] = (vnew if a == iw else a, vnew if b == iw else b)
    ends.append((iw, vnew))
    Tp = TT(nv0 + 1, ne0 + 1, ends)
    for A, o, it in zip(W.A_list, combo_opts, items):
        usig, vsig, ndU, ndV, dgU, dgV = it
        th = o.theta
        nU, nV = th.nU, th.nV
        ids = [0] * (nU + nV)
        for b in range(nU + nV):
            if b == 0:
                ids[b] = A
                vt[A] = iw
                vm[A] = th.muU[0]
            else:
                ids[b] = len(vt)
                if b < nU:
                    vt.append(iw)
                    vm.append(th.muU[b])
                else:
                    vt.append(vnew)
                    vm.append(th.muV[b - nU])
        # make sure bin 0 is a U bin with the right margin
        # (bins 0..nU-1 are U bins, nU.. are V bins)
        # nd items
        j = 0
        for pi, lst in enumerate(ndU):
            caps = list(th.muU)
            for e in lst:
                b = o.uassign[j]
                j += 1
                caps[b] -= em[e]
                binid = ids[b]
                att[e] = binid
                if ex[e] == A:
                    ex[e] = binid
                else:
                    ey[e] = binid
            # dangling fillers of this position
            dl = dgU[pi]
            k = 0
            for b in range(nU):
                for _ in range(caps[b]):
                    e = dl[k]
                    k += 1
                    binid = ids[b]
                    if ex[e] == A:
                        ex[e] = binid
                    else:
                        ey[e] = binid
            assert k == len(dl), "dangling filler count mismatch"
        j = 0
        for pi, lst in enumerate(ndV):
            caps = list(th.muV)
            for e in lst:
                b = o.vassign[j]
                j += 1
                caps[b] -= em[e]
                binid = ids[nU + b]
                att[e] = binid
                if ex[e] == A:
                    ex[e] = binid
                else:
                    ey[e] = binid
            dl = dgV[pi]
            k = 0
            for b in range(nV):
                for _ in range(caps[b]):
                    e = dl[k]
                    k += 1
                    binid = ids[nU + b]
                    if ex[e] == A:
                        ex[e] = binid
                    else:
                        ey[e] = binid
            assert k == len(dl), "dangling filler count mismatch"
        for (iu, iv, w) in th.edges:
            ex.append(ids[iu])
            ey.append(ids[nU + iv])
            et.append(ne0)
            em.append(w)
    Gp = GG()
    Gp.nvG = len(vt)
    Gp.nEG = len(ex)
    Gp.vt = vt
    Gp.vm = vm
    Gp.ex = ex
    Gp.ey = ey
    Gp.et = et
    Gp.em = em
    return Tp, Gp, att


# --------------------------------------------------------------------------
# step 4: evaluate a candidate
# --------------------------------------------------------------------------
class Chamber:
    __slots__ = ("Tp", "Gp", "att", "ctype", "newcol", "sign", "mult", "detB", "D", "lT", "ds_native",
                 "digest", "anomaly", "is_self", "key", "S", "relcert", "amap")


def resolution_type(W, Gp, att):
    """pairing of the four non-dangling G_0-edges at the 4-valent vertex A according to the H'-vertex at
    which they end (following the H'-edge into the blow-up of A).  type 1/2/3 (I/II/III): the first edge is
    paired with the 2nd/3rd/4th"""
    nEG0 = W.G0.nEG
    four = W.A4edges
    abins = set(att[e] for e in four)
    # all bins of the blow-up of A: the G'-vertices of the connected piece above {u',t1',v'} containing abins
    # (the edges above t1' of that piece); computed from the new edges
    adjn = defaultdict(list)
    for e in range(nEG0, Gp.nEG):
        adjn[Gp.ex[e]].append(Gp.ey[e])
        adjn[Gp.ey[e]].append(Gp.ex[e])
    comp = set()
    stack = list(abins)
    while stack:
        x = stack.pop()
        if x in comp:
            continue
        comp.add(x)
        stack.extend(adjn[x])
    ends = {}
    for (x, y, path) in Gp.hedges:
        orig = [k for k, e in enumerate(path) if e < nEG0]
        if not orig:
            continue
        for e in four:
            if e in path:
                k = path.index(e)
                if k == orig[0] and x in comp and (k != orig[-1] or y not in comp):
                    ends[e] = x
                elif k == orig[-1] and y in comp:
                    ends[e] = y
                elif k == orig[0] and x in comp:
                    ends[e] = x
    if len(ends) != 4:
        return None
    vs = [ends[e] for e in four]
    if len(set(vs)) != 2 or vs.count(vs[0]) != 2:
        return None
    for j in (1, 2, 3):
        if vs[j] == vs[0]:
            return j
    return None


def eval_candidate(ctx, W, S, Tp, Gp, att):
    """Return Chamber if the regrown morphism is full dimensional (trivalent H of genus g, det != 0)."""
    g = ctx.g
    L = ctx.L
    t0 = _clock()
    compute_core(Gp)
    compute_H(Gp)
    ctx.tm["eval_graph"] += _clock() - t0
    if not is_trivalent_H(Gp, g):
        ctx.cnt["local_trivalent_mismatch"] += 1
        return None
    t0 = _clock()
    ne0 = Tp.ne - 1      # t1' has index ne0
    nrows = 3 * g - 3
    nEG0 = W.G0.nEG
    R0 = W.R0
    roe = W.row_of_edge
    native = row_numerators(Gp, Tp, L)
    amap = [None] * nrows
    anomaly = []
    h1 = None
    used = [False] * (R0 + 1)
    for i, (x, y, path) in enumerate(Gp.hedges):
        r = None
        anyold = False
        for e in path:
            if e < nEG0:
                anyold = True
                rr = roe[e]
                if rr < 0:
                    anomaly.append("H'-edge contains a G-edge dangling in G0")
                elif r is None:
                    r = rr
                elif r != rr:
                    anomaly.append("H'-edge maps to two H0-edges")
        if not anyold:
            if W.kind == "N" and h1 is None:
                r = R0
                h1 = i
            else:
                anomaly.append("H'-edge entirely above t1'")
        if r is None:
            r = -1
        amap[i] = r
        if r >= 0:
            if used[r]:
                anomaly.append("two H'-edges map to the same H0-edge")
            used[r] = True
    expected_rows = R0 + (1 if W.kind == "N" else 0)
    if not all(used[:expected_rows]):
        anomaly.append("H'-edges do not cover H0-edges")
    if not anomaly:
        fixed = [None] * nrows
        for i in range(nrows):
            row = native[i]
            fixed[amap[i]] = [row[ne0]] + row[:ne0]
        for r in range(R0):
            if fixed[r][1:] != W.rowsL0[r]:
                anomaly.append("limit-matrix mismatch row %d" % r)
                break
        if W.kind == "N" and any(fixed[R0][1:]):
            anomaly.append("h1 row has entries outside t1' column")
        use_rows = fixed
    else:
        use_rows = [[row[ne0]] + row[:ne0] for row in native]
    detB = None
    if not anomaly:
        if W.dd is None:
            wall_det_data(ctx, W)
        dd, g0 = W.dd
        if dd is not None:
            newcol = [r[0] for r in use_rows]
            if dd[0] == "T":
                _, kappa, cof, k0 = dd
                dot = 0
                for k, c in zip(kappa, newcol):
                    dot += k * c
                num = cof * dot
                detN = num // k0 if num % k0 == 0 else None
            else:
                detN = (newcol[R0] * dd[1]) * (-1 if (R0 & 1) else 1)
            if detN is not None:
                if detN == 0:
                    ctx.tm["det"] += _clock() - t0
                    ctx.cnt["det_zero"] += 1
                    if ctx.diag:
                        B, D, ds = scale_rows(use_rows, L)
                        assert int_det(B) == 0, "dot-product determinant says 0, direct determinant disagrees"
                    return None
                ds = [L // gcd(g0[i], newcol[i]) for i in range(R0)]
                if W.kind == "N":
                    ds.append(L // gcd(L, newcol[R0]))
                D = 1
                for x in ds:
                    D *= x
                num2 = D * detN
                den2 = L ** nrows
                if num2 % den2 == 0:
                    detB = num2 // den2
                    if ctx.diag:
                        B2, D2, ds2 = scale_rows(use_rows, L)
                        assert int_det(B2) == detB and D2 == D and ds2 == ds, "dot-product determinant mismatch"
    if detB is None:
        ctx.cnt["det_direct"] += 1
        B, D, ds = scale_rows(use_rows, L)
        detB = int_det(B)
    ctx.tm["det"] += _clock() - t0
    if detB == 0:
        return None
    ch = Chamber()
    ch.Tp = Tp
    ch.Gp = Gp
    ch.att = att
    ch.S = S
    ch.detB = detB
    ch.D = D
    ch.lT = Tp.leaves()
    ch.sign = 1 if detB > 0 else -1
    if abs(detB) % (1 << ch.lT) == 0:
        ch.mult = abs(detB) >> ch.lT
    else:
        ch.mult = 0
        anomaly.append("Mult not an integer (det(B)=%d, l(T)=%d)" % (detB, ch.lT))
    ch.anomaly = anomaly
    ch.newcol = tuple(r[0] for r in use_rows)
    ch.ds_native = None
    if not anomaly or True:
        # ds in native order of H' edges
        dsn = [0] * nrows
        if not anomaly:
            for i in range(nrows):
                dsn[i] = ds[amap[i]]
        else:
            dsn = ds
        ch.ds_native = dsn
    ch.ctype = None
    if W.kind == "N" and not anomaly:
        ch.ctype = resolution_type(W, Gp, att)
        if ch.ctype is None:
            anomaly.append("resolution type undetermined")
    ch.digest = None
    ch.is_self = False
    ch.relcert = None
    ch.amap = amap
    ch.key = (S, ch.ctype, ch.newcol)
    return ch


def relative_digest(ctx, W, ch):
    """canonical form of the morphism relative to the labelled T' (T-edges individually coloured) and the
    rows of H(M_0) (non-dangling G'-edges coloured by the row of their H'-edge): isomorphisms of this
    coloured structure are exactly the isomorphisms of regrowths inducing the identity on E(T_0) and E(H)."""
    Gp = ch.Gp
    erow = [-1] * Gp.nEG
    for i, (x, y, path) in enumerate(Gp.hedges):
        r = ch.amap[i]
        for e in path:
            erow[e] = r
    tcol = list(range(ch.Tp.ne))
    return canon_morphism(ch.Tp, Gp, tcol=tcol, gcol=erow)


# --------------------------------------------------------------------------
# full deformation step for one edge
# --------------------------------------------------------------------------
class EdgeResult:
    __slots__ = ("status", "W", "chambers", "wall_digest", "groups", "balanced", "bal_detail", "ncand",
                 "nfd", "self_found", "anomalies", "label", "kind", "valw", "uniq", "n_spec", "balanced_spec",
                 "bal_detail_spec", "recheck")


def deform_edge(ctx, M, t1, self_digest):
    g = ctx.g
    PT = ctx.PT
    res = EdgeResult()
    res.anomalies = []
    t0 = _clock()
    M0, iw = limit(M, t1, PT)
    genus0 = genus_of(M0, PT)
    if genus0 < g:
        res.status = "drop"
        ctx.tm["limit"] += _clock() - t0
        res.label = None
        res.valw = len(M0.inc()[iw])
        return res
    if genus0 != g:
        res.anomalies.append("genus of limit %d != g" % genus0)
    W = wall_stage1(ctx, M0, iw)
    ctx.tm["limit"] += _clock() - t0
    t0 = _clock()
    wd = ctx.canon(M0, W.G0)
    ctx.tm["canon"] += _clock() - t0
    res.wall_digest = wd
    res.W = W
    res.valw = W.valw
    res.recheck = False
    res.label = (W.valw,)
    if ctx.walltab is not None:
        if claim_wall(ctx.walltab, wd):
            if ctx.rng.random() >= ctx.recheck:
                res.status = "skip"
                return res
            res.recheck = True
    t0 = _clock()
    wall_stage2(ctx, W)
    ctx.tm["limit"] += _clock() - t0
    res.label = W.label
    res.kind = W.kind
    res.status = "ok"
    if W.kind == "X":
        res.anomalies.append("unexpected wall type: |E(H0)|=%d, vertices %d" % (len(W.G0.hedges), len(W.G0.hv)))
    chambers = []
    ncand = 0
    k = W.valw
    for (S, Sp) in splits(k):
        lu = len(S) + 1
        lv = len(Sp) + 1
        t0 = _clock()
        items = []
        optlists = []
        ok = True
        for A in W.A_list:
            it = a_items(W, A, S, Sp)
            items.append(it)
            usig, vsig = it[0], it[1]
            # dangling items must have m=1 (dangling-no-glue holds in limits of FD morphisms)
            G0 = W.G0
            if ctx.dng:
                for e in G0.adj[A]:
                    if not G0.alive_e[e] and G0.em[e] != 1:
                        res.anomalies.append("limit violates dangling-no-glue")
                        ok = False
            opts = local_options(ctx.memo, G0.vm[A], usig, vsig, ctx.dng)
            if not opts:
                ok = False
                break
            optlists.append(opts)
        if not ok:
            ctx.tm["enum"] += _clock() - t0
            continue
        target = (3 - lu) if ctx.prune_cm else None
        combos = list(gen_combos(optlists, target))
        ctx.tm["enum"] += _clock() - t0
        for combo in combos:
            ncand += 1
            t0 = _clock()
            Tp, Gp, att = build_regrown(ctx, W, S, Sp, items, [optlists[i][c] for i, c in enumerate(combo)])
            ctx.tm["regrow"] += _clock() - t0
            ch = eval_candidate(ctx, W, S, Tp, Gp, att)
            if ch is not None:
                chambers.append(ch)
    res.ncand = ncand
    res.nfd = len(chambers)
    # canonical forms of the FD candidates and of the wall
    t0 = _clock()
    nself = 0
    for ch in chambers:
        ch.digest = ctx.canon(ch.Tp, ch.Gp)
        ch.is_self = (ch.digest == self_digest)
        if ch.is_self:
            nself += 1
    res.self_found = nself
    if nself < 1:
        res.anomalies.append("the original morphism was not regrown")
    ctx.tm["canon"] += _clock() - t0
    groups = defaultdict(list)
    for ch in chambers:
        groups[ch.key].append(ch)
    res.chambers = chambers
    res.groups = groups
    # distinct chambers (multiset c*(M_0)): regrowths with the same split, type and new column are the same
    # chamber if they are isomorphic relative to the labelled T' and the rows of H(M_0); otherwise distinct.
    uniq = []
    for key, lst in groups.items():
        if len(lst) == 1:
            uniq.append(lst[0])
            continue
        t0 = _clock()
        sub = {}
        for c in lst:
            c.relcert = relative_digest(ctx, W, c)
            if c.relcert not in sub:
                sub[c.relcert] = c
        ctx.tm["canon"] += _clock() - t0
        if len(sub) > 1:
            ctx.cnt["same_cone_distinct_chambers"] += 1
            res.anomalies.append("same cone (split,type,newcol) realised by %d relatively non-isomorphic regrowths" % len(sub))
        else:
            ctx.cnt["dupcone_same_chamber"] += 1
        uniq.extend(sub.values())
    res.uniq = uniq
    # the task's rule: a cone is identified by (type, new column) only
    spec = {}
    for ch in chambers:
        spec.setdefault((ch.ctype, ch.newcol), ch)
    res.n_spec = len(spec)
    for ch in chambers:
        if ch.anomaly:
            res.anomalies.append("chamber anomaly: " + "; ".join(ch.anomaly))

    def balance(chs):
        if W.kind == "T":
            s = 0
            for ch in chs:
                s += ch.sign * ch.mult
            return (s == 0), ("sum", s)
        elif W.kind == "N":
            mults = set()
            smults = set()
            tc = defaultdict(int)
            for ch in chs:
                mults.add(ch.mult)
                smults.add(ch.sign * ch.mult)
                tc[ch.ctype] += 1
            ok = (len(mults) == 1) and (tc[1] == tc[2] == tc[3]) and (tc[1] > 0)
            return ok, ("N", sorted(mults), dict(tc), sorted(smults))
        return False, ("X",)

    res.balanced, res.bal_detail = balance(uniq)
    res.balanced_spec, res.bal_detail_spec = balance(list(spec.values()))
    return res
