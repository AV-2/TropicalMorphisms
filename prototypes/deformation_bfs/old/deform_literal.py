"""
deform.py -- generic local regrowth (deformation step) around a codimension-1 limit.

For a full-dimensional gluing datum M and an edge t1={u,v} of T:
  1. limit M_0 (contract t1, ~_{w0} = join(~_u,~_v));  genus drop -> boundary face
  2. classify the wall (H(M_0) trivalent or one 4-valent vertex)
  3. enumerate ALL regrowths of w0 into an edge t1'={u',v'} (generic: no case analysis)
  4. keep the full-dimensional candidates (H trivalent of genus g, det A != 0)
  5. record the adjacent cones in fixed coordinates, check balancing.
"""
import time
from collections import defaultdict
from tmcore import (PartTable, GD, build_graph, compute_core, compute_H, analyze_graph, genus_of,
                    is_trivalent_H, row_numerators, scale_rows, int_det, int_rank, canon_morphism,
                    canon_H, r_values, check_properties, lcm_upto)


class Ctx:
    def __init__(self, g, prune_cm=True, general_pt=False, diag=False):
        self.g = g
        self.d = g // 2 + 1
        self.PT = PartTable.get(self.d)
        self.L = lcm_upto(self.d)
        self.prune_cm = prune_cm        # prune by change-minimality at u', v'
        self.general_pt = general_pt    # enumerate every refinement of meet(~u',~v') for ~t1' (validation)
        self.diag = diag
        self.memo = {}
        self.seen = set()               # digests already reported by this worker
        self.seen_wall = set()
        self.tm = defaultdict(float)    # timing breakdown
        self.cnt = defaultdict(int)     # counters
        self.anomalies = []             # list of strings (with datum blobs)


# --------------------------------------------------------------------------
# step 1: limit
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
    emap = []
    ends0 = []
    pe0 = []
    Su = []
    Sv = []
    for t in range(ne):
        if t == t1:
            continue
        x, y = M.ends[t]
        new = len(emap)
        ends0.append((vmap[x], vmap[y]))
        pe0.append(M.pe[t])
        emap.append(t)
        if x == a or y == a:
            Su.append(new)
        if x == b or y == b:
            Sv.append(new)
    pv0 = [None] * (nv - 1)
    for v in range(nv):
        if v == b:
            continue
        pv0[vmap[v]] = M.pv[v]
    pv0[iw] = PT.join[M.pv[a]][M.pv[b]]
    M0 = GD(M.d, nv - 1, ne - 1, ends0, pv0, pe0)
    info = dict(iw=iw, pu=M.pv[a], pvv=M.pv[b], pt=M.pe[t1], Su=Su, Sv=Sv, emap=emap)
    return M0, info


# --------------------------------------------------------------------------
# step 2: wall analysis
# --------------------------------------------------------------------------
class Wall:
    __slots__ = ("M0", "G0", "iw", "valw", "kind", "rowsL0", "row0", "R0", "label", "A4edges",
                 "chw", "special", "fine")


def analyze_wall(ctx, M0, iw):
    g = ctx.g
    d = ctx.d
    PT = ctx.PT
    W = Wall()
    W.M0 = M0
    W.iw = iw
    G0 = analyze_graph(M0, PT)
    W.G0 = G0
    inc = M0.inc()
    W.valw = len(inc[iw])
    nE = len(G0.hedges)
    cd = G0.cd
    nvH = len(G0.hv)
    if nE == 3 * g - 3 and nvH == 2 * g - 2 and all(cd[v] == 3 for v in G0.hv):
        W.kind = "T"
    elif nE == 3 * g - 4 and nvH == 2 * g - 3 and sum(1 for v in G0.hv if cd[v] == 4) == 1 \
            and all(cd[v] in (3, 4) for v in G0.hv):
        W.kind = "N"
    else:
        W.kind = "X"   # unexpected
    W.R0 = nE
    W.rowsL0 = row_numerators(G0, M0, ctx.L)
    row0 = {}
    sh = 1 << d
    for i, (x, y, path) in enumerate(G0.hedges):
        for e in path:
            row0[G0.et[e] * sh + G0.emk[e]] = i
    W.row0 = row0
    # special vertices above w0
    r = r_values(M0, G0)
    best = (-1, -1)
    fine = []
    A4 = None
    for x in range(G0.nvG):
        if G0.vt[x] == iw:
            nd = cd[x] if G0.alive_v[x] else 0
            if nd > 0:
                fine.append((r[x], nd))
            if G0.alive_v[x] and (r[x], nd) > best:
                best = (r[x], nd)
            if G0.alive_v[x] and nd == 4:
                A4 = x
    W.chw = sum(r[x] for x in range(G0.nvG) if G0.vt[x] == iw)
    W.special = best
    W.fine = tuple(sorted(fine, reverse=True))
    W.label = (W.valw, W.kind, best[0], best[1])
    if W.kind == "N":
        # the 4 non-dangling edges at the 4-valent vertex A (must lie above w0)
        if A4 is None:
            W.kind = "X"
            W.A4edges = None
        else:
            es = [e for e in G0.adj[A4] if G0.alive_e[e]]
            es.sort(key=lambda e: (G0.et[e], G0.emk[e]))
            W.A4edges = [(G0.et[e], G0.emk[e]) for e in es]
    else:
        W.A4edges = None
    return W


# --------------------------------------------------------------------------
# step 3: enumerate regrowths
# --------------------------------------------------------------------------
def enum_regrowths(ctx, Pw, qs):
    """All regrowths of a vertex w0 with partition Pw and incident edge partitions qs (tuple, positional).
    Returns list of (Spos tuple, pu, pv, pt): S = positions of incident edges attached to u' (|S| <= |S'|,
    and position 0 in S when sizes are equal), partitions of u', v', t1'."""
    key = (Pw, qs, ctx.prune_cm, ctx.general_pt)
    r = ctx.memo.get(key)
    if r is not None:
        return r
    PT = ctx.PT
    d = ctx.d
    nb = PT.nb
    refines = PT.refines
    join = PT.join
    meet = PT.meet
    k = len(qs)
    out = []
    nw = nb[Pw]
    for Sbits in range(1 << k):
        S = [i for i in range(k) if Sbits >> i & 1]
        Sp = [i for i in range(k) if not (Sbits >> i & 1)]
        if len(S) > len(Sp):
            continue
        if len(S) == len(Sp) and not (Sbits & 1):
            continue
        if len(Sp) > 2 or len(S) > 2:
            continue
        lu = len(S) + 1
        lv = len(Sp) + 1
        loU = PT.discrete
        for i in S:
            loU = join[loU][qs[i]]
        loV = PT.discrete
        for i in Sp:
            loV = join[loV][qs[i]]
        candU = PT.interval(loU, Pw)
        candV = PT.interval(loV, Pw)
        cu = d * (lu - 2) + 3 - lu - sum(nb[qs[i]] for i in S)
        cv = d * (lv - 2) + 3 - lv - sum(nb[qs[i]] for i in Sp)
        byV = defaultdict(list)
        if ctx.prune_cm:
            for pv in candV:
                byV[2 * nb[pv] + cv].append(pv)
        for pu in candU:
            if ctx.prune_cm:
                nt = 2 * nb[pu] + cu
                lst = byV.get(nt, ())
            else:
                nt = None
                lst = candV
            nbu = nb[pu]
            for pv in lst:
                if join[pu][pv] != Pw:
                    continue
                pt = meet[pu][pv]
                # genus preserved: the graph above each block of w0 is a tree
                if nb[pt] != nbu + nb[pv] - nw:
                    continue
                if ctx.prune_cm and nb[pt] != nt:
                    continue
                # Riemann-Hurwitz at u' and v' (per block)
                ok = True
                ktu = PT.kvec(pt, pu)
                sz = PT.sizes[pu]
                base = [ktu[b] - 2 - sz[b] * (lu - 2) for b in range(len(ktu))]
                for i in S:
                    kv = PT.kvec(qs[i], pu)
                    for b in range(len(kv)):
                        base[b] += kv[b]
                for b in range(len(base)):
                    if base[b] < 0:
                        ok = False
                        break
                if not ok:
                    continue
                ktv = PT.kvec(pt, pv)
                sz = PT.sizes[pv]
                base = [ktv[b] - 2 - sz[b] * (lv - 2) for b in range(len(ktv))]
                for i in Sp:
                    kv = PT.kvec(qs[i], pv)
                    for b in range(len(kv)):
                        base[b] += kv[b]
                for b in range(len(base)):
                    if base[b] < 0:
                        ok = False
                        break
                if not ok:
                    continue
                out.append((tuple(S), pu, pv, pt))
    ctx.memo[key] = out
    return out


def general_pt_check(ctx, Pw, pu, pv, pt_expected):
    """validation helper: enumerate ALL refinements pt of meet(pu,pv) with the per-block count condition
    and return the list of those found (mathematically only meet(pu,pv) can occur)"""
    PT = ctx.PT
    mu = PT.meet[pu][pv]
    res = []
    bw = PT.rgs[Pw]
    for pt in range(PT.n):
        if not PT.refines[pt][mu]:
            continue
        ok = True
        cnt_t = PT.kvec(pt, Pw)
        cnt_u = PT.kvec(pu, Pw)
        cnt_v = PT.kvec(pv, Pw)
        for b in range(len(cnt_t)):
            if cnt_t[b] != cnt_u[b] + cnt_v[b] - 1:
                ok = False
                break
        if ok:
            res.append(pt)
    return res


def regrow(M0, iw, cand):
    Spos, pu, pvv, pt = cand
    inc_w = M0.inc()[iw]
    Sedges = set(inc_w[i] for i in Spos)
    nv0 = M0.nv
    ne0 = M0.ne
    ends = list(M0.ends)
    vnew = nv0
    for e in inc_w:
        if e in Sedges:
            continue
        a, b = ends[e]
        ends[e] = (vnew if a == iw else a, vnew if b == iw else b)
    ends.append((iw, vnew))
    pv = list(M0.pv)
    pv[iw] = pu
    pv.append(pvv)
    pe = list(M0.pe)
    pe.append(pt)
    return GD(M0.d, nv0 + 1, ne0 + 1, ends, pv, pe)


def self_candidate(M0, info):
    iw = info["iw"]
    inc_w = M0.inc()[iw]
    pos = {e: i for i, e in enumerate(inc_w)}
    PSu = tuple(sorted(pos[e] for e in info["Su"]))
    PSv = tuple(sorted(pos[e] for e in info["Sv"]))
    if len(PSu) < len(PSv) or (len(PSu) == len(PSv) and 0 in PSu):
        return (PSu, info["pu"], info["pvv"], info["pt"])
    return (PSv, info["pvv"], info["pu"], info["pt"])


# --------------------------------------------------------------------------
# step 4: evaluate a candidate regrowth
# --------------------------------------------------------------------------
class Chamber:
    __slots__ = ("cand", "Mp", "G", "ctype", "newcol", "sign", "mult", "detB", "D", "lT", "ds_native",
                 "rowsL_native", "digest", "meta", "anomaly", "is_self", "key")


def eval_candidate(ctx, W, cand, Mp, t_det=None):
    """Return Chamber if Mp is full dimensional (trivalent H of genus g, det != 0), else None."""
    g = ctx.g
    PT = ctx.PT
    L = ctx.L
    t0 = time.perf_counter()
    G = analyze_graph(Mp, PT)
    ctx.tm["eval_graph"] += time.perf_counter() - t0
    if not is_trivalent_H(G, g):
        return None
    t0 = time.perf_counter()
    ne0 = Mp.ne - 1      # t1' has index ne0
    d = ctx.d
    sh = 1 << d
    nrows = 3 * g - 3
    native = row_numerators(G, Mp, L)
    row0 = W.row0
    R0 = W.R0
    et = G.et
    emk = G.emk
    amap = [None] * nrows        # native index -> fixed row
    anomaly = []
    h1 = None
    used = [False] * (R0 + 1)
    for i, (x, y, path) in enumerate(G.hedges):
        r = None
        anyold = False
        for e in path:
            if et[e] != ne0:
                anyold = True
                rr = row0.get(et[e] * sh + emk[e])
                if rr is None:
                    anomaly.append("H'-edge has G-edge not non-dangling in G0")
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
    fixed = [None] * nrows
    if not anomaly:
        for i in range(nrows):
            r = amap[i]
            row = native[i]
            fixed[r] = [row[ne0]] + row[:ne0]
        # consistency with the limit matrix
        for r in range(R0):
            if fixed[r][1:] != W.rowsL0[r]:
                anomaly.append("limit-matrix mismatch row %d" % r)
                break
        if W.kind == "N" and any(fixed[R0][1:]):
            anomaly.append("h1 row has entries outside t1' column")
        use_rows = fixed
    else:
        # cannot build fixed coordinates; use native order for the determinant
        use_rows = [[row[ne0]] + row[:ne0] for row in native]
    B, D, ds = scale_rows(use_rows, L)
    detB = int_det(B)
    if t_det is not None:
        ctx.tm["det"] += time.perf_counter() - t0
    if detB == 0:
        return None
    ch = Chamber()
    ch.cand = cand
    ch.Mp = Mp
    ch.G = G
    ch.detB = detB
    ch.D = D
    ch.lT = Mp.leaves()
    ch.sign = 1 if detB > 0 else -1
    if abs(detB) % (1 << ch.lT) == 0:
        ch.mult = abs(detB) >> ch.lT
    else:
        ch.mult = 0
        anomaly.append("Mult not an integer (det(B)=%d, l(T)=%d)" % (detB, ch.lT))
    ch.anomaly = anomaly
    ch.rowsL_native = native
    ch.ds_native = None
    if not anomaly:
        ch.newcol = tuple(use_rows[r][0] for r in range(nrows))
        ds_native = [0] * nrows
        for i in range(nrows):
            ds_native[i] = ds[amap[i]]
        ch.ds_native = ds_native
    else:
        ch.newcol = tuple(r[0] for r in use_rows)
        ch.ds_native = ds
    # resolution type
    ch.ctype = None
    if W.kind == "N" and not anomaly:
        ch.ctype = resolution_type(ctx, W, G, Mp)
        if ch.ctype is None:
            anomaly.append("resolution type undetermined")
    ch.digest = None
    ch.meta = None
    ch.is_self = False
    ch.key = (ch.ctype, ch.newcol)
    return ch


def resolution_type(ctx, W, G, Mp):
    """pairing of the four non-dangling G0-edges at the 4-valent vertex according to which end
    (vertex of G') they attach to; type I/II/III = 1/2/3 according to which edge is paired with the first"""
    ne0 = Mp.ne - 1
    d = ctx.d
    PT = ctx.PT
    sh = 1 << d
    iw = None
    # the T'-vertices that are ends of t1'
    ua, ub = Mp.ends[ne0]
    att = []
    for (t, mask) in W.A4edges:
        # find the edge in G'
        e = None
        for e2 in range(G.eoff[t], G.eoff[t] + PT.nb[Mp.pe[t]]):
            if G.emk[e2] == mask:
                e = e2
                break
        if e is None:
            return None
        x, y = G.ex[e], G.ey[e]
        if G.vt[x] in (ua, ub):
            att.append(x)
        elif G.vt[y] in (ua, ub):
            att.append(y)
        else:
            return None
    # group
    if len(set(att)) != 2:
        return None
    if att.count(att[0]) != 2:
        return None
    for j in (1, 2, 3):
        if att[j] == att[0]:
            return j       # I: e3 with e2, II: e4 with e2, III: e5 with e2
    return None


# --------------------------------------------------------------------------
# full deformation step for one edge
# --------------------------------------------------------------------------
class EdgeResult:
    __slots__ = ("status", "W", "chambers", "wall_digest", "groups", "balanced", "bal_detail", "ncand_num",
                 "ncand_eval", "self_found", "anomalies", "label", "kind", "valw")


def deform_edge(ctx, M, t1, self_digest, want_wall_digest=True):
    g = ctx.g
    PT = ctx.PT
    res = EdgeResult()
    res.anomalies = []
    t0 = time.perf_counter()
    M0, info = limit(M, t1, PT)
    genus0 = genus_of(M0, PT)
    if genus0 < g:
        res.status = "drop"
        ctx.tm["limit"] += time.perf_counter() - t0
        res.label = None
        res.valw = len(M0.inc()[info["iw"]])
        return res
    if genus0 != g:
        res.anomalies.append("genus of limit %d != g" % genus0)
    W = analyze_wall(ctx, M0, info["iw"])
    ctx.tm["limit"] += time.perf_counter() - t0
    res.status = "ok"
    res.W = W
    res.label = W.label
    res.kind = W.kind
    res.valw = W.valw
    if W.kind == "X":
        res.anomalies.append("unexpected wall type: |E(H0)|=%d, vertices %d" % (len(W.G0.hedges), len(W.G0.hv)))
    t0 = time.perf_counter()
    iw = info["iw"]
    inc_w = M0.inc()[iw]
    qs = tuple(M0.pe[e] for e in inc_w)
    cands = enum_regrowths(ctx, M0.pv[iw], qs)
    ctx.tm["enum"] += time.perf_counter() - t0
    res.ncand_num = len(cands)
    selfc = self_candidate(M0, info)
    chambers = []
    nself = 0
    for cand in cands:
        t0 = time.perf_counter()
        Mp = regrow(M0, iw, cand)
        ctx.tm["regrow"] += time.perf_counter() - t0
        ch = eval_candidate(ctx, W, cand, Mp, t_det=True)
        if ch is None:
            continue
        ch.is_self = (cand == selfc)
        if ch.is_self:
            nself += 1
        chambers.append(ch)
    res.ncand_eval = len(chambers)
    res.self_found = nself
    if nself != 1:
        res.anomalies.append("self-regrowth found %d times among FD candidates" % nself)
    # canonical forms for every non-self FD candidate; self gets self_digest
    t0 = time.perf_counter()
    for ch in chambers:
        if ch.is_self:
            ch.digest = self_digest
        else:
            ch.digest = canon_morphism(ch.Mp, ch.G)
    wd = None
    if want_wall_digest:
        wd = canon_morphism(M0, W.G0)
    ctx.tm["canon"] += time.perf_counter() - t0
    res.wall_digest = wd
    # group chambers into distinct cones
    groups = defaultdict(list)
    for ch in chambers:
        groups[ch.key].append(ch)
    res.chambers = chambers
    res.groups = groups
    for key, lst in groups.items():
        if len(lst) > 1:
            dg = set(c.digest for c in lst)
            if len(dg) > 1:
                res.anomalies.append("same cone (type,newcol) realised by non-isomorphic morphisms")
            else:
                ctx.cnt["dupcone_same_class"] += 1
    for ch in chambers:
        if ch.anomaly:
            res.anomalies.append("chamber anomaly: " + "; ".join(ch.anomaly))
    # balancing
    keys = list(groups.keys())
    if W.kind == "T":
        s = 0
        for key in keys:
            ch = groups[key][0]
            s += ch.sign * ch.mult
        res.balanced = (s == 0)
        res.bal_detail = ("sum", s)
    elif W.kind == "N":
        mults = set()
        smults = set()
        tc = defaultdict(int)
        for key in keys:
            ch = groups[key][0]
            mults.add(ch.mult)
            smults.add(ch.sign * ch.mult)
            tc[ch.ctype] += 1
        ok = (len(mults) == 1) and (tc[1] == tc[2] == tc[3]) and (tc[1] > 0)
        res.balanced = ok
        res.bal_detail = ("N", sorted(mults), dict(tc), sorted(smults))
    else:
        res.balanced = False
        res.bal_detail = ("X",)
    return res
