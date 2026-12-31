"""
tmcore.py -- core library for the deformation-BFS prototype
(gluing data of discrete tropical morphisms to trees, tropical geometry).

Everything here is exact (integer arithmetic only; python-flint for integer
determinants).  No floating point is used for determinants.

Conventions
-----------
* Sheets are 0..d-1.  A set partition of the sheets is stored as an integer id
  into a per-d table (restricted growth strings).
* A gluing datum M is a GD object: tree T with vertices 0..nv-1 and edges
  0..ne-1 (ends[e] = (a,b)), and for each vertex/edge a partition id.
* G = G(M): vertices (v, block) , edges (t, block).  Parallel edges allowed,
  no loops.
* dangling = not in the 2-core of G.
* H(M): vertices = 2-core vertices of core degree >= 3, edges = maximal 2-core
  paths through core-degree-2 vertices.
* Edge length matrix A: a_{h,t} = sum_{e in h, phi(e)=t} 1/m(e); we store the
  numerators over L = lcm(1..d).
* Mult(M) = (D / 2^{l(T)}) * det A = det(B) / 2^{l(T)} where B is the row-scaled
  integer matrix (row i multiplied by the least positive integer d_i that makes
  the row integral), D = prod d_i.
"""
import sys
import time
import hashlib
from math import gcd
from collections import defaultdict

import pynauty
from flint import fmpz_mat


# --------------------------------------------------------------------------
# partitions of [d]
# --------------------------------------------------------------------------
class PartTable:
    """All set partitions of {0..d-1} with refinement / join / meet tables."""
    _cache = {}

    @classmethod
    def get(cls, d):
        if d not in cls._cache:
            cls._cache[d] = PartTable(d)
        return cls._cache[d]

    def __init__(self, d):
        self.d = d
        rgs = []

        def rec(i, cur, m):
            if i == d:
                rgs.append(tuple(cur))
                return
            for b in range(m + 1):
                cur.append(b)
                rec(i + 1, cur, max(m, b + 1))
                cur.pop()

        rec(0, [], 0)
        self.rgs = rgs
        self.n = len(rgs)
        self.index = {r: i for i, r in enumerate(rgs)}
        self.nb = [max(r) + 1 for r in rgs]
        masks = []
        sizes = []
        for r in rgs:
            nbk = max(r) + 1
            mk = [0] * nbk
            for s, b in enumerate(r):
                mk[b] |= 1 << s
            masks.append(tuple(mk))
            sizes.append(tuple(bin(x).count("1") for x in mk))
        self.masks = masks
        self.sizes = sizes
        self.discrete = self.index[tuple(range(d))]
        self.single = self.index[tuple([0] * d)]
        n = self.n
        # refines[i][j]: i is finer than or equal to j
        ref = [[False] * n for _ in range(n)]
        for i in range(n):
            ri = rgs[i]
            for j in range(n):
                rj = rgs[j]
                ok = True
                m = {}
                for s in range(d):
                    b = ri[s]
                    if b in m:
                        if m[b] != rj[s]:
                            ok = False
                            break
                    else:
                        m[b] = rj[s]
                ref[i][j] = ok
        self.refines = ref
        # join / meet
        join = [[0] * n for _ in range(n)]
        meet = [[0] * n for _ in range(n)]
        for i in range(n):
            ri = rgs[i]
            for j in range(i, n):
                rj = rgs[j]
                # meet: pairs
                lab = {}
                out = []
                for s in range(d):
                    k = (ri[s], rj[s])
                    if k not in lab:
                        lab[k] = len(lab)
                    out.append(lab[k])
                meet[i][j] = meet[j][i] = self.index[tuple(out)]
                # join: union find on sheets
                par = list(range(d))

                def find(x):
                    while par[x] != x:
                        par[x] = par[par[x]]
                        x = par[x]
                    return x

                for r in (ri, rj):
                    first = {}
                    for s in range(d):
                        b = r[s]
                        if b in first:
                            a1 = find(first[b])
                            a2 = find(s)
                            if a1 != a2:
                                par[a2] = a1
                        else:
                            first[b] = s
                lab = {}
                out = []
                for s in range(d):
                    f = find(s)
                    if f not in lab:
                        lab[f] = len(lab)
                    out.append(lab[f])
                join[i][j] = join[j][i] = self.index[tuple(out)]
        self.join = join
        self.meet = meet
        self._interval = {}
        self._kvec = {}
        self.low = [0] * (1 << d)
        self.pc = [0] * (1 << d)
        for m_ in range(1, 1 << d):
            self.low[m_] = (m_ & -m_).bit_length() - 1
            self.pc[m_] = bin(m_).count("1")

    def norm(self, labels):
        m = {}
        out = []
        for x in labels:
            if x not in m:
                m[x] = len(m)
            out.append(m[x])
        return self.index[tuple(out)]

    def from_blocks(self, blocks):
        """partition with the given non-singleton blocks (iterables of sheets); rest singletons"""
        lab = list(range(self.d))
        for B in blocks:
            B = list(B)
            if not B:
                continue
            m = min(B)
            for s in B:
                lab[s] = m
        return self.norm(lab)

    def interval(self, lo, hi):
        """all partitions p with lo finer-or-equal p finer-or-equal hi"""
        key = (lo, hi)
        r = self._interval.get(key)
        if r is None:
            ref = self.refines
            r = [p for p in range(self.n) if ref[lo][p] and ref[p][hi]]
            self._interval[key] = r
        return r

    def kvec(self, f, c):
        """number of blocks of f (finer) inside each block of c"""
        key = (f, c)
        r = self._kvec.get(key)
        if r is None:
            cnt = [0] * self.nb[c]
            rc = self.rgs[c]
            for mask in self.masks[f]:
                cnt[rc[self.low[mask]]] += 1
            r = tuple(cnt)
            self._kvec[key] = r
        return r

    def block_str(self, p):
        return "|".join("".join(str(s) for s in range(self.d) if mk >> s & 1) for mk in self.masks[p])


def lcm_upto(d):
    L = 1
    for k in range(1, d + 1):
        L = L * k // gcd(L, k)
    return L


# --------------------------------------------------------------------------
# gluing datum
# --------------------------------------------------------------------------
class GD:
    __slots__ = ("d", "nv", "ne", "ends", "pv", "pe", "_inc")

    def __init__(self, d, nv, ne, ends, pv, pe):
        self.d = d
        self.nv = nv
        self.ne = ne
        self.ends = ends  # list of (a,b)
        self.pv = pv
        self.pe = pe
        self._inc = None

    def inc(self):
        if self._inc is None:
            inc = [[] for _ in range(self.nv)]
            for t, (a, b) in enumerate(self.ends):
                inc[a].append(t)
                inc[b].append(t)
            self._inc = inc
        return self._inc

    def blob(self):
        b = bytearray([self.d, self.nv, self.ne])
        for a, c in self.ends:
            b.append(a)
            b.append(c)
        b.extend(self.pv)
        b.extend(self.pe)
        return bytes(b)

    @staticmethod
    def from_blob(b):
        d, nv, ne = b[0], b[1], b[2]
        ends = [(b[3 + 2 * i], b[4 + 2 * i]) for i in range(ne)]
        o = 3 + 2 * ne
        pv = list(b[o:o + nv])
        pe = list(b[o + nv:o + nv + ne])
        return GD(d, nv, ne, ends, pv, pe)

    def leaves(self):
        inc = self.inc()
        return sum(1 for v in range(self.nv) if len(inc[v]) == 1)

    def describe(self, PT):
        s = "T edges: " + " ".join("%d:(%d,%d)" % (t, a, b) for t, (a, b) in enumerate(self.ends))
        s += "\n vertex parts: " + " ".join("%d:%s" % (v, PT.block_str(p)) for v, p in enumerate(self.pv))
        s += "\n edge parts: " + " ".join("%d:%s" % (t, PT.block_str(p)) for t, p in enumerate(self.pe))
        return s


# --------------------------------------------------------------------------
# the graph G(M), 2-core, H(M)
# --------------------------------------------------------------------------
class GG:
    """graph data of a gluing datum"""
    __slots__ = ("nvG", "nEG", "voff", "vm", "vt", "ex", "ey", "et", "em", "emk", "adj",
                 "alive_v", "alive_e", "cd", "hv", "hedges", "eoff")


def build_graph(M, PT):
    nv = M.nv
    ne = M.ne
    pv = M.pv
    pe = M.pe
    nbk = PT.nb
    rgs = PT.rgs
    masks = PT.masks
    sizes = PT.sizes
    low = PT.low
    pc = PT.pc
    G = GG()
    voff = [0] * nv
    n = 0
    vm = []
    vt = []
    for v in range(nv):
        voff[v] = n
        p = pv[v]
        k = nbk[p]
        n += k
        vm.extend(sizes[p])
        vt.extend([v] * k)
    ex = []
    ey = []
    et = []
    em = []
    emk = []
    eoff = [0] * ne
    ends = M.ends
    for t in range(ne):
        a, b = ends[t]
        ra = rgs[pv[a]]
        rb = rgs[pv[b]]
        oa = voff[a]
        ob = voff[b]
        eoff[t] = len(ex)
        for mask in masks[pe[t]]:
            s = low[mask]
            ex.append(oa + ra[s])
            ey.append(ob + rb[s])
            et.append(t)
            em.append(pc[mask])
            emk.append(mask)
    G.nvG = n
    G.nEG = len(ex)
    G.voff = voff
    G.vm = vm
    G.vt = vt
    G.ex = ex
    G.ey = ey
    G.et = et
    G.em = em
    G.emk = emk
    G.eoff = eoff
    return G


def compute_core(G):
    """2-core by peeling; fills alive_v, alive_e, cd, adj"""
    n = G.nvG
    nE = G.nEG
    ex = G.ex
    ey = G.ey
    adj = [[] for _ in range(n)]
    for e in range(nE):
        adj[ex[e]].append(e)
        adj[ey[e]].append(e)
    deg = [len(a) for a in adj]
    alive_v = [True] * n
    alive_e = [True] * nE
    stack = [v for v in range(n) if deg[v] == 1]
    while stack:
        v = stack.pop()
        if not alive_v[v]:
            continue
        alive_v[v] = False
        for e in adj[v]:
            if alive_e[e]:
                alive_e[e] = False
                w = ex[e] if ey[e] == v else ey[e]
                deg[w] -= 1
                deg[v] -= 1
                if deg[w] == 1:
                    stack.append(w)
    G.adj = adj
    G.alive_v = alive_v
    G.alive_e = alive_e
    G.cd = deg


def compute_H(G):
    """vertices (core degree>=3), edges as (x,y,path of G-edge ids)"""
    n = G.nvG
    nE = G.nEG
    alive_v = G.alive_v
    alive_e = G.alive_e
    cd = G.cd
    ex = G.ex
    ey = G.ey
    adj = G.adj
    hv = [v for v in range(n) if alive_v[v] and cd[v] >= 3]
    isH = [False] * n
    for v in hv:
        isH[v] = True
    used = [False] * nE
    hedges = []
    for x in hv:
        for e in adj[x]:
            if not alive_e[e] or used[e]:
                continue
            path = [e]
            used[e] = True
            cur = ex[e] if ey[e] == x else ey[e]
            prev = e
            while not isH[cur]:
                e2 = -1
                for e3 in adj[cur]:
                    if alive_e[e3] and e3 != prev:
                        e2 = e3
                        break
                path.append(e2)
                used[e2] = True
                prev = e2
                cur = ex[e2] if ey[e2] == cur else ey[e2]
            hedges.append((x, cur, path))
    G.hv = hv
    G.hedges = hedges


def analyze_graph(M, PT):
    G = build_graph(M, PT)
    compute_core(G)
    compute_H(G)
    return G


def genus_of(M, PT):
    nb = PT.nb
    return sum(nb[p] for p in M.pe) - sum(nb[p] for p in M.pv) + 1


def is_trivalent_H(G, g):
    """H trivalent of genus g with 3g-3 edges"""
    if len(G.hedges) != 3 * g - 3:
        return False
    cd = G.cd
    for v in G.hv:
        if cd[v] != 3:
            return False
    return len(G.hv) == 2 * g - 2


def row_numerators(G, M, L):
    """rows (one per H edge) of L*A as lists of ints over T-edge columns"""
    ne = M.ne
    em = G.em
    et = G.et
    rows = []
    for (x, y, path) in G.hedges:
        r = [0] * ne
        for e in path:
            r[et[e]] += L // em[e]
        rows.append(r)
    return rows


def scale_rows(rows, L):
    """-> (B integer matrix (list of lists), D, list of d_i)"""
    B = []
    D = 1
    ds = []
    for r in rows:
        g_ = L
        for x in r:
            if x:
                g_ = gcd(g_, x)
        di = L // g_
        ds.append(di)
        D *= di
        B.append([x * di // L for x in r])
    return B, D, ds


def int_det(B):
    n = len(B)
    flat = [x for r in B for x in r]
    return int(fmpz_mat(n, n, flat).det())


def int_rank(B):
    n = len(B)
    m = len(B[0]) if n else 0
    flat = [x for r in B for x in r]
    return int(fmpz_mat(n, m, flat).rank())


# --------------------------------------------------------------------------
# canonical forms
# --------------------------------------------------------------------------
def _digest(sig, cert):
    h = hashlib.blake2b(digest_size=16)
    h.update(repr(sig).encode())
    h.update(cert)
    return h.digest()


def canon_morphism(M, G, want_cert=False, tcol=None, gcol=None):
    """canonical form of the DT-morphism: coloured simple graph with nodes
    T-vertices, T-edges, G-vertices, G-edges; adjacency = incidences in T, in G,
    and node -> its image phi.  colours = (kind, m).  Returns digest (16 bytes)
    (and the full certificate bytes + signature if want_cert).
    Optional extra colours (used for relative isomorphism): tcol = list of colours of T-edges,
    gcol = list of colours of G-edges."""
    nv = M.nv
    ne = M.ne
    nvG = G.nvG
    nEG = G.nEG
    b1 = nv + ne
    b2 = b1 + nvG
    n = b2 + nEG
    adjd = {}
    ends = M.ends
    for t in range(ne):
        a, b = ends[t]
        adjd[nv + t] = [a, b]
    vt = G.vt
    for x in range(nvG):
        adjd[b1 + x] = [vt[x]]
    ex = G.ex
    ey = G.ey
    et = G.et
    for e in range(nEG):
        adjd[b2 + e] = [b1 + ex[e], b1 + ey[e], nv + et[e]]
    # colour classes
    gv = defaultdict(set)
    ge = defaultdict(set)
    vm = G.vm
    em = G.em
    for x in range(nvG):
        gv[vm[x]].add(b1 + x)
    for e in range(nEG):
        ge[(em[e], gcol[e]) if gcol is not None else em[e]].add(b2 + e)
    classes = [set(range(nv))]
    sig = [("Tv", nv)]
    if tcol is None:
        classes.append(set(range(nv, nv + ne)))
        sig.append(("Te", ne))
    else:
        tc = defaultdict(set)
        for t in range(ne):
            tc[tcol[t]].add(nv + t)
        for c in sorted(tc):
            classes.append(tc[c])
            sig.append(("Te", c, len(tc[c])))
    for m in sorted(gv):
        classes.append(gv[m])
        sig.append(("Gv", m, len(gv[m])))
    for m in sorted(ge):
        classes.append(ge[m])
        sig.append(("Ge", m, len(ge[m])))
    g = pynauty.Graph(n, directed=False, adjacency_dict=adjd, vertex_coloring=classes)
    cert = pynauty.certificate(g)
    dg = _digest(sig, cert)
    if want_cert:
        return dg, cert, sig
    return dg


def canon_reduced(M, G, want_cert=False):
    """canonical form of the DT-morphism restricted to T and the 2-core of G.  For morphisms satisfying
    dangling-no-glue (all FD morphisms and their limits) the dangling part is determined by the balancing
    condition (a dangling edge above t at a core vertex A, one for each missing unit of multiplicity, leads to a
    copy of the branch of T beyond t), so this is a complete isomorphism invariant of the DT-morphism, and is
    about twice as cheap as canon_morphism."""
    nv = M.nv
    ne = M.ne
    alive_v = G.alive_v
    alive_e = G.alive_e
    vid = {}
    for x in range(G.nvG):
        if alive_v[x]:
            vid[x] = len(vid)
    eid = [e for e in range(G.nEG) if alive_e[e]]
    b1 = nv + ne
    b2 = b1 + len(vid)
    n = b2 + len(eid)
    adjd = {}
    ends = M.ends
    for t in range(ne):
        a, b = ends[t]
        adjd[nv + t] = [a, b]
    vt = G.vt
    for x, i in vid.items():
        adjd[b1 + i] = [vt[x]]
    ex = G.ex
    ey = G.ey
    et = G.et
    for k, e in enumerate(eid):
        adjd[b2 + k] = [b1 + vid[ex[e]], b1 + vid[ey[e]], nv + et[e]]
    gv = defaultdict(set)
    ge = defaultdict(set)
    vm = G.vm
    em = G.em
    for x, i in vid.items():
        gv[vm[x]].add(b1 + i)
    for k, e in enumerate(eid):
        ge[em[e]].add(b2 + k)
    classes = [set(range(nv)), set(range(nv, nv + ne))]
    sig = [("Tv", nv), ("Te", ne)]
    for m in sorted(gv):
        classes.append(gv[m])
        sig.append(("Gv", m, len(gv[m])))
    for m in sorted(ge):
        classes.append(ge[m])
        sig.append(("Ge", m, len(ge[m])))
    gr = pynauty.Graph(n, directed=False, adjacency_dict=adjd, vertex_coloring=classes)
    cert = pynauty.certificate(gr)
    dg = _digest(sig, cert)
    if want_cert:
        return dg, cert, sig
    return dg


def canon_H(G, want_cert=False):
    """canonical form of H (subdivided graph; loop edge-node adjacent once to its vertex)"""
    hv = G.hv
    idx = {v: i for i, v in enumerate(hv)}
    nH = len(hv)
    nE = len(G.hedges)
    adjd = {}
    for i, (x, y, path) in enumerate(G.hedges):
        a = idx[x]
        b = idx[y]
        adjd[nH + i] = [a] if a == b else [a, b]
    g = pynauty.Graph(nH + nE, directed=False, adjacency_dict=adjd,
                      vertex_coloring=[set(range(nH)), set(range(nH, nH + nE))])
    cert = pynauty.certificate(g)
    sig = ("H", nH, nE)
    dg = _digest(sig, cert)
    if want_cert:
        return dg, cert, sig
    return dg


def canon_H_graph(nH, edges):
    """canonical digest of an abstract multigraph (list of (a,b) edges, loops allowed)"""
    nE = len(edges)
    adjd = {}
    for i, (a, b) in enumerate(edges):
        adjd[nH + i] = [a] if a == b else [a, b]
    g = pynauty.Graph(nH + nE, directed=False, adjacency_dict=adjd,
                      vertex_coloring=[set(range(nH)), set(range(nH, nH + nE))])
    cert = pynauty.certificate(g)
    return _digest(("H", nH, nE), cert)


# --------------------------------------------------------------------------
# property checks for FD morphisms (published lemmas) -- violation reporting
# --------------------------------------------------------------------------
def r_values(M, G):
    """r(A) for every G-vertex A: 2(m(A)-1) - sum_{e in N(A)} (m(e)-1)"""
    n = G.nvG
    r = [2 * (G.vm[x] - 1) for x in range(n)]
    em = G.em
    ex = G.ex
    ey = G.ey
    for e in range(G.nEG):
        c = em[e] - 1
        if c:
            r[ex[e]] -= c
            r[ey[e]] -= c
    return r


def check_properties(M, G, g, rows, ds, det, lT):
    """return list of violation strings for the published FD consequences"""
    viol = []
    nv = M.nv
    inc = M.inc()
    r = r_values(M, G)
    ch = [0] * nv
    for x in range(G.nvG):
        ch[G.vt[x]] += r[x]
    for v in range(nv):
        if ch[v] + len(inc[v]) != 3:
            viol.append("change-minimal:v%d ch=%d val=%d" % (v, ch[v], len(inc[v])))
    for x in range(G.nvG):
        if r[x] < 0:
            viol.append("RH:negative-r")
    # dangling-no-glue
    for x in range(G.nvG):
        if not G.alive_v[x] and G.vm[x] != 1:
            viol.append("dangling-no-glue:vertex")
    for e in range(G.nEG):
        if not G.alive_e[e] and G.em[e] != 1:
            viol.append("dangling-no-glue:edge")
    # no-return
    for x in range(G.nvG):
        if G.alive_v[x] and len(inc[G.vt[x]]) != 1:
            ts = set()
            for e in G.adj[x]:
                if G.alive_e[e]:
                    ts.add(G.et[e])
            if len(ts) < 2:
                viol.append("no-return")
    # pass-once
    leafedge = [False] * M.ne
    for t, (a, b) in enumerate(M.ends):
        if len(inc[a]) == 1 or len(inc[b]) == 1:
            leafedge[t] = True
    for (x, y, path) in G.hedges:
        seen = set()
        for e in path:
            t = G.et[e]
            if leafedge[t]:
                continue
            if t in seen:
                viol.append("pass-once")
                break
            seen.add(t)
    # edge-denominator lemma
    for i, (x, y, path) in enumerate(G.hedges):
        ms = [G.em[e] for e in path]
        over_leaf = any(leafedge[G.et[e]] for e in path)
        di = ds[i]
        if over_leaf:
            if di != 1 or any(m != 1 for m in ms):
                viol.append("edge-denominators(a)")
        else:
            s = set(ms)
            if len(s) == 1:
                k = ms[0]
                if di != k:
                    viol.append("edge-denominators(b)")
            elif len(s) == 2:
                k = min(s)
                if max(s) != k + 1 or di != k * (k + 1):
                    viol.append("edge-denominators(c)")
            else:
                viol.append("edge-denominators(>2 values)")
    # max degree
    for v in range(nv):
        if len(inc[v]) > 3:
            viol.append("T-valency>3")
    # multiplicity integrality
    if det == 0:
        viol.append("det=0")
    else:
        if det % (1 << lT) != 0:
            viol.append("Mult-not-integer")
    return viol


# --------------------------------------------------------------------------
# full FD analysis of a gluing datum
# --------------------------------------------------------------------------
class FDInfo:
    __slots__ = ("G", "rowsL", "B", "D", "ds", "detB", "lT", "mult", "H", "viol")


def fd_analyze(M, PT, g, want_checks=True, G=None):
    """Return FDInfo if M is full-dimensional (H trivalent of genus g, det A != 0), else None"""
    if G is None:
        G = analyze_graph(M, PT)
    if not is_trivalent_H(G, g):
        return None
    d = M.d
    L = lcm_upto(d)
    rows = row_numerators(G, M, L)
    B, D, ds = scale_rows(rows, L)
    detB = int_det(B)
    if detB == 0:
        return None
    info = FDInfo()
    info.G = G
    info.rowsL = rows
    info.B = B
    info.D = D
    info.ds = ds
    info.detB = detB
    info.lT = M.leaves()
    info.mult = detB // (1 << info.lT) if detB % (1 << info.lT) == 0 else None
    info.H = None
    info.viol = None
    if want_checks:
        info.viol = check_properties(M, G, g, rows, ds, detB, info.lT)
    return info
