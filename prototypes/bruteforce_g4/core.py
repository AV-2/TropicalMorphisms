"""Core library for gluing data of DT-morphisms to trees (tropical geometry prototype).

Implements, with exact arithmetic:
  * gluing data  M = (T, d, ~)   (refinement / RH / connectedness checks)
  * the graph G, the map phi, index map m, r(A), change ch(v)
  * 2-core (dangling elements), the graph H(M), the edge-length matrix A (exact rationals)
  * full-dimensionality, multiplicity Mult(M) = D/2^{l(T)} det A
  * local conditions: change-minimal, dangling-no-glue, no-return, pass-once
  * canonical forms (pynauty) of the DT-morphism and of H(M), automorphism data,
    the groups P(H) and P_phi (images in Sym(E(H))).

Conventions: sheets are 0..d-1; vertices/edges of T are 0..n-1 / 0..n-2.
A datum is stored as a Datum(tree, d, vp, ep) with vp[v] / ep[t] = partition id in
PartLattice.get(d) (RGS tuples; block a of RGS = a-th block by smallest element).
"""
from __future__ import annotations

import hashlib
import math
from fractions import Fraction
from functools import reduce

from partitions import PartLattice
from trees import Tree

try:
    from flint import fmpz_mat, fmpq_mat, fmpq
    HAVE_FLINT = True
except Exception:   # pragma: no cover
    HAVE_FLINT = False

try:
    import pynauty
    HAVE_NAUTY = True
except Exception:   # pragma: no cover
    HAVE_NAUTY = False


# ----------------------------------------------------------------------
# Gluing datum
# ----------------------------------------------------------------------
class Datum:
    """A labelled gluing datum (T, d, ~)."""
    __slots__ = ("tree", "d", "vp", "ep", "_lat")

    def __init__(self, tree: Tree, d: int, vp, ep):
        self.tree = tree
        self.d = d
        self.vp = tuple(vp)
        self.ep = tuple(ep)
        self._lat = PartLattice.get(d)

    @property
    def lat(self):
        return self._lat

    @staticmethod
    def from_blocks(tree: Tree, d: int, vblocks, eblocks):
        """Build from explicit partitions: vblocks[v] / eblocks[t] = list of lists of sheets."""
        lat = PartLattice.get(d)

        def conv(blocks):
            lab = [None] * d
            for bi, B in enumerate(blocks):
                for i in B:
                    lab[i] = bi
            assert None not in lab, "partition must cover all sheets"
            return lat.normalize(lab)
        return Datum(tree, d, [conv(b) for b in vblocks], [conv(b) for b in eblocks])

    def rgs(self, kind, idx):
        return self._lat.parts[self.vp[idx] if kind == 0 else self.ep[idx]]

    def vertex_blocks(self, v):
        return self._lat.blocks[self.vp[v]]

    def edge_blocks(self, t):
        return self._lat.blocks[self.ep[t]]

    def key(self):
        return (self.vp, self.ep)

    def __repr__(self):
        return f"Datum(n={self.tree.n}, d={self.d}, vp={self.vp}, ep={self.ep})"


def check_refinement(M: Datum) -> bool:
    lat = M._lat
    for t, (u, v) in enumerate(M.tree.edges):
        q = M.ep[t]
        if not (lat.leq[q][M.vp[u]] and lat.leq[q][M.vp[v]]):
            return False
    return True


def vertex_S(M: Datum, v: int):
    """S_A = sum over incident edges t of k_t(A), as a tuple over blocks A of p_v."""
    lat = M._lat
    p = M.vp[v]
    S = [0] * lat.nb[p]
    for (w, t) in M.tree.adj[v]:
        K = lat.K[M.ep[t]][p]
        for a, k in enumerate(K):
            S[a] += k
    return S


def r_values_T(M: Datum, v: int):
    """r(A) for each block A of ~_v, from the closed formula val_G(A) - 2 - |A|(l-2)."""
    lat = M._lat
    p = M.vp[v]
    l = M.tree.deg[v]
    S = vertex_S(M, v)
    sz = lat.sizes[p]
    return [S[a] - 2 - sz[a] * (l - 2) for a in range(len(S))]


def check_RH(M: Datum) -> bool:
    return all(r >= 0 for v in range(M.tree.n) for r in r_values_T(M, v))


def is_connected_datum(M: Datum) -> bool:
    lat = M._lat
    J = M.vp[0]
    for v in range(1, M.tree.n):
        J = lat.join[J][M.vp[v]]
    return J == lat.top


def is_valid_datum(M: Datum, connected: bool = True) -> bool:
    return check_refinement(M) and check_RH(M) and (is_connected_datum(M) if connected else True)


def change_vector(M: Datum):
    """ch(v) for all vertices v of T (sum of r(A) over A above v)."""
    return [sum(r_values_T(M, v)) for v in range(M.tree.n)]


def is_change_minimal(M: Datum) -> bool:
    return all(M.tree.deg[v] + c == 3 for v, c in enumerate(change_vector(M)))


# ----------------------------------------------------------------------
# The graph G, its 2-core, H, and the edge-length matrix
# ----------------------------------------------------------------------
class GGraph:
    """The graph G(M) with the map phi and index map m.

    vertex ids 0..nV-1: vphi[i] = T-vertex, vm[i] = m;  vblock[i] = sheets in the block.
    edge ids 0..nE-1: ephi[j] = T-edge, em[j] = m, ends[j] = (A_u, A_v) vertex ids (u<->v of the T-edge).
    """
    __slots__ = ("M", "nV", "nE", "vphi", "vm", "vsheets", "ephi", "em", "esheets", "ends",
                 "vadj", "voff", "eoff", "core_v", "core_e", "core_deg", "genus", "ncomp")

    def __init__(self, M: Datum):
        self.M = M
        lat = M._lat
        T = M.tree
        d = M.d
        self.voff = []
        vphi = []
        vm = []
        vsheets = []
        off = 0
        for v in range(T.n):
            self.voff.append(off)
            blks = lat.blocks[M.vp[v]]
            for B in blks:
                vphi.append(v)
                vm.append(len(B))
                vsheets.append(B)
            off += len(blks)
        self.nV = off
        self.eoff = []
        ephi = []
        em = []
        esheets = []
        ends = []
        off = 0
        for t, (u, v) in enumerate(T.edges):
            self.eoff.append(off)
            blks = lat.blocks[M.ep[t]]
            pu = lat.parts[M.vp[u]]
            pv = lat.parts[M.vp[v]]
            for B in blks:
                i = B[0]
                ephi.append(t)
                em.append(len(B))
                esheets.append(B)
                ends.append((self.voff[u] + pu[i], self.voff[v] + pv[i]))
            off += len(blks)
        self.nE = off
        self.vphi, self.vm, self.vsheets = vphi, vm, vsheets
        self.ephi, self.em, self.esheets, self.ends = ephi, em, esheets, ends
        # incidence lists
        vadj = [[] for _ in range(self.nV)]
        for j, (a, b) in enumerate(ends):
            vadj[a].append(j)
            vadj[b].append(j)
        self.vadj = vadj
        self._core()

    def _core(self):
        nV, nE = self.nV, self.nE
        deg = [len(a) for a in self.vadj]
        alive_v = [True] * nV
        alive_e = [True] * nE
        stack = [i for i in range(nV) if deg[i] <= 1]
        while stack:
            i = stack.pop()
            if not alive_v[i]:
                continue
            alive_v[i] = False
            for j in self.vadj[i]:
                if alive_e[j]:
                    alive_e[j] = False
                    a, b = self.ends[j]
                    o = b if a == i else a
                    deg[o] -= 1
                    if alive_v[o] and deg[o] <= 1:
                        stack.append(o)
        self.core_v = alive_v
        self.core_e = alive_e
        cdeg = [0] * nV
        for j in range(nE):
            if alive_e[j]:
                a, b = self.ends[j]
                cdeg[a] += 1
                cdeg[b] += 1
        self.core_deg = cdeg
        # connected components of G (for genus bookkeeping)
        parent = list(range(nV))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for (a, b) in self.ends:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb
        self.ncomp = len({find(i) for i in range(nV)})
        self.genus = nE - nV + 1     # equals first Betti number only if connected

    # ---- basic quantities ----
    def r_vertex(self, i):
        """r(A) = 2(m(A)-1) - sum_{e at A} (m(e)-1)."""
        return 2 * (self.vm[i] - 1) - sum(self.em[j] - 1 for j in self.vadj[i])

    def ch(self):
        T = self.M.tree
        out = [0] * T.n
        for i in range(self.nV):
            out[self.vphi[i]] += self.r_vertex(i)
        return out

    def dangling_vertices(self):
        return [i for i in range(self.nV) if not self.core_v[i]]

    def dangling_edges(self):
        return [j for j in range(self.nE) if not self.core_e[j]]

    # ---- local conditions ----
    def is_change_minimal(self):
        T = self.M.tree
        ch = self.ch()
        return all(ch[v] + T.deg[v] == 3 for v in range(T.n))

    def dng(self):
        """dangling-no-glue: every dangling element has m = 1."""
        for i in range(self.nV):
            if not self.core_v[i] and self.vm[i] != 1:
                return False
        for j in range(self.nE):
            if not self.core_e[j] and self.em[j] != 1:
                return False
        return True

    def no_return(self):
        T = self.M.tree
        for i in range(self.nV):
            if not self.core_v[i]:
                continue
            if T.deg[self.vphi[i]] == 1:
                continue
            imgs = {self.ephi[j] for j in self.vadj[i] if self.core_e[j]}
            if len(imgs) < 2:
                return False
        return True


def build_G(M: Datum) -> GGraph:
    return GGraph(M)


class HGraph:
    """H(M): vertices = core vertices of core-degree >= 3; edges = maximal paths.

    hverts: list of G-vertex ids; hedges: list of dict(ends=(a,b) as H-vertex indices,
    gedges=[G-edge ids along the path], gverts=[interior G-vertex ids]).
    `kind` is 'ok' when the core has at least one vertex of core-degree >= 3; otherwise
    H is not defined (genus <= 1 or core a union of cycles).
    """
    __slots__ = ("G", "hverts", "hedges", "hdeg", "genus", "trivalent", "kind", "vindex")

    def __init__(self, G: GGraph):
        self.G = G
        cdeg = G.core_deg
        hverts = [i for i in range(G.nV) if G.core_v[i] and cdeg[i] >= 3]
        self.hverts = hverts
        self.vindex = {v: k for k, v in enumerate(hverts)}
        hedges = []
        if not hverts:
            self.kind = "none"
            self.hedges = []
            self.hdeg = []
            self.genus = None
            self.trivalent = False
            return
        self.kind = "ok"
        used = set()
        ends = G.ends
        for hv in hverts:
            for j in G.vadj[hv]:
                if not G.core_e[j] or j in used:
                    continue
                # walk
                path_e = [j]
                path_v = []
                used.add(j)
                a, b = ends[j]
                cur = b if a == hv else a
                # for a loop (a == b == hv) handled below (no loops in G, so never)
                while cdeg[cur] == 2 and cur not in self.vindex:
                    path_v.append(cur)
                    nxt = None
                    for j2 in G.vadj[cur]:
                        if G.core_e[j2] and j2 not in used:
                            nxt = j2
                            break
                    assert nxt is not None
                    used.add(nxt)
                    path_e.append(nxt)
                    a2, b2 = ends[nxt]
                    cur = b2 if a2 == cur else a2
                hedges.append({"ends": (self.vindex[hv], self.vindex[cur]), "gedges": path_e, "gverts": path_v})
        self.hedges = hedges
        hdeg = [0] * len(hverts)
        for h in hedges:
            hdeg[h["ends"][0]] += 1
            hdeg[h["ends"][1]] += 1
        self.hdeg = hdeg
        self.genus = len(hedges) - len(hverts) + 1
        self.trivalent = all(x == 3 for x in hdeg)


def build_H(G: GGraph) -> HGraph:
    return HGraph(G)


def edge_length_matrix_int(H: HGraph, scale: int):
    """Integer matrix scale*A (rows = H-edges, cols = T-edges); requires m | scale for all m."""
    G = H.G
    nT = G.M.tree.m
    rows = []
    for h in H.hedges:
        row = [0] * nT
        for j in h["gedges"]:
            m = G.em[j]
            row[G.ephi[j]] += scale // m
        rows.append(row)
    return rows


def lcm_upto(n: int) -> int:
    r = 1
    for i in range(1, n + 1):
        r = r * i // math.gcd(r, i)
    return r


def edge_length_matrix(H: HGraph):
    """Exact edge-length matrix as a list of rows of Fractions."""
    sc = lcm_upto(H.G.M.d)
    I = edge_length_matrix_int(H, sc)
    return [[Fraction(x, sc) for x in row] for row in I]


def det_exact_int(rows):
    """Exact integer determinant of a square integer matrix (rows: list of lists)."""
    n = len(rows)
    if HAVE_FLINT:
        return int(fmpz_mat(n, n, [x for r in rows for x in r]).det())
    return bareiss_det(rows)


def bareiss_det(rows):
    """Fraction-free (Bareiss) determinant on a list of lists of Python ints."""
    A = [list(r) for r in rows]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def row_denominators(rows_int, scale):
    """d_h = least positive integer with d_h * a_{h,t} integral, from scale*A rows."""
    out = []
    for row in rows_int:
        den = 1
        for x in row:
            f = Fraction(x, scale)
            den = den * f.denominator // math.gcd(den, f.denominator)
        out.append(den)
    return out


class FDInfo:
    """Result of the full-dimensionality analysis of a (connected) datum."""
    __slots__ = ("square", "det", "A_int", "scale", "D", "lT", "mult", "dens")


def full_dim_info(M: Datum, G: GGraph | None = None, H: HGraph | None = None, need_det=True):
    """Return (G, H, info) where info has square/det/mult (if H trivalent genus g with 3g-3 edges ...)."""
    if G is None:
        G = build_G(M)
    if H is None:
        H = build_H(G)
    info = FDInfo()
    info.square = False
    info.det = None
    info.mult = None
    nT = M.tree.m
    if H.kind != "ok" or len(H.hedges) != nT:
        return G, H, info
    info.square = True
    sc = lcm_upto(M.d)
    rows = edge_length_matrix_int(H, sc)
    info.A_int = rows
    info.scale = sc
    if not need_det:
        return G, H, info
    dI = det_exact_int(rows)
    info.det = Fraction(dI, sc ** nT)
    if dI != 0:
        dens = row_denominators(rows, sc)
        D = 1
        for x in dens:
            D *= x
        lT = len(M.tree.leaves)
        info.dens = dens
        info.D = D
        info.lT = lT
        info.mult = Fraction(D, 2 ** lT) * info.det
    return G, H, info


def is_full_dimensional(M: Datum, info=None, G=None, H=None):
    """Full-dimensional: connected valid datum, genus g even, d = g/2+1, |E(T)| = 3g-3,
    H trivalent with 3g-3 edges and det A != 0."""
    if info is None:
        G, H, info = full_dim_info(M)
    if H.kind != "ok" or not info.square or info.det is None:
        return False
    g = H.genus
    return (H.trivalent and g % 2 == 0 and M.d == g // 2 + 1 and M.tree.m == 3 * g - 3
            and len(H.hedges) == 3 * g - 3 and info.det != 0)


# ----------------------------------------------------------------------
# pass-once
# ----------------------------------------------------------------------
def pass_once(G: GGraph, H: HGraph) -> bool:
    T = G.M.tree
    leaf_edge = set()
    for v in T.leaves:
        for (_, t) in T.adj[v]:
            leaf_edge.add(t)
    for h in H.hedges:
        seen = set()
        for j in h["gedges"]:
            t = G.ephi[j]
            if t in leaf_edge:
                continue
            if t in seen:
                return False
            seen.add(t)
    return True


# ----------------------------------------------------------------------
# canonical forms (pynauty)
# ----------------------------------------------------------------------
def combined_graph(M: Datum, G: GGraph | None = None):
    """Build the vertex-coloured simple graph encoding the DT-morphism phi: G -> T with m.

    Node order: T-vertices, T-edges, G-vertices, G-edges.
    Returns (adjacency dict, colour tuples list, offsets).
    """
    if G is None:
        G = build_G(M)
    T = M.tree
    nTv, nTe = T.n, T.m
    oTe = nTv
    oGv = oTe + nTe
    oGe = oGv + G.nV
    N = oGe + G.nE
    adj = {i: [] for i in range(N)}
    colour = [None] * N
    for v in range(nTv):
        colour[v] = (0, 0)
    for t, (u, v) in enumerate(T.edges):
        colour[oTe + t] = (1, 0)
        adj[oTe + t].append(u)
        adj[oTe + t].append(v)
    for i in range(G.nV):
        colour[oGv + i] = (2, G.vm[i])
        adj[oGv + i].append(G.vphi[i])
    for j in range(G.nE):
        colour[oGe + j] = (3, G.em[j])
        adj[oGe + j].append(oTe + G.ephi[j])
        a, b = G.ends[j]
        adj[oGe + j].append(oGv + a)
        adj[oGe + j].append(oGv + b)
    return adj, colour, (oTe, oGv, oGe, N)


def _nauty_graph(adj, colour):
    N = len(colour)
    classes = {}
    for i, c in enumerate(colour):
        classes.setdefault(c, set()).add(i)
    ckeys = sorted(classes)
    g = pynauty.Graph(N, directed=False, adjacency_dict=adj, vertex_coloring=[classes[c] for c in ckeys])
    sig = tuple((c, len(classes[c])) for c in ckeys)
    return g, sig


def canonical_key(M: Datum, G: GGraph | None = None, full=False):
    """Hashable canonical key of the isomorphism class of phi_M (16-byte digest, or full bytes)."""
    adj, colour, _ = combined_graph(M, G)
    g, sig = _nauty_graph(adj, colour)
    cert = pynauty.certificate(g)
    if full:
        return sig, cert
    h = hashlib.blake2b(digest_size=16)
    h.update(repr(sig).encode())
    h.update(cert)
    return h.digest()


def aut_order_fast(M: Datum, G: GGraph | None = None) -> int:
    """|Aut(phi)| (order of the automorphism group of the DT-morphism) using one nauty call."""
    adj, colour, _ = combined_graph(M, G)
    g, sig = _nauty_graph(adj, colour)
    gens, g1, g2, orbits, norb = pynauty.autgrp(g)
    return int(round(g1 * 10 ** g2))


def canonical_data(M: Datum, G: GGraph | None = None):
    """Return dict with canonical certificate, canonical labelling, |Aut|, generators."""
    if G is None:
        G = build_G(M)
    adj, colour, offs = combined_graph(M, G)
    g, sig = _nauty_graph(adj, colour)
    cert = pynauty.certificate(g)
    lab = pynauty.canon_label(g)
    gens, g1, g2, orbits, norb = pynauty.autgrp(g)
    order = int(round(g1 * 10 ** g2))
    return {"sig": sig, "cert": cert, "lab": lab, "gens": gens, "aut_order": order, "offsets": offs, "G": G}


# ----------------------------------------------------------------------
# sheet-labelling count L(phi) and orbit size of a datum among labelled data on T
# ----------------------------------------------------------------------
def labelling_count(M: Datum, G: GGraph | None = None, root: int = 0) -> int:
    """L(phi): number of consistent systems of sheet labellings (chi_x) of the DT-morphism phi_M
    (Construction cons-dtmor-to-gd), computed by the product formula

      L = d!/prod_{A above root} m(A)!  *  prod_{t} prod_{A above the endpoint of t nearer the root}
                m(A)! / prod_{e at A above t} m(e)!
    """
    if G is None:
        G = build_G(M)
    T = M.tree
    f = math.factorial
    parent, pedge, order, children = T.rooted_children(root)
    L = f(M.d)
    for i in range(G.nV):
        if G.vphi[i] == root:
            L //= f(G.vm[i])
    # for every T-edge t with near endpoint x (the parent side): for each A above x: m(A)!/prod m(e)!
    num = 1
    den = 1
    for t, (u, v) in enumerate(T.edges):
        near = u if parent[v] == u else v
        # group edges above t by their endpoint above `near`
        for j in range(G.nE):
            pass
        # per vertex A above near: product of m(e)! over e at A above t
        prodm = {}
        for j in range(G.nE):
            if G.ephi[j] != t:
                continue
            a, b = G.ends[j]
            A = a if G.vphi[a] == near else b
            prodm[A] = prodm.get(A, 1) * f(G.em[j])
        for A, pm in prodm.items():
            num *= f(G.vm[A])
            den *= pm
    # vertices above near without edges above t do not exist (every A has >= 1 edge above t)
    assert num % den == 0
    return L * (num // den)


def labelled_orbit_size(M: Datum, G: GGraph | None = None, aut_phi: int | None = None, aut_T: int | None = None):
    """|{labelled data on the same labelled tree isomorphic to M}| = L(phi) |Aut T| / |Aut phi|."""
    if G is None:
        G = build_G(M)
    if aut_phi is None:
        aut_phi = canonical_data(M, G)["aut_order"]
    if aut_T is None:
        aut_T = M.tree.aut_order()
    L = labelling_count(M, G)
    num = L * aut_T
    assert num % aut_phi == 0, (L, aut_T, aut_phi)
    return num // aut_phi
