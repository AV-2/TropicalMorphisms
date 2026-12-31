"""Tree dynamic programming for counting / sampling / enumerating labelled gluing data.

A (labelled) gluing datum on a fixed labelled tree T and d sheets is a choice of a set
partition p_v of [d] for every vertex v and q_t for every edge t such that

  (refinement)  q_t is finer than p_u and p_v for t = {u, v};
  (RH)          for every vertex v (valency l) and block A of p_v:
                  sum_{t at v} k_t(A) - 2 >= |A| (l - 2),   k_t(A) = #blocks of q_t inside A.

Optionally ('cm' mode) the datum is change-minimal: sum_A r(A) = 3 - l at every vertex,
where r(A) = sum_t k_t(A) - 2 - |A|(l-2).

Connectedness: the join of all p_v is the one-block partition.

The DP is rooted at a leaf.  For a non-root vertex v with parent edge partition q:
  F_v[(p, q)][J] = number of ways to fill the subtree below v, given p_v = p and the
                   parent-edge partition q (q <= p), whose join of vertex partitions is J;
  G_v[e][J]      = sum_{p >= e} F_v[(p, e)][J]    (contribution seen from the parent).
"""
from __future__ import annotations

import bisect
import random
from collections import defaultdict
from functools import lru_cache

from partitions import PartLattice, set_partitions
from trees import Tree


def make_cond(lat: PartLattice, mode: str):
    sizes = lat.sizes
    cache = {}

    def cond(p, S, l):
        key = (p, S, l)
        r = cache.get(key)
        if r is None:
            sz = sizes[p]
            tot = 0
            ok = True
            for a, s in enumerate(S):
                need = 2 + sz[a] * (l - 2)
                if s < need:
                    ok = False
                    break
                tot += s - need
            if ok and mode == "cm" and tot != 3 - l:
                ok = False
            cache[key] = ok
            r = ok
        return r
    return cond


def _addS(S, K):
    return tuple(a + b for a, b in zip(S, K))


class TreeDP:
    """DP tables for one labelled tree."""

    def __init__(self, tree: Tree, d: int, mode: str = "rh", track_join: bool = True, root: int | None = None):
        self.tree = tree
        self.d = d
        self.mode = mode
        self.lat = PartLattice.get(d)
        self.track_join = track_join
        if root is None:
            root = tree.leaves[0] if tree.n > 1 else 0
        self.root = root
        self.parent, self.pedge, self.order, self.children = tree.rooted_children(root)
        self.cond = make_cond(self.lat, mode)
        self._cum = {}
        self._tuple_cache = {}
        self._cc_cache = {}
        self.F = [None] * tree.n      # F[v]: dict (p,q) -> dict J -> count   (non-root);  root: dict p -> dict J -> count
        self.G = [None] * tree.n      # G[v]: dict e -> dict J -> count
        self._build()

    # ------------------------------------------------------------------
    def _build(self):
        lat = self.lat
        T = self.tree
        for v in reversed(self.order):
            kids = self.children[v]
            is_root = (v == self.root)
            l = len(kids) + (0 if is_root else 1)
            Fv = {}
            for p in range(lat.n):
                conv = self._convolve(v, p, kids)       # dict (S, J) -> weight
                if not conv:
                    continue
                if is_root:
                    acc = defaultdict(int)
                    for (S, J), w in conv.items():
                        if self.cond(p, S, l):
                            acc[J] += w
                    if acc:
                        Fv[p] = dict(acc)
                else:
                    for q in lat.below[p]:
                        Kq = lat.K[q][p]
                        acc = defaultdict(int)
                        for (S, J), w in conv.items():
                            if self.cond(p, _addS(S, Kq), l):
                                acc[J] += w
                        if acc:
                            Fv[(p, q)] = dict(acc)
            self.F[v] = Fv
            if not is_root:
                Gv = defaultdict(lambda: defaultdict(int))
                for (p, q), dj in Fv.items():
                    for J, w in dj.items():
                        Gv[q][J] += w
                self.G[v] = {e: dict(dj) for e, dj in Gv.items()}

    def _convolve(self, v, p, kids):
        """dict (S, J) -> weight over choices of (e_i, p'_i, subtree) for all children of v,
        excluding the parent edge contribution.  S lives over the blocks of p."""
        lat = self.lat
        nbl = lat.nb[p]
        track = self.track_join
        top = None
        base_J = p if track else None
        states = {(tuple([0] * nbl), base_J): 1}
        for (c, ei) in kids:
            Gc = self.G[c]
            # aggregate over e <= p
            poly = defaultdict(int)
            for e in lat.below[p]:
                dj = Gc.get(e)
                if not dj:
                    continue
                Ke = lat.K[e][p]
                for Jc, w in dj.items():
                    poly[(Ke, Jc)] += w
            if not poly:
                return {}
            new = defaultdict(int)
            for (S, J), w in states.items():
                for (Ke, Jc), w2 in poly.items():
                    J2 = lat.join[J][Jc] if track else None
                    new[(_addS(S, Ke), J2)] += w * w2
            states = new
        return states

    # ------------------------------------------------------------------
    def count(self, connected: bool = False) -> int:
        tot = 0
        top = self.lat.top
        for p, dj in self.F[self.root].items():
            for J, w in dj.items():
                if (not connected) or (J == top):
                    tot += w
        return tot

    # ------------------------------------------------------------------
    # Sampling / enumeration (unconnected tables; use track_join=False tables for speed)
    # ------------------------------------------------------------------
    def _total(self, dj):
        return sum(dj.values())

    def _tuples(self, v, p, q):
        """List of (tuple_of_e, weight) for the children of v given (p, q) (valid ones only)."""
        key = (v, p, q)
        cache = self._tuple_cache
        res = cache.get(key)
        if res is not None:
            return res
        lat = self.lat
        kids = self.children[v]
        is_root = (v == self.root)
        l = len(kids) + (0 if is_root else 1)
        nbl = lat.nb[p]
        # per child: list of (e, K, weight)
        opts = []
        for (c, ei) in kids:
            Gc = self.G[c]
            lst = []
            for e in lat.below[p]:
                dj = Gc.get(e)
                if dj:
                    lst.append((e, lat.K[e][p], sum(dj.values())))
            opts.append(lst)
        # suffix reachable S sets for pruning
        suffix = [None] * (len(kids) + 1)
        suffix[len(kids)] = {tuple([0] * nbl)}
        for i in range(len(kids) - 1, -1, -1):
            s = set()
            for (e, K, w) in opts[i]:
                for S in suffix[i + 1]:
                    s.add(_addS(S, K))
            suffix[i] = s
        Kq = tuple([0] * nbl) if q is None else lat.K[q][p]
        out = []

        def rec(i, S, tup, w):
            if i == len(kids):
                if self.cond(p, S, l):
                    out.append((tuple(tup), w))
                return
            for (e, K, w2) in opts[i]:
                S2 = _addS(S, K)
                # prune: some suffix completion must satisfy cond
                if any(self.cond(p, _addS(S2, T), l) for T in suffix[i + 1]):
                    tup.append(e)
                    rec(i + 1, S2, tup, w * w2)
                    tup.pop()
        rec(0, Kq, [], 1)
        res = out
        cache[key] = res
        return res

    def _child_choices(self, c, e):
        """List of (p', weight) for child c given edge partition e."""
        key = (c, e)
        cache = self._cc_cache
        r = cache.get(key)
        if r is None:
            r = []
            for p2 in self.lat.above[e]:
                dj = self.F[c].get((p2, e))
                if dj:
                    r.append((p2, sum(dj.values())))
            cache[key] = r
        return r

    def sample(self, rng: random.Random):
        """Uniform sample (over unconnected data).  Returns (vp, ep) lists."""
        T = self.tree
        vp = [0] * T.n
        ep = [0] * T.m
        # root
        roots = []
        tot = []
        cum = 0
        for p, dj in self.F[self.root].items():
            cum += sum(dj.values())
            roots.append(p)
            tot.append(cum)
        r = rng.randrange(cum)
        p0 = roots[bisect.bisect_right(tot, r)]
        stack = [(self.root, p0, None)]
        while stack:
            v, p, q = stack.pop()
            vp[v] = p
            kids = self.children[v]
            if not kids:
                continue
            tl = self._tuples(v, p, q)
            cumkey = ("tc", v, p, q)
            cw = self._cum.get(cumkey)
            if cw is None:
                c = 0
                cw = []
                for (tup, w) in tl:
                    c += w
                    cw.append(c)
                self._cum[cumkey] = cw
            r = rng.randrange(cw[-1])
            tup, _ = tl[bisect.bisect_right(cw, r)]
            for (c_, ei), e in zip(kids, tup):
                ep[ei] = e
                # choose child's p' with weight F_c[(p', e)]
                ch = self._child_choices(c_, e)
                if len(ch) == 1:
                    p2 = ch[0][0]
                else:
                    ck = ("cc", c_, e)
                    cw2 = self._cum.get(ck)
                    if cw2 is None:
                        c = 0
                        cw2 = []
                        for (_, w) in ch:
                            c += w
                            cw2.append(c)
                        self._cum[ck] = cw2
                    r2 = rng.randrange(cw2[-1])
                    p2 = ch[bisect.bisect_right(cw2, r2)][0]
                stack.append((c_, p2, e))
        return vp, ep

    # ------------------------------------------------------------------
    def enumerate(self):
        """Generator over all (vp, ep) (tuples) -- unconnected data."""
        T = self.tree
        kids_of = self.children
        root = self.root
        order = self.order

        # recursive generator producing dict-free assignment as list pairs
        def gen_vertex(v, p, q):
            """yield list of (kind, idx, value) triples for subtree below v (inclusive of v's p)"""
            kids = kids_of[v]
            if not kids:
                yield [(0, v, p)]
                return
            for tup, _w in self._tuples(v, p, q):
                # for each child choose p' and recurse
                lists = []
                for (c, ei), e in zip(kids, tup):
                    lists.append([(e, p2) for (p2, _) in self._child_choices(c, e)])
                yield from self._product_children(v, p, kids, tup, lists, 0, [(0, v, p)], gen_vertex)

        # iterative cartesian product helper defined as method below
        for p0 in self.F[root]:
            for item in gen_vertex(root, p0, None):
                vp = [0] * T.n
                ep = [0] * T.m
                for (kind, idx, val) in item:
                    if kind == 0:
                        vp[idx] = val
                    else:
                        ep[idx] = val
                yield tuple(vp), tuple(ep)

    def _product_children(self, v, p, kids, tup, lists, i, acc, gen_vertex):
        if i == len(kids):
            yield list(acc)
            return
        (c, ei) = kids[i]
        e = tup[i]
        for (e_, p2) in lists[i]:
            base = len(acc)
            acc.append((1, ei, e))
            for sub in gen_vertex(c, p2, e):
                n0 = len(acc)
                acc.extend(sub)
                yield from self._product_children(v, p, kids, tup, lists, i + 1, acc, gen_vertex)
                del acc[n0:]
            del acc[base:]


# ----------------------------------------------------------------------
# convenient wrappers
# ----------------------------------------------------------------------
def count_data(tree: Tree, d: int, mode: str = "rh", connected: bool = False) -> int:
    dp = TreeDP(tree, d, mode, track_join=connected)
    return dp.count(connected)


def count_connected_incl_excl(tree: Tree, d: int) -> int:
    """Connected count in 'rh' mode via Moebius inversion over the partition lattice of [d]."""
    from math import factorial
    N = {n: count_data(tree, n, "rh", False) for n in range(1, d + 1)}
    total = 0
    for part in set_partitions(list(range(d))):
        k = len(part)
        mu = (-1) ** (k - 1) * factorial(k - 1)
        prod = 1
        for B in part:
            prod *= N[len(B)]
        total += mu * prod
    return total
