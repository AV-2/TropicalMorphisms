"""Set partitions of [d] (restricted growth strings) and the lattice operations
needed for gluing data.

A partition of [d] = {0,...,d-1} is encoded as a restricted growth string (RGS):
a tuple p with p[0] = 0 and p[i] <= 1 + max(p[:i]); p[i] is the index of the block
containing sheet i.  Blocks are numbered in order of their smallest element.
"""
from __future__ import annotations

import itertools
from functools import lru_cache


def restricted_growth_strings(d: int):
    """All set partitions of range(d) as RGS tuples, in lexicographic order."""
    def rec(prefix, mx):
        if len(prefix) == d:
            yield tuple(prefix)
            return
        for a in range(mx + 2):
            prefix.append(a)
            yield from rec(prefix, max(mx, a))
            prefix.pop()
    if d == 0:
        yield ()
        return
    yield from rec([0], 0)


class PartLattice:
    """The lattice of set partitions of [d] with precomputed tables.

    Attributes
    ----------
    parts : list of RGS tuples; the index into this list is the 'partition id'.
    nb[p] : number of blocks of partition p
    sizes[p] : tuple of block sizes (block a = a-th block of RGS)
    leq[q][p] : True iff q is finer than (or equal to) p  (every block of q inside a block of p)
    K[q][p] : for q <= p, tuple over blocks A of p of the number of blocks of q inside A
    join[a][b], meet[a][b]
    """

    _cache: dict = {}

    @classmethod
    def get(cls, d: int) -> "PartLattice":
        if d not in cls._cache:
            cls._cache[d] = cls(d)
        return cls._cache[d]

    def __init__(self, d: int):
        self.d = d
        self.parts = list(restricted_growth_strings(d))
        self.idx = {p: i for i, p in enumerate(self.parts)}
        self.n = len(self.parts)
        self.nb = [max(p) + 1 for p in self.parts]
        self.sizes = [tuple(p.count(a) for a in range(max(p) + 1)) for p in self.parts]
        self.blocks = [tuple(tuple(i for i in range(d) if p[i] == a) for a in range(max(p) + 1))
                       for p in self.parts]
        n = self.n
        self.leq = [[False] * n for _ in range(n)]
        self.K = [[None] * n for _ in range(n)]
        for qi, q in enumerate(self.parts):
            for pi, p in enumerate(self.parts):
                ok = all(not (q[i] == q[j]) or p[i] == p[j] for i in range(d) for j in range(i + 1, d))
                self.leq[qi][pi] = ok
                if ok:
                    # number of blocks of q inside each block of p
                    cnt = [0] * (max(p) + 1)
                    for b in range(max(q) + 1):
                        i = q.index(b)
                        cnt[p[i]] += 1
                    self.K[qi][pi] = tuple(cnt)
        # join (finest common coarsening) and meet (common refinement)
        self.join = [[0] * n for _ in range(n)]
        self.meet = [[0] * n for _ in range(n)]
        for ai, a in enumerate(self.parts):
            for bi, b in enumerate(self.parts):
                self.join[ai][bi] = self._join(a, b)
                self.meet[ai][bi] = self._meet(a, b)
        self.top = self.idx[tuple([0] * d)]       # single block
        self.bottom = self.idx[tuple(range(d))]   # all singletons
        # list of q <= p for each p
        self.below = [[qi for qi in range(n) if self.leq[qi][pi]] for pi in range(n)]
        # list of p >= q for each q
        self.above = [[pi for pi in range(n) if self.leq[qi][pi]] for qi in range(n)]

    def _join(self, a, b):
        d = self.d
        parent = list(range(d))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for p in (a, b):
            first = {}
            for i, blk in enumerate(p):
                if blk in first:
                    ri, rj = find(i), find(first[blk])
                    if ri != rj:
                        parent[ri] = rj
                else:
                    first[blk] = i
        return self.idx[self._normalize([find(i) for i in range(d)])]

    def _meet(self, a, b):
        return self.idx[self._normalize([(a[i], b[i]) for i in range(self.d)])]

    @staticmethod
    def _normalize(labels):
        mp = {}
        out = []
        for x in labels:
            if x not in mp:
                mp[x] = len(mp)
            out.append(mp[x])
        return tuple(out)

    def normalize(self, labels) -> int:
        return self.idx[self._normalize(labels)]


def set_partitions(items):
    """All set partitions of a list (as lists of lists); used for Moebius inversion."""
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        # put first in its own block
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
