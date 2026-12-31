"""Tree utilities: enumeration of non-isomorphic trees, rooted shapes, automorphism counts."""
from __future__ import annotations

import math
from functools import lru_cache

import networkx as nx


class Tree:
    """A labelled tree on vertices 0..n-1 with an ordered list of edges (u, v)."""
    __slots__ = ("n", "edges", "adj", "deg", "leaves")

    def __init__(self, n, edges):
        self.n = n
        self.edges = [tuple(e) for e in edges]
        assert len(self.edges) == n - 1
        self.adj = [[] for _ in range(n)]       # adj[v] = list of (nbr, edge index)
        for i, (u, v) in enumerate(self.edges):
            self.adj[u].append((v, i))
            self.adj[v].append((u, i))
        self.deg = [len(a) for a in self.adj]
        self.leaves = [v for v in range(n) if self.deg[v] == 1]

    @property
    def m(self):
        return len(self.edges)

    @staticmethod
    def from_nx(G: nx.Graph) -> "Tree":
        nodes = sorted(G.nodes())
        idx = {v: i for i, v in enumerate(nodes)}
        edges = sorted((min(idx[u], idx[v]), max(idx[u], idx[v])) for u, v in G.edges())
        return Tree(len(nodes), edges)

    def to_nx(self) -> nx.Graph:
        G = nx.Graph()
        G.add_nodes_from(range(self.n))
        G.add_edges_from(self.edges)
        return G

    def max_degree(self):
        return max(self.deg)

    def rooted_children(self, root):
        """Return (parent, parent_edge, order, children) for the tree rooted at `root`.

        order: vertices in DFS preorder; children[v] = list of (child, edge_index).
        """
        parent = [-1] * self.n
        pedge = [-1] * self.n
        children = [[] for _ in range(self.n)]
        order = []
        stack = [root]
        seen = [False] * self.n
        seen[root] = True
        while stack:
            v = stack.pop()
            order.append(v)
            for (w, ei) in self.adj[v]:
                if not seen[w]:
                    seen[w] = True
                    parent[w] = v
                    pedge[w] = ei
                    children[v].append((w, ei))
                    stack.append(w)
        return parent, pedge, order, children

    def shape(self, root):
        """Canonical (AHU) nested tuple of the tree rooted at root."""
        _, _, _, children = self.rooted_children(root)

        def rec(v):
            return tuple(sorted(rec(c) for c, _ in children[v]))
        return rec(root)

    def aut_order(self) -> int:
        """|Aut(T)| as a tree (graph automorphisms), via the centre."""
        G = self.to_nx()
        centers = nx.center(G)
        if len(centers) == 1:
            return _rooted_aut(self, centers[0], -1)[1]
        a, b = centers
        sha, sa = _rooted_aut(self, a, b)
        shb, sb = _rooted_aut(self, b, a)
        return sa * sb * (2 if sha == shb else 1)


def _rooted_aut(tree: Tree, root: int, banned: int):
    """(canonical shape, |Aut|) of the subtree rooted at `root` away from `banned`."""
    from collections import Counter

    def rec(v, par):
        res = [rec(w, v) for (w, _) in tree.adj[v] if w != par]
        shapes = sorted(s for s, _ in res)
        total = 1
        for _, a in res:
            total *= a
        for s, c in Counter(shapes).items():
            total *= math.factorial(c)
        return tuple(shapes), total
    return rec(root, banned)


@lru_cache(maxsize=None)
def all_trees(nvert: int, maxdeg: int | None = None):
    """All non-isomorphic trees with nvert vertices (optionally with max degree <= maxdeg)."""
    out = []
    for G in nx.nonisomorphic_trees(nvert):
        if maxdeg is not None and max(dict(G.degree()).values()) > maxdeg:
            continue
        out.append(Tree.from_nx(G))
    return tuple(out)


def path_tree(nvert):
    return Tree(nvert, [(i, i + 1) for i in range(nvert - 1)])


def star_tree(nleaves):
    return Tree(nleaves + 1, [(0, i + 1) for i in range(nleaves)])
