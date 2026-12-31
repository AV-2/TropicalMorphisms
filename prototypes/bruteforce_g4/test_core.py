"""Unit tests for the core library.  Run:  .venv/bin/python -m unittest -v test_core
"""
from __future__ import annotations

import itertools
import random
import unittest
from collections import Counter
from fractions import Fraction

from analysis import analyze
from core import (Datum, build_G, build_H, full_dim_info, is_connected_datum, is_change_minimal,
                  check_refinement, check_RH, canonical_key, canonical_data, labelling_count,
                  edge_length_matrix, pass_once, bareiss_det, det_exact_int)
from dp import TreeDP, count_data, count_connected_incl_excl
from partitions import PartLattice
from symm import h_canonical, P_phi_group, canonical_datum
from trees import Tree, all_trees, path_tree, star_tree


def mat_signature(rows):
    """Row/column-permutation invariant signature (sorted multiset of sorted rows -- weak but handy)."""
    return sorted(tuple(sorted(r)) for r in rows)


class TestPartitions(unittest.TestCase):
    def test_bell_numbers(self):
        self.assertEqual([PartLattice.get(d).n for d in range(1, 6)], [1, 2, 5, 15, 52])

    def test_join_meet(self):
        lat = PartLattice.get(3)
        a = lat.idx[(0, 0, 1)]
        b = lat.idx[(0, 1, 1)]
        self.assertEqual(lat.join[a][b], lat.top)
        self.assertEqual(lat.meet[a][b], lat.bottom)
        self.assertTrue(lat.leq[lat.bottom][a])
        self.assertTrue(lat.leq[a][lat.top])
        self.assertFalse(lat.leq[a][b])


class TestDP(unittest.TestCase):
    def brute(self, T, d):
        lat = PartLattice.get(d)
        cnt = Counter()
        for vp in itertools.product(range(lat.n), repeat=T.n):
            for ep in itertools.product(range(lat.n), repeat=T.m):
                M = Datum(T, d, vp, ep)
                if not (check_refinement(M) and check_RH(M)):
                    continue
                cnt["rh"] += 1
                c = is_connected_datum(M)
                cnt["conn"] += c
                if is_change_minimal(M):
                    cnt["cm"] += 1
                    cnt["cmconn"] += c
        return cnt

    def test_small_trees_d2_d3(self):
        for T, d in [(path_tree(3), 3), (path_tree(4), 2), (star_tree(3), 2), (star_tree(3), 3),
                     (path_tree(5), 2), (star_tree(4), 2)]:
            if PartLattice.get(d).n ** (T.n + T.m) > 3e6:
                continue
            b = self.brute(T, d)
            self.assertEqual(count_data(T, d, "rh", False), b["rh"])
            self.assertEqual(count_data(T, d, "rh", True), b["conn"])
            self.assertEqual(count_connected_incl_excl(T, d), b["conn"])
            self.assertEqual(count_data(T, d, "cm", False), b["cm"])
            self.assertEqual(count_data(T, d, "cm", True), b["cmconn"])

    def test_enumeration_matches_count(self):
        T = all_trees(5)[1]
        for mode in ("rh", "cm"):
            dp = TreeDP(T, 3, mode, track_join=False)
            items = list(dp.enumerate())
            self.assertEqual(len(items), dp.count())
            self.assertEqual(len(set(items)), len(items))
            for vp, ep in items[:200]:
                M = Datum(T, 3, vp, ep)
                self.assertTrue(check_refinement(M) and check_RH(M))
                if mode == "cm":
                    self.assertTrue(is_change_minimal(M))

    def test_sampling_is_uniformish(self):
        T = path_tree(4)
        dp = TreeDP(T, 2, "rh", track_join=False)
        rng = random.Random(5)
        items = list(dp.enumerate())
        cnt = Counter(tuple(map(tuple, dp.sample(rng))) for _ in range(len(items) * 200))
        self.assertEqual(len(cnt), len(items))
        mean = sum(cnt.values()) / len(cnt)
        for v in cnt.values():
            self.assertLess(abs(v - mean) / mean, 0.35)


def enumerate_classes(T, d, mode="cm"):
    dp = TreeDP(T, d, mode, track_join=False)
    classes = {}
    for vp, ep in dp.enumerate():
        M = Datum(T, d, vp, ep)
        rec = analyze(M)
        classes.setdefault(rec["key"], []).append((M, rec))
    return classes


class TestGenus2(unittest.TestCase):
    def test_two_full_dimensional_classes(self):
        fd = []
        for T in all_trees(4):
            for key, lst in enumerate_classes(T, 2).items():
                M, rec = lst[0]
                if rec["fd"]:
                    fd.append((T, M, rec))
        self.assertEqual(len(fd), 2)
        sigs = set()
        for T, M, rec in fd:
            G = build_G(M)
            H = build_H(G)
            self.assertEqual(H.genus, 2)
            A = edge_length_matrix(H)
            # diagonal up to permutation
            nz = [[x for x in row if x != 0] for row in A]
            self.assertTrue(all(len(r) == 1 for r in nz))
            diag = sorted(r[0] for r in nz)
            self.assertEqual(abs(rec["mult"]), 1)
            sigs.add((tuple(diag), tuple(sorted(H.hdeg)), len(H.hverts)))
        self.assertIn(((Fraction(1, 2), Fraction(2), Fraction(2)), (3, 3), 2), sigs)    # dumbbell
        self.assertIn(((Fraction(2), Fraction(2), Fraction(2)), (3, 3), 2), sigs)        # theta
        # theta over the star, dumbbell over the path
        for T, M, rec in fd:
            G = build_G(M)
            H = build_H(G)
            loops = sum(1 for h in H.hedges if h["ends"][0] == h["ends"][1])
            if T.max_degree() == 3:
                self.assertEqual(loops, 0)       # theta over star
            else:
                self.assertEqual(loops, 2)       # dumbbell over path

    def test_g2_counts(self):
        for T in all_trees(4):
            self.assertEqual(count_data(T, 2, "cm", False), 1)


def caterpillar_g4_data(variant):
    """Hand-built genus-4 caterpillar-of-loops gluing data (d = 3).

    T: central edge c = {x,y}; pendant paths x-u1-v1, x-u2-v2, y-u3-v3, y-u4-v4.
    variant 'a': slopes (2,3,2): m(B2)=m(B3)=3 ;  variant 'b': slopes (2,1,2): m(B2)=m(B3)=2.
    """
    # vertices: x=0,y=1,u1=2,v1=3,u2=4,v2=5,u3=6,v3=7,u4=8,v4=9
    edges = [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (1, 6), (6, 7), (1, 8), (8, 9)]
    T = Tree(10, edges)
    S = [[0], [1], [2]]
    if variant == "a":
        px = [[0, 1, 2]]
        py = [[0, 1, 2]]
        ec = [[0, 1, 2]]
        pairs = [(0, 1), (0, 2), (1, 2), (0, 1)]       # arbitrary pairs for the four pendant paths
    else:
        px = [[0, 1], [2]]
        py = [[0, 2], [1]]
        ec = [[0], [1], [2]]
        pairs = [(0, 1), (0, 1), (0, 2), (0, 2)]
    vblocks = [px, py]
    eblocks = [ec]

    def pair_blocks(P):
        rest = [i for i in range(3) if i not in P]
        return [list(P), rest]
    # pendant path i: (x or y)-u_i edge, u_i, leaf edge, v_i
    vb = {0: px, 1: py}
    eb = {0: ec}
    for k, (xv, ui, vi, e_in, e_leaf) in enumerate([(0, 2, 3, 1, 2), (0, 4, 5, 3, 4), (1, 6, 7, 5, 6), (1, 8, 9, 7, 8)]):
        P = pairs[k]
        vb[ui] = pair_blocks(P)
        vb[vi] = pair_blocks(P)
        eb[e_in] = pair_blocks(P)
        eb[e_leaf] = [[0], [1], [2]]
    vblocks = [vb[v] for v in range(10)]
    eblocks = [eb[t] for t in range(9)]
    return Datum.from_blocks(T, 3, vblocks, eblocks)


class TestCaterpillar(unittest.TestCase):
    def test_hand_built_caterpillars(self):
        keys = set()
        for variant in ("a", "b"):
            M = caterpillar_g4_data(variant)
            self.assertTrue(check_refinement(M) and check_RH(M) and is_connected_datum(M))
            self.assertTrue(is_change_minimal(M))
            G = build_G(M)
            H = build_H(G)
            self.assertEqual(H.genus, 4)
            self.assertTrue(H.trivalent)
            self.assertEqual(len(H.hedges), 9)
            self.assertTrue(G.dng() and G.no_return() and pass_once(G, H))
            # H = caterpillar of loops: 4 loops, 4 bridges, a path edge in the middle
            loops = sum(1 for h in H.hedges if h["ends"][0] == h["ends"][1])
            self.assertEqual(loops, 4)
            A = edge_length_matrix(H)
            nz = [[x for x in row if x != 0] for row in A]
            self.assertTrue(all(len(r) == 1 for r in nz), "A must be diagonal up to permutation")
            G2, H2, info = full_dim_info(M)
            self.assertNotEqual(info.det, 0)
            self.assertEqual(abs(info.mult), 1)
            keys.add(canonical_key(M, G))
            # structure of H: path A1-B2-B3-A4 with lollipops; check degree structure of the loop vertices
            deg1 = [i for i in range(len(H.hverts)) if H.hdeg[i] == 3]
            self.assertEqual(len(deg1), 6)
        self.assertEqual(len(keys), 2)

    def test_caterpillars_in_enumeration(self):
        # all FD data over the 'H-shaped' tree with H = caterpillar: exactly two classes
        keys_hand = {canonical_key(caterpillar_g4_data(v)) for v in ("a", "b")}
        T = caterpillar_g4_data("a").tree
        cls = enumerate_classes(T, 3)
        fd = {k for k, lst in cls.items() if lst[0][1]["fd"]}
        self.assertTrue(keys_hand <= fd)
        # the caterpillar-of-loops H: 4 loops
        cl = set()
        for k in fd:
            M, rec = cls[k][0]
            G = build_G(M)
            H = build_H(G)
            if sum(1 for h in H.hedges if h["ends"][0] == h["ends"][1]) == 4:
                cl.add(k)
        self.assertEqual(cl, keys_hand)


class TestCanonical(unittest.TestCase):
    @staticmethod
    def permute_sheets(M, pi):
        lat = M.lat
        d = M.d

        def mp(p):
            lab = [None] * d
            for i in range(d):
                lab[pi[i]] = lat.parts[p][i]
            return lat.normalize(lab)
        return Datum(M.tree, d, [mp(p) for p in M.vp], [mp(p) for p in M.ep])

    @staticmethod
    def relabel_tree(M, vperm, eperm):
        T = M.tree
        n = T.n
        edges = [None] * T.m
        for t, (u, v) in enumerate(T.edges):
            edges[eperm[t]] = (vperm[u], vperm[v])
        T2 = Tree(n, edges)
        vp = [None] * n
        for v in range(n):
            vp[vperm[v]] = M.vp[v]
        ep = [None] * T.m
        for t in range(T.m):
            ep[eperm[t]] = M.ep[t]
        return Datum(T2, M.d, vp, ep)

    @staticmethod
    def branch_swap(M, v, comp_vertices, i, j):
        """swap sheets i, j in all partitions in the branch (comp_vertices plus v) -- requires i ~_v j."""
        lat = M.lat
        d = M.d
        S = set(comp_vertices)
        pi = list(range(d))
        pi[i], pi[j] = j, i

        def mp(p):
            lab = [None] * d
            for k in range(d):
                lab[pi[k]] = lat.parts[p][k]
            return lat.normalize(lab)
        vp = list(M.vp)
        ep = list(M.ep)
        for w in S:
            vp[w] = mp(vp[w])
        for t, (a, b) in enumerate(M.tree.edges):
            if (a in S or a == v) and (b in S or b == v) and (a in S or b in S):
                ep[t] = mp(ep[t])
        return Datum(M.tree, d, vp, ep)

    def test_invariance_under_relabelling(self):
        rng = random.Random(7)
        T = all_trees(10)[40]
        dp = TreeDP(T, 3, "cm", track_join=False)
        items = list(dp.enumerate())
        for vp, ep in rng.sample(items, 30):
            M = Datum(T, 3, vp, ep)
            k0 = canonical_key(M)
            pi = list(range(3))
            rng.shuffle(pi)
            vperm = list(range(T.n))
            rng.shuffle(vperm)
            eperm = list(range(T.m))
            rng.shuffle(eperm)
            M2 = self.relabel_tree(self.permute_sheets(M, pi), vperm, eperm)
            self.assertEqual(canonical_key(M2), k0)

    def test_branch_swap_isomorphism(self):
        rng = random.Random(11)
        T = all_trees(10)[40]
        dp = TreeDP(T, 3, "cm", track_join=False)
        items = list(dp.enumerate())
        n_done = 0
        for vp, ep in rng.sample(items, 60):
            M = Datum(T, 3, vp, ep)
            lat = M.lat
            v = rng.randrange(T.n)
            pv = lat.parts[M.vp[v]]
            pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if pv[i] == pv[j]]
            if not pairs or T.deg[v] < 2:
                continue
            i, j = rng.choice(pairs)
            # a branch at v: choose a neighbour w and the component of T - v containing w
            w, _ = rng.choice(T.adj[v])
            comp = set()
            stack = [w]
            while stack:
                x = stack.pop()
                if x in comp:
                    continue
                comp.add(x)
                for (y, _) in T.adj[x]:
                    if y != v and y not in comp:
                        stack.append(y)
            M2 = self.branch_swap(M, v, comp, i, j)
            self.assertTrue(check_refinement(M2) and check_RH(M2))
            self.assertEqual(canonical_key(M2), canonical_key(M))
            n_done += 1
        self.assertGreater(n_done, 5)

    def test_orbit_sizes_per_class(self):
        for ti in (0, 40, 66, 94):
            T = all_trees(10)[ti]
            cls = enumerate_classes(T, 3)
            autT = T.aut_order()
            for key, lst in cls.items():
                M, rec = lst[0]
                G = rec["_G"]
                cd = canonical_data(M, G)
                L = labelling_count(M, G)
                self.assertEqual((L * autT) % cd["aut_order"], 0)
                self.assertEqual(L * autT // cd["aut_order"], len(lst))

    def test_canonical_datum_roundtrip(self):
        T = all_trees(10)[10]
        cls = enumerate_classes(T, 3)
        for key, lst in list(cls.items())[:60]:
            M, rec = lst[0]
            cdm = canonical_datum(M)
            T2 = Tree(T.n, cdm["tree_edges"])
            M2 = Datum.from_blocks(T2, 3, cdm["vblocks"], cdm["eblocks"])
            self.assertTrue(check_refinement(M2) and check_RH(M2) and is_connected_datum(M2) == rec["conn"])
            self.assertEqual(canonical_key(M2), key)
            # canonical datum is a function of the class: recompute from a different representative
            M3, _ = lst[-1]
            cdm3 = canonical_datum(M3)
            self.assertEqual(cdm3["tree_edges"], cdm["tree_edges"])
            self.assertEqual(cdm3["vblocks"], cdm["vblocks"])
            self.assertEqual(cdm3["eblocks"], cdm["eblocks"])


class TestDet(unittest.TestCase):
    def test_bareiss_vs_flint(self):
        rng = random.Random(3)
        for _ in range(50):
            n = rng.randrange(1, 8)
            A = [[rng.randrange(-5, 6) for _ in range(n)] for _ in range(n)]
            self.assertEqual(bareiss_det(A), det_exact_int(A))


if __name__ == "__main__":
    unittest.main()
