"""
seeds.py -- caterpillar-of-loops seeds (one per ballot sequence) and the abstract
caterpillar-of-loops graph H^CL_g for verification.
"""
import random
from tmcore import PartTable, GD


def ballot_sequences(g):
    """all b_1..b_g in {+1,-1}, b_1=+1, b_g=-1, partial sums >= 0, total 0"""
    out = []

    def rec(seq, s):
        if len(seq) == g:
            if s == 0:
                out.append(tuple(seq))
            return
        rem = g - len(seq)
        for b in (1, -1):
            s2 = s + b
            if s2 < 0 or s2 > rem - 1:
                continue
            seq.append(b)
            rec(seq, s2)
            seq.pop()

    rec([], 0)
    return [b for b in out if b[0] == 1 and b[-1] == -1]


def caterpillar_H(g):
    """edge list of the genus-g caterpillar of loops (vertices 0..2g-3)"""
    # A_1..A_g -> 0..g-1 ; B_2..B_{g-1} -> g..2g-3
    A = {i: i - 1 for i in range(1, g + 1)}
    B = {i: g + (i - 2) for i in range(2, g)}
    edges = []
    # path A_1 - B_2 - ... - B_{g-1} - A_g
    edges.append((A[1], B[2]))
    for i in range(2, g - 1):
        edges.append((B[i], B[i + 1]))
    edges.append((B[g - 1], A[g]))
    # loops at A_1 and A_g, lollipops at B_i
    edges.append((A[1], A[1]))
    edges.append((A[g], A[g]))
    for i in range(2, g):
        edges.append((B[i], A[i]))
        edges.append((A[i], A[i]))
    assert len(edges) == 3 * g - 3
    return 2 * g - 2, edges


def caterpillar_seed(g, b, rng=None):
    """Gluing datum of the caterpillar-of-loops morphism for ballot sequence b.
    rng: optional random.Random to randomise the free choices (dropped sheet, pair L_i)."""
    d = g // 2 + 1
    PT = PartTable.get(d)
    assert len(b) == g
    s = {}
    run = 0
    for i in range(1, g):
        run += b[i - 1]
        s[i] = 1 + run
    assert s[1] == 2 and s[g - 1] == 2
    # sheet sets
    S = {1: [0, 1]}
    Bset = {}
    nxt = 2
    for i in range(2, g):
        if s[i] == s[i - 1] + 1:
            Bset[i] = list(S[i - 1]) + [nxt]
            nxt += 1
            S[i] = list(Bset[i])
        else:
            assert s[i] == s[i - 1] - 1
            Bset[i] = list(S[i - 1])
            Sl = list(Bset[i])
            if rng is None:
                Sl.pop()
            else:
                Sl.pop(rng.randrange(len(Sl)))
            S[i] = Sl
    assert nxt == d, (nxt, d)
    assert len(S[g - 1]) == 2
    L = {1: list(S[1]), g: list(S[g - 1])}
    for i in range(2, g):
        if rng is None:
            L[i] = sorted(Bset[i])[:2]
        else:
            L[i] = sorted(rng.sample(Bset[i], 2))
    # tree
    vid = {}

    def V(name):
        if name not in vid:
            vid[name] = len(vid)
        return vid[name]

    for i in range(2, g):
        V(("b", i))
    for i in range(1, g + 1):
        V(("u", i))
        V(("v", i))
    edges = []
    epart = []
    # spine edges sigma_i = {b_i, b_{i+1}}, i = 2..g-2
    for i in range(2, g - 1):
        edges.append((V(("b", i)), V(("b", i + 1))))
        epart.append(PT.from_blocks([S[i]]))
    for i in range(1, g + 1):
        anchor = 2 if i == 1 else (g - 1 if i == g else i)
        edges.append((V(("b", anchor)), V(("u", i))))   # p_i
        epart.append(PT.from_blocks([L[i]]))
        edges.append((V(("u", i)), V(("v", i))))        # l_i
        epart.append(PT.discrete)
    nv = len(vid)
    pv = [PT.discrete] * nv
    for i in range(2, g):
        pv[V(("b", i))] = PT.from_blocks([Bset[i]])
    for i in range(1, g + 1):
        pv[V(("u", i))] = PT.from_blocks([L[i]])
        pv[V(("v", i))] = PT.from_blocks([L[i]])
    ne = len(edges)
    assert ne == 3 * g - 3, ne
    return GD(d, nv, ne, edges, pv, epart)
