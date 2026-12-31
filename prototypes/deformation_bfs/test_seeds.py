import random, time
from tmcore import *
from seeds import *

def slopes(b):
    s=[];run=0
    for x in b[:-1]:
        run+=x; s.append(1+run)
    return tuple(s)

def run(g, trials=5):
    d = g//2+1
    PT = PartTable.get(d)
    bs = ballot_sequences(g)
    print("g=%d d=%d ballot sequences: %d" % (g, d, len(bs)))
    nH, hedges = caterpillar_H(g)
    hcl = canon_H_graph(nH, hedges)
    digs = {}
    for b in bs:
        M = caterpillar_seed(g, b)
        info = fd_analyze(M, PT, g)
        assert info is not None, b
        dH = canon_H(info.G)
        assert dH == hcl, "H not caterpillar for %s" % (b,)
        rows = info.rowsL
        assert all(sum(1 for x in r if x) == 1 for r in rows)
        assert all(sum(1 for r in rows if r[j]) == 1 for j in range(M.ne))
        assert abs(info.mult) == 1, (b, info.mult)
        assert info.viol == [], (b, info.viol)
        dg = canon_morphism(M, info.G)
        digs.setdefault(dg, []).append(b)
        for _ in range(trials):
            rng = random.Random(random.random())
            M2 = caterpillar_seed(g, b, rng)
            i2 = fd_analyze(M2, PT, g)
            assert i2 is not None
            assert canon_morphism(M2, i2.G) == dg, "choice-dependence for %s" % (b,)
    # isomorphic iff slope sequence equal up to reversal
    classes = {}
    for b in bs:
        s = slopes(b); key = min(s, s[::-1])
        classes.setdefault(key, []).append(b)
    print("  ballot sequences: %d ; iso classes of seeds: %d ; ballot sequences modulo reversal: %d" % (len(bs), len(digs), len(classes)))
    assert len(digs) == len(classes)
    # check the grouping is exactly the reversal grouping
    g1 = sorted(sorted(v) for v in digs.values()); g2 = sorted(sorted(v) for v in classes.values())
    assert g1 == g2
    print("  all seeds: FD, H = caterpillar of loops, A = permutation-like (diagonal), |Mult|=1, no property violations, free choices irrelevant")

for g in (4, 6, 8, 10):
    t=time.time(); run(g, trials=3 if g<=8 else 1); print("  %.2fs"%(time.time()-t))
