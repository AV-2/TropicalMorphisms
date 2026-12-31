"""mult_db.py g [db] : list FD classes with |Mult|>=3, and tabulate (|Mult|, #generalized tripods) for |Mult|>=2."""
import sys, sqlite3, json
from collections import Counter
from fractions import Fraction
from tmcore import *
g=int(sys.argv[1]); db=sys.argv[2] if len(sys.argv)>2 else 'fd_g%d.sqlite'%g
d=g//2+1; PT=PartTable.get(d); L=lcm_upto(d)
con=sqlite3.connect('file:%s?mode=ro'%db,uri=True)
tab=Counter(); out=[]; notrip=[]
for nid,blob,mult in con.execute("select id,datum,mult from fd where mult>=2"):
    M=GD.from_blob(blob); info=fd_analyze(M,PT,g,want_checks=False)
    inc=M.inc(); supp=[frozenset(j for j,x in enumerate(r) if x) for r in info.rowsL]
    n=0
    for v,es in enumerate(inc):
        if len(es)==3:
            i,j,k=es
            if all(frozenset(p) in supp for p in ((i,j),(i,k),(j,k))): n+=1
    tab[(mult,n)]+=1
    if mult>=3: out.append((nid,mult,n,blob.hex()))
    if mult==2 and n==0 and len(notrip)<200: notrip.append((nid,info))
print("(|Mult|, #tripods) -> count:",sorted(tab.items()))
print("classes with |Mult|>=3:",len(out))
for o in out[:50]: print("  id %d mult %d tripods %d datum %s"%o)
# features of mult-2 without tripod
feat=Counter()
for nid,info in notrip:
    G=info.G
    ms=sorted(Counter(G.em[e] for (x,y,p) in G.hedges for e in p).items())
    dens=tuple(sorted(Counter(d_ for d_ in info.ds).items()))
    feat[(info.lT,dens,tuple(ms))]+=1
print("mult-2 without tripod: (l(T), row-denominator multiset, core edge-multiplicity multiset) -> count")
for k,v in feat.most_common(15): print("  ",k,v)
