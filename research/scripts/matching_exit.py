"""exitCost-type finite tests on the matching lattice S* (8 neighbours). A test passing at q
gives q <= p_c(S*), hence (with Russo's duality p_c(S)+p_c(S*)=1, NOT yet formalized)
p_c(S) <= 1-q. Prints, for boxes around the origin, the root of exitCost*=1."""
import sys
from collections import defaultdict
def nb(z):
    x,y=z; return [(x+a,y+b) for a in (-1,0,1) for b in (-1,0,1) if (a,b)!=(0,0)]
def poly(d):
    d=frozenset(d); coeff=defaultdict(int)
    def rec(K,C):
        fr=[v for v in d if v not in K and v not in C and any(w in K for w in nb(v))]
        if not fr:
            N={w for z in K for w in nb(z)}-K
            coeff[(len(K),len(C))]+=sum(1 for w in N if w not in d); return
        v=min(fr); rec(K|{v},C); rec(K,C|{v})
    rec(frozenset([(0,0)]),frozenset()); return coeff
def ev(c,p): return sum(v*p**k*(1-p)**m for (k,m),v in c.items())
def root(c):
    lo,hi=0.,1.
    for _ in range(50):
        m=(lo+hi)/2
        lo,hi=(m,hi) if ev(c,m)<1 else (lo,m)
    return lo
for r in [0,1]:
    d=[(x,y) for x in range(-r,r+1) for y in range(-r,r+1)]
    rt=root(poly(d)); print('box radius',r,len(d),'L*',round(rt,5),'=> U',round(1-rt,5),flush=True)
for d in [[(x,y) for x in range(-1,3) for y in range(-1,2)], [(x,y) for x in range(-1,3) for y in range(-1,3)]]:
    rt=root(poly(d)); print(len(d),'sites L*',round(rt,5),'=> U',round(1-rt,5),flush=True)
