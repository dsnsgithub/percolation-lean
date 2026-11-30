"""PSLQ on [1, x, ..., x^d] for x = 0.59274605079210 (Jacobsen 2015) at tolerance 1e-11
(the width of the envelope of published estimates).  Any relation returned is the
smallest-norm *apparent* relation PSLQ finds at this precision; genuine relations of
smaller height would have been found first (PSLQ finds a relation whose norm is within a
factor of the smallest), so heights well below the reported norm are excluded heuristically."""
import mpmath as mp
mp.mp.dps=30
x=mp.mpf('0.59274605079210')
for d in range(2,13):
    rel=mp.pslq([x**i for i in range(d+1)],tol=mp.mpf('1e-11'),maxcoeff=10**8,maxsteps=10**6)
    if rel is None: print(d,'none'); continue
    h=max(abs(c) for c in rel)
    roots=[r for r in mp.polyroots(rel[::-1],maxsteps=200,extraprec=60) if abs(mp.im(r))<1e-20]
    near=min(roots,key=lambda r:abs(r-x))
    print(f"deg {d}: first apparent relation height {h}: {rel}; nearest real root {mp.nstr(mp.re(near),16)} (dist {mp.nstr(abs(near-x),3)})")
