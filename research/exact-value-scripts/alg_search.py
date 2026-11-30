"""Exhaustive search: integer polynomials c0 + c1 x + ... + cd x^d (height <= H)
with a root in the envelope [L,U] = [0.592746050782, 0.592746050794].
For each (c1..cd) the range of S(x)=sum_{i>=1} c_i x^i over [L,U] is computed by
interval arithmetic (x>0 so x^i is increasing); a root needs an integer c0 in [-Smax,-Smin].
Float pre-filter, exact Fraction re-check of every candidate."""
import numpy as np, itertools, sys
from fractions import Fraction as F
L=F(592746050782,10**12); U=F(592746050794,10**12)
Lf,Uf=float(L),float(U)
def search(d,H):
    rng=np.arange(-H,H+1,dtype=np.float64)
    hits=[]
    # enumerate c2..cd via itertools, vectorize over c1
    for tail in itertools.product(range(-H,H+1),repeat=d-1):
        lo=np.zeros_like(rng); hi=np.zeros_like(rng)
        for i,c in enumerate(tail, start=2):
            a,b=c*Lf**i,c*Uf**i
            lo+=min(a,b); hi+=max(a,b)
        a,b=rng*Lf,rng*Uf
        lo2=lo+np.minimum(a,b)-1e-9; hi2=hi+np.maximum(a,b)+1e-9
        ok=np.floor(-lo2)>=np.ceil(-hi2)
        for j in np.nonzero(ok)[0]:
            cs=(int(rng[j]),)+tail
            if all(c==0 for c in cs): continue
            # exact check
            lo_e=sum(min(c*L**i,c*U**i) for i,c in enumerate(cs,1))
            hi_e=sum(max(c*L**i,c*U**i) for i,c in enumerate(cs,1))
            import math
            c0lo=math.ceil(-hi_e); c0hi=math.floor(-lo_e)
            for c0 in range(c0lo,c0hi+1):
                if abs(c0)<=H: hits.append((c0,)+cs)
    return hits
if __name__=="__main__":
    d=int(sys.argv[1]); H=int(sys.argv[2])
    h=search(d,H)
    # remove those that are multiples / reducible duplicates later
    print(f"degree<={d} height<={H}: {len(h)} candidate polynomials with interval-arith root window")
    for x in h[:40]: print(x)
