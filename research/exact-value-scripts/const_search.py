"""Exhaustive small-height search for linear relations
   c0 + c1*x + a*K1 + b*K2 = 0   (integers, |c1|,|a|,|b| <= H, c0 arbitrary)
with x anywhere in the envelope [0.592746050782, 0.592746050794], for pairs of classical
constants K1, K2. Interval test: x-term range plus constants (known to 40 digits) must
contain an integer.  Reports every surviving tuple (expected: none for small H)."""
import mpmath as mp, numpy as np, itertools, sys
mp.mp.dps=40
import os
L=mp.mpf(os.environ.get('ENV_L','0.592746050782')); U=mp.mpf(os.environ.get('ENV_U','0.592746050794'))
K={'pi':mp.pi,'1/pi':1/mp.pi,'pi^2':mp.pi**2,'sqrt2':mp.sqrt(2),'sqrt3':mp.sqrt(3),'sqrt5':mp.sqrt(5),
   'ln2':mp.log(2),'ln3':mp.log(3),'e':mp.e,'gamma':mp.euler,'catalan':mp.catalan,'zeta3':mp.zeta(3),
   'sqrt7':mp.sqrt(7),'ln5':mp.log(5),'sin(pi/18)':mp.sin(mp.pi/18),'cbrt2':mp.cbrt(2),'phi':(1+mp.sqrt(5))/2}
H=int(sys.argv[1]) if len(sys.argv)>1 else 25
r=np.arange(-H,H+1,dtype=np.float64)
Lf,Uf=float(L),float(U)
tot=0; hits=[]
names=list(K)
for i,j in itertools.combinations(range(len(names)),2):
    k1,k2=float(K[names[i]]),float(K[names[j]])
    # grid over (c1,a,b)
    base=r[:,None]*k1+r[None,:]*k2
    for cc in range(-H,H+1):
      if cc==0: continue
      lo=min(cc*Lf,cc*Uf)+base-1e-10; hi=max(cc*Lf,cc*Uf)+base+1e-10
      ok=np.floor(hi)>=np.ceil(lo)
      for idx in zip(*np.nonzero(ok)):
        aa,bb=(int(r[t]) for t in idx)
        # exact recheck with mpmath, tight
        lo_e=min(cc*L,cc*U)+aa*K[names[i]]+bb*K[names[j]]
        hi_e=max(cc*L,cc*U)+aa*K[names[i]]+bb*K[names[j]]
        if mp.floor(hi_e)>=mp.ceil(lo_e):
            hits.append((names[i],names[j],cc,aa,bb,float(-(aa*K[names[i]]+bb*K[names[j]]-mp.floor(hi_e))/cc)))
    tot+=1
print(f"pairs={tot}, H={H}, x-involving relations found: {len(hits)}")
for h in hits: print(h)
