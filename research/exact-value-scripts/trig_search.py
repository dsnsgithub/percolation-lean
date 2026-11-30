"""Search x = -(c0 + a*v)/c1 with v = sin, cos, tan of pi*k/n (n<=N, 0<k<n), |c1|,|a|<=H,
c0 any integer, x in the envelope [0.592746050782, 0.592746050794].
This family contains every exactly known 2D threshold of 'trigonometric' type
(2 sin(pi/18), 1-2 sin(pi/18), Wierman-type roots are of this flavour)."""
import numpy as np, mpmath as mp, sys
mp.mp.dps=30
N=int(sys.argv[1]); H=int(sys.argv[2])
Lf,Uf=0.592746050782,0.592746050794
vals=[]
for n in range(2,N+1):
    k=np.arange(1,n)
    g=np.gcd(k,n); k=k[g==1]
    t=np.pi*k/n
    for f,name in ((np.sin,'sin'),(np.cos,'cos'),(np.tan,'tan')):
        v=f(t)
        if name=='tan': v=v[np.abs(v)<1e3]; kk=k[np.abs(f(t))<1e3]
        else: kk=k
        vals.append((v,[(name,int(a),n) for a in kk]))
V=np.concatenate([v for v,_ in vals]); lab=sum((l for _,l in vals),[])
print("values:",len(V))
hits=[]
a=np.arange(-H,H+1)
for c1 in range(1,H+1):   # sign of c1 wlog positive
    lo=c1*Lf; hi=c1*Uf
    S=a[:,None]*V[None,:]
    lo2=lo+S-1e-9; hi2=hi+S+1e-9
    ok=np.floor(hi2)>=np.ceil(lo2)
    ok[a==0,:]=False
    for i,j in zip(*np.nonzero(ok)):
        name,k,n=lab[j]; f={'sin':mp.sin,'cos':mp.cos,'tan':mp.tan}[name]
        v=f(mp.pi*k/n); aa=int(a[i])
        lo_e=c1*mp.mpf('0.592746050782')+aa*v; hi_e=c1*mp.mpf('0.592746050794')+aa*v
        if mp.floor(hi_e)>=mp.ceil(lo_e):
            c0=-int(mp.floor(hi_e)); hits.append((c1,aa,c0,name,k,n, float(-(c0+aa*v)/c1)))
print(f"N={N} H={H}: {len(hits)} hits")
for h in hits[:50]: print(h)
