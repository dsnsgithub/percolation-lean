import numpy as np, sys, itertools
from scipy.optimize import minimize
D=int(sys.argv[1]); p=float(sys.argv[2]); q=1-p; seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
rng=np.random.default_rng(seed)
nM=D*D
def unpack(x):
    R=x[:nM].reshape(D,D); A0=np.exp(R); A0/=A0.sum(1,keepdims=True)
    A1=np.exp(x[nM:2*nM]).reshape(D,D); G0=np.exp(x[2*nM:3*nM]).reshape(D,D); G1=np.exp(x[3*nM:4*nM]).reshape(D,D)
    w,V=np.linalg.eig(A0.T); k=np.argmin(abs(w-1)); a=np.real(V[:,k]); a=abs(a)/abs(a).sum()
    b=np.ones(D)
    return A0,A1,G0,G1,a,b
def viol(x):
    A0,A1,G0,G1,a,b=unpack(x)
    B=p*A1+q*A0
    cons=[(a,a@G0),(G0@b,b),(G0@A0,A0@G0),(G0@B,A1@G1),(G1@B,A0@G0),(G1@B,A1@G1)]
    v=0
    for l,r in cons:
        v+=np.sum(np.maximum(0,(l-r)/(abs(r)+1e-3))**2)
    return v, a@A1@b
def psi_fns(x):
    A0,A1,G0,G1,a,b=unpack(x); B=p*A1+q*A0
    def psi(w):
        M=a.copy()
        for c in w: M=M@(A1 if c else A0)
        return M@b
    def epsi(w):
        w=[0]+list(w)+[0]; M=a.copy()
        for y in range(1,len(w)): M=M@(B if (w[y] or w[y-1]) else A0)
        return M@b
    return psi,epsi
best=None
for trial in range(30):
    x0=rng.normal(size=4*nM)*2
    f=lambda x: viol(x)[0]*1000+viol(x)[1]
    r=minimize(f,x0,method='L-BFGS-B',options={'maxiter':3000})
    v,ps=viol(r.x)
    if v<1e-12 and (best is None or ps<best[1]): best=(v,ps,r.x)
if best is None: print(D,p,"no feasible"); sys.exit()
psi,epsi=psi_fns(best[2]); worst=0
for L in range(1,12):
    for w in itertools.product([0,1],repeat=L):
        if w[0] and w[-1]: worst=max(worst,epsi(w)/psi(w))
print(D,p,"viol",best[0],"psi1",best[1],"worst",worst)
np.save(f"b2_{D}_{p}.npy",best[2])
