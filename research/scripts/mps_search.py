import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
D=int(sys.argv[1]); p=float(sys.argv[2]); q=1-p
nM=D*D
def unpack(x):
    i=0
    def take(n):
        nonlocal i; v=np.exp(x[i:i+n]); i+=n; return v
    A0=take(nM).reshape(D,D);A1=take(nM).reshape(D,D);G0=take(nM).reshape(D,D);G1=take(nM).reshape(D,D)
    a=take(D);b=take(D)
    return A0,A1,G0,G1,a,b
def viol(x):
    A0,A1,G0,G1,a,b=unpack(x)
    B=p*A1+q*A0
    s=a@b
    a=a/np.sqrt(s); b=b/np.sqrt(s)
    cons=[(a,a@G0),(G0@b,b),(G0@A0,A0@G0),(G0@B,A1@G1),(G1@B,A0@G0),(G1@B,A1@G1)]
    v=0
    for l,r in cons:
        v+=np.sum(np.maximum(0,np.log(l)-np.log(r))**2)
    return v, a@A1@b
best=None
for trial in range(40):
    x0=rng.normal(size=4*nM+2*D)*2
    f=lambda x: viol(x)[0]*100+viol(x)[1]
    r=minimize(f,x0,method='L-BFGS-B',options={'maxiter':5000})
    v,psi=viol(r.x)
    if best is None or (v<1e-10 and psi<best[1]) or (best[0]>1e-10 and v<best[0]):
        best=(v,psi,r.x)
print(D,p,"viol",best[0],"psi1",best[1])
np.save(f"best_{D}_{p}.npy",best[2])
