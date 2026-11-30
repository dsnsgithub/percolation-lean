import numpy as np, sys, itertools
D=int(sys.argv[1]); p=float(sys.argv[2]); q=1-p
x=np.load(f"best_{D}_{p}.npy")
nM=D*D
v=np.exp(x); A0=v[:nM].reshape(D,D);A1=v[nM:2*nM].reshape(D,D);G0=v[2*nM:3*nM].reshape(D,D);G1=v[3*nM:4*nM].reshape(D,D);a=v[4*nM:4*nM+D];b=v[4*nM+D:]
s=a@b;a/=np.sqrt(s);b/=np.sqrt(s)
np.set_printoptions(precision=4)
print("A0",A0,"A1",A1,"G0",G0,"G1",G1,"a",a,"b",b,sep="\n")
B=p*A1+q*A0
def psi(w):
    M=a.copy()
    for c in w: M=M@(A1 if c else A0)
    return M@b
def epsi(w):
    w=[0]+list(w)+[0]
    M=a.copy()
    for y in range(1,len(w)):
        M=M@(B if (w[y] or w[y-1]) else A0)
    return M@b
worst=0
for L in range(1,13):
    for w in itertools.product([0,1],repeat=L):
        if w[0]==0 or w[-1]==0: continue
        r=epsi(w)/psi(w); worst=max(worst,r)
print("worst ratio",worst, "psi1",psi([1]),"psi0",a@b)
