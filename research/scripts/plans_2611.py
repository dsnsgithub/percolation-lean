from fractions import Fraction as Fr
exec(open('check_2611_lower.py').read().split('# published law')[1].split('shapes=')[0].replace('',''), globals()) if False else None
q=Fr(11171,20000); p=1-q; d=Fr(337,5000); g=Fr(1459,2500); M=Fr(41009,100000); N=Fr(2367,5000)
def nat(a): return p if a=='W' else 1-q*q
def mass(m,k,y,a):
    j=sum(y[:m]); u=nat(a); ds=0 if a=='W' else d
    pm=u**j*(1-u)**(m-j) if m<2 else {0:(1-u)**2,1:u*(1-u)+ds*u*u,2:(1-2*ds)*u*u}[j]
    h=g if (m==2 and j==1) else 1
    if k:
        s = p if a=='S' else p*(1+h*q)
        pm*= s if y[m] else 1-s
    return pm
codes={(0,1):[(0,0),(0,1),(1,1)],(1,0):[(0,0),(0,1),(1,1)],
 (1,1):[(0,0),(2,2),(0,2),(0,1),(1,1),(1,3),(3,3)],
 (2,0):[(0,0),(0,1),(1,1),(1,3),(2,2),(2,3),(3,3)],
 (2,1):[(0,0),(2,2),(4,4),(0,4),(0,1),(1,1),(5,5),(1,5),(1,3),(6,6),(2,6),(2,3),(3,3),(3,7),(7,7)]}
for (m,k),pl in codes.items():
    n=m+k
    for v in ((M if m==2 else min(M,g*N)),Fr(1)):
        bits=lambda c: tuple((c>>b)&1 for b in range(n))
        f={c:(1+q*v)*q**sum(bits(c))*p**(n-sum(bits(c))) for c in range(2**n)}
        G={c:q*mass(m,k,bits(c),'W')+q*v*mass(m,k,bits(c),'S')+p*mass(m,k,bits(c),'C') for c in range(2**n)}
        ok=True
        for i,j in pl:
            if i&~j: ok=False
            a=min(f[i],G[j]); 
            if a<0: ok=False
            f[i]-=a; G[j]-=a
        ok = ok and all(x==0 for x in f.values()) and all(x==0 for x in G.values())
        print((m,k),v,ok)
import random
m,k=2,1;n=3
bits=lambda c: tuple((c>>b)&1 for b in range(n))
pairs=[(i,j) for i in range(8) for j in range(8) if not i&~j]
def run(pl,v):
    f={c:(1+q*v)*q**sum(bits(c))*p**(n-sum(bits(c))) for c in range(8)}
    G={c:q*mass(m,k,bits(c),'W')+q*v*mass(m,k,bits(c),'S')+p*mass(m,k,bits(c),'C') for c in range(8)}
    for i,j in pl:
        a=min(f[i],G[j]); f[i]-=a; G[j]-=a
    return all(x==0 for x in f.values()) and all(x==0 for x in G.values())
random.seed(1)
for t in range(200000):
    pl=pairs[:]; random.shuffle(pl)
    if run(pl,M) and run(pl,Fr(1)):
        # prune
        i=0
        while i<len(pl):
            t2=pl[:i]+pl[i+1:]
            if run(t2,M) and run(t2,Fr(1)): pl=t2
            else: i+=1
        print(t,pl); break
