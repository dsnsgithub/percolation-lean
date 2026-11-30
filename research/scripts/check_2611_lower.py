# Exact rational re-check of the finite lower-bound claims of preprint 2611.01212 (Section 2).
from fractions import Fraction as Fr
from itertools import combinations
q=Fr(11171,20000); p=1-q; d=Fr(337,5000); g=Fr(1459,2500)
T=Fr(33,100); Z=Fr(243,625); M=Fr(41009,100000); N=Fr(2367,5000)
F=lambda v,w:(p+q*v)/(p+q*v+q*w)
B=1/q; Bs=q/(q*q+d*(1-q*q)); K=1/(1-2*d); a=lambda h:1/(1+h*q)
D=lambda h:min(a(h),F(T,h*B))
ok={}
for h in (1,g):
    ok[f'B*,h={h}']=1<=Bs<=B
    ok[f'minor h={h}']=1<=1/(1-h*p)<=B
    ok[f'a h={h}']=a(h)>=a(1)>=T
ok['F(T^2,B)>=T']=F(T*T,B)>=T
ok['F(T^2,1)>=N>=Z']=F(T*T,1)>=N>=Z
mid=[F(D(g)*Z,Bs),F(D(1)*Z,K),F(D(1)*g*Z,1)]
last=[F(a(g)*Z,Bs),F(a(1)*Z,K),F(a(1)*g*Z,1)]
ok['mid>=Z']=all(x>=Z for x in mid); ok['last>=M']=all(x>=M for x in last)
ok['min']=min(M,g*N)==Fr(3453453,12500000)
ok['row1last']=last[0]==Fr(575162746015891485151323,1402509817889376385151323)
print(ok); print([float(x) for x in mid],[float(x) for x in last], float(D(1)),float(D(g)))
# published law
def nat(a): return p if a=='W' else 1-q*q
def mass(m,k,y,a):
    j=sum(y[:m]); u=nat(a); ds=0 if a=='W' else d
    if m<2: pm=1
    for i in range(m): pass
    if m<2: pm=u**j*(1-u)**(m-j)
    else:
        pm={0:(1-u)**2,1:u*(1-u)+ds*u*u,2:(1-2*ds)*u*u}[j]
    h=g if (m==2 and j==1) else 1
    if k:
        s = p if a=='S' else p*(1+h*q)
        pm*= s if y[m] else 1-s
    return pm
shapes=[(0,1),(1,0),(1,1),(2,0),(2,1)]
worst=None;cnt=0
for (m,k) in shapes:
    n=m+k; masks=[tuple((i>>b)&1 for b in range(n)) for i in range(2**n)]
    for a in 'WSC': assert sum(mass(m,k,y,a) for y in masks)==1
    ups=[]
    for r in range(1,2**n):
        for U in combinations(masks,r):
            Us=set(U)
            if all(tuple(1 if (t==i) else y[t] for t in range(n)) in Us for y in U for i in range(n)):
                ups.append(Us)
    print((m,k),len(ups))
    lo = M if m==2 else min(M,g*N)
    for U in ups:
        nu=sum(q**sum(y)*p**(n-sum(y)) for y in U)
        for v in (lo,1):
            mix=sum(q*mass(m,k,y,'W')+q*v*mass(m,k,y,'S')+p*mass(m,k,y,'C') for y in U)/(1+q*v)
            mg=mix-nu; cnt+=1
            if worst is None or mg<worst[0]: worst=(mg,(m,k),sorted(U),v)
print(cnt, worst, float(worst[0]))
print(p*p-(q**3+q**4*(q*M+p))/(1+q*M), Fr(14394176127638528447,131099282080000000000000000))
print('root', 1-q*q>q)
