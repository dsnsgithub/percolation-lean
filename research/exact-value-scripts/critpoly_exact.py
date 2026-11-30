import subprocess, sympy as sp
p=sp.symbols('p')
def P(m,n,tri):
    out=subprocess.run(['/workspace/pc-n5-scratch/critpoly',str(m),str(n),str(tri)],capture_output=True,text=True).stdout
    rows=[list(map(int,l.split())) for l in out.strip().splitlines()]
    return sp.factor(sp.expand(sum((a-b)*p**k*(1-p)**(m*n-k) for k,a,b in rows)))
for tri in (1,0):
  for mn in [(2,2),(3,3)]:
    print('triangular' if tri else 'square', mn, P(*mn,tri))
