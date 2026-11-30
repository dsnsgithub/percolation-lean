import subprocess, mpmath as mp, sys
mp.mp.dps=30
def poly(m,n,tri):
    out=subprocess.run(['/workspace/pc-n5-scratch/critpoly',str(m),str(n),str(tri)],capture_output=True,text=True).stdout
    rows=[list(map(int,l.split())) for l in out.strip().splitlines()]
    S=m*n
    return lambda p: sum((c2-c0)*p**k*(1-p)**(S-k) for k,c2,c0 in rows)
for tri in (1,0):
    for (m,n) in [(1,1),(2,2),(3,3),(4,4),(2,1),(3,1),(4,2)] + ([(5,5)] if len(sys.argv)>1 else []):
        f=poly(m,n,tri)
        try: r=mp.findroot(f,0.55)
        except Exception as e: r=None
        print(('triangular' if tri else 'square'),f"{m}x{n}", mp.nstr(r,15) if r is not None else r)
