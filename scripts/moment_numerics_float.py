"""Float version: enumerate D_n exactly as counts, then evaluate M_{k,n} = int_0^1 D_n(p)^k dp
by Gauss-Legendre quadrature. Numerical illustration only."""
import sys, time
import numpy as np
from moment_numerics import stopped_counts

n = int(sys.argv[1])
t = time.time()
cnt = stopped_counts(n)
x, w = np.polynomial.legendre.leggauss(400)
# composite on 50 panels
edges = np.linspace(0, 1, 51)
P = np.concatenate([(a + b) / 2 + (b - a) / 2 * x for a, b in zip(edges[:-1], edges[1:])])
W = np.concatenate([(b - a) / 2 * w for a, b in zip(edges[:-1], edges[1:])])
D = np.zeros_like(P)
for (a, b), m in cnt.items():
    D += m * P**a * (1 - P)**b
print(f"n={n} explorations={sum(cnt.values())} enum_time={time.time()-t:.1f}s")
for p0 in (0.5, 0.55, 0.5927, 0.65, 0.8):
    i = np.argmin(abs(P - p0)); print(f"  D_{n}({P[i]:.4f}) = {D[i]:.6f}")
print("  " + "  ".join(f"M[{k},{n}]={np.sum(W*D**k):.5f}" for k in (1, 2, 4, 8, 16, 64, 256, 1024)))
