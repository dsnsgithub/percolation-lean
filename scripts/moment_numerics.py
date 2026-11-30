"""Exact stopped-search polynomials D_n(p) and factorial sums M_{k,n}, tau_n for small n.
D_n(p) = P(search from the origin adds no site at step n+1).
T_n(p) = P(|C| > n).  Numerical illustration only; not part of any proof."""
import sys, time
from fractions import Fraction
from math import comb, factorial
from collections import defaultdict

def nb(z):
    x, y = z
    return ((x+1, y), (x-1, y), (x, y+1), (x, y-1))

def stopped_counts(n):
    """counts[(a,b)] = number of explorations with a open, b closed examined sites that stop by step n+1"""
    counts = defaultdict(int)
    # origin closed
    counts[(0, 1)] += 1
    def rec(V, F, depth, a, b):
        # F = layer reached at step `depth` (nonempty). Need layer at depth+1.
        C = set()
        for z in F:
            for w in nb(z):
                if w not in V:
                    C.add(w)
        C = sorted(C)
        m = len(C)
        V2 = V | set(C)
        # subset S of C open
        # empty subset: stops at step depth+1 <= n+1
        counts[(a, b + m)] += 1
        if depth + 1 >= n + 1:
            return  # nonempty layer at step n+1 -> not stopped
        for mask in range(1, 1 << m):
            S = [C[i] for i in range(m) if mask >> i & 1]
            rec(V2, S, depth + 1, a + len(S), b + m - len(S))
    rec({(0, 0)}, [(0, 0)], 0, 1, 0)
    return counts

def to_poly(counts):
    deg = max(a + b for a, b in counts)
    c = [0] * (deg + 1)
    for (a, b), m in counts.items():
        for j in range(b + 1):
            c[a + j] += m * comb(b, j) * (-1) ** j
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c

def pmul(x, y):
    r = [0] * (len(x) + len(y) - 1)
    for i, u in enumerate(x):
        if u:
            for j, v in enumerate(y):
                r[i + j] += u * v
    return r

def integ(c):
    return sum(Fraction(v, i + 1) for i, v in enumerate(c))

def peval(c, p):
    s = 0.0
    for v in reversed(c):
        s = s * p + v
    return s

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    K = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
    for n in range(N + 1):
        t = time.time()
        cnt = stopped_counts(n)
        D = to_poly(cnt)
        row = []
        P = [1]
        powers = {}
        k = 0
        pk = [1]
        for kk in K:
            while k < kk:
                pk = pmul(pk, D); k += 1
            powers[kk] = float(integ(pk))
        print(f"n={n} explorations={sum(cnt.values())} deg={len(D)-1} time={time.time()-t:.1f}s")
        print("  D_n(0.5927)=%.6f  D_n(0.5)=%.6f  D_n(0.65)=%.6f" % (peval(D,0.5927), peval(D,0.5), peval(D,0.65)))
        print("  M_{k,n}: " + "  ".join(f"k={kk}:{v:.5f}" for kk, v in powers.items()))
        sys.stdout.flush()
