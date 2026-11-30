"""Beam search over small finite domains d (containing the origin) maximizing the root of
exitCost(d, p) = 1. Small domains are the ones whose exitCost can be kernel-evaluated."""
import sys
from exit_cost import poly, root, nb
def score(d):
    return root(poly(d))
def canon(d):
    return frozenset(d)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 14
W = int(sys.argv[2]) if len(sys.argv) > 2 else 12
beam = [frozenset([(0,0)])]
for size in range(2, N+1):
    cands = {}
    for d in beam:
        front = {w for z in d for w in nb(z)} - d
        for w in front:
            e = d | {w}
            if e not in cands:
                cands[e] = score(e)
    beam = sorted(cands, key=lambda e: -cands[e])[:W]
    b = beam[0]
    print(size, round(cands[b], 6), sorted(b), flush=True)
