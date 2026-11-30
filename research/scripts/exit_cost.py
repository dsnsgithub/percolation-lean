"""Numerically evaluate the repo's exitCost(d, p) for finite domains d and find the
root of exitCost = 1 (a certified lower bound once the identity/inequality is kernel-checked).
exitCost(d,p) = sum over connected K containing 0, K subset d, of |N(K)\\d| p^|K| (1-p)^|N(K)∩d \\ K|.
Uses Redelmeier-style enumeration of rooted animals inside d, aggregated into a polynomial."""
import sys
from collections import defaultdict
from fractions import Fraction

def nb(z):
    x, y = z
    return [(x+1, y), (x-1, y), (x, y+1), (x, y-1)]

def ball(r):
    return {(x, y) for x in range(-r, r+1) for y in range(-r, r+1) if abs(x)+abs(y) <= r}

def box(a, b, c, e):
    return {(x, y) for x in range(a, b+1) for y in range(c, e+1)}

def poly(d):
    d = frozenset(d)
    coeff = defaultdict(int)  # (k, closed) -> sum of exits
    # Redelmeier: grow animals with untried set
    def rec(K, untried, forbidden):
        # record K
        nbrs = set()
        for z in K:
            nbrs.update(nb(z))
        nbrs -= K
        exits = sum(1 for z in nbrs if z not in d)
        closed = sum(1 for z in nbrs if z in d)
        coeff[(len(K), closed)] += exits
        untried = list(untried)
        while untried:
            v = untried.pop()
            newK = K | {v}
            newforb = set(forbidden)
            new_untried = list(untried)
            for w in nb(v):
                if w in d and w not in newK and w not in forbidden and w not in untried:
                    # only cells not already adjacent to K (not in K's neighbourhood)
                    if w not in nbrs:
                        new_untried.append(w)
            rec(newK, new_untried, forbidden)
            forbidden = forbidden | {v}
    start = (0, 0)
    init = [w for w in nb(start) if w in d]
    rec(frozenset([start]), init, frozenset([start]))
    return dict(coeff)

def evalp(c, p):
    return sum(v * p**k * (1-p)**m for (k, m), v in c.items())

def root(c):
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo+hi)/2
        if evalp(c, mid) < 1: lo = mid
        else: hi = mid
    return lo

if __name__ == '__main__':
    for name, d in [('ball2', ball(2)), ('ball3', ball(3)), ('ball4', ball(4)),
                    ('box3x3', box(-1,1,-1,1)), ('box5x5', box(-2,2,-2,2)), ('ball5', ball(5))]:
        c = poly(d)
        print(name, len(d), 'animals-terms', sum(1 for _ in c), 'root', root(c), flush=True)
