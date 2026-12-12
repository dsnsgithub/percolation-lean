#!/usr/bin/env python3
"""Alternative exact check of pivotal_bound.pdf. Python 3.10+, standard library.

Keep verify_pivot.py beside this file, or pass its path as the only argument.
Only the integer rows are read. No code from the main verifier is executed.
We use explicit graph searches on the centered grid, evaluate each polynomial
at 14 rational points, then recover its Bernstein coefficients by interpolation.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, lcm
from pathlib import Path
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def encode(entries):
    # Retain the distinction between terminal blocks and other blocks.
    codes = {0: 0}
    terminal, other = 1, 3
    for entry in entries:
        if entry in codes:
            continue
        if entry in (1, 2):
            codes[entry] = terminal
            terminal += 1
        else:
            codes[entry] = other
            other += 1
    return tuple(codes[v] for v in entries)


@lru_cache(None)
def partitions(k):
    """Append one run. Reopening a block must not interlace another block."""
    if k == 0:
        return [()]
    result = []
    for old in partitions(k-1):
        for label in range(max(old, default=-1)+2):
            if label in old:
                start = old.index(label)
                end = len(old) - old[::-1].index(label)
                if set(old[:start]).intersection(old[end:]):
                    continue
            result.append(old+(label,))
    return result


def states(n):
    out = set()
    for mask in range(1, 1 << n):
        run = -1
        indices = []
        for j in range(n):
            if not (mask >> j) & 1:
                indices.append(None)
                continue
            if not (mask >> ((j-1) % n)) & 1:
                run += 1
            indices.append(run)
        if run < 1:
            continue
        for word in partitions(run+1):
            for a, b in combinations(sorted(set(word)), 2):
                marked = [1 if x == a else 2 if x == b else x+3 for x in word]
                out.add(encode([0 if i is None else marked[i] for i in indices]))
    return out


def action(word, width):
    # On a cyclic boundary, flips are index reversals with an offset.
    n = len(word)
    step = n//4 if 4*width == n else n//2
    return [encode([word[(i+off if not flip else width-i+off) % n]
                    for i in range(n)])
            for off in range(0, n, step) for flip in (False, True)]


def read_table(path):
    rows = path.read_text(encoding='utf8').split('WITNESS = """')[1].split('"""')[0]
    table = {}
    for line in rows.strip().splitlines():
        tag, *nums = line.split()
        key = (tag[0], tuple(map(int, tag[1:])))
        check(key not in table and len(nums) == 10, tag)
        table[key] = list(map(int, nums))
    short = states(8)
    check(len(short) == 536 and set(table) == set(product('AB', short)), "table")
    for a in short:
        for h, width in [('A', 2), ('B', 1)]:
            for col in zip(*(table[h, s] for s in action(a, width))):
                check(sum(col) == 0, ("symmetry", h, a))
    return table


def perimeter(w, h):
    return ([(x, 0) for x in range(w+1)] + [(w, y) for y in range(1, h+1)]
            + [(x, h) for x in range(w-1, -1, -1)]
            + [(0, y) for y in range(h-1, 0, -1)])


def graph(w, h):
    """Remove the open interior of [0,w] x [0,h]. Use doubled coordinates."""
    outer = perimeter(2, 3)
    ring = perimeter(w, h) if w else ()
    internal = [(1, y) for y in (1, 2) if not w or (1, y) in ring]
    points = [(2*x, 2*y) for x, y in outer+internal]
    centers = [(2*x+1, 2*y+1) for x, y in product(range(2), range(3))
               if x >= w or y >= h]
    sites = points+centers
    adj = [0]*len(sites)
    for i, (x, y) in enumerate(sites):
        for j, (u, v) in enumerate(sites):
            if i >= len(points) and j >= len(points):
                continue
            if abs(x-u)+abs(y-v) != 2:
                continue
            # Exclude edges whose midpoint lies inside the removed region.
            if 0 < x+u < 4*w and 0 < y+v < 4*h:
                continue
            adj[i] |= 1 << j
    return [points.index((2*x, 2*y)) for x, y in ring], adj, len(internal)


def counts(state, geometry):
    ring, base, k = geometry
    adj = list(base)
    occ = 0
    for i, name in enumerate(state):
        if name:
            occ |= 1 << i
            for j, other in enumerate(state):
                if name == other:
                    adj[i] |= 1 << j

    def reach(seed, opened):
        seen = 0
        todo = seed
        while todo:
            flag = todo & -todo
            seen |= flag
            todo = (todo | (adj[flag.bit_length()-1] & opened)) & ~seen
        return seen

    first, second = 1 << state.index(1), 1 << state.index(2)
    freq = Counter()
    for bits in range(1 << (len(adj)-10)):
        opened = occ | (bits << 10)
        a = reach(first, opened)
        if not ring:
            if not a & second:
                continue
            out = None
        else:
            if a & second:
                continue
            b = reach(second, opened)
            labels = [0]*len(ring)
            other = 3
            for i, pos in enumerate(ring):
                if labels[i] or not (opened >> pos) & 1:
                    continue
                block = reach(1 << pos, opened)
                if block == a:
                    name = 1
                elif block == b:
                    name = 2
                else:
                    name = other
                    other += 1
                for j, q in enumerate(ring):
                    if (block >> q) & 1:
                        labels[j] = name
            if 1 not in labels or 2 not in labels:
                continue
            out = encode(labels)
        freq[(bits % (1 << k)).bit_count(), (bits >> k).bit_count(), out] += 1
    return freq


def integerize(rows):
    den = lcm(*(x.denominator for row in rows for x in row))
    return den, [[int(x*den) for x in row] for row in rows]


def inverse():
    # Invert the Bernstein evaluation matrix by exact Gauss-Jordan elimination.
    matrix = [[F(comb(13, k)*j**k*(13-j)**(13-k), 13**13) for k in range(14)]
              + [F(k == j) for k in range(14)] for j in range(14)]
    for i in range(14):
        pivot = matrix[i][i]
        matrix[i] = [x/pivot for x in matrix[i]]
        for j in range(14):
            if j != i:
                matrix[j] = [x-matrix[j][i]*y for x, y in zip(matrix[j], matrix[i])]
    return integerize([row[14:] for row in matrix])


def sample(a, b, r):
    z = F(r, 13)
    t = ((1-z)*a+z*b)/10000
    p = (5843-t*(1422+t*(635+t*(95-614*t))))/10000
    slope = (-1422-1270*t-285*t**2+2456*t**3)/10000
    out = {}
    for h, n, m in [('D', 2, 6), ('A', 1, 2), ('B', 2, 3)]:
        for i in range(n+1):
            for j in range(m+1):
                pr = p**i*(1-p)**(n-i)*t**j*(1-t)**(m-j)
                if h == 'D':
                    # Logarithmic derivatives of the two probability factors.
                    out[h, i, j, 0] = pr*((j/t-(m-j)/(1-t))/m
                                         + (i/p-(n-i)/(1-p))*slope/n)
                else:
                    for k, x in enumerate([1-z, z]):
                        out[h, i, j, k] = -pr*x/(4*10**8)
    return out


def scales(a, b):
    vals = [sample(a, b, j) for j in range(14)]
    keys = list(vals[0])
    den, rows = integerize([[row[k] for row in vals] for k in keys])
    return den, dict(zip(keys, rows))


def main(path):
    table = read_table(path)
    d, inv = inverse()
    knots = [5, 1000, 2000, 3000, 4000, 4999]
    pieces = [scales(a, b) for a, b in zip(knots, knots[1:])]
    full = graph(0, 0)
    sub = [('A', graph(2, 2)), ('B', graph(1, 3))]
    all_states = states(10)
    seen = set()
    orbits = 0
    minima = [None]*5
    for s in sorted(all_states):
        if s in seen:
            continue
        group = action(s, 2)
        seen.update(group)
        orbits += 1
        conn = counts(s, full)
        coeffs = []
        for u in group:
            check(counts(u, full) == conn, ("rectangle symmetry", s, u))
            for h, shape in sub:
                for (i, j, word), n in counts(u, shape).items():
                    coeffs.append((h, i, j, table[h, word], n))
        for piece, (den, vals) in enumerate(pieces):
            q = Counter({('D', i, j, 0): n for (i, j, _), n in conn.items()})
            for h, i, j, row, n in coeffs:
                for k in (0, 1):
                    q[h, i, j, k] += n*row[2*piece+k]
            samples = [0]*14
            for term, n in q.items():
                samples = [a+n*b for a, b in zip(samples, vals[term])]
            lowest = min(sum(x*y for x, y in zip(v, samples)) for v in inv)
            check(lowest > 0, ("nonpositive coefficient", s, piece, lowest))
            margin = F(lowest, den*d)
            if minima[piece] is None or margin < minima[piece]:
                minima[piece] = margin
    check(seen == all_states and len(seen) == 5920 and orbits == 1550, "coverage")
    printed = [(v*10**9)//1 for v in minima]
    print("Minimum coefficients times 10^9, rounded down:", printed)
    check(printed == [2101, 28141, 40442, 29853, 43430], "table in Section 3")
    print("PASS: graph search and exact interpolation verified all 108500 coefficients.")


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("verify_pivot.py"))
