"""Exact free-square crossing certificates. Run with Python 3.10+ (no dependencies)."""

from collections import defaultdict
from math import comb


def transition(front, row, first_column, occupied):
    # 0 denotes an empty site, 1 a component touching the left side.
    labels = list(front)
    links = set()
    if occupied:
        links.add(1 if first_column else front[row])
        if row:
            links.add(front[row-1])
        links.discard(0)
        label = min(links) if links else max(2, max(front)+1)
        if len(links) == 2:
            labels = [label if old in links else old for old in labels]
        labels[row] = label
    else:
        labels[row] = 0
    canonical = {0: 0, 1: 1}
    return tuple(canonical.setdefault(label, len(canonical)) for label in labels)


def crossing_counts(n):
    m = n*n//2
    bits = n*n+1   # Every count is at most 2^(n*n), so addition is carry-free.
    strides = (bits, (m+1)*bits)
    states = {(0,)*n: 1}
    for col in range(n):
        for row in range(n):
            following = defaultdict(int)
            shift = strides[(col+row) % 2]
            for front, counts in states.items():
                for occupied in (False, True):
                    new = transition(front, row, col == 0, occupied)
                    if col > 0 and 1 not in new:
                        continue
                    following[new] += counts << shift if occupied else counts
            states = following
    packed = sum(counts for front, counts in states.items() if 1 in front)
    mask = (1 << bits)-1
    return [[(packed >> (i*strides[0]+j*strides[1])) & mask
             for j in range(m+1)] for i in range(m+1)]


def exhaustive_counts(n):
    """Independent flood fill on all masks of the 4 by 4 square."""
    m = n*n//2
    counts = [[0]*(m+1) for _ in range(m+1)]
    square = (1 << (n*n))-1
    left = sum(1 << (n*r) for r in range(n))
    right = left << (n-1)
    even = sum(1 << (n*r+c) for r in range(n) for c in range(n) if (r+c) % 2 == 0)
    for mask in range(square+1):
        reached = mask & left
        while reached and not reached & right:
            adjacent = ((reached & ~right) << 1 | (reached & ~left) >> 1 |
                        reached << n | reached >> n)
            new = reached | (mask & adjacent)
            if new == reached:
                break
            reached = new
        if reached & right:
            counts[(mask & even).bit_count()][(mask & ~even).bit_count()] += 1
    return counts


def pivotal_coefficients(counts):
    m = len(counts)-1
    def c(i, j):
        return counts[i][j] if 0 <= i <= m and 0 <= j <= m else 0

    positives = 0
    for i in range(m+1):
        for j in range(i):
            # Count all pivotal B sites minus all pivotal A sites at counts i,j.
            d = ((j+1)*c(i, j+1) - (i+1)*c(i+1, j) + 2*(j-i)*c(i, j)
                 + (j-1-m)*c(i, j-1) - (i-1-m)*c(i-1, j))
            assert d >= 0, (i, j, d)
            positives += d > 0
    return positives


def endpoint_coefficients(counts):
    m = len(counts)-1
    coeffs = [0]*(2*m+1)
    for i, row in enumerate(counts):
        for j, count in enumerate(row):
            for k in range(i+j+1):
                coeffs[k] += count * comb(i+j, k) * 2**k
    for j, count in enumerate(counts[m]):
        for k in range(2*j+1):
            for h in range(m-j+1):
                coeffs[k+h] -= (count * comb(2*j, k) * 2**k *
                                comb(m-j, h) * 3**(m-j-h) * 4**h)
    assert min(coeffs) >= 0
    return sum(x > 0 for x in coeffs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the certificate checks.")
    print("width  crossing masks  positive pivotal coefficients  positive endpoint coefficients")
    for width in (2, 4, 6, 8, 10):
        counts = crossing_counts(width)
        m = width**2//2
        assert all(counts[i][j] == counts[j][i] <= comb(m, i)*comb(m, j)
                   for i in range(m+1) for j in range(m+1))
        if width == 4:
            assert counts == exhaustive_counts(width)
        print(width, sum(map(sum, counts)), pivotal_coefficients(counts),
              endpoint_coefficients(counts), flush=True)
