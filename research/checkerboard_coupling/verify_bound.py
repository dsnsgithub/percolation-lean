"""Exact arithmetic for the algebraic lower bound. Run with Python 3.10+."""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product
from math import comb, prod


POLY = (1, -5, 7, 6, -28, 29, -3, -18, 20, -8, -1, 1)
LO, HI = F("0.56267205"), F("0.56267206")
S_STRONG, S_WEAK = F(13, 50), F(6, 25)


def horner(coefficients, x):
    value = 0
    for a in coefficients:
        value = value * x + a
    return value


def verify_isolation():
    assert horner(POLY, LO) > 0 > horner(POLY, HI)
    # P' on the entire positive interval, grouped by sign of its monomials.
    derivative = [k * a for k, a in enumerate(reversed(POLY)) if k]
    upper = sum(a * (HI if a > 0 else LO) ** k for k, a in enumerate(derivative))
    lower = sum(a * (LO if a > 0 else HI) ** k for k, a in enumerate(derivative))
    assert F("-0.501") < lower <= upper < F("-0.500")

    # Coefficients of P''(9/16+x), for the ceiling of this comparison.
    second = [k*a for k, a in enumerate(derivative) if k]
    base = F(9, 16)
    shifted = [sum(second[k]*comb(k, j)*base**(k-j) for k in range(j, len(second)))
               for j in range(len(second))]
    assert shifted[0] > 9
    assert [k for k, a in enumerate(shifted) if a < 0] == [4, 6, 7]
    assert all(shifted[k] > -limit for k, limit in ((4, 77), (6, 22), (7, 269)))
    assert horner(POLY, F(5, 8)) == -F(108637003, 8589934592)


def parameters(q):
    p = 1 - q
    w = (p**2 - q**4) / (q**2 * (1 - q**2))
    v = (p - q * (1 - w)) / (p * q)
    return w, v


def verify_identity():
    # After clearing denominators both sides have degree at most 11.
    # The paper also gives the polynomial obtained by multiplication.
    for k in range(1, 13):
        q = F(k, 14)
        p = 1 - q
        w, v = parameters(q)
        gap = p**2 + 2*p*q*w + q**2*w*v - w*(1-p**2)**2 - (1-w)*q**2
        assert gap * q**2 * p**3 * (1+q)**2 == horner(POLY, q)


def verify_root_inequalities():
    # For positive products and quotients only the indicated endpoints are needed.
    pl, ph = 1-HI, 1-LO
    wl = (pl**2-HI**4) / (HI**2*(1-LO**2))
    wh = (ph**2-LO**4) / (LO**2*(1-HI**2))
    vl = (pl-HI*(1-wl)) / (ph*HI)
    vh = (ph-LO*(1-wh)) / (pl*LO)
    assert 0 < wl <= wh < vl <= vh < 1
    assert wl > F("0.42067") and wh < F("0.42070")
    assert vl > F("0.45250") and vh < F("0.45261")
    wl, wh = F("0.42067"), F("0.42070")
    vl, vh = F("0.45250"), F("0.45261")
    s, t = S_STRONG, S_WEAK
    cl, ch = 1-wh-s, 1-wl-s
    dl, dh = 1-vh-t, 1-vl-t
    assert min(cl, dl) > 0
    assert min(cl/(1-wl), dl/(1-vl)) > F(11, 20)

    # The S-or-C major inequality is an equality by the definition of v.
    major = (pl**2-HI*ch, pl-HI*(1-s), pl+(1-vh)*pl*LO-HI)
    z = F(11, 20)
    minor = (pl**2-HI*dh, pl-HI*(1-t), pl**2+z*pl*LO-HI*(1-vl),
             pl+z*pl*LO-HI)
    assert min(major + minor) > F(8, 1000)

    deltas = {
        "WW": (pl*LO)**2-HI**2*wh*vh,
        "0C": 2*(pl**2*(wl*LO+(1-wh)*LO**2)-ph*HI*ch),
        "WS": 2*(1-wh)*(pl*LO)**2-HI**2*(wh*t+s*vh),
        "WC": 2*pl**3*LO-HI**2*(wh*dh+ch*vh),
        "SS": (1-wh)*(pl*LO)**2-HI**2*s*t,
        "SC": 2*(1-wh)*pl**3*LO-HI**2*(s*dh+ch*t),
        "CC": pl**4-HI**2*ch*dh,
    }
    for name, bound in zip(deltas, (26, 350, 90, 730, 1520, 490, 545)):
        assert deltas[name] > F(bound, 100000), (name, deltas[name])


def physical_batch(q, positive, parent_law, major, minor):
    """Reachable physical layers, before thinning, in a fresh batch."""
    p = 1-q
    fresh = (q*q, p*q, p*q, p*p)
    directions = [positive]*major + [not positive]*minor

    def orient(mask, direction):
        # Physical bit 1 = lower, bit 2 = upper.
        return mask if direction else (mask & 1)*2 + (mask >> 1)

    mass = defaultdict(F)
    for parent_mark, weight in enumerate(parent_law, 1):
        parent = orient(parent_mark, positive)
        for columns in product(range(4), repeat=len(directions)):
            key = 0
            for child, forward in zip(columns, directions):
                cross = (parent & 2 and child & 1) if forward else (parent & 1 and child & 2)
                mark = orient(child, forward) if parent & child or cross else 0
                key = 4*key + mark
            mass[key] += weight * prod(fresh[x] for x in columns)
    return mass


def target_batch(q, strong, weak, major, minor):
    mass = {}
    for key, marks in enumerate(product(range(4), repeat=major+minor)):
        def one(mark, law):
            return q*law[mark-1] if mark else 1-q

        if major == 2 and all(marks[:2]):
            a, b = marks[:2]
            majority_mass = (one(a, strong)*one(b, weak) + one(a, weak)*one(b, strong))/2
        else:
            majority_mass = prod(one(mark, strong) for mark in marks[:major])
        mass[key] = majority_mass * prod(one(mark, weak) for mark in marks[major:])
    return mass


def check_downward_transport(difference):
    """Ship exact surplus to deficits along single layer deletions."""
    size = len(difference)
    source, sink = size, size+1
    capacity = [defaultdict(F) for _ in range(size+2)]
    for i, delta in enumerate(difference):
        if delta > 0:
            capacity[source][i] = delta
        if delta < 0:
            capacity[i][sink] = -delta
        for bit in range((size-1).bit_length()):
            if i & (1 << bit):
                capacity[i][i ^ (1 << bit)] = F(1)

    while any(capacity[source].values()):
        previous = {source: source}
        queue = deque([source])
        while queue and sink not in previous:
            u = queue.popleft()
            for v, room in capacity[u].items():
                if room > 0 and v not in previous:
                    previous[v] = u
                    queue.append(v)
        assert sink in previous, "A set of layer marks has a transport deficit"
        path = []
        v = sink
        while v != source:
            u = previous[v]
            path.append((u, v))
            v = u
        sent = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= sent
            capacity[v][u] += sent


def verify_labelled_batches_at_decimal():
    q = LO
    w, v = parameters(q)
    strong = (w, S_STRONG, 1-w-S_STRONG)
    weak = (v, S_WEAK, 1-v-S_WEAK)
    for law, cap in ((strong, 2), (weak, 1)):
        for m, k in product(range(cap+1), range(2)):
            src = physical_batch(q, True, law, m, k)
            assert src == physical_batch(q, False, law, m, k)
            dst = target_batch(q, strong, weak, m, k)
            assert sum(src.values()) == sum(dst.values()) == 1
            difference = [src[i]-dst[i] for i in range(len(dst))]
            check_downward_transport(difference)
            if (m, k) == (2, 0):
                # Check transport independently against every labelled increasing set.
                checked = 0
                for event in range(1, (1 << 16)-1):
                    members = [i for i in range(16) if event >> i & 1]
                    if all(event >> (i | 1 << bit) & 1 for i in members for bit in range(4)):
                        assert sum(difference[i] for i in members) >= 0
                        checked += 1
                assert checked == 166


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the certificate checks.")
    verify_isolation()
    verify_identity()
    verify_root_inequalities()
    verify_labelled_batches_at_decimal()
    print("Root bracket, polynomial identity, interval margins, full batch transports and 166 labelled upsets verified.")
