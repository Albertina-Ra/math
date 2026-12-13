"""Fixed-layout recovery, Python 3.10+, standard library only.

The forward path integrates cuts directly, splitting the angular domain at
projection-order changes. The inverse obtains widths from a convex hull.
The two paths share no Möbius computation or hull calculation.
"""
from collections import Counter
from itertools import combinations, product
from math import atan2, cos, dist, fsum, log2, pi, sin


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def entropy_profile(rows, weights):
    n = len(rows[0])
    assert len(rows) == len(weights) and all(w > 0 for w in weights)
    mass = sum(weights)
    h = []
    for a in range(1 << n):
        counts = Counter()
        for x, w in zip(rows, weights):
            counts[tuple(x[i] for i in indices(a))] += w
        h.append(fsum((v / mass) * log2(mass / v) for v in counts.values()))
    return h


def integrate(points, h, a):
    """Analytic integral of successive projection gaps on each angular cell."""
    ids = list(indices(a))
    angles = {0.0, pi}
    for i, j in combinations(ids, 2):
        dx, dy = (x - y for x, y in zip(points[i], points[j]))
        angles.add(atan2(dx, -dy) % pi)
    angles = sorted(angles)
    terms = []
    for lo, hi in zip(angles, angles[1:]):
        mid = (hi + lo) / 2
        order = sorted(ids, key=lambda i: points[i][0] * cos(mid) + points[i][1] * sin(mid))
        left = 0
        for i, j in zip(order, order[1:]):
            left |= 1 << i
            dx, dy = (y - x for x, y in zip(points[i], points[j]))
            gap = dx * (sin(hi) - sin(lo)) + dy * (cos(lo) - cos(hi))
            terms.append(gap * (h[left] + h[a ^ left] - h[a]))
    return fsum(terms) / 2


def half_perimeter(coords):
    ps = sorted(set(coords))
    if len(ps) <= 1:
        return 0.0

    def turn(a, b, c):
        return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

    def chain(items):
        s = []
        for p in items:
            while len(s) > 1 and turn(s[-2], s[-1], p) <= 0:
                s.pop()
            s.append(p)
        return s[:-1]
    hull = chain(ps) + chain(reversed(ps))
    return fsum(dist(hull[j-1], p) for j, p in enumerate(hull)) / 2


def transform(table, sign):
    """Subset Möbius (sign=-1) or zeta (sign=+1) transform in O(n 2^n)."""
    v = table.copy()
    step = 1
    while step < len(v):
        for a in range(len(v)):
            if a & step:
                v[a] += sign * v[a ^ step]
        step *= 2
    return v


def recover(points, readings):
    if len(set(points)) != len(points):
        raise ValueError("Coincident sites make inversion singular")
    assert len(readings) == 1 << len(points)
    c = transform(readings, -1)
    for s in range(len(c)):
        c[s] = (c[s] / half_perimeter(points[i] for i in indices(s))
                if s.bit_count() >= 2 else 0.0)
    return transform(c, +1)


def check(name, points, rows, weights):
    h = entropy_profile(rows, weights)
    g = [integrate(points, h, a) for a in range(len(h))]
    decoded = recover(points, g)
    expected = [fsum(h[1 << i] for i in indices(a)) - h[a] for a in range(len(h))]
    err = max(abs(x-y) for x, y in zip(expected, decoded))
    print(f"{name}: {len(h)} subsets, max error {err:.3g} bits")
    assert err < 1e-10
    return g, decoded


def main():
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    bits = list(product(range(2), repeat=2))
    g1, t1 = check("horizontal", square, [(u,u,w,w) for u,w in bits], [1]*4)
    g2, t2 = check("vertical", square, [(u,w,w,u) for u,w in bits], [1]*4)
    for mask in [15, 14, 13, 11, 7]:
        assert abs(g1[mask] - g2[mask]) < 1e-12
    assert abs(t1[3]-1) + abs(t2[3]) < 1e-12
    print("same full/single-deletion readings, different pair AB:", round(g1[3],6), round(g2[3],6))
    rows = [(u,v,w,u^v,v^w,u^v^w) for u,v,w in product(range(2), repeat=3)]
    weights = [1,2,4,5,8,11,13,17]
    check("irregular", [(0,0),(5,1),(4,6),(-1,4),(2,3),(2,2)], rows, weights)
    check("collinear", [(i,0) for i in range(6)], rows, weights)
    # Only the joint order-four constraint is nonzero.
    g, t = check("parity", square, [(u,v,w,u^v^w) for u,v,w in product(range(2),repeat=3)], [1]*8)
    assert max(map(abs, g[:-1])) < 1e-12 and abs(g[-1]-2) < 1e-12 and abs(t[-1]-1) < 1e-12


if __name__ == "__main__":
    main()
