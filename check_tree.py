"""Exhaust positive monotone price tables on <=4 vertices, with levels 1,2,3."""
from itertools import product, combinations
from collections import Counter


def scan(n):
    sets = range(1, 1 << n)
    pairs = [s for s in sets if s.bit_count() == 2]
    big = [s for s in sets if s.bit_count() >= 2]
    covers = [(s ^ i, s) for s in big for i in sets if i.bit_count() == 1 and i & s]
    overlap = [(s, t) for s, t in combinations(big, 2) if s & t and (s | t) not in (s, t)]
    height = [0]*(1 << n)
    counts = Counter()
    for values in product((1, 2, 3), repeat=len(big)):
        for i, h in zip(big, values):
            height[i] = h
        if any(height[t] > height[s] for t, s in covers):
            continue
        bad = any(height[s | t] > max(height[s], height[t]) for s, t in overlap)
        fork = [s for s in big if sum(height[s ^ (1 << i)] < height[s]
                                      for i in range(n)) >= 2 and s.bit_count() >= 3]
        ultra = all(sum(height[p] == max(height[q] for q in pairs if q | s == s)
                        for p in pairs if p | s == s) >= 2 for s in big if s.bit_count() == 3)
        diam = all(height[s] == max(height[q] for q in pairs if q | s == s) for s in big)
        if not (bad == bool(fork) == (not (ultra and diam))):
            raise ValueError(height)
        counts["non-ultra" if not ultra else ("surcharge" if not diam else "tree")] += 1
    print(n, "vertices", sum(counts.values()), "monotone tables", dict(counts))


if __name__ == "__main__":
    for size in (3, 4):
        scan(size)
