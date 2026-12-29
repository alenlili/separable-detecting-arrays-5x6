"""Verify the 180-row sharp example by composing actual permutations."""
import csv
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path


def check(path):
    with open(path, newline="", encoding="ascii") as f:
        rows = [tuple(map(int, r)) for r in csv.reader(f)]
    if len(rows) != 180 or any(len(r) != 4 or set(r) - set(range(6)) for r in rows):
        raise ValueError("Expected 180 rows of four symbols in [0,5]")
    for n, size, weight in [(2, 36, 5), (3, 180, 1)]:
        for I in combinations(range(4), n):
            count = Counter(tuple(r[i] for i in I) for r in rows)
            if len(count) != size or set(count.values()) != {weight}:
                raise ValueError(f"Projection failed on {I}")

    perms = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 0, 2), (2, 1, 0)]

    def product(row):
        p = perms[0]
        for j in row:
            p = tuple(p[u] for u in perms[j])
        return p

    outside = [r for r in rows if product(r) != perms[0]]
    if len(outside) != 30:
        raise ValueError("Unexpected distance from the identity-product equation")
    print("verified 6 pair and 4 triple projections, 150 products equal identity")
    for i in range(4):
        print(i, [sum(r[i] == x for r in outside) for x in range(6)])


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) == 2 else Path(__file__).with_name("s3_180.csv"))
