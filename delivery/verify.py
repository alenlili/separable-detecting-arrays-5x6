"""Check a 5-column CSV by exact interaction supports, independently of generation."""
import argparse
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def read(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        records = []
        for i, row in enumerate(csv.reader(stream), start=1):
            if len(row) != 5 or any(x not in tuple("012345") for x in row):
                raise ValueError(f"row {i}: expected five digits in 0..5")
            records.append(tuple(map(int, row)))
        return records


def project(rows, k):
    supports = {}
    for cols in combinations(range(5), k):
        buckets = dict.fromkeys(product(range(6), repeat=k), 0)
        for i, row in enumerate(rows):
            entry = tuple(row[j] for j in cols)
            buckets[entry] |= 1 << i
        supports.update({(cols, v): mask for v, mask in buckets.items()})
    return supports


def check(rows, target):
    if len(rows) != target:
        raise ValueError(f"expected {target} rows, got {len(rows)}")
    triples = project(rows, 3)
    fours = project(rows, 4)
    h3 = Counter(v.bit_count() for v in triples.values())
    h4 = Counter(v.bit_count() for v in fours.values())
    print("N =", len(rows), "distinct =", len(set(rows)))
    print("3-way multiplicities", dict(sorted(h3.items())))
    print("4-way multiplicities", dict(sorted(h4.items())))
    if min(h3) < 5:
        raise ValueError("a target has fewer than five covering rows")
    if target == 1080 and (h3 != {5: 2160} or max(h4) > 1):
        raise ValueError("not an SSOA of index five")

    # For a fixed target A only the intersections with A matter. Repeating
    # an intersection does not enlarge a union. Using at most 3 others
    # has the same maximum as exactly 3, since unused slots can be padded.
    masks = list(triples.values())
    counts = Counter()
    largest = 0
    for i, a in enumerate(masks):
        parts = {a & x for j, x in enumerate(masks) if j != i}
        parts.discard(0)
        largest = max(largest, len(parts))
        unions = {0}
        for _ in range(3):
            unions |= {u | p for u in unions for p in parts}
        minimum = a.bit_count() - max(u.bit_count() for u in unions)
        counts[minimum] += 1
        if minimum < 2:
            raise ValueError(f"separation {minimum} at {list(triples)[i]}")
    print("targets by worst-case separation", dict(sorted(counts.items())))
    print("max distinct nonempty intersections per target =", largest)
    print("PASS: (3,3,2)-SDA", "at lower bound" if target == 1080 else "upper bound only")
    return h3, h4, counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--rows", type=int, default=1080,
                        help="expected size, default 1080 for the original question")
    args = parser.parse_args()
    try:
        check(read(args.path), args.rows)
    except (OSError, ValueError, csv.Error) as exc:
        parser.exit(1, f"FAIL: {exc}\n")
