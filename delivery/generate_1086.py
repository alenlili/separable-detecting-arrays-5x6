"""Generate the 1086-row SDA from the orbit representatives below.

No external libraries or input are needed.  The order of the five columns
is fixed. Each six-valued symbol is 3 times a bit plus a ternary digit.
"""
import argparse
import csv
from collections import Counter
from itertools import permutations
from pathlib import Path

ORDERS = ((0, 1, 2, 3, 4), (1, 0, 3, 2, 4),
          (2, 3, 0, 1, 4), (3, 2, 1, 0, 4))
SEEDS = """
00003 00011 00030 00044 00112 00123 00135 00140 00342 00445
00453 01015 01034 01043 01050 01102 01121 01145 01154 01233
01241 01252 01332 01353 01435 01451 03041 03134 03153 03312
03333 03345 03402 03423 03431 03444 03450 04042 04132 04151
04244 04323 04335 04341 04350 04405 04421 04440 04454 04500
04533 04552 33330 33344 33442 34345 34353 34432 34451
""".split()


def orbit(x):
    return {tuple(3 * (x[i] // 3) + p[x[i] % 3] for i in order)
            for order in ORDERS for p in permutations(range(3))}


def generate():
    rows = set()
    sizes = Counter()
    for seed in SEEDS:
        x = tuple(map(int, seed))
        group = orbit(x)
        if min(group) != x or rows.intersection(group):
            raise ValueError("representatives are not distinct minima")
        rows.update(group)
        sizes[len(group)] += 1
    if len(rows) != 1086:
        raise ValueError("wrong number of rows")
    print("number of orbits by size:", dict(sorted(sizes.items())))
    return sorted(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    data = generate()
    with args.path.open("w", encoding="ascii", newline="") as output:
        csv.writer(output, lineterminator="\n").writerows(data)
    print("wrote", len(data), "rows")
