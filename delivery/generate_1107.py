"""Generate the 1107-row upper-bound example from three order-seven squares."""
import argparse
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path

V = range(7)
N = 1107
STAR = (3, 2, 4, 2, 2)
# Row-major tables of three operations on 0..6.
TABLES = (
    "4356102354201654302616201453102463501653242613540",
    "5603412605214305612343214506412536014306252346051",
    "0214365210563410265434563012365042163412505432106",
)
# Each component is (changed axis, seed in the original array, other label, size).
TRADES = (
    (0, (3, 1, 0, 2, 1), 4, 84),
    (0, (1, 0, 2, 2, 2), 5, 24),
    (0, (1, 0, 1, 2, 1), 5, 16),
    (0, (0, 4, 3, 4, 3), 2, 16),
    (0, (3, 1, 0, 1, 3), 4, 16),
    (0, (2, 0, 4, 0, 2), 5, 16),
    (0, (1, 2, 2, 2, 1), 5, 36),
    (4, (0, 3, 1, 1, 5), 2, 36),
    (1, (0, 0, 0, 1, 1), 3, 72),
    (0, (2, 0, 3, 0, 1), 5, 16),
    (0, (1, 5, 0, 2, 2), 2, 16),
    (0, (1, 5, 1, 1, 2), 2, 24),
    (0, (1, 5, 1, 2, 3), 2, 16),
    (0, (3, 0, 2, 2, 6), 4, 54),
)


def other_columns(row, i):
    return row[:i] + row[i + 1:]


def change(row, i, value):
    return row[:i] + (value,) + row[i + 1:]


def projection_tables(rows):
    if len(rows) != 7**4:
        raise ValueError("Incorrect size of the seven-symbol array")
    maps = [{other_columns(row, i): row for row in rows} for i in range(5)]
    if any(len(m) != 7**4 for m in maps):
        raise ValueError("Four-column collision in the seven-symbol array")
    return maps


def initial():
    a, b, c = [tuple(map(int, s)) for s in TABLES]
    for op in (a, b, c):
        if len(op) != 49:
            raise ValueError("Wrong table size")
        for i in V:
            if set(op[7*i:7*i+7]) != set(V) or set(op[i::7]) != set(V):
                raise ValueError("Non-Latin table")
    return {(x, y, z, t, c[7*a[7*x+y]+b[7*z+t]])
            for x, y, z, t in product(V, repeat=4)}


def switched():
    rows = initial()
    maps = projection_tables(rows)
    removed, added = set(), set()
    for i, seed, target, size in TRADES:
        if seed not in rows or seed[i] == target:
            raise ValueError("Invalid seed")
        pair_sum = seed[i] + target
        queue = [seed]
        old, new = {seed}, set()
        for x in queue:
            y = change(x, i, pair_sum - x[i])
            if y[i] not in (target, seed[i]):
                raise ValueError("Invalid exchange")
            new.add(y)
            for j in range(5):
                z = maps[j][other_columns(y, j)]
                if z not in old:
                    old.add(z)
                    queue.append(z)
        if len(old) != size or len(new) != size or old & removed or new & added:
            raise ValueError("Incompatible exchanges")
        for j in range(5):
            if {other_columns(x, j) for x in old} != {other_columns(x, j) for x in new}:
                raise ValueError("Exchange changes a projection")
        removed.update(old)
        added.update(new)
    final = (rows - removed) | added
    projection_tables(final)
    return final


def generate():
    full = switched()
    rows = sorted(x for x in full if all(a != b for a, b in zip(x, STAR)))
    eligible = set()
    for x in rows:
        if all(change(change(x, i, STAR[i]), j, STAR[j]) in full
               for i, j in combinations(range(5), 2)):
            eligible.add(x)
    for i, j in combinations(range(5), 2):
        if len({(x[i], x[j]) for x in eligible}) != len(eligible):
            raise ValueError("The removable rows share two entries")
    result = [tuple(a - int(a > b) for a, b in zip(x, STAR))
              for x in rows if x not in eligible]
    if len(result) != N:
        raise ValueError("Unexpected number of generated rows")
    return result, sorted(eligible), STAR in full


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows, removed, corner = generate()
    with args.output.open("w", encoding="ascii", newline="") as f:
        csv.writer(f, lineterminator="\n").writerows(rows)
    print("Corner present:", corner)
    print("Component sizes:", dict(sorted(Counter(x[-1] for x in TRADES).items())))
    print("Removed after restriction:", removed)
    print("Generated", len(rows), "rows")


if __name__ == "__main__":
    main()
