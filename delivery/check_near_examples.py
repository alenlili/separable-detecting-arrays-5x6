"""Direct checks of two local order-six witnesses. Uses only the standard library."""
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys


def inspect(rows):
    assert len(rows) == 180
    assert all(len(r) == 4 and all(x in range(6) for x in r) for r in rows)
    pairs = list(combinations(range(4), 2))
    for cols in pairs:
        counts = Counter(tuple(r[k] for k in cols) for r in rows)
        assert len(counts) == 36 and set(counts.values()) == {5}
    for cols in combinations(range(4), 3):
        assert len({tuple(r[k] for k in cols) for r in rows}) == 180
    scores = []
    for i, j in pairs:
        k, h = sorted(set(range(4)) - {i, j})
        unused = []
        for x, y in product(range(6), repeat=2):
            cell = [r for r in rows if r[k] == x and r[h] == y]
            a, = set(range(6)) - {r[i] for r in cell}
            b, = set(range(6)) - {r[j] for r in cell}
            unused.append((a, b))
        scores.append(sum(a == b for a, b in combinations(unused, 2)))
    return tuple(scores)


def inspect_pair(rows):
    assert len(rows) == 216
    assert all(len(r) == 5 and all(x in range(6) for x in r) for r in rows)
    for output in (3, 4):
        for cols in combinations((0, 1, 2, output), 3):
            assert len({tuple(r[k] for k in cols) for r in rows}) == 216
    ratings, supports = [], []
    for i in range(3):
        scores, sizes = [], []
        for x in range(6):
            pairs = [r[-2:] for r in rows if r[i] == x]
            assert len(pairs) == 36
            scores.append(sum(a == b for a, b in combinations(pairs, 2)))
            sizes.append(len(set(pairs)))
        ratings.append(scores)
        supports.append(sizes)
    assert ratings[0] == ratings[1] == [2] * 6 and min(ratings[2]) >= 12
    return ratings, supports


def data(path):
    with open(path, encoding="ascii", newline="") as f:
        return [tuple(map(int, r)) for r in csv.reader(f)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    base = Path(__file__).resolve().parent
    score = inspect(data(base / "triangle180.csv"))
    assert score == (2, 2, 22, 2, 21, 19)
    print("180-row slice", score)
    a, b = inspect_pair(data(sys.argv[1] if len(sys.argv) > 1 else base / "twelve.csv"))
    print("two Latin cubes", a, "distinct", b)
