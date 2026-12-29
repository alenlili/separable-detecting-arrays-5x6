"""Check the six 30-point sets directly from a marks file."""

from collections import Counter
from itertools import combinations
import sys


def point(number):
    return number // 36, number // 6 % 6, number % 6


def projection(t, a, b):
    return {6 * p[a] + p[b] for p in t}


def inspect(row, shapes, b):
    index, square, amount, *rest = row.split()
    n = int(amount)
    assert len(square) == 36 and len(rest) == n + 12
    pos = [point(int(x)) for x in rest[:n]]
    assert len(set(pos)) == n
    spec = shapes[int(index)]
    assert spec[1] == n
    slot = 2 + b * 3
    assert len(spec) == slot + 4 * n
    expected = {tuple(spec[i:i + 3]): spec[i + 3] for i in range(slot, len(spec), 4)}
    h = {j: point(6 * j + int(z)) for j, z in enumerate(square) if z != "6"}
    assert len(h) == 36 - b and set(h.values()).isdisjoint(pos)
    for k, (x, y) in enumerate(combinations(range(3), 2)):
        absent = set(range(36)) - projection(h.values(), x, y)
        assert absent == set(spec[2 + k * b:2 + (k + 1) * b])
    wanted = Counter(expected)
    wanted.update({p: 5 for p in h.values()})
    seen = Counter()
    for i in range(6):
        flags, marks = map(int, rest[n + 2 * i:n + 2 * i + 2])
        assert 0 <= flags < 2 ** n
        assert 0 <= marks < 2 ** 36 and all(j in h for j in range(36) if marks >> j & 1)
        t = {p for k, p in h.items() if not (marks >> k & 1)}
        t.update(p for k, p in enumerate(pos) if flags >> k & 1)
        assert len(t) == 30
        for x in range(3):
            assert Counter(p[x] for p in t) == {j: 5 for j in range(6)}
        for x, y in combinations(range(3), 2):
            assert len(projection(t, x, y)) == 30
        seen.update(t)
    assert seen == wanted
    return int(index)


if __name__ == "__main__":
    assert __debug__
    with open(sys.argv[1], encoding="ascii") as fp:
        model = [list(map(int, line.split())) for line in fp]
    with open(sys.argv[2], encoding="ascii") as fp:
        records = Counter(inspect(row, model, int(sys.argv[3])) for row in fp)
    assert records
    print(sum(records.values()), sorted(records.items()))
