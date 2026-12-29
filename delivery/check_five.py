"""Check the second (matching) step from the marked layer runs."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

VALUES = range(5)
EXCLUDED = {
    5: (49296, 16432, 8, 0), 6: (49296, 16432, 11, 0),
    7: (49296, 49296, 24, 0), 23: (49200, 2530, 4, 0),
    24: (49200, 4940, 1, 0), 25: (49200, 4940, 5, 0),
    32: (49200, 111, 61, 0), 33: (49200, 1271, 55, 0)
}
CONTROL = {21: (49296, 740, 48, 1)}


def test_control(words, cube):
    assert len(words) == 720
    rows = {tuple(map(int, words[k:k + 4])) for k in range(0, 720, 4)}
    assert len(rows) == 180 and all(max(r) <= 5 for r in rows)
    for k in (2, 3):
        for cols in combinations(range(4), k):
            totals = Counter(tuple(r[i] for i in cols) for r in rows)
            assert set(totals.values()) == ({5} if k == 2 else {1})
    assert (0, 5, 5, 5) in rows
    inside = [r for r in rows if max(r) < 5]
    assert len(inside) == 86
    for a, b, c, d in inside:
        assert cube[25 * a + 5 * b + c] == str(d)
    print("positive control: 180 rows, 86 in the 5 by 5 by 5 cube")


def read_runs(path, stem, root):
    for k, expected in (EXCLUDED | CONTROL).items():
        base = path / f"{stem}{k}"
        log = base.with_suffix(".log").read_text(encoding="ascii").splitlines()
        result = [tuple(map(int, s.split()[1:])) for s in log if s.startswith("result ")]
        assert result == [(k, *expected)], (k, result)
        start = [s.split() for s in log if s.startswith("type ")]
        assert len(start) == 1
        assert list(map(int, start[0][1::2])) == [k, int(root[k][2]), *expected[:2]]
        ranges = [s for s in log if s.startswith("mode ")]
        assert not ranges or ranges == [f"mode 0 interval 0 {expected[1]}"]
        rows = base.with_suffix(".dat").read_text(encoding="ascii").splitlines()
        assert len(rows) == expected[3]
        if k == 21:
            test_control(rows[0].split()[-1], root[k][-1])


def matching3(grid):
    for xx in combinations(VALUES, 3):
        for yy in permutations(VALUES, 3):
            if all(grid[x][y] for x, y in zip(xx, yy)):
                return True
    return False


def main():
    assert __debug__
    ap = argparse.ArgumentParser()
    ap.add_argument("path", type=Path, help="directory with root5.dat, app5.dat and runs")
    ap.add_argument("--stem", default="u5case_")
    args = ap.parse_args()
    root = [s.split() for s in (args.path / "root5.dat").read_text().splitlines()]
    assert [int(s[0]) for s in root] == list(range(34))
    read_runs(args.path, args.stem, root)
    table = {}
    for line in (args.path / "app5.dat").read_text().splitlines():
        n, i, x, *u = map(int, line.split())
        assert len(u) == 20 and all(0 <= t < 34 for t in u)
        for j, y in product(VALUES, repeat=2):
            if j != i:
                key = (n, i, x, j, y)
                assert key not in table
                table[key] = u[5 * (j - (j > i)) + y]
    assert len(table) == 86 * 5 * 5 * 4 * 5
    distribution = Counter()
    for n in range(86):
        count = 0
        for i, j in combinations(VALUES, 2):
            allowed = [[table[n, i, x, j, y] not in EXCLUDED and
                        table[n, j, y, i, x] not in EXCLUDED for y in VALUES] for x in VALUES]
            count += not matching3(allowed)
        assert count >= 1, n
        distribution[count] += 1
    print("number of obstructing column pairs -> classes", sorted(distribution.items()))
    print("verified 86 exclusions after eight negative marked-layer enumerations")


if __name__ == "__main__":
    main()
