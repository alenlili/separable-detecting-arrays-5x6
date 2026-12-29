"""Verify local 180-word data, with optional independent checks of all emitted slices."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
axes = range(4)
labels = range(3)
triples = set(product(range(6), repeat=3))
classes = {(0, 0): 18, (0, 1): 1, (20, 0): 1, (26, 0): 52}


def parse(s):
    assert len(s) == 720 and set(s) <= set("012345")
    rows = tuple(tuple(map(int, s[i:i+4])) for i in range(0, 720, 4))
    assert rows == tuple(sorted(set(rows)))
    return set(rows)


def holes(rows):
    assert len(rows) == 180
    for i, j in combinations(axes, 2):
        counts = Counter((r[i], r[j]) for r in rows)
        assert len(counts) == 36 and set(counts.values()) == {5}
    out = []
    for j in axes:
        used = {r[:j]+r[j+1:] for r in rows}
        assert len(used) == 180
        h = triples-used
        for a, b in combinations(range(3), 2):
            assert len({(t[a], t[b]) for t in h}) == 36
        out.append(h)
    return out


def cubes(boundary):
    result = []
    for h in boundary:
        table = {}
        for t in h:
            q = tuple(x % 3 for x in t)
            par = sum(a // 3 for a in t) % 2
            assert table.setdefault(q, par) == par
        assert len(table) == 9
        for a, b in combinations(range(3), 2):
            assert len({(t[a], t[b]) for t in table}) == 9
        result.append(table)
    return result


def expected(x, h):
    coeff = []
    for i in axes:
        a = []
        for j in axes:
            if i == j:
                continue
            if i == 0 or j == 0 or (i, j) == (1, 2):
                a.append(1)
            else:
                a.append(1 - 2*(x % 2))
                x //= 2
        coeff.append(a)
    assert not x
    return [{t for t in product(labels, repeat=3)
             if sum(u*v for u, v in zip(a, t)) % 3 == h // 3**i % 3}
            for i, a in enumerate(coeff)]


def check_pair():
    pair = dict(x.split() for x in (here/"tri_pair.dat").read_text("ascii").splitlines() if x)
    x = parse(pair["left"])
    y = parse(pair["right"])
    a, b = holes(x), holes(y)
    p, q = cubes(a), cubes(b)
    for i in axes:
        assert not a[i] & b[i]
        assert p[i].keys() == q[i].keys()
        assert all(p[i][r] == 1-q[i][r] for r in p[i])
    assert len(x & y) == 12
    print("Two slices with complementary holes, intersection", len(x & y))


def verify_file(path, normalized):
    counts, frequency = Counter(), {}
    seen = set()
    total = 0
    grouped = {}
    for line in path.read_text("ascii").splitlines():
        row = line.split()
        s = row[-1]
        if normalized:
            n, k, h, mult = map(int, row[:-1])
            assert n == total and mult >= 1
            frequency[k, h] = frequency.get((k, h), 0) + mult
        else:
            k, h, f, *m = map(int, row[:-1])
            assert len(m) == 3
        words = parse(s)
        table = cubes(holes(words))
        assert all(set(d) == supp for d, supp in zip(table, expected(k, h)))
        assert s not in seen
        seen.add(s)
        if not normalized:
            assert f == sum(p << (3*a+b) for (a, b, c), p in table[0].items())
            assert all(0 <= v < 256 for v in m)
            v = sum(1 << (216*a+36*b+6*c+d) for a, b, c, d in words)
            flipped = sum(1 << (216*((a+3) % 6)+36*((b+3) % 6)+6*((c+3) % 6)+(d+3) % 6)
                          for a, b, c, d in words)
            grouped.setdefault((k, h, f, *m), []).append((v, flipped))
            for i in range(1, 4):
                for (a, b, c), p in table[i].items():
                    assert p == (m[a] >> (3*(i-1)+b)) & 1
        counts[k, h] += 1
        total += 1
    target = {(0, 0): 3600, (0, 1): 144, (20, 0): 16, (26, 0): 2752}
    if normalized:
        assert counts == classes and frequency == target
    else:
        assert counts == target
        hist = Counter()
        for group in grouped.values():
            for _, flipped in group:
                for b, _ in group:
                    hist[(flipped & b).bit_count()] += 1
        assert sum(hist.values()) == 77024 and min(hist) == 12
        print("Ordered pairs", sum(hist.values()), "minimum", min(hist), "attained", hist[12])
    print(path.name, total, dict(counts))


if __name__ == "__main__":
    check_pair()
    verify_file(here/"tri_reps.dat", True)
    if len(sys.argv) > 1:
        verify_file(Path(sys.argv[1]), False)
