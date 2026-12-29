from collections import Counter, defaultdict
from itertools import permutations, product
import sys
from pathlib import Path
from check_near_examples import inspect


def extend(raw):
    assert len(raw) == 720
    rows = {tuple(map(int, raw[k:k + 4])) for k in range(0, 720, 4)}
    assert len(rows) == 180 and all(max(x) < 6 for x in rows)
    for d in range(4):
        used = {r[:d] + r[d + 1:] for r in rows if 6 not in r}
        assert len(used) == 180
        for t in product(range(6), repeat=3):
            if t not in used:
                rows.add(t[:d] + (6,) + t[d:])
    assert len(rows) == 324
    for d in range(4):
        assert len({r[:d] + r[d + 1:] for r in rows}) == 324
    return rows


def relabel(p, q):
    a = [0] * 7
    for x, y in enumerate(p):
        a[q[x]] = q[y]
    return tuple(a)


def changed(s, q):
    return tuple(sorted(relabel(p, q) for p in s))


def local(rows, axes):
    i, j, k, l = axes
    a = [[[-1] * 7 for _ in range(7)] for _ in range(7)]
    for r in rows:
        a[r[i]][r[j]][r[k]] = r[l]
    for b, c in product(range(6), repeat=2):
        p = a[b][c]
        assert sorted(p) == list(range(7)) and p[6] != 6
        x = [p.index(6)] + [v for v in range(6) if p[v] != 6] + [6]
        y = [p[6]] + [p[v] for v in x[1:6]] + [6]
        inv = [y.index(t) for t in range(7)]

        def term(u, v):
            return tuple(inv[a[u][v][d]] for d in x)

        assert term(b, c) == (6, 1, 2, 3, 4, 5, 0)
        s = tuple(sorted(term(b, t) for t in range(6) if t != c))
        t = tuple(sorted(term(r, c) for r in range(6) if r != b))
        yield s, t


def check(path):
    sym = [(0,) + q + (6,) for q in permutations(range(1, 6))]
    graph, loose = defaultdict(set), defaultdict(set)
    total = 0
    names = {}

    def index(key):
        return names.setdefault(key, len(names))

    total_in = 0
    for line in open(path):
        total_in += 1
        raw = line.split()[-1]
        items = [tuple(map(int, raw[j:j+4])) for j in range(0, 720, 4)]
        scores = inspect(items)
        assert scores == (2, 2, 74, 58, 2, 2)
        print('scores', scores)
        rows = extend(line.split()[-1])
        for axes in permutations(range(4)):
            for s, t in local(rows, axes):
                total += 1
                a, b = [], []
                for q in sym:
                    v, w = index(changed(s, q)), index(changed(t, q))
                    graph[v].add(w)
                    graph[w].add(v)
                    a.append(v)
                    b.append(w)
                i, j = min(a), min(b)
                loose[i].add(j)
                loose[j].add(i)
    assert total_in == 1
    print("local views", total)
    for label, g in [("separate", loose), ("common", graph)]:
        loops = sum(v in m for v, m in g.items())
        edges = sum(map(len, g.values()))
        triangles = sum(len(m & g[w]) for m in g.values() for w in m)
        print(label, "vertices", len(g), "directed", edges, "loops", loops,
              "ordered triangles", triangles)
        if label == "common":
            assert loops == triangles == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('near_cycle.dat'))
