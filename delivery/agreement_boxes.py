"""Generate the missing CD, CE, DE projections and the residual counts.

Every line starts with a shape index and the number of positive residual
sites. Then come 3*b pairs encoded as 6*x+y and the positive sites encoded
as (c,d,e,multiplicity). See agreement.md for the mathematical reduction.
"""

import sys
from itertools import combinations, combinations_with_replacement, permutations, product

PAIRS = ((0, 1), (0, 2), (1, 2))


def parts(b, hi=6):
    if b == 0:
        yield ()
        return
    for x in range(min(b, hi), 0, -1):
        for w in parts(b - x, x):
            yield (x,) + w


def graph(x, y):
    if x[0] > len(y) or y[0] > len(x):
        return
    rows = (combinations(range(len(y)), n) for n in x)
    for s in product(*rows):
        if all(sum(j in u for u in s) == m for j, m in enumerate(y)):
            yield frozenset((i, j) for i, u in enumerate(s) for j in u)


def aut(deg):
    return [
        p for p in permutations(range(len(deg))) if tuple(deg[i] for i in p) == deg
    ]


def transforms(deg):
    for a in aut(deg):
        for q in product(*map(aut, deg)):
            yield a, q


def move(t, a, q):
    edges = (tuple(sorted((a[j], q[j][v]) for j, v in u)) for u in t)
    return tuple(sorted(edges))


def patterns(b):
    seen = set()
    for c, d, e in combinations_with_replacement(parts(b), 3):
        deg = c, d, e
        for h in product(graph(c, d), graph(c, e), graph(d, e)):
            t = tuple(sorted(
                ((i, x), (j, y)) for (i, j), g in zip(PAIRS, h) for x, y in g
            ))
            if t in seen:
                continue
            stabilizer = []
            for a, q in transforms(deg):
                u = move(t, a, q)
                seen.add(u)
                if u == t:
                    stabilizer.append((a, q))
            yield deg, h, stabilizer


def residual(deg, h, stabilizer):
    cd, ce, de = h
    c, d, e = deg
    n, m, t = map(len, deg)
    k = m * t
    xd, xe = range(m), range(t)

    # A level fixes the coordinate c. Enforce CD and CE capacities now,
    # then enforce the aggregate DE capacities in work().
    def level(i):
        x = [6 if (i, j) in cd else 1 for j in xd]
        y = [6 if (i, l) in ce else 1 for l in xe]
        z = [6 if (j, l) in de else 1 for j in xd for l in xe]
        u = [0] * k

        def walk(p, left):
            if p == k:
                if not left:
                    yield tuple(u)
                return
            if sum(x[p // t:]) < left or sum(y) < left:
                return
            j, l = divmod(p, t)
            for v in range(min(4, x[j], y[l], z[p], left) + 1):
                x[j] -= v
                y[l] -= v
                u[p] = v
                yield from walk(p + 1, left - v)
                x[j] += v
                y[l] += v

        return list(walk(0, 5 * c[i]))

    av = [level(i) for i in range(n)]
    order = sorted(range(n), key=lambda i: len(av[i]))
    allv = list(product(range(n), xd, xe))

    def index(a, q, x):
        v = [0] * 3
        for i in range(3):
            v[a[i]] = q[i][x[i]]
        return v[0] * k + v[1] * t + v[2]

    trans = [tuple(index(a, q, x) for x in allv) for a, q in stabilizer]
    seen = set()
    w = [6 if (j, l) in de else 1 for j in xd for l in xe]
    s = [None] * n
    dx = [5 * x for x in d]
    ex = [5 * x for x in e]

    def work(r):
        if r == n:
            assert not any(dx) and not any(ex)
            v = sum(s, ())
            if v not in seen:
                for p in trans:
                    seen.add(tuple(v[i] for i in p))
                yield v
            return
        i = order[r]
        for u in av[i]:
            if any(a > b for a, b in zip(u, w)):
                continue
            a = [sum(u[t * j:t * j + t]) for j in xd]
            b = [sum(u[l::t]) for l in xe]
            if any(x > y for x, y in zip(a, dx)) or any(x > y for x, y in zip(b, ex)):
                continue
            s[i] = u
            for j in xd:
                dx[j] -= a[j]
            for l in xe:
                ex[l] -= b[l]
            for p in range(k):
                w[p] -= u[p]
            yield from work(r + 1)
            for p in range(k):
                w[p] += u[p]
            for j in xd:
                dx[j] += a[j]
            for l in xe:
                ex[l] += b[l]

    yield from work(0)


def expand(deg, v):
    positions = product(*(range(len(d)) for d in deg))
    return [x + (r,) for x, r in zip(positions, v) if r]


def main(b, path):
    assert b in (2, 3)
    total = 0
    with open(path, "w", encoding="ascii") as f:
        for j, (deg, h, sta) in enumerate(patterns(b)):
            s = list(residual(deg, h, sta))
            print(j, deg, len(sta), len(s))
            total += len(s)
            for v in s:
                t = expand(deg, v)
                pairs = (6 * x + y for g in h for x, y in sorted(g))
                print(j, len(t), *pairs, *(x for p in t for x in p), file=f)
    print("total", total)


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
