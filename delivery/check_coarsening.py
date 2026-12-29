"""Exact weight check on two coarsenings of the six symbols."""
from itertools import combinations, combinations_with_replacement, permutations, product

# p, q, certified lower bound, denominator, row-major array of numerators.
# Both matrix axes are indexed by distinct group sizes in descending order.
WEIGHTS = [
    (0, 0, 0, 1, 0),
    (0, 1, 180, 1, 0, 1),
    (0, 2, 360, 1, 0, 1),
    (0, 3, 360, 1, 0, 1),
    (0, 4, 432, 5, 2),
    (0, 5, 540, 1, 0, 1, 1),
    (0, 6, 540, 1, 0, 1),
    (0, 7, 648, 5, 3),
    (0, 8, 648, 5, 3, 3),
    (0, 9, 720, 1, 0, 1),
    (0, 10, 864, 5, 4),
    (1, 1, 300, 1, 0, 1, 1, 0),
    (1, 2, 300, 1, 0, 1, 0, 0),
    (1, 3, 420, 1, 0, 1, 1, 0),
    (1, 4, 252, 5, 2, -3),
    (1, 5, 360, 1, 0, 1, 1, -1, 0, 0),
    (1, 6, 450, 1, 0, 1, 0, 0),
    (1, 7, 468, 5, 3, -2),
    (1, 8, 468, 5, 3, 3, -2, -2),
    (1, 9, 540, 1, 0, 1, -1, 0),
    (1, 10, 684, 5, 4, -1),
    (2, 2, 120, 2, 0, 1, 0, 0),
    (2, 3, 264, 10, -2, 8, 3, 8),
    (2, 4, 72, 5, 2, -3),
    (2, 5, 180, 1, 0, 0, 1, 0, 0, 1),
    (2, 6, 324, 5, -1, 4, -1, 4),
    (2, 7, 288, 5, 3, -2),
    (2, 8, 360, 1, 0, 1, 0, 1),
    (2, 9, 504, 5, -1, 4, -1, 4),
    (2, 10, 648, 5, 3, 3),
    (3, 3, 360, 2, 0, 2, 1, 0),
    (3, 4, 216, 5, 1, 1),
    (3, 5, 264, 5, -1, 4, 4, -1, 4, -1),
    (3, 6, 360, 1, 0, 1, 0, 0),
    (3, 7, 288, 5, 3, -2),
    (3, 8, 312, 5, 2, 2, 2, -3),
    (3, 9, 408, 5, 3, 3, 3, -2),
    (3, 10, 504, 5, 4, -1),
    (4, 4, 0, 1, 0),
    (4, 5, 180, 1, 0, 0, 1),
    (4, 6, 324, 5, -1, 4),
    (4, 7, 216, 5, 1),
    (4, 8, 360, 1, 0, 1),
    (4, 9, 504, 5, -1, 4),
    (4, 10, 648, 5, 3),
    (5, 5, 126, 20, 4, 4, 14, -1, -6, -16, 14, 4, -6),
    (5, 6, 252, 15, 1, 6, 6, 6, 6, -9),
    (5, 7, 108, 5, 3, -2, -2),
    (5, 8, 180, 1, 0, 1, 0, 1, -1, 0),
    (5, 9, 324, 5, -1, 4, -1, 4, -6, -1),
    (5, 10, 468, 5, 3, 3, -2),
    (6, 6, 288, 15, 4, 9, 9, -6),
    (6, 7, 216, 5, 1, 1),
    (6, 8, 252, 5, 2, 2, 2, -3),
    (6, 9, 288, 5, 3, 3, 3, -2),
    (6, 10, 324, 5, 4, -1),
    (7, 7, 0, 1, 0),
    (7, 8, 144, 5, -1, 4),
    (7, 9, 288, 5, -2, 3),
    (7, 10, 432, 5, 2),
    (8, 8, 96, 5, 1, 1, 1, -4),
    (8, 9, 192, 5, 2, 2, 2, -3),
    (8, 10, 288, 5, 3, -2),
    (9, 9, 168, 5, 3, 3, 3, -2),
    (9, 10, 144, 5, 4, -1),
    (10, 10, 0, 1, 0),
]


def parts(n=6, cap=6):
    if not n:
        yield ()
    for t in range(min(n, cap), 0, -1):
        for rest in parts(n-t, t):
            yield (t,) + rest


def labels(p):
    return tuple(i for i, size in enumerate(p) for _ in range(size))


def minimum_lost(a, b):
    # If exactly one of the input/output labels agrees, one endpoint of
    # this conflict must be deleted. This is also sufficient.
    edges = []
    for i, j in combinations(range(5), 2):
        if (a[i] == a[j]) != (b[i] == b[j]):
            edges.append((1 << i) | (1 << j))
    for m in BY_SIZE:
        if all(m & e for e in edges):
            return m.bit_count()
    raise AssertionError


BY_SIZE = sorted(range(32), key=int.bit_count)


def check():
    assert __debug__
    types = list(parts())
    print('types', *(''.join(map(str, p)) for p in types))
    assert len(types) == 11
    assert [(t[0],t[1]) for t in WEIGHTS] == list(combinations_with_replacement(range(11), 2))
    low = {}
    tests = 0
    for u, v, k, denom, *values in WEIGHTS:
        p, q = types[u], types[v]
        a, b = labels(p), labels(q)
        keys = list(product(sorted(set(p), reverse=True), sorted(set(q), reverse=True)))
        assert len(keys) == len(values) and denom > 0
        mat = dict(zip(keys, values))
        assert k*denom == 30*sum(mat[p[i], q[j]] for i in a for j in b)
        cache = {}
        for omit in range(6):
            x = a[:omit] + a[omit+1:]
            for seq in permutations(range(6), 5):
                y = tuple(b[j] for j in seq)
                if (x,y) not in cache:
                    cache[x,y] = minimum_lost(x,y)
                upper = cache[x,y]*denom
                assert sum(mat[p[i], q[j]] for i, j in zip(x, y)) <= upper
                tests += 1
        if k < 96:
            low[u,v] = k
    print('tests', tests, 'below 96', low)
    assert tests == 285120 and low == {(0,0):0,(2,4):72,(4,4):0,(7,7):0,(10,10):0}


if __name__ == '__main__':
    check()
