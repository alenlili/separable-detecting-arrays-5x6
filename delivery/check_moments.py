"""Exact four-point feasibility check for a relaxation, not a 1080-row array checker."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from pathlib import Path


GROUP = factorial(5) * factorial(6) ** 5
ORDERS = [list(permutations(range(k))) for k in range(5)]
LINE_ORDERS = [[s + (k,) for s in ORDERS[k]] for k in range(4)]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


@lru_cache(None)
def remap(column, order):
    names = {"6": "6", "7": "7"}
    return "".join(names.setdefault(column[i], str(len(names) - 2)) for i in order)


@lru_cache(None)
def unused(z):
    return factorial(6 - len(set(z) - {"6", "7"}))


def canonical(rows, tail=None):
    k = len(rows)
    if not k and tail is None:
        return ("",) * 5, GROUP
    orders = ORDERS[k] if tail is None else LINE_ORDERS[k]
    cols = tuple(zip(*(rows if tail is None else rows + (tail,))))
    best, ways = None, 0
    for order in orders:
        w = tuple(sorted(remap(c, order) for c in cols))
        if best is None or w < best:
            best, ways = w, 1
        elif best == w:
            ways += 1
    multiple = 0
    last = None
    for z in best:
        multiple = multiple + 1 if last == z else 1
        ways *= multiple * unused(z)
        last = z
    return best, ways


SOURCE = Path(__file__).with_name("moments4.dat")


def records():
    with SOURCE.open(encoding="ascii") as f:
        for line in f:
            n, *w = line.split()
            yield int(n), tuple(w)


def check_counts():
    weight, total = {}, [0] * 5
    for count, w in records():
        require(count > 0 and len(w) <= 4, "bad record")
        for x in w:
            require(len(x) == 5 and set(x) <= set("0123456") and x.count("6") <= 1, x)
        for x, y in combinations(w, 2):
            require(sum(a != b for a, b in zip(x, y)) >= 2, (x, y))
        key, stabilizer = canonical(w)
        require(key not in weight and GROUP % stabilizer == 0, "bad orbit")
        require(count * stabilizer <= GROUP, "excessive frequency")
        weight[key] = count * stabilizer
        total[len(w)] += count
    require(total == [comb(2160, k) for k in range(5)], "bad totals")
    print("orbits", len(weight), "counts", total)

    residual = {}
    ratios = [(0, 1)] * 4
    for count, w in records():
        if not w:
            continue
        child = weight[canonical(w)[0]]
        for i, x in enumerate(w):
            parent = w[:i] + w[i+1:]
            scale = weight[canonical(parent)[0]]
            k = len(parent)
            a, b = ratios[k]
            if child * b > a * scale:
                ratios[k] = child, scale
            for j in range(5):
                line = x[:j] + "7" + x[j+1:]
                key, stabilizer = canonical(parent, line)
                if key not in residual:
                    require(scale % stabilizer == 0, "noninteger line count")
                    residual[key] = -(scale // stabilizer)
                residual[key] += count
    require(not any(residual.values()), "nonzero line residual")
    print("nontrivial line equations", len(residual))
    require(all((4-k)*a < b for k, (a, b) in enumerate(ratios)), "local probability bound")
    from fractions import Fraction
    print("conditional maxima", [str(Fraction(a, b)) for a, b in ratios])
    return weight


X = range(6)
PATTERNS = sorted({remap(w, (0, 1, 2, 3)) for w in product("0123", repeat=4)})
SIZES = (2, 3, 1, 1)


def directions(i, j):
    u = (1, -1, 0, 0, 0, 0)
    v = (0, 0, 1, -1, 0, 0)
    cycle = {(0, 1), (1, 2), (2, 0)}
    return (
        (1, 6 * (i == j) - 1),
        (u[i], u[j], 6 * (i == j) * u[i] - u[i] - u[j]),
        (u[i] * v[j] + u[j] * v[i],),
        (int((i, j) in cycle) - int((j, i) in cycle),),
    )


def contractions():
    pairs = [(t, i, j) for t in range(4) for i in range(SIZES[t]) for j in range(SIZES[t])]
    values = [[0] * 15 for _ in pairs]
    require(len(pairs) == len(PATTERNS) == 15, "invariant count")
    for p, q, r, s in product(X, repeat=4):
        left, right = directions(p, q), directions(r, s)
        pat = remap((p, q, r, s), (0, 1, 2, 3))
        k = PATTERNS.index(pat)
        for row, (t, i, j) in zip(values, pairs):
            row[k] += left[t][i] * right[t][j]
    return pairs, values


def tests(t):
    for w in product(*(range(SIZES[x]) for x in t)):
        m, n = 5, 5
        first = None
        for x, z in zip(t, w):
            if x == 0 and z == 0:
                m -= 1
                n -= 1
            if x == 1 and z in (0, 1):
                if first is None:
                    first = z
                if z == 0:
                    n -= 1
                else:
                    m -= 1
        if m not in (0, 4, 5) or n not in (0, 4, 5):
            continue
        if first == 0 or (first is None and t.count(3) % 2 == 0):
            yield w


def energy(weight, codes, values):
    # Compress symmetric arguments of a five-fold tensor contraction.
    tuples = [list(combinations_with_replacement(range(15), k)) for k in range(6)]
    index = [{x: i for i, x in enumerate(level)} for level in tuples]
    routes = []
    for k in range(1, 6):
        routes.append([[index[k][tuple(sorted(s + (j,)))] for j in range(15)]
                       for s in tuples[k-1]])
    start = []
    for tup in tuples[5]:
        rows = tuple(dict.fromkeys("".join(c) for c in zip(*(PATTERNS[j] for j in tup))))
        start.append(weight.get(canonical(rows)[0], 0))

    result = {}

    def contract(k, work, data):
        if not k:
            require(len(work) == len(data) == 1, "bad tensor contraction")
            result[work[0]] = data[0]
            return
        by = {}
        for d in work:
            by.setdefault(d[5-k], []).append(d)
        for code, group in by.items():
            col = [(j, v) for j, v in enumerate(values[code]) if v]
            v = [sum(data[row[j]] * a for j, a in col) for row in routes[k-1]]
            contract(k-1, group, v)

    contract(5, sorted(codes), start)
    return result


def positive_semidefinite(m):
    require(all(list(x) == y for x, y in zip(zip(*m), m)), "not symmetric")
    rank, denom = 0, 1
    while m:
        p = m[0][0]
        require(p >= 0, "negative pivot")
        if p == 0:
            require(not any(m[0]), "nonzero row at zero pivot")
            m = [r[1:] for r in m[1:]]
        else:
            def step(row):
                q = [p * x - row[0] * y for x, y in zip(row[1:], m[0][1:])]
                require(all(x % denom == 0 for x in q), "inexact division")
                return [x // denom for x in q]

            m = [step(r) for r in m[1:]]
            denom = p
            rank += 1
    return rank


def check_positive(weight):
    pairs, values = contractions()
    blocks, codes = [], set()
    for t in combinations_with_replacement(range(4), 5):
        basis = list(tests(t))
        if not basis:
            continue
        terms = [[tuple(sorted(pairs.index(x) for x in zip(t, u, v)))
                  for v in basis] for u in basis]
        blocks.append(terms)
        codes.update(d for row in terms for d in row)
    table = energy(weight, codes, values)
    rank = sum(positive_semidefinite([[table[z] for z in row] for row in t]) for t in blocks)
    print("products", len(codes), "blocks", len(blocks), "max size", max(map(len, blocks)),
          "sum of ranks", rank)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=SOURCE)
    SOURCE = parser.parse_args().certificate
    check_positive(check_counts())
