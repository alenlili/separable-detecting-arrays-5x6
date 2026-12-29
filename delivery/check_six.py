"""Independent six-letter checks. No C++ code or generated arrays are read."""
from itertools import permutations

F = tuple(range(6))
P = tuple(permutations(F))
S = (1, 2, 3, 4, 0, 5)
INV = {p: tuple(p.index(x) for x in F) for p in P}


def mul(a, b):
    return tuple(a[x] for x in b)


def closure(gens):
    queue = [F]
    found = {F}
    for v in queue:
        for g in gens:
            w = mul(v, g)
            if w not in found:
                found.add(w)
                queue.append(w)
    return found


def pgl():
    # Translation, scaling, reciprocal.
    K = closure([S, (0, 2, 4, 1, 3, 5), (5, 1, 3, 2, 4, 0)])
    assert len(K) == 120
    five = set()
    for p in P:
        if p[0] or p[1] != 2:
            continue
        q = closure([p])
        if len(q) == 5:
            five.add("".join(map(str, p)))
    words = {"023451": "sssst", "023514": "ssttst", "024531": "ssststt",
             "024153": "sstttst", "025134": "sststt"}
    assert set(words) | {"025413"} == five
    ok = (0, 2, 5, 4, 1, 3)
    assert ok in K
    for digits, expression in words.items():
        t = tuple(map(int, digits))
        assert t not in K
        q = F
        for c in expression:
            q = mul(q, S if c == "s" else t)
        assert sum(i != x for i, x in enumerate(q)) == 3
    return K


def imprimitive(size):
    return {p for p in P if all(p[i] // size == p[i-1] // size
                                  for i in range(1, 6) if i % size)}


def lines(K):
    # Ordinary pairs only. Store omitted images separately.
    def points(i, p):
        return sum(1 << (6 * x + p[x]) for x in F if x != i)
    allowed = [[(p, 1 << p[i], points(i, p)) for p in K] for i in F]
    ans = set()

    def visit(t, mask, used):
        k = len(t)
        if k == 6:
            assert mask == 63 and used.bit_count() == 30
            ans.add(t)
            return
        for p, b, h in allowed[k]:
            if not (b & mask or h & used):
                visit(t+(p,), mask | b, used | h)
    visit((F,), 1, points(0, F))
    return ans


def orbit(row, K):
    out = set()
    for pivot in F:
        for flip in (False, True):
            p = row[pivot]
            start = p[pivot] if flip else pivot
            for a in K:
                if a[start]:
                    continue
                b = mul(a, p if flip else INV[p])
                image = [None] * 6
                for i, q in enumerate(row):
                    j = a[q[i] if flip else i]
                    image[j] = mul(mul(b, INV[q] if flip else q), INV[a])
                assert image[0] == F
                out.add(tuple(image))
    return out


def check(K, n, expected):
    pool = lines(K)
    assert len(pool) == n
    sizes = []
    while pool:
        r = next(iter(pool))
        o = orbit(r, K)
        assert o <= pool and r in o
        sizes.append(len(o))
        pool -= o
    assert sorted(sizes) == expected
    print("Group order, lines, types, orbit sizes", len(K), n, len(sizes), *sorted(sizes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(imprimitive(3), 0, [])
    check(imprimitive(2), 704, [2]*2+[6]*2+[12]*8+[16]+[24]*8+[48]*6+[96])
    check(pgl(), 2608, [10]*2+[30]*2+[48]+[60]*10+[80]+[120]*5+[240]*5)
