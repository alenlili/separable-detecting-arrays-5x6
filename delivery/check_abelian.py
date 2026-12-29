"""Integer checks for additive equations on a six-symbol strength-3 table.

Run after check_order7.cpp and check_group78.cpp. The separate order-6 check is check_group6.cpp.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys


def triples(square):
    assert len(square) == 49
    return [(x - 1, y - 1, int(square[7*x + y]) - 1)
            for x in range(1, 7) for y in range(1, 7) if square[7*x + y] != '0']


def matrix(rows, removed):
    """Translate the first symbol in each of the first two axes to zero."""
    a = []
    for j, (x, y, z) in enumerate(rows):
        if (removed >> j) & 1:
            continue
        r = [0] * 16
        if x:
            r[x-1] = 1
        if y:
            r[y+4] = 1
        r[z+10] = 1
        a.append(r)
    return a


def bezout(x, y):
    a, b, c, d = 1, 0, 0, 1
    while y:
        q = x // y
        x, y = y, x-q*y
        a, b, c, d = c, d, a-q*c, b-q*d
    return x, a, b


def triangular(a):
    """Use only unimodular row operations. Return index and a lattice basis."""
    index = 1
    for j in range(16):
        pivot = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        for k in range(j + 1, len(a)):
            u, v = a[j], a[k]
            x, y = u[j], v[j]
            if not y:
                continue
            if y % x == 0:
                for i in range(j, 16):
                    v[i] -= (y // x) * u[i]
            else:
                g, s, t = bezout(x, y)
                assert s*x + t*y == g and x % g == y % g == 0
                p, q = -y // g, x // g
                assert s*q - t*p == 1
                for i in range(j, 16):
                    u[i], v[i] = s*u[i]+t*v[i], p*u[i]+q*v[i]
            assert v[j] == 0
        index *= a[j][j]
    assert all(not any(r) for r in a[16:])
    return abs(index), a[:16]



S = range(1, 7)


def key(w, target):
    # The zero target also permits scaling by the units of the field.
    return min(tuple(sorted(x*s % 7 for x in w)) for s in ([1] if target else S))


def names(n, target):
    return sorted({key(w, target) for w in combinations_with_replacement(S, n)})


def check_profiles(filename):
    raw = list(combinations_with_replacement(S, 3))
    profiles = set()
    for row in Path(filename).read_text(encoding="ascii").splitlines():
        size, *keys = map(int, row.split())
        assert 3 <= size <= 7 and len(keys) == size
        assert keys == sorted(keys) and all(0 <= k < len(raw) for k in keys)
        profile = tuple(raw[k] for k in keys)
        assert all(sum(e) % 7 != 1 for e in profile)
        profiles.add(profile)
    assert Counter(map(len, profiles)) == {3: 4, 4: 16, 5: 87, 6: 389, 7: 1835}
    return profiles


def check_weights(lines, target, profiles):
    label, limit, den = next(lines)
    assert label == target and limit == 8 and den > 0
    values = []
    for n in (3, 4):
        keys = names(n, target)
        nums = next(lines)
        assert len(nums) == len(keys)
        weights = dict(zip(keys, nums))
        values.append({w: weights[key(w, target)] for w in product(S, repeat=n)})
    a, b = values
    assert min(b.values()) >= 0

    # For each pair, use the deviations inside a 30-row plane.
    errtypes = [e for e in combinations_with_replacement(S, 3) if sum(e) % 7 != 1]
    local = {}
    for k in names(2, target):
        if (sum(k)-target) % 7 == 0:
            continue
        base, *ws = next(lines)
        assert base >= 0 and len(ws) == len(errtypes) and min(ws) >= 0
        bonus = dict(zip(errtypes, ws))
        for p in profiles:
            assert sum(base + bonus[e] for e in p) >= limit * base
        local[k] = (base, bonus)

    for w in product(S, repeat=5):
        err = sum(w) % 7 != target
        v = sum(a[t] for t in combinations(w, 3)) - sum(b[t] for t in combinations(w, 4))
        if err:
            for i, j in combinations(range(5), 2):
                diff = (target-w[i]-w[j]) % 7
                if not diff:
                    continue
                scale = pow(diff, -1, 7)
                e = tuple(sorted(x*scale % 7 for k, x in enumerate(w) if k not in (i, j)))
                base, bonus = local[key((w[i], w[j]), target)]
                v += base + bonus[e]
        assert v <= den * err
    add = sum(limit*local[key(t, target)][0] for t in product(S, repeat=2)
              if (sum(t)-target) % 7)
    total = 50*sum(a.values()) - 5*sum(b.values()) + 10*add
    assert total == (180808650, 187771345)[target] and den == 1000000
    print("group 7, RHS", target, "distance >=", total, "/", den)


def main(catalog, survivors, profile_file):
    squares = Path(catalog).read_text(encoding="ascii").split()
    assert len(set(squares)) == len(squares) == 4260
    planes = [triples(square) for square in squares]
    assert all(len(p) == 30 for p in planes)
    counts = Counter()
    prior = set()
    for line in Path(survivors).read_text(encoding="ascii").splitlines():
        i, d, _ = map(int, line.split())
        assert 0 <= i < len(planes) and 0 <= d < 1 << 30 and (i, d) not in prior
        prior.add((i, d))
        order, _ = triangular(matrix(planes[i], d))
        assert 6 <= order <= 9
        counts[d.bit_count(), order] += 1
    expected = [[0, 1, 0, 0], [0, 30, 0, 0], [1, 435, 0, 0],
                [50, 4066, 1, 1], [988, 27585, 57, 27]]
    assert len(prior) == 33242
    assert [[counts[k, n] for n in range(6, 10)] for k in range(5)] == expected
    print("deletions and group orders", sorted(counts.items()))
    profiles = check_profiles(profile_file)
    cert = Path(__file__).with_name("add7.dat")
    lines = (list(map(int, line.split())) for line in cert.read_text(encoding="ascii").splitlines())
    for target in (0, 1):
        check_weights(lines, target, profiles)
    assert next(lines, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    main(*sys.argv[1:])
