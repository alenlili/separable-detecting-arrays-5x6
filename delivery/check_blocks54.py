"""Integer-only verification for the 54 occupied ternary cells obstruction.

Use the representatives printed by check_labels54.cpp for a full rerun.
This checker alone verifies the supplied representatives and certificates.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")

HERE = Path(__file__).resolve().parent
AXES = range(5)
TRIPLES = list(combinations(AXES, 3))
WORDS = list(product(range(3), repeat=5))
CUBE = range(32)


def read_array(line):
    s = line.strip()
    assert len(s) == 270 and set(s) <= set("012")
    a = [tuple(map(int, s[i:i+5])) for i in range(0, len(s), 5)]
    for t in TRIPLES:
        counts = Counter(tuple(w[i] for i in t) for w in a)
        assert len(counts) == 27 and set(counts.values()) == {2}
    return a


def same(x, y):
    return tuple(i for i in AXES if x[i] == y[i])


def graph(points):
    return {x: {y: same(x, y) for y in points
                if x != y and len(same(x, y)) >= 3} for x in points}


def forced_zero(g, required):
    """A quantity negated across every qualifying edge is zero here."""
    todo = set(g)
    bad = set()
    while todo:
        v = todo.pop()
        color = {v: 0}
        queue = [v]
        odd = False
        for x in queue:
            for y, s in g[x].items():
                if not all(i in s for i in required):
                    continue
                if y in color:
                    if color[y] == color[x]:
                        odd = True
                else:
                    color[y] = 1-color[x]
                    queue.append(y)
                    todo.remove(y)
        if odd:
            bad.update(color)
    return bad


def independent(t=(), room=tuple(CUBE)):
    if len(t) == 8:
        if all(sum((x >> j) & 1 for x in t) == 4 for j in AXES):
            yield t
        return
    for h, w in enumerate(room):
        if len(room)-h < 8-len(t):
            break
        pool = tuple(x for x in room[h+1:] if (w ^ x).bit_count() > 1)
        yield from independent(t+(w,), pool)


def key(t):
    return min(sum(1 << (x ^ a) for x in t) for a in CUBE)


@cache
def cells(m):
    return tuple(x for x in CUBE if (m >> x) & 1)


@cache
def left(m):
    return sum(all((x ^ u).bit_count() >= 2 for u in cells(m)) for x in CUBE)


@cache
def proj(m, s):
    mask = sum(1 << j for j in s)
    c = Counter(x & mask for x in cells(m))
    u = [x for x in CUBE if x & mask == x]
    target = 5-len(s)
    assert target in (1, 2) and max(c.values()) <= target
    # Translate only the projected coordinates. Also allow complementation.
    upper = sum(target << (2*x) for x in u)
    def entry(b):
        z = sum(c[x ^ b] << (2*x) for x in u)
        return min(z, upper-z)
    return min(map(entry, u)), 8-sum(c[x] == 1 for x in u)


def allowed(g, patterns):
    xs = set(g)
    assert forced_zero(g, ()) == xs
    for j in AXES:
        assert forced_zero(g, (j,)) == xs
    tests = {}
    for i, j in combinations(AXES, 2):
        tests[i, j] = forced_zero(g, (i, j))
    def valid(x, m):
        for (i, j), bad in tests.items():
            if x in bad and sum(((u >> i) ^ (u >> j)) & 1 for u in cells(m)) != 4:
                return False
        return True
    return {x: {m for m in patterns if valid(x, m)} for x in xs}


def contexts(xs):
    """Cells where further rows are not already ruled out."""
    inside, outside = [], {}
    for w in WORDS:
        nb = []
        for x in xs:
            a = [k for k in AXES if w[k] != x[k]]
            if len(a) == 1:
                nb.append((x, a[0]))
        if w in xs:
            if not nb:
                inside.append(w)
        elif len({j for _, j in nb}) == len(nb):
            # Keep just one end of each pair for the projected deficit.
            assert len(nb) in (2, 3)
            outside[w] = []
            for (x, i), (y, j) in combinations(nb, 2):
                t = same(x, y)
                assert t == tuple(k for k in AXES if k not in (i, j))
                outside[w].append((x, t))
    assert len(inside) == 36 and len(outside) == 180
    return inside, outside


def stabilizer(xs, t):
    group = []
    for q in permutations(AXES):
        for sign in product((1, -1), repeat=5):
            def move(w):
                return tuple((t[j]+sign[j]*(w[q[j]]-t[q[j]])) % 3 for j in AXES)
            if all(move(x) in xs for x in xs):
                assert move(t) == t
                group.append(q)
    return group


def transport(m, q):
    return key([sum(((u >> q[j]) & 1) << j for j in AXES) for u in cells(m)])

def nums(f, n):
    v = list(map(int, next(f).split()))
    assert len(v) == n
    return v


def verify(a, f, patterns):
    g = graph(a)
    ds = allowed(g, patterns)
    inside, outside = contexts(a)
    count, = nums(f, 1)
    assert count > 0
    anchor, seen = None, set()
    for _ in range(count):
        start, mask, nn, extra, claim = nums(f, 5)
        assert 0 <= start < 243
        x0 = WORDS[start]
        if anchor is None:
            anchor = x0
            group = stabilizer(set(a), anchor)
        assert anchor == x0 and mask in ds[x0] and claim > 0
        mu = nums(f, 270)

        def weight(z):
            return sum(mu[27*h+9*z[i]+3*z[j]+z[k]]
                       for h, (i, j, k) in enumerate(TRIPLES))

        coef = {w: max(weight(w), 0) for w in inside+list(outside)}
        score = {x: dict.fromkeys(ds[x], 0) for x in a}
        for _ in range(nn):
            u, v, sig, h = nums(f, 4)
            assert 0 <= u < v < 243
            x, y = WORDS[u], WORDS[v]
            s = g[x][y]
            for z, k in ((x, h), (y, -h)):
                for m in ds[z]:
                    if proj(m, s)[0] == sig:
                        score[z][m] += k
        for _ in range(extra):
            idx, value = nums(f, 2)
            assert 0 <= idx < 243 and value > 0
            coef[WORDS[idx]] += value
        total = 24*sum(mu)
        for w in inside:
            for m in ds[w]:
                score[w][m] -= coef[w]*left(m)
        for w, pairs in outside.items():
            total -= 8*coef[w]
            for x, s in pairs:
                for m in ds[x]:
                    score[x][m] += coef[w]*proj(m, s)[1]
        total += sum(score[x][mask] if x == anchor else min(score[x].values())
                     for x in a)
        assert total == claim > 0, (x0, mask, total, claim)
        seen.update(transport(mask, q) for q in group)
    assert seen == ds[anchor]
    print('block', ''.join(map(str, anchor)), 'certificates', count,
          'stabilizer', len(group), 'covered', len(seen),
          'allowed at all points', sum(map(len, ds.values())))


def main():
    arrays = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE/'labels54.dat'
    certificate = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE/'blocks54.dat'
    reps = [read_array(s) for s in arrays.read_text(encoding='ascii').splitlines()]
    assert [len(set(a)) for a in reps] == [54, 54, 52, 53]
    blocks = list(independent())
    patterns = {key(b) for b in blocks}
    assert len(blocks) == 1100 and len(patterns) == 95
    print('balanced independent sets', len(blocks), 'shapes', len(patterns))
    with certificate.open(encoding='ascii') as f:
        for a in reps[:2]:
            verify(a, f, patterns)
        assert not f.read().strip()


if __name__ == '__main__':
    main()
