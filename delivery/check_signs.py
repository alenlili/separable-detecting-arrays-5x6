"""Verify a small permutation lemma and the parity of completed slices."""
from collections import Counter
from itertools import permutations, combinations
from pathlib import Path
import argparse

V = tuple(range(7))
S = V[1:] + (0,)


def times(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in V)


def seven_cycle(p):
    i = 0
    for k in range(1, 8):
        i = p[i]
        if i == 0:
            return k == 7
    raise AssertionError()


def no_short_support(p):
    """Is there no nonidentity element moving only two or three letters?"""
    seen = {V}
    queue = [V]
    for u in queue:
        for g in (S, p):
            h = times(u, g)
            if h in seen:
                continue
            if sum(a == b for a, b in enumerate(h)) >= 4:
                return False
            seen.add(h)
            queue.append(h)
    return True


def group_lemma():
    pool = [p for p in permutations(V)
            if seven_cycle(p) and seven_cycle(times(inverse(S), p))]
    candidates = [p for p in pool if no_short_support(p)]
    edges = [(p, q) for p, q in combinations(candidates, 2)
             if seven_cycle(times(inverse(p), q))]
    powers = set()
    v = S
    for _ in range(5):
        v = times(v, S)
        powers.add(v)
    assert (len(pool), len(candidates), len(edges)) == (180, 19, 10)
    assert {p for e in edges for p in e} == powers
    print("7-cycles after I and shift: 180, then 19, compatible pairs 10, all powers")


def sign(p):
    assert sorted(p) == list(V)
    return sum(p[i] > p[j] for i, j in combinations(V, 2)) % 2


def matching(pairs):
    rows = [6] * 7
    for a, b in pairs:
        rows[a] = b
    assert rows.count(6) == 2
    missing, = set(V) - set(rows)
    rows[6] = missing
    return sign(rows)


def decode(text):
    assert len(text) == 720
    rows = [tuple(map(int, text[i:i + 4])) for i in range(0, 720, 4)]
    assert len(set(rows)) == 180 and all(max(r) <= 5 for r in rows)
    for k in (2, 3):
        for axes in combinations(range(4), k):
            total = Counter(tuple(r[i] for i in axes) for r in rows)
            assert set(total.values()) == ({5} if k == 2 else {1})
    return rows


def weights(rows):
    result = []
    for u in range(6):
        layer = [w[1:] for w in rows if w[0] == u]
        assert len(layer) == 30
        wt = []
        for i in range(3):
            j, k = (x for x in range(3) if i != x)
            wt.append(sum(matching((r[j], r[k]) for r in layer if r[i] == v)
                          for v in range(6)))
        result.append(tuple(wt))
    return result


def verify_three(base):
    count = Counter()
    for k, total in enumerate((0, 0, 19, 0, 1, 4, 0, 4)):
        path = base / f"sg3_{k}.dat"
        data = path.read_text("ascii").splitlines()
        assert len(data) == total, (k, len(data))
        for line in data:
            wt = weights(decode(line.split()[-1]))
            assert len(set(wt[:4])) == 1 and set(wt[0]) <= {0, 6}
            matched = wt.count(wt[0])
            errors = sum(min(s, 36 - s) for s in map(sum, zip(*wt)))
            count[matched, errors] += 1
    assert count == {(4, 9): 12, (5, 9): 8, (5, 7): 8}
    print("three prescribed signs, matched layers and minimum errors:", sorted(count.items()))


def verify_two(base):
    totals = Counter()
    for k in range(29):
        path = base / f"pairsg_{k}.dat"
        data = path.read_text("ascii").splitlines()
        assert len(data) == (2, 0, 17, 2, 0, 0, 0, 4, 9, 3, 0, 0, 0, 1, 3, 1, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0)[k]
        for line in data:
            _, n, a, b, word = line.split()
            w = weights(decode(word))
            goal = (6 * int(a), 6 * int(b))
            assert all(v[1:] == goal for v in w[:4])
            good = sum(v[1:] == goal for v in w)
            assert good == int(n)
            totals[good] += 1
    assert totals == {4: 30, 5: 21}
    print("two prescribed signs, matched layers:", sorted(totals.items()))


def verify_near(base):
    hist = Counter()
    for prefix, pattern in (("zero3", (0, 0, 0, 1)), ("near3sign", (0, 1, 1, 1))):
        for k in range(8):
            data = (base / f"{prefix}_{k}.dat").read_text("ascii").splitlines()
            for line in data:
                wt = weights(decode(line.split()[-1]))
                goal = wt[0]
                assert set(goal) <= {0, 6}
                cost = tuple(sum(abs(x-y) for x,y in zip(w, goal)) for w in wt)
                assert cost[:4] == pattern
                best = sum(min(s, 36 - s) for s in map(sum, zip(*wt)))
                assert best >= 6
                hist[prefix, k, best] += 1
    assert hist == {("zero3", 6, 14): 2, ("near3sign", 4, 21): 1, ("near3sign", 7, 24): 1}
    print("near signs, anchor types and minimum errors:", sorted(hist.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions on")
    parser = argparse.ArgumentParser()
    parser.add_argument("--three", type=Path)
    parser.add_argument("--two", type=Path)
    parser.add_argument("--near", type=Path)
    args = parser.parse_args()
    group_lemma()
    if args.three:
        verify_three(args.three)
    if args.two:
        verify_two(args.two)
    if args.near:
        verify_near(args.near)
