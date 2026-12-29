"""Verify each decoded triple and all retained completions without using Census."""

from collections import Counter
from itertools import combinations, product
import sys


J = range(6)
PAIRS = list(combinations(range(4), 2))
TRIPLES = list(combinations(range(4), 3))
SLOTS = list(product(J, repeat=3))


def holes(fields):
    assert len(fields) == 3 and all(len(t) == 36 for t in fields)
    result = []
    for t in fields:
        v = {(int(a), k // 6, k % 6) for k, a in enumerate(t)}
        assert all(a in J for a, _, _ in v)
        for r, s in combinations(range(3), 2):
            assert len({(p[r], p[s]) for p in v}) == 36
        result.append(v)
    return result


def costs(missing):
    score = []
    for i, j in PAIRS:
        if j >= len(missing):
            continue
        rest = sorted(set(range(4)) - {i, j})

        def evaluate(first, second):
            keys = sorted([second] + rest)
            ans = {}
            for p in missing[first]:
                v = dict(zip(keys, p))
                ans[tuple(v[k] for k in rest)] = v[second]
            assert len(ans) == 36
            return ans

        x, y = evaluate(i, j), evaluate(j, i)
        val = Counter((x[p], y[p]) for p in x)
        score.append(sum(n * (n - 1) // 2 for n in val.values()))
    return score


def audit(text, prescribed):
    assert len(text) == 720
    rows = [tuple(map(int, text[k:k + 4])) for k in range(0, 720, 4)]
    assert all(set(t) <= set(J) for t in rows)
    for i, j in PAIRS:
        c = Counter((p[i], p[j]) for p in rows)
        assert len(c) == 36 and set(c.values()) == {5}
    missing = []
    for i in range(4):
        seen = {p[:i] + p[i + 1:] for p in rows}
        assert len(seen) == 180
        missing.append(set(SLOTS) - seen)
    assert missing[:3] == prescribed
    return costs(missing)


def main(decoded, data, raw):
    with open(decoded, encoding="ascii") as f:
        faces = [holes(line.split()) for line in f]
    assert len(faces) == 115
    assert all(costs(g) == [2, 2, 2] for g in faces)
    results = Counter()
    seen = set()
    with open(data, encoding="ascii") as f, open(raw, "w", encoding="ascii") as dst:
        for row, line in enumerate(f):
            key, text = line.split()
            i = int(key)
            assert 0 <= i < len(faces)
            s = audit(text, faces[i])
            assert [s[k] for k in (0, 1, 3)] == [2, 2, 2] and s.count(2) == 3
            assert text not in seen
            seen.add(text)
            results[i] += 1
            print(row, 0, 0, 0, text, file=dst)
            print(i, s)
    print("fillings", len(seen), "indices", sorted(results.items()))


if __name__ == "__main__":
    assert __debug__
    main(*sys.argv[1:])
