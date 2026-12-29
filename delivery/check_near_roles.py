"""Check the overlap of three slices, without assuming a symmetry of D."""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys

I4 = tuple(range(4))
I5 = tuple(range(5))
I6 = tuple(range(6))
BASE = ((1, 2, 3, 4), (3, 4, 2, 0), (4, 1, 0, 3))


def get_example(path):
    items = dict(row.split() for row in Path(path).read_text(encoding="ascii").splitlines())
    s = items["slice"]
    assert len(s) == 720
    words = frozenset(tuple(map(int, s[j:j + 4])) for j in range(0, len(s), 4))
    assert len(words) == 180 and all(c in I6 for w in words for c in w)
    return words


def reorder(words, g):
    return frozenset(tuple(w[j] for j in g) for w in words)


def automorphisms(words):
    # Only simultaneous permutations of symbols fixing 0 are sought here.
    result = set()
    for g in permutations(I4):
        z = reorder(words, g)
        for p in permutations(I6[1:]):
            f = (0,) + p
            if all(tuple(f[x] for x in w) in words for w in z):
                result.add((f, g))
    return result


def missing(section, j):
    z = set(product(I6, repeat=2)) - {(w[0], w[j]) for w in section}
    f = dict(z)
    assert len(z) == len(f) == len(set(f.values())) == 6
    return tuple(f[i] for i in I6)


def comparisons(words, group):
    # Compare every ordered pair of rooted three-column sections, including
    # all six coordinate orders for the source. Missing pairs fix the last
    # two symbol permutations once the first permutation is chosen.
    cuts = [frozenset(w[:j] + w[j + 1:] for w in words if w[j] == a)
            for j in I4 for a in I6]
    assert all(len(s) == 30 for s in cuts)
    maps = tuple(permutations(I6))
    count = 0
    for cut in cuts:
        for order in permutations(range(3)):
            s = reorder(cut, order)
            u, v = missing(s, 1), missing(s, 2)
            iu = tuple(u.index(x) for x in I6)
            iv = tuple(v.index(x) for x in I6)
            sample = tuple((x, iu[y], iv[z]) for x, y, z in s)
            for dest in cuts:
                m, n = missing(dest, 1), missing(dest, 2)
                for p in maps:
                    if not all((p[x], m[p[y]], n[p[z]]) in dest for x, y, z in sample):
                        continue
                    count += 1
                    assert p in group
                    assert all(p[u[x]] == m[p[x]] and p[v[x]] == n[p[x]] for x in I6)
    print("Section comparisons", 24 * 6 * 24 * 720, "isomorphisms", count)


def triples(words, aut):
    choices = [tuple(permutations(x for x in I5 if x != j)) for j in range(3)]

    @lru_cache(None)
    def section(g, j, x):
        pj = g.index(j)
        keep = tuple(g.index(k) for k in sorted(g) if k != j)
        return frozenset(tuple(w[k] for k in keep) for w in words if w[pj] == x)

    selected = []
    cases = set()
    levels = [0] * 4

    def search(i):
        levels[i] += 1
        if i == 3:
            cases.add(tuple(selected))
            return
        for g in choices[i]:
            for x in I6:
                if all(section(g, j, y) == section(h, i, x)
                       for j, (h, y) in enumerate(selected)):
                    selected.append((g, x))
                    search(i + 1)
                    selected.pop()

    search(0)
    images = set()
    for a in permutations(I5[:3]):
        for b in permutations(I5[3:]):
            f = a + b
            for _, order in aut:
                candidate = [None] * 3
                for i in range(3):
                    candidate[f[i]] = (tuple(f[BASE[i][j]] for j in order), 0)
                images.add(tuple(candidate))
    print("Triples by depth", levels, "images of the test case", len(images))
    assert cases == images and len(cases) == 24


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    words = get_example(sys.argv[1])
    aut = automorphisms(words)
    group = {f for f, _ in aut}
    print("Simultaneous actions", len(aut), "symbol permutations", len(group))
    assert len(aut) == len(group) == 20
    comparisons(words, group)
    triples(words, aut)
    print("All possible triple overlaps reduce to the indicated test case.")


if __name__ == "__main__":
    main()
