"""Check whether deleting rows from a 1086-row finite restriction can give a maximal core."""

from collections import Counter
from itertools import combinations, product

from core435 import Core, Impossible, components, counts
from generate_1086 import generate, orbit

PROJ = [s for r in (1, 2, 3) for s in combinations(range(5), r)]
LIMITS = {1: (86, 90), 2: (15, 18), 3: (3, 5)}


def erase(rows, d):
    """Maintain projection counts while deleting d distinct rows in increasing order."""
    data = []
    for cols in PROJ:
        keys = [sum(w[i]*5**k for k, i in enumerate(cols)) for w in rows]
        freq = [0]*5**len(cols)
        for m in keys:
            freq[m] += 1
        lo, hi = LIMITS[len(cols)]
        if min(freq) < lo or max(freq) > hi+d:
            return
        data.append((keys, freq, lo, hi))
    candidates = [a for a in range(len(rows))
                  if all(f[p[a]] > lo for p, f, lo, _ in data)]
    high = [(f, i, hi) for _, f, _, hi in data
            for i, n in enumerate(f) if n > hi]

    def search(start, rem, deleted):
        if any(f[i] > hi+rem for f, i, hi in high):
            return
        if not rem:
            yield [x for a, x in enumerate(rows) if a not in deleted]
            return
        for s in range(start, len(candidates)-rem+1):
            a = candidates[s]
            if any(f[p[a]] <= lo for p, f, lo, _ in data):
                continue
            for p, f, _, _ in data:
                f[p[a]] -= 1
            yield from search(s+1, rem-1, deleted+(a,))
            for p, f, _, _ in data:
                f[p[a]] += 1

    yield from search(0, d, ())


def run():
    stages, sizes, drops = Counter(), Counter(), Counter()
    table = generate()
    for v in product(range(6), repeat=5):
        orb = orbit(v)
        if min(orb) != v:
            continue
        sub = [tuple((a-b-1) % 6 for a, b in zip(w, v)) for w in table
               if all(a != b for a, b in zip(w, v))]
        d = len(sub)-435
        sizes[d] += len(orb)
        stages['orbits'] += 1
        if d < 0:
            continue
        stages['large'] += 1
        for c in erase(sub, d):
            stages['cores'] += 1
            drops[d] += 1
            try:
                b = counts(c, 6)
                stages['counts'] += 1
                for i in range(5):
                    list(components(5, b, i))
                stages['bip'] += 1
                model = Core(c)
                stages['formed'] += 1
                if model.solve() is not None:
                    raise AssertionError("extendible core")
            except Impossible:
                pass
    print('sizes', sorted(sizes.items()), 'sum', sum(sizes.values()))
    print('admissible', sorted(drops.items()), 'stages', sorted(stages.items()))
    assert sum(sizes.values()) == 7776
    assert drops == {0: 6, 1: 4}
    assert stages == dict(orbits=382, large=374, cores=10, counts=10, bip=6)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    run()
