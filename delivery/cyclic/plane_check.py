"""Direct enumeration of the labelled group planes. Optional cross-check of counts."""
from collections import Counter
from itertools import permutations
import sys


def inv(p):
    return tuple(p.index(x) for x in range(7))


def pack(v):
    return ''.join(map(str, v))


def direct():
    f = (1, 2, 3, 4, 5, 6, 0)
    perms = [(p+(0,), inv(p+(0,))) for p in permutations(range(1, 7))]
    out = {}
    for g, gi in perms:
        for h, hi in perms:
            # In both cases the relation must agree with 000xy.
            if any(hi[(-1-g[x]) % 7] != gi[(-h[0]-f[x]) % 7] for x in range(7)):
                continue
            p = tuple(hi[(-1-g[x]) % 7] for x in range(7))
            r = tuple(hi[(-g[0]-f[x]) % 7] for x in range(7))
            if p[p[0]] or r[r[0]] or p[0] != r[0]:
                continue
            m = pow(h[0], -1, 7)
            order = sorted(range(7), key=lambda i: (m*h[i]-1) % 7)
            dual = tuple(tuple(m*t[i] % 7 for i in order) for t in (g, f))
            out[g, h] = (p, r, dual)
    assert all(out[t][-1] == k for k, (_, _, t) in out.items())
    print("all", len(out), "b", sorted(Counter(p[0] for p, _, _ in out.values()).items()))
    print("fixed", sum(t == k for k, (_, _, t) in out.items()))
    return [tuple(map(pack, (*k, p, r))) for k, (p, r, t) in out.items() if k <= t]


if __name__ == '__main__':
    expect = direct()
    print("representatives", len(expect))
    if len(sys.argv) > 1:
        seen = {}
        total = Counter()
        for file in sys.argv[1:]:
            with open(file, encoding="ascii") as src:
                for line in src:
                    if not line.startswith("case "):
                        continue
                    _, j, g, h, p, r, n, ok, visits, *_ = line.split()
                    assert int(j) not in seen
                    seen[int(j)] = g, h, p, r
                    assert int(visits) > 0
                    assert int(ok) == 0
                    total["pairs"] += int(n)
                    total["nodes"] += int(visits)
        assert sorted(seen) == list(range(len(expect)))
        assert sorted(seen.values()) == sorted(expect)
        print("checked", dict(total))
