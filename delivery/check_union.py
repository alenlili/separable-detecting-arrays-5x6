"""Independent ternary completion test on 576-point masks, plus a control."""
from collections import Counter
from itertools import product
from pathlib import Path
from time import perf_counter
from argparse import ArgumentParser
from split import Geometry, Factor

geo = Geometry(6, 4)


def mask_index(p):
    a, b, c, d = p
    z = (a+c+d) % 3 + 3*((b+c+2*d) % 3)
    return sum((x//3) << i for i, x in enumerate(p)), z


ordinary = [(i, *mask_index(p)) for i, p in enumerate(geo.points) if 6 not in p]
assert len(ordinary) == 1296


def support(m):
    y = [0]*len(geo.points)
    for i, b, z in ordinary:
        y[i] = (m[b] >> z) & 1
    assert sum(y) == 576
    star = set()
    for line in geo.lines:
        if len(line) == 7:
            # Each single-star point is on exactly one long line.
            j, = [i for i in line if 6 in geo.points[i]]
            assert j not in star
            star.add(j)
            y[j] = 3-sum(y[i] for i in line)
            assert y[j] in (0, 1)
    assert len(star) == 864
    assert all(sum(y[i] for i in l) == len(l)-4 for l in geo.lines)
    return y


def check_mask(y):
    f = Factor(y, geo.lines, False, True)
    coeff = f.first()
    if coeff is not None:
        v = f.decode(coeff)
        rows = dict(zip(f.points, v))
        for label in (0, 1, 2):
            ordinary_rows = [geo.points[i] for i in rows
                             if rows[i] == label and 6 not in geo.points[i]]
            assert len(ordinary_rows) == (180 if label else 216)
            for j in range(4):
                assert len({r[:j]+r[j+1:] for r in ordinary_rows}) == len(ordinary_rows)
        return True, f.dim, f.nodes
    return False, f.dim, f.nodes


def control(path):
    tab = dict(zip(product(range(6), repeat=3),
                   map(int, path.read_text(encoding="ascii").strip())))
    assert len(tab) == 216
    y = []
    reps = Path(__file__).with_name("tri_reps.dat").read_text(encoding="ascii")
    s = reps.splitlines()[0].split()[-1]
    a = {tuple(map(int, s[i:i+4])) for i in range(0, len(s), 4)}
    assert len(a) == 180
    p = list(range(6))
    from itertools import permutations
    order = sorted(permutations(p), key=lambda v: any(v[i]%3 != v[i+3]%3 for i in range(3)))
    # Representative pair 0 and its symbol relabeling.
    col = (2, 22, 43, 31)
    b = {tuple(order[col[i]][r[i]] for i in range(4)) for r in a}
    h = {w+(c,) for w, c in tab.items()}
    union = a | b | h
    assert len(union) == 576
    for p in geo.points:
        if 6 not in p:
            y.append(int(p in union))
        else:
            i = p.index(6)
            y.append(3-sum(p[:i]+(k,)+p[i+1:] in union for k in range(6)))
    assert set(y) == {0, 1}
    ok, d, nodes = check_mask(y)
    assert ok
    print("positive control accepted, dimension", d, "nodes", nodes)


def main():
    p = ArgumentParser()
    p.add_argument("file", type=Path)
    args = p.parse_args()
    start = perf_counter()
    control(Path(__file__).with_name("union_positive.dat"))
    stat = Counter()
    ranks = Counter()
    n = live = nodes = hits = 0
    for line in args.file.read_text(encoding="ascii").splitlines():
        if not line:
            continue
        t, *v = map(int, line.split())
        assert len(v) == 16 and all(0 <= x < 512 for x in v)
        ok, d, count = check_mask(support(v))
        n += 1
        stat[t] += 1
        ranks[d] += 1
        live += count > 0
        nodes += count
        if ok:
            print("has a ternary completion", line)
            hits += 1
        if n % 200 == 0:
            print(n, "masks, hits", hits, "seconds", round(perf_counter()-start, 2), flush=True)
    print("by plan", sorted(stat.items()))
    print("nullity", sorted(ranks.items()))
    print("masks", n, "without zero form", live, "nodes", nodes, "solvable", hits)
    assert n and not hits


if __name__ == "__main__":
    main()
