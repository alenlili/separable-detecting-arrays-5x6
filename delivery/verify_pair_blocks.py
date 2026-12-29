"""Independent final overlap and binary-face checks, with plain Python."""
import sys
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path


def read(code):
    assert len(code) == 720 and set(code) <= set("012345")
    rows = {tuple(map(int, code[j:j + 4])) for j in range(0, 720, 4)}
    assert len(rows) == 180
    for i, j in combinations(range(4), 2):
        assert sorted(Counter((r[i], r[j]) for r in rows).values()) == [5] * 36
    return rows


def holes(rows):
    all3 = set(product(range(6), repeat=3))
    for j in range(4):
        unused = all3 - {x[:j] + x[j + 1:] for x in rows}
        assert len(unused) == 36
        for x in unused:
            yield x[:j] + (6,) + x[j:]


def block(x):
    return tuple(a // 3 for a in x)


def squares(rows):
    for x in holes(rows):
        assert sum(block(x)) % 2 == 1  # the star contributes 2
    count, central = 0, 0
    for s in product(range(2), repeat=4):
        pts = [x for x in rows if block(x) == s]
        for a in product((1, -1), repeat=3):
            weight = (1,) + a
            if len({sum(u * v for u, v in zip(weight, x)) % 3 for x in pts}) <= 1:
                count += 1
                central += sum(s) in (2, 3)
                break
    return count, central


def check_binary(path):
    dist = Counter(squares(read(line.split()[-1]))
                   for line in Path(path).read_text(encoding="ascii").splitlines())
    print("affine blocks", dict(sorted(dist.items())))
    assert dist == {(1, 0): 112, (2, 0): 17, (3, 0): 2, (4, 0): 142, (5, 0): 512, (6, 0): 64}


def check_log(path):
    lines = Path(path).read_text(encoding="ascii").splitlines()
    assert lines[-1].startswith("processed 9712 ")
    assert "tested 12 valid 0" in lines[-1]
    count = 0
    for i, l in enumerate(lines):
        if not l.startswith("sliceA "):
            continue
        a = read(l.split()[1])
        b = read(lines[i + 2].split()[1])
        assert lines[i + 2].startswith("sliceB ")
        assert not {r for r in a & b if r[0] < 3}
        for s in product(range(2), repeat=3):
            if sum(s) % 2:
                continue
            sub = [r for u in (a, b) for r in u if block(r) == (0,) + s]
            assert len(sub) == 27
            for j in range(4):
                assert len({r[:j] + r[j + 1:] for r in sub}) == 27
        a |= set(holes(a))
        b |= set(holes(b))
        assert len(a) == len(b) == 324
        hits = []
        for p in permutations(range(3, 6)):
            perm = (0, 1, 2) + p + (6,)
            hits.append(len(a & {(perm[t], y, z, w) for t, y, z, w in b}))
        assert hits == list(map(int, lines[i + 1].split()[1:]))
        print("intersections", hits, "stars on first axis", sum(x[0] == 6 for x in a & b))
        assert min(hits) > 0
        count += 1
    assert count == 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check_binary(sys.argv[1])
    check_log(sys.argv[2])
    print("OK binary faces and overlaps")
