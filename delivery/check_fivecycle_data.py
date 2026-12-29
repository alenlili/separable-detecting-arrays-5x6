"""Check the printed five-cycle slices, their alignments and the avoiding cubes."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

from check_four_links import C, V, G, derive, read, unpack


def audit(path):
    reps = []
    patterns = Counter()
    for idx, _, _, _, s in read(path / "c5reps.dat"):
        rows = unpack(s)
        assert int(idx) == len(reps)
        derive(rows)
        points = set(rows)
        for row in points:
            assert tuple((x + 1) % 5 if x != 5 else 5 for x in row) in points
        tag = []
        for i, j in combinations(C, 2):
            diffs = [(r[j] - r[i]) % 5 for r in rows
                     if all(r[k] == 5 for k in C if k != i and k != j)]
            assert len(diffs) == 5 and len(set(diffs)) == 1
            if i == 0:
                assert not diffs[0]
            else:
                tag.append(str(diffs[0]))
        patterns["".join(tag)] += 1
        reps.append(rows)
    assert patterns == dict(zip(("000", "001", "012", "111", "112", "123"),
                                (8, 22, 25, 47, 34, 10)))
    print("slices", len(reps), sorted(patterns.items()))

    placed = []
    for t in read(path / "c5pairs.dat"):
        i, j, *g = map(int, t)
        assert 0 <= i <= j < len(reps)
        assert len(g) == 8 and sorted(g[:4]) == list(C)
        assert all(0 <= a < 720 for a in g[4:])
        left, _ = derive(reps[i])
        right, _ = derive([tuple(G[g[4+k]][r[g[k]]] for k in C)
                           for r in reps[j]])
        assert not left & right
        placed.append(left | right)
    assert len(placed) == 617
    print("pair representatives", len(placed))

    data = read(path / "c5holes.dat")
    assert len({tuple(line) for line in data}) == len(data)
    solutions = Counter()
    for idx, s in data:
        assert len(s) == 216 and set(s) <= set("012345")
        i = int(idx)
        assert 0 <= i < len(placed)
        cube = {a + (int(b),) for a, b in zip(product(V, repeat=3), s)}
        assert not placed[i] & cube
        for j in C:
            assert len({r[:j] + r[j+1:] for r in cube}) == 216
        solutions[i] += 1
    counts = read(path / "c5holes.log")
    assert len(counts) == len(placed)
    for i, log in enumerate(counts):
        assert int(log[0]) == i
        assert int(log[log.index("nodes") + 7]) == solutions[i]
    assert sum(solutions.values()) == 612
    print("pairs with a cube", len(solutions), "cubes", len(data),
          "maximum for a pair", max(solutions.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    audit(Path(sys.argv[1]))
