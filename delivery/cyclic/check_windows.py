"""Rebuild the remaining window cover directly from saved 180- or 100-row slices."""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import sys


def rotations(w):
    return {w[i:]+w[:i] for i in range(5)}


def partial(record, q):
    assert len(record)==4*q*q*(q-1)
    rows = {tuple(map(int,record[i:i+4])) for i in range(0,len(record),4)}
    assert len(rows) == q*q*(q-1)
    assert all(0<=v<q for t in rows for v in t)
    for i,j in combinations(range(4),2):
        c = Counter((x[i],x[j]) for x in rows)
        assert len(c)==q*q and set(c.values())=={q-1}
    aug = set(rows)
    for i in range(4):
        have = {x[:i]+x[i+1:] for x in rows}
        assert len(have)==len(rows)
        for x in set(product(range(q),repeat=3))-have:
            aug.add(x[:i]+(q,)+x[i:])
    assert len(aug)==q*q*(q+3)
    words = set().union(*(rotations((0,)+x) for x in aug))
    assert {x[1:] for x in words if x[0]==0} == aug
    covered = {w[:4] for w in words}
    assert len(covered)==len(words)
    a = {w[2:] for w in words if w[:2]==(0,0)}
    b = {(w[1],w[3],w[4]) for w in words if w[0]==w[2]==0}
    aligned = any({tuple(x[i] for i in p) for x in a}==b for p in permutations(range(3)))
    mirror = all(w[::-1] in words for w in words if w.count(0)>=2)
    return covered,aligned,mirror


def cover(left,orbits):
    by = {x:[] for x in left}
    for orb in orbits:
        if orb <= left:
            for x in orb:
                by[x].append(orb)

    def visit(todo):
        if not todo:
            return 1
        options = None
        for x in todo:
            cur = [s for s in by[x] if s <= todo]
            if not cur:
                return 0
            if options is None or len(cur)<len(options):
                options = cur
        return sum(visit(todo-s) for s in options)
    return visit(left)


def main(q,files):
    windows = {w for w in product(range(q+1),repeat=4) if w.count(q)<=1}
    orbits = {frozenset(w[:4] for w in rotations(x)) for x in product(range(1,q+1),repeat=5)
              if x.count(q)<=1}
    for f in files:
        lines = Path(f).read_text(encoding='ascii').splitlines()
        counts = Counter()
        for line in lines:
            used,aligned,mirror = partial(line,q)
            assert used<=windows
            left = windows-used
            assert not any(0 in x for x in left)
            counts['aligned']+=aligned
            counts['reflected']+=mirror
            counts['full']+=cover(left,orbits)
        print(f,len(lines),dict(counts))
        if q==6:
            assert not counts['full']
        if q==5:
            assert counts['full']>0

if __name__=='__main__':
    main(int(sys.argv[1]),sys.argv[2:])
