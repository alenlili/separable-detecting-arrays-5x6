"""Small Latin-square orbit checks when three coordinates are cycled."""
from itertools import product

def count(twisted):
    q = range(6)
    remaining = set(product(q, repeat=3))
    universe = set(product(q, repeat=2))
    if not twisted:
        universe -= {(i,i) for i in q}
    by = {p: [] for p in universe}
    usable = total = 0
    while remaining:
        x = min(remaining)
        orb = []
        while x not in orb:
            orb.append(x)
            remaining.remove(x)
            a,b,c = x
            x = b,c,a//3*3+(a+1)%3 if twisted else a
        total += 1
        pairs = {w[:2] for w in orb}
        if len(pairs)==len(orb) and pairs <= universe:
            usable += 1
            for p in pairs:
                by[p].append(pairs)
    def visit(left):
        if not left:
            return 1
        return sum(visit(left-t) for t in by[min(left)] if t <= left)
    solutions = visit(universe)
    print('twist', twisted, 'orbits', total, 'usable',usable, 'solutions',solutions)
    assert (total,usable,solutions) == ((24,18,0) if twisted else (76,40,0))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    count(False)
    count(True)
