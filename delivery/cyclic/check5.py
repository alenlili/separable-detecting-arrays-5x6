"""Independent verifier and simultaneous-symbol/affine-column orbit counts."""
from collections import Counter
from itertools import permutations, combinations, product
from pathlib import Path
import sys

def load(file):
    data = [tuple(map(int, x.split(','))) for x in file.read_text(encoding='ascii').splitlines()]
    rows = set(data)
    assert len(data) == len(rows) == 500
    assert all(len(r) == 5 and all(0 <= x < 5 for x in r) and r[1:]+r[:1] in rows for r in rows)
    for idx in combinations(range(5), 3):
        counts = Counter(tuple(r[i] for i in idx) for r in rows)
        assert len(counts) == 125 and set(counts.values()) == {4}
    for j in range(5):
        assert len({r[:j]+r[j+1:] for r in rows}) == len(rows)
    return rows

def canonical(rows):
    head = None
    count = 0
    for c in (1,2,3,4):
        for s in permutations(range(5)):
            orbit = sorted(tuple(s[r[i*c % 5]] for i in range(5)) for r in rows)
            if head is None or orbit < head:
                head = orbit
                count = 1
            elif head == orbit:
                count += 1
    return tuple(head), count

def centers(rows):
    ext = {r[:4]:r[-1] for r in rows}
    return [ext.get((x,)*4, 5) for x in range(5)]

def main(prefix):
    report = Path(prefix+'.summary').read_text(encoding='ascii').splitlines()
    assert report == ['0 133 75789 12 1','1 22 327856 5 1','5 25 122176 66 4','total 6']
    root = Path(prefix)
    paths = {p.name for p in root.parent.iterdir()
             if p.name.startswith(root.name+'_') and p.suffix=='.csv'}
    assert paths == {root.name+f'_{n}.csv' for n in range(1,7)}, paths
    model = {x for x in product(range(5), repeat=5) if not sum(x)%5 and sum(i*v for i,v in enumerate(x))%5}
    target = canonical(model)[0]
    seen = {}
    total = 0
    for k in range(1, 7):
        rows = load(Path(f"{prefix}_{k}.csv"))
        key, num = canonical(rows)
        assert not 480 % num
        if key not in seen:
            seen[key] = len(seen)
            total += 480//num
        print(k, 'class', seen[key], 'centers', centers(rows), 'size', 480//num, 'standard', key == target)
    assert (len(seen),total)==(4,90)
    print('classes',len(seen),'labelled',total)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    main(sys.argv[1])
