"""Checks requiring only Python. Tests use all splits of one actual four-column slice."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import argparse
from halves import Domain, close, kernel, solve, without, lift, wedge, binary

# One 180-row slice. Select by path so no generated data are required.
def read_rows(path):
    token = Path(path).read_text(encoding="ascii").splitlines()[0].split()[-1]
    assert len(token)==720
    return [tuple(map(int,token[i:i+4])) for i in range(0,720,4)]


def colour(d, rows):
    u = {p[:-1]:p[-1] for p in rows}
    assert len(u)==180
    hole = {p for p in product(range(6),repeat=3) if p not in u}
    b = Domain(hole,d)
    for p in b.points:
        if 6 in p:
            i = p.index(6)
            v = set(range(6)) - {w for q,w in u.items()
                                 if 6 not in q and without(q,i)==without(p,i)}
            assert len(v)==1
            u[p] = v.pop()
    z = [u[p] for p in b.points]
    assert set(b.decode(z))==set(rows)
    return b,z


def cyclic():
    h = {p for p in product(range(6),repeat=4) if
         sum(x//3 for x in p)%2 == 0 and sum(p)%3 == 0}
    b = Domain(h)
    f = []
    for p in b.points:
        k = sum(x//3 for x in p if x<6)
        t = sum(p)%3
        a = (-1)**k if 6 in p else (-1, 1 if t else -1,
                                    1 if t==1 else -1, -1 if t else 1, 1)[k]
        f.append((a+1)//2)
    assert b.balanced(f) and b.expand(b.encode(f))==f
    return b,f


def dims(b,f):
    return tuple(kernel(b,{i for i,u in enumerate(f) if u==c})[1] for c in (0,1))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("slice")
    q = p.parse_args()
    rows = read_rows(q.slice)
    h = Counter()
    for i in range(4):
        b,z = colour(3,[without(r,i)+(r[i],) for r in rows])
        for three in combinations(range(1,6),3):
            f = [int(v in three) for v in z]
            assert b.balanced(f)
            assert b.expand(b.encode(f))==f
            assert solve(b,f) is not None
            h[dims(b,f)] += 1
            for partial in (f,[v if i%5 else -1 for i,v in enumerate(f)]):
                v,why,_ = close(b,partial)
                assert not why and all(a in (-1,w) for a,w in zip(v,f))
    print("positive splits",sum(h.values()),"dimensions",sorted(h.items()))
    b,f = cyclic()
    print("cyclic",b.n,b.m,len(b.free),dims(b,f),close(b,f)[1:])
    for mask in ([v if 6 in p else -1 for v,p in zip(f,b.points)],
                 [v if 6 not in p else -1 for v,p in zip(f,b.points)]):
        v,why,dim = close(b,mask)
        print("partial",b.n-mask.count(-1),b.n-v.count(-1),why,dim)

if __name__ == "__main__":
    main()

