"""Enumerate legal completions of two colours and the hole on a punctured face."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path

R = range(7)
A = range(6)
Q = frozenset(product(A, repeat=2))
P = frozenset(product(R, repeat=2)) - {(6,6)}
D = frozenset(p for p in product(R, repeat=3) if p.count(6) <= 1)


def project(p, i):
    return p[:i] + p[i+1:]


def validate(s, hole=False):
    base = Q if hole else P
    assert len(s) == len(base) and s <= D
    assert all({project(p, i) for p in s} == base for i in range(3))


def read(s, width):
    assert len(s) % width == 0
    return {tuple(map(int, s[i:i+width])) for i in range(0, len(s), width)}


def layers(s):
    return tuple(frozenset((y,z) for x,y,z in s if x == i) for i in R)


def unroll(t):
    return frozenset((i,y,z) for i,s in enumerate(t) for y,z in s)


def pack(s):
    return tuple(sum(1 << (7*y+z) for y,z in t) for t in layers(s))


def unpack(m):
    return frozenset((i,y,z) for i,w in enumerate(m) for y,z in P if w >> (7*y+z) & 1)


def examples():
    lines = Path(__file__).with_name("faces.dat").read_text(encoding="ascii").splitlines()
    result = []
    for line in lines[:2]:
        word,u,v = line.split()
        assert len(word) == 216
        cube = {p + (int(x),) for p,x in zip(product(A, repeat=3), word)}
        assert all(len({project(p,i) for p in cube}) == 216 for i in range(4))
        h = {p[1:] for p in cube if p[0] == 0}
        result.append((cube,h,read(u,3),read(v,3)))
    # Complete the four-column positive control by inserting the missing triples.
    rows = read(lines[2],4)
    assert len(rows) == 180
    ext = set(rows)
    for j in range(4):
        left = set(product(A,repeat=3)) - {project(p,j) for p in rows}
        ext.update(t[:j]+(6,)+t[j:] for t in left)
    assert len(ext) == 324
    c = [{p[:3] for p in ext if p[-1]==i} for i in R]
    for i in R:
        validate(c[i], i==6)
    assert set().union(*c) == D and c[6] == result[0][1]
    result.append((result[0][0],c[6],c[0],c[1]))
    for cube,h,u,v in result:
        validate(h,True)
        validate(u)
        validate(v)
        assert len(h|u|v)==132
    return result,c


def matchings(s, n=7):
    def rec(i, cols, curr):
        if i == n:
            yield frozenset(curr)
            return
        for y in range(n):
            if y not in cols and (i,y) in s:
                yield from rec(i+1, cols|{y}, curr+[(i,y)])
    yield from rec(0,set(),[])


@lru_cache(maxsize=2048)
def choices(s):
    return tuple(matchings(s))


def last_three(used,h4,h5):
    """The last two ordinary matchings leave the unique * matching."""
    r = P - used
    for a in choices(r):
        if a & h4:
            continue
        for b in choices(r-a):
            if not b & h5:
                yield a,b,r-a-b


def split_plane(s):
    """All ordered (hole, U, V) triples on a specified ordinary plane."""
    for t in matchings(s & Q,6):
        for u in matchings(s-t):
            yield t,u,s-t-u


def four(masks):
    """Only the four excluded masks. No prior hole or named colour."""
    assert len(masks) == 4
    lists = [list(split_plane(s)) for s in masks]

    def rec(t, used):
        i = len(t)
        if i == 4:
            for h4 in matchings(Q-used[0],6):
                h5 = Q-used[0]-h4
                h = (h4,h5,frozenset())
                a = list(last_three(used[1],h4,h5))
                b = list(last_three(used[2],h4,h5))
                for u,v in product(a,b):
                    if all(not x&y for x,y in zip(u,v)):
                        yield tuple(map(unroll,zip(*(t+list(zip(h,u,v))))))
            return
        for w in lists[i]:
            if i == 0 and min(w[1]) > min(w[2]):
                continue
            if all(not x&y for x,y in zip(used,w)):
                yield from rec(t+[w], tuple(x|y for x,y in zip(used,w)))
    yield from rec([], (frozenset(),)*3)


def halves(points):
    """Enumerate both-colour splits up to one global exchange."""
    edges = {p:set() for p in points}
    for j in range(3):
        by = defaultdict(list)
        for p in points:
            by[project(p,j)].append(p)
        for q in by.values():
            if len(q)>2:
                return
            if len(q)==2:
                a,b = q
                edges[a].add(b)
                edges[b].add(a)
    seen = {}
    parts = []
    for p in sorted(points):
        if p in seen:
            continue
        seen[p]=0
        comp = [p]
        for x in comp:
            for y in edges[x]:
                if y not in seen:
                    seen[y] = seen[x]^1
                    comp.append(y)
                if seen[x] == seen[y]:
                    return
        parts.append(tuple(frozenset(x for x in comp if seen[x]==i) for i in (0,1)))
    for signs in product((0,1), repeat=len(parts)-1):
        u = frozenset().union(*(c[k] for c,k in zip(parts,(0,)+signs)))
        yield u,points-u


def one_colour(prefix,h):
    """Complete 21 specified occurrences when the Latin hole is fixed."""
    t = layers(prefix)
    r = P-t[0]-t[1]-t[2]
    for z in choices(r):
        if not z&h[3]:
            for v in last_three(P-(r-z),h[4],h[5]):
                yield unroll(t[:3]+(z,)+v)


def three(h,points,extra=None):
    """Only the hole and the union on planes 0,1,2. Optional one marked point per side."""
    assert len(points)==42 and all(p[0]<3 for p in points)
    q = layers(h)
    for u,v in halves(points):
        a,b = [list(one_colour(s,q)) for s in (u,v)]
        for x,y in product(a,b):
            if x&y:
                continue
            if extra:
                e,f = extra
                if not (e in x and f in y or e in y and f in x):
                    continue
            yield h,x,y


def group(triples):
    out = defaultdict(list)
    for h,u,v in triples:
        validate(h,True)
        validate(u)
        validate(v)
        assert len(h|u|v)==132
        m = pack(h|u|v)
        assert unpack(m)==h|u|v
        out[m].append((frozenset(h),frozenset(u),frozenset(v)))
    return dict(sorted(out.items()))


def batches(supports, d, step=64):
    keys = list(supports)
    assert len({m[:d] for m in keys})==1 and 1<=step<=64
    for i in range(0,len(keys),step):
        yield keys[i:i+step]


def write_batch(stream, keys, d):
    print(d,len(keys),file=stream)
    for m in keys:
        print(*m,file=stream)


def reference():
    ((H,h,u,v),(G,g,x,y),(_,_,a,b)),c = examples()
    def first(t):
        return {p for p in t if p[0]<3}
    assert len(list(halves(first(x|y))))==len(list(halves(first(u|v))))==1
    return [
        ("four",4,H,group(four(layers(h|u|v)[:4]))),
        ("positive",4,H,group(four(layers(h|a|b)[:4]))),
        ("marked",3,H,group(three(h,first(u|v),((3,2,1),(5,3,4))))),
        ("three",3,G,group(three(g,first(x|y)))),
    ]


if __name__=="__main__":
    import sys
    for name,d,cube,s in reference():
        h = {p[1:] for p in cube if p[0]==0}
        print(name,len(s),len({t for v in s.values() for t,u,w in v}),
              sum(len(v) for v in s.values()),sum(t==h for v in s.values() for t,u,w in v))
        if len(sys.argv)>1:
            path = Path(sys.argv[1])/(name+".in")
            with path.open("w",encoding="ascii") as file:
                for keys in batches(s,d):
                    write_batch(file,keys,d)

