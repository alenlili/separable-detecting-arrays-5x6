"""Check a subset known to have colours in one fixed triple. Pure Python."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from itertools import combinations,permutations
from pathlib import Path
from halves import Domain, bits, read_hole, text, without, binary, wedge

BASE = Path(__file__).resolve().parent


def lines(points):
    g = defaultdict(list)
    for i,v in enumerate(points):
        for j in range(len(v)):
            g[j,without(v,j)].append(i)
    return tuple(tuple(t) for t in g.values() if len(t)>1)


def tests(points):
    g = lines(points)
    assert all(len(t)<=3 for t in g)
    # A vector colour is nonzero. Any three on a line must sum to zero.
    a,free = binary(len(points),((sum(1<<j for j in t),0) for t in g if len(t)==3))
    x = [v for v,c in a]
    k = len(free)
    pairs = [(i,j) for t in g for i,j in combinations(t,2)]
    d = k*(k-1)//2
    equations = binary(d,((wedge(x[i],x[j]),1) for i,j in pairs))
    return len(pairs),k,d,None if equations is None else d-len(equations[1])


def colour3(points):
    n = len(points)
    neighbours = [0]*n
    for t in lines(points):
        if len(t)>3:
            return None
        m = sum(1<<i for i in t)
        for i in t:
            neighbours[i] |= m ^ (1<<i)
    allbits = (1<<n)-1
    def search(a,b,c):
        # The three masks encode available colours of all unassigned vertices.
        if not (a|b|c):
            return (0,0,0)
        forced = (a&~(b|c), b&~(a|c), c&~(a|b))
        w = forced[0]|forced[1]|forced[2]
        if w:
            i = (w & -w).bit_length()-1
        else:
            m = (a|b|c)&~(a&b&c)
            if not m:
                m = a|b|c
            i = max(bits(m),key=lambda j:(neighbours[j] & (a|b|c)).bit_count())
        h = 1<<i
        domains = (a,b,c)
        for u,mask in enumerate(domains):
            if not (mask & h) or mask in domains[:u]:
                continue
            if forced[u] & neighbours[i]:
                continue
            rest = [d & ~h for d in domains]
            rest[u] &= ~neighbours[i]
            z = search(*rest)
            if z is not None:
                return tuple(x|h if j==u else x for j,x in enumerate(z))
        return None
    z = search(allbits,allbits,allbits)
    if z is not None:
        assert z[0]|z[1]|z[2]==allbits and sum(x.bit_count() for x in z)==n
        assert all(not(neighbours[j]&s) for s in z for j in bits(s))
    return z


def cases(b,p,h):
    src = (BASE/"critical_sets.dat").read_text("ascii").splitlines()
    assert len(src)==2
    for num,s in enumerate(src):
        P = [(0,)+tuple(map(int,s[i:i+3])) for i in range(0,len(s),3)]
        assert len(P)==len(set(P))==[51,69][num]
        assert all([p,h][num][b.index[v]]==str(1-num) for v in P)
        assert colour3(P) is None
        assert all(colour3(P[:j]+P[j+1:]) is not None for j in range(len(P)))
        print("critical",len(P),"edges, kernel, alternating dimension, rank",tests(P))


def batch(b,h):
    stats = Counter()
    for i in range(4):
        for x in range(6):
            for j in range(4):
                if i==j:
                    continue
                for c in '01':
                    layers = [[] for k in range(6)]
                    for w,v in zip(b.points,h):
                        if w[i]==x and w[j]<6 and v==c:
                            layers[w[j]].append(w)
                    for n in (3,4):
                        for spec in combinations(range(6),n):
                            pts = [p for k in spec for p in layers[k]]
                            stats[n,colour3(pts) is not None] += 1
    assert stats==Counter({(3,True):2880,(4,True):2105,(4,False):55})
    print("all specified parallel sets",sorted(stats.items()))


def parts(n,lo=2):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for rest in parts(n-i,i):
            yield (i,)+rest


def matchings(a):
    def rec(i,mask,h):
        if i==len(a):
            yield h
            return
        s = a[i] & ~mask
        while s:
            x = s & -s
            s -= x
            yield from rec(i+1,mask|x,h+[x])
    return rec(0,0,[])


def number(a):
    c = 0
    for h in matchings(a):
        two = [x^y for x,y in zip(a,h)]
        parts = 0
        m = (1<<len(a))-1
        while m:
            v = m & -m
            for _ in range(len(a)):
                old = v
                for e in two:
                    if e & v:
                        v |= e
                if old==v:
                    break
            m ^= v
            parts += 1
        c += 1<<parts
    assert not c%6
    return c//6


def census(n):
    counts = Counter()
    for t in parts(n):
        p = []
        for sz in t:
            m = len(p)
            p.extend(range(m+1,m+sz))
            p.append(m)
        for q in permutations(range(n)):
            if any(q[i]==i or q[i]==p[i] for i in range(n)):
                continue
            a = [1<<i|1<<p[i]|1<<q[i] for i in range(n)]
            counts[number(a)] += 1
    print("side",n,"normalised choices",sum(counts.values()),"histogram",sorted(counts.items()))
    assert max(counts)=={6:24,7:48}[n]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--batch',action='store_true')
    ap.add_argument('--census',action='store_true')
    ap.add_argument('--set',type=Path,help="one four-digit vertex per line, star=6")
    args = ap.parse_args()
    if args.set is not None:
        s = args.set.read_text("ascii").split()
        if not s or len(set(s))!=len(s) or any(len(x)!=4 or x.count('6')>1 or
                                                set(x)-set('0123456') for x in s):
            raise ValueError("bad four-digit vertices")
        v = [tuple(map(int,x)) for x in s]
        z = colour3(v)
        if z is None:
            print("REJECT this set of vertices in a common triple of colours")
        else:
            print("local colouring",''.join(str(next(j for j,c in enumerate(z) if c>>i&1))
                                            for i in range(len(v))))
        return
    b = Domain(read_hole(text(BASE/'cycle.hole')))
    h = text(BASE/'open.mask')
    p = (BASE/'boxes.dat').read_text('ascii').splitlines()[0]
    cases(b,p,h)
    if args.census:
        census(6)
        census(7)
    if args.batch:
        batch(b,h)


if __name__=="__main__":
    main()

