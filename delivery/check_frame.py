"""Exact small checks, export of the affine rank-4 model, candidate decoder."""
from collections import defaultdict, Counter
from itertools import combinations, product
from pathlib import Path
from argparse import ArgumentParser
import csv
import json
from halves import Domain, bits, read_hole, text, without
from check_halves import read_rows, colour


def dot(x,y):
    return (x & y).bit_count() % 2


def swap(x):
    return ((x & 5) << 1) | ((x & 10) >> 1)


def sym(x,y):
    return dot(swap(x),y)


def bases():
    odd = [i for i in range(64) if dot(i,i)]
    def rec(curr, pool):
        if len(curr)==6:
            yield frozenset(curr)
        for i,x in enumerate(pool):
            if len(curr)+len(pool)-i < 6:
                break
            yield from rec(curr+[x],[y for y in pool[i+1:] if not dot(x,y)])
    def flip(s):
        return frozenset(x^63 for x in s)
    out = set(rec([],odd))
    assert len(out)==32
    for s in out:
        assert flip(s) in out and not (s & flip(s))
        nb = [r for r in out if s!=r and s & r]
        assert {s & r for r in nb}=={frozenset(t) for t in combinations(s,2)}
        assert len(nb)==15
        for r in out-{s,flip(s)}:
            assert sorted([len(s&r),len(s&flip(r))])==[0,2]
        for r,t in combinations(nb,2):
            assert bool(r & t)==bool(s & r & t)
    print("orthonormal bases",len(out),"neighbours",len(nb))


def lines(points):
    h = defaultdict(list)
    for i,p in enumerate(points):
        for j in range(len(p)):
            h[j,without(p,j)].append(i)
    return h


def linear_model():
    p = [v for v in product(range(7),repeat=4) if v.count(6)<=1]
    h = lines(p)
    t = 1
    free = [i for i,v in enumerate(p) if 5 not in v]
    a = {i:1 << (1+j) for j,i in enumerate(free)}
    for i in sorted((j for j in range(len(p)) if j not in a),
                    key=lambda j:p[j].count(5)):
        d = p[i].index(5)
        y = t
        for q in h[d,without(p[i],d)]:
            if q!=i:
                y ^= a[q]
        a[i] = y
    count = 0
    for L in h.values():
        y = 0
        for v in L:
            y ^= a[v]
        assert y == t
        count += len(L)*(len(L)-1)//2
    assert len(free)==1125 and count==24624
    print("unpunctured",len(p),Counter(map(len,h.values())),len(free)+1,count)


def xor(v):
    x = 0
    for y in v:
        x ^= y
    return x


class Frame:
    """Represent all alternating forms of rank 4 in the anchored coordinates."""
    def __init__(self, b):
        self.domain = b
        a = [z for z,t in b.parity]    # linear parts, a basis of the homogeneous kernel
        assert all(x.bit_count()%2 == 1 for x in a)
        assert all(not xor(a[i] for i in L) for L in b.lines)
        for L in b.lines:
            span = {0}
            for i in L[:5]:
                span |= {x ^ a[i] for x in span}
            assert len(span) == 32 and a[L[5]] in span
        self.k = len(b.free)-1
        self.ref = b.lines[0]
        r = xor(a[i] for i in self.ref[:3])
        # Even weight subspace. Deleting bit zero is an isomorphism.
        v = [(x^r) >> 1 for x in a]
        lead = [v[self.ref[j]] for j in [0,1,3,4]]
        piv = {}
        def elim(x,c):
            for j,(h,z) in piv.items():
                if x>>j&1:
                    x ^= h
                    c ^= z
            return x,c
        for i,x in enumerate(lead):
            y,c = elim(x,1<<i)
            assert y
            piv[y.bit_length()-1] = y,c
        self.tail = [j for j in range(self.k) if j not in piv]
        def coord(x):
            y,c = elim(x,0)
            z = c | sum(((y>>j)&1) << (j1+4) for j1,j in enumerate(self.tail))
            assert (xor(lead[j] for j in bits(z & 15)) ^
                    xor(1 << self.tail[j] for j in bits(z >> 4))) == x
            return z
        self.coords = [coord(x) for x in v]
        assert [self.coords[i] for i in self.ref] == [1,2,3,4,8,12]
        assert all(not xor(self.coords[i] for i in L) for L in b.lines)
        nbr = [[] for i in range(b.n)]
        edges = set()
        for L in b.lines:
            for i,j in combinations(L,2):
                nbr[i].append(j)
                nbr[j].append(i)
                assert (i,j) not in edges and i<j
                edges.add((i,j))
        self.root = self.ref[0]
        seen = {self.root}
        queue = [self.root]
        self.tree = []
        for i in queue:
            for j in nbr[i]:
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
                    self.tree.append((i,j))
                    edges.remove(tuple(sorted((i,j))))
        assert len(seen)==b.n
        self.chords = sorted(edges)
        if b.d == 4:
            assert self.k==908 and len(self.chords)==17497
        print("anchored",self.k,"tree",len(self.tree),"chords",len(self.chords),
              "binary entries",4*len(self.tail))

    def export(self,path):
        with open(path,'w',encoding='ascii') as o:
            json.dump(dict(dim=self.k, root=self.root, reference=self.ref, points=self.domain.points,
                           coordinates_hex=[format(x,'x') for x in self.coords],
                           tree=self.tree, chords=self.chords),o,separators=(',',':'))
            o.write('\n')

    def encode(self, z):
        ref = [z[i] for i in self.ref]
        assert sorted(ref)==list(range(6))
        names = dict(zip(ref,[1,2,3,4,8,12]))
        value = [names[t] for t in z]
        # The chosen r maps to zero. Each tail basis vector corresponds to the
        # sum of original basis vectors with indices 0 and j+1.
        original = [value[v] for v in self.domain.free]
        tail = [swap(original[0] ^ original[j+1]) for j in self.tail]
        return ''.join(str(x>>k&1) for k in range(4) for x in tail)

    def decode(self, s):
        n = len(self.tail)
        if len(s)!=4*n or set(s)-set("01"):
            raise ValueError("expected %d binary digits for X" % (4*n))
        # P is its own inverse. Each tail column has image P times that column.
        row = [sum(int(v)<<j for j,v in enumerate(s[k*n:k*n+n])) for k in range(4)]
        vec = [(x&15) ^ swap(sum(dot(x>>4,row[i])<<i for i in range(4)))
               for x in self.coords]
        f = [None]*len(vec)
        f[self.root] = 0
        for i,j in self.tree:
            f[j] = f[i] ^ 1 ^ sym(vec[i],vec[j])
        for i,j in self.chords:
            if sym(vec[i],vec[j]) != 1 ^ f[i] ^ f[j]:
                raise ValueError("inconsistent fundamental cycle for %d %d" % (i,j))
        gram = [sum((1 ^ f[i] ^ f[j] ^ sym(vec[i],vec[j])) << k
                    for k,i in enumerate(self.ref)) for j in range(len(vec))]
        # The rigidity theorem predicts actual unit vectors.
        assert all(v.bit_count()==1 for v in gram)
        colours = [v.bit_length()-1 for v in gram]
        return self.domain.decode(colours)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('slice',nargs='?')
    parser.add_argument('--hole',type=Path,default=Path(__file__).with_name("cycle.hole"))
    parser.add_argument('--export')
    parser.add_argument('--assignment',help='3616 digits of X in row-major order')
    parser.add_argument('--out')
    q = parser.parse_args()
    bases()
    linear_model()
    f = Frame(Domain(read_hole(text(q.hole))))
    if q.export:
        f.export(q.export)
    if q.assignment:
        data = f.decode(text(q.assignment))
        print("verified solution",len(data))
        if q.out:
            with open(q.out,'w',encoding='ascii',newline='') as stream:
                csv.writer(stream).writerows(data)
    if q.slice:
        src = read_rows(q.slice)
        for d in range(4):
            rows = [without(w,d)+(w[d],) for w in src]
            b,z = colour(3,rows)
            t = Frame(b)
            check = t.decode(t.encode(z))
            order = [z[j] for j in t.ref]
            assert {w[:-1]+(order[w[-1]],) for w in check}==set(rows)
        print("all four output coordinates restored")


if __name__ == '__main__':
    main()

