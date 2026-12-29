"""Export or test the shorter list of equations. Input order as in check_frame.py."""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
from collections import defaultdict
import json
from check_frame import Frame, swap, dot, sym, xor
from check_halves import read_rows, colour
from halves import Domain, read_hole, text, without, bits


def anchors(d):
    # (directions, fixed values in increasing index order)
    if d==4:
        return ([(0,1,(i,j)) for i,j in product(range(4),repeat=2)]
                + [(0,2,(0,j)) for j in range(4)] + [(0,3,(0,0))])
    assert d==3
    return [(0,1,(i,)) for i in range(4)] + [(0,2,(0,))]


def plane_of(p,i,j):
    return tuple(v for k,v in enumerate(p) if k!=i and k!=j)


def independent(rows):
    piv = {}
    for L in rows:
        x = sum(1<<v for v in L)
        t = 1
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = x,t
                yield L
                break
            h,b = piv[k]
            x ^= h
            t ^= b
        else:
            assert not t


class Sparse:
    def __init__(self, frame):
        self.frame = frame
        b = frame.domain
        self.root = next(i for i,p in enumerate(b.points) if 6 not in p)
        ordinary = [i for i,p in enumerate(b.points) if 6 not in p]
        groups = anchors(b.d)
        # Check that a single shared basis propagates from the selected planes.
        faces = [{v for v,p in enumerate(b.points) if plane_of(p,i,j)==a}
                 for i,j,a in groups]
        assert all(len(F)==42 for F in faces)
        seen = set(faces[0])
        while True:
            n = len(seen)
            for F in faces:
                if len(F & seen)>=6 and any(set(L)<=F & seen for L in b.lines):
                    seen |= F
            if n==len(seen):
                break
        assert all(F<=seen for F in faces)
        self.short = []
        for i,j,a in groups:
            L = [v for v,p in enumerate(b.points) if p[j]==6 and plane_of(p,i,j)==a]
            assert tuple(L) in b.lines
            self.short.append(L)
        assert len(set(map(tuple,self.short)))==len(groups)
        self.long = [list(L) for L in b.lines if sum(6 in b.points[v] for v in L)==1]
        while True:
            n = len(seen)
            for L in self.long:
                if len(seen.intersection(L))>=3:
                    seen.update(L)
            if n==len(seen):
                break
        assert len(seen)==b.n
        self.stars = []
        edges = set()
        nbr = defaultdict(list)
        for L in self.long:
            v, = [v for v in L if 6 in b.points[v]]
            rest = [i for i in L if i!=v]
            self.stars.append((v,rest))
            for i,j in combinations(rest,2):
                assert (i,j) not in edges
                edges.add((i,j))
                nbr[i].append(j)
                nbr[j].append(i)
        assert sorted(v for v,r in self.stars)==[i for i,p in enumerate(b.points) if 6 in p]
        queue = [self.root]
        self.tree = []
        visited = {self.root}
        for i in queue:
            for j in nbr[i]:
                if j not in visited:
                    visited.add(j)
                    queue.append(j)
                    self.tree.append((i,j))
                    edges.remove(tuple(sorted((i,j))))
        assert sorted(visited)==ordinary
        self.chords = sorted(edges)
        planes = defaultdict(list)
        for v in ordinary:
            for i,j in combinations(range(b.d),2):
                planes[i,j,plane_of(b.points[v],i,j)].append(v)
        assert all(len(L)==30 for L in planes.values())
        self.parity = list(independent(planes.values()))
        self.extra = [tuple(e) for L in self.short for e in combinations(L[:5],2)]
        sizes = (len(self.tree),len(self.chords),len(self.parity),len(self.extra))
        assert sizes=={4:(1079,7561,171,210),3:(179,901,16,50)}[b.d]
        print('sparse tree, chords, plane sums, short pairs',sizes,'tests',sum(sizes[1:]))

    def export(self,path):
        f = self.frame
        with open(path,'w',encoding='ascii') as o:
            json.dump(dict(dim=f.k,root=self.root,reference=f.ref,points=f.domain.points,
                           coordinates_hex=[format(x,'x') for x in f.coords],
                           tree=self.tree,chords=self.chords,plane_parity=self.parity,
                           star_from_five=self.stars,extra_pairs=self.extra),
                      o,separators=(',',':'))
            o.write('\n')

    def accepts(self, s):
        n = len(self.frame.tail)
        if len(s)!=4*n or set(s)-set('01'):
            raise ValueError('invalid X')
        row = [sum(int(v)<<j for j,v in enumerate(s[k*n:k*n+n])) for k in range(4)]
        vec = [(x&15)^swap(sum(dot(x>>4,row[i])<<i for i in range(4)))
               for x in self.frame.coords]
        f = [None]*len(vec)
        f[self.root] = 0
        for i,j in self.tree:
            f[j] = f[i] ^ 1 ^ sym(vec[i],vec[j])
        for i,j in self.chords:
            if f[i]^f[j]^sym(vec[i],vec[j]) != 1:
                return False
        if any(xor(f[v] for v in L)!=1 for L in self.parity):
            return False
        for v,t in self.stars:
            f[v] = 1 ^ xor(f[i] for i in t)
        return all(f[i]^f[j]^sym(vec[i],vec[j])==1 for i,j in self.extra)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('slice',nargs='?')
    p.add_argument('--hole',type=Path,default=Path(__file__).with_name('cycle.hole'))
    p.add_argument('--export')
    p.add_argument('--assignment')
    args = p.parse_args()
    b = Domain(read_hole(text(args.hole)))
    t = Sparse(Frame(b))
    if args.export:
        t.export(args.export)
    if args.assignment:
        s = text(args.assignment)
        if t.accepts(s):
            print("accepted, full decoder verified",len(t.frame.decode(s)))
        else:
            print("rejected this X")
            raise SystemExit(1)
    if args.slice:
        src = read_rows(args.slice)
        for d in range(4):
            rows = [without(w,d)+(w[d],) for w in src]
            b,z = colour(3,rows)
            t = Sparse(Frame(b))
            good = t.frame.encode(z)
            assert t.accepts(good) and len(t.frame.decode(good))==180
            bad = str(1-int(good[0]))+good[1:]
            assert not t.accepts(bad)
            try:
                t.frame.decode(bad)
            except ValueError:
                pass
            else:
                raise AssertionError("inconsistent rejection")
        print('checked four positives and four bit flips')


if __name__=='__main__':
    main()

