from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import sys

V = tuple(range(6))
C = tuple(range(4))
pairs = tuple(combinations(C,2))
P = tuple(permutations(V))
G = sorted(P, key=lambda p: not all(p[i]%3==p[i+3]%3 for i in range(3)))

def unpack(s):
    assert len(s)==720 and set(s)<=set("012345")
    data = [tuple(map(int, s[i:i+4])) for i in range(0,720,4)]
    return data

def derive(rows):
    expanded = set(rows)
    assert len(expanded)==180
    for j in C:
        missing = {tuple(r[:j]+r[j+1:]) for r in rows}
        assert len(missing)==180
        for a in V:
            for b in V:
                for c in V:
                    t=(a,b,c)
                    if t not in missing:
                        expanded.add(t[:j]+(6,)+t[j:])
    assert len(expanded)==324
    graphs = []
    for i,j in pairs:
        u,v = (x for x in C if x!=i and x!=j)
        xy = {(a,b):[set(),set()] for a in V for b in V}
        for r in rows:
            x,y=xy[r[u],r[v]]
            x.add(r[i])
            y.add(r[j])
        g=set()
        for x,y in xy.values():
            assert len(x)==len(y)==5
            g.add(((set(V)-x).pop(), (set(V)-y).pop()))
        graphs.append(frozenset(g))
    return expanded,graphs

def measure(edges):
    color = list(range(12))
    for a,b in edges:
        x,y = color[a],color[b+6]
        color=[x if j==y else j for j in color]
    return len(set(color))

def read(file):
    return [line.split() for line in file.read_text(encoding='ascii').splitlines()]


def prepare(folder, dst):
    words = []
    spectra = Counter()
    holes = set()
    for name, lo, hi, expected in (("k4cv",30,36,136),("k4lt",24,29,24)):
        lines=read(folder/(name+".dat"))
        assert len(lines)==expected
        for sig,s in lines:
            ex, graphs=derive(unpack(s))
            observed = tuple(sorted(map(measure,graphs)))
            assert "".join(map(str,observed)) == sig
            assert min(observed)>=4 and lo<=sum(observed)<=hi
            spectra[sig]+=1
            holes.add(frozenset(t for t in ex if 6 in t))
            words.append(s)
    assert len(words)==160 and len(holes)==10
    print("slices",len(words),"boundaries",len(holes),"profiles",sorted(spectra.items()))
    with (dst/"k4U.dat").open("w",encoding="ascii") as f:
        for i,s in enumerate(words):
            print(i,0,0,0,s,file=f)

def audit(folder, dst):
    reps = {}
    for idx,_,_,_,s in read(folder/"k4rep.dat"):
        i = int(idx)
        assert i==len(reps)
        reps[i] = unpack(s)
        assert min(map(measure,derive(reps[i])[1]))>=4
    assert len(reps)==16
    counts=Counter()
    accepted=[]
    pairfiles=read(folder/"k4pairs.dat")
    assert len(pairfiles)==881
    for line in pairfiles:
        i,j,*q = map(int,line)
        assert i<=j and len(q)==8 and sorted(q[:4])==list(C)
        assert all(0<=x<720 for x in q[4:])
        a,ga=derive(reps[i])
        b,gb=derive([tuple(G[q[4+k]][r[q[k]]] for k in C) for r in reps[j]])
        assert not (a & b)
        profile = tuple(sorted(measure(x|y) for x,y in zip(ga,gb)))
        if min(profile)>=4:
            counts[i,j]+=1
            accepted.append(line)
    assert counts=={(4,10):1,(4,11):1,(8,10):6,(8,11):6,(9,10):4,(9,11):4}
    print("pairs",len(pairfiles),"kept",len(accepted),sorted(counts.items()))
    with (dst/"k4links.dat").open("w", encoding="ascii") as f:
        for line in accepted:
            print(*line, file=f)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    op=sys.argv[1]
    folder=Path(sys.argv[2])
    dst=Path(sys.argv[3]) if len(sys.argv)>3 else folder
    {"prepare":prepare,"audit":audit}[op](folder,dst)
