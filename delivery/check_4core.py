from itertools import combinations,permutations,product
from pathlib import Path
from collections import Counter
import sys

def syn(v):
    a,x,y,z = v
    return a^(x>>1)^(y&2)^(3*(z>>1))^(4*((x^y^z)&1))

def lift(line):
    s=line.split()[-1]
    assert len(s)==720 and set(s)<=set("012345")
    R={tuple(map(int,s[j:j+4])) for j in range(0,720,4)}
    assert len(R)==180
    assert {v for v in R if max(v)<4} == {v for v in product(range(4),repeat=4) if not syn(v)}
    ans=set(R)
    for i,j in combinations(range(4),2):
        d=Counter((v[i],v[j]) for v in R)
        assert len(d)==36 and set(d.values())=={5}
    for i in range(4):
        f={v[:i]+v[i+1:] for v in R}
        assert len(f)==180
        ans.update(u[:i]+(6,)+u[i:] for u in product(range(6),repeat=3) if u not in f)
    assert len(ans)==324
    assert all(len({v[:i]+v[i+1:] for v in ans})==324 for i in range(4))
    return ans

def group():
    sym=tuple(range(3))
    for p in permutations(sym):
        M=[]
        for a in range(4):
            high=(a&1,a>>1,0)
            x,y,z=[high[i] for i in p]
            M.append((x^z)+2*(y^z))
        for x,y,z in product(range(4),repeat=3):
            if (x^y^z)&1:continue
            a=(x>>1)^(y&2)^(3*(z>>1))
            maps=[[e^a for e in M]]+[[e^u for e in range(4)] for u in (x,y,z)]
            for b in range(16):
                m=[j+[4+(b>>i&1),5-(b>>i&1),6] for i,j in enumerate(maps)]
                yield (0,)+tuple(v+1 for v in p),m


def image(A,p,g):
    return {tuple(g[i][w[p[i]]] for i in range(4)) for w in A}

def cycles(p):
    unseen=set(range(7))
    sizes=[]
    while unseen:
        i=next(iter(unseen))
        size=0
        while i in unseen:
            unseen.remove(i)
            i=p[i]
            size+=1
        sizes.append(size)
    return tuple(sorted(sizes))

def invariant(A):
    result=[]
    for i,j in combinations(range(4),2):
        a,b=sorted({0,1,2,3}-{i,j})
        h={}
        for w in A:
            if max(w[a],w[b])<6:
                p=h.setdefault((w[a],w[b]),[None]*7)
                p[w[i]]=w[j]
        assert len(h)==36
        u=Counter()
        for v,p in h.items():
            assert sorted(p)==list(range(7))
            ip=list(map(p.index,range(7)))
            counts=Counter()
            for w,q in h.items():
                if v==w:continue
                r=cycles([ip[z] for z in q])
                counts[(sum(v[k]==w[k] for k in range(2)),r)]+=1
            u[tuple(sorted(counts.items()))]+=1
        result.append(tuple(sorted(u.items())))
    return tuple(sorted(result))

def main():
    a=[lift(line) for line in Path(sys.argv[1]).read_text('ascii').splitlines()]
    assert len(a)==18
    eq=any(image(a[0],p,m)==a[1] for p,m in group())
    assert eq
    shapes=[invariant(A) for A in a]
    assert shapes[0]==shapes[1] and len(set(shapes))==17
    print('verified 18 slices, 17 classes')
    p=sorted(permutations(range(6)),key=lambda z:any(z[i]%3!=z[3+i]%3 for i in range(3)))
    pairs=Path(sys.argv[2]).read_text('ascii').splitlines()
    assert len(pairs)==1
    x,y,*h=map(int,pairs[0].split())
    assert x==y==0 and len(h)==8
    g=[p[z]+(6,) for z in h[4:]]
    b=image(a[0],h[:4],g)
    assert a[0].isdisjoint(b)
    assert image(b,h[:4],g)==a[0]
    print('verified the disjoint pair, and the involution')

if __name__=="__main__":
    if not __debug__:raise RuntimeError('enable assertions')
    main()
