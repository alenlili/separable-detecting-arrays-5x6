"""Check transported certificates and support lower bounds using ordinary points."""
from itertools import permutations, combinations
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("keep Python assertions enabled")

def boundary(s):
    ordinary=[set()for _ in range(6)]
    for j in range(0,len(s),4):
        i,x,y,z=map(int,s[j:j+4])
        ordinary[i].add((x,y,z))
    full=[]
    for w in ordinary:
        assert len(w)==30
        z=set(w)
        for k in range(3):
            used={a[:k]+a[k+1:]for a in w}
            assert len(used)==30
            for x in range(6):
                for y in range(6):
                    if (x,y) not in used:
                        q=x,y
                        z.add(q[:k]+(6,)+q[k:])
        assert len(z)==48
        full.append(frozenset(z))
    assert len(set().union(*full))==288
    return full

def autom(A):
    def proj(L,k):return {x[k]:x[0]for x in L if x[3-k]==6}
    yo,zo=[{v:k for k,v in proj(A,j).items()}for j in (1,2)]
    for p in permutations(range(3)):
        B={tuple(x[j]for j in p) for x in A}
        m,l=(proj(B,k)for k in[1,2])
        for a in permutations(range(6)):
            maps=(a+(6,),tuple(yo[a[m[j]]]for j in range(6))+(6,),tuple(zo[a[l[j]]]for j in range(6))+(6,))
            if all((maps[0][x],maps[1][y],maps[2][z])in A for x,y,z in B):
                yield p,maps

def cube(s):
    return [frozenset((i//6,i%6,int(t))for i,t in enumerate(s[36*j:36*j+36]))for j in range(6)]

def verify(rows,lines):
    u,v,_,_=rows[0]
    assert all(x[:2]==[u,v] for x in rows)
    R,C=boundary(v),boundary(u)
    assert R[0]==C[0]
    @lru_cache(None)
    def act(p,m,F):return frozenset(tuple(m[i][t[p[i]]]for i in range(3))for t in F)
    group=[]
    for p,m in autom(R[0]):
        for flip in range(2):
            try:
                a=tuple((C if flip else R).index(act(p,m,q))for q in R)
                b=tuple((R if flip else C).index(act(p,m,q))for q in C)
            except ValueError:continue
            group.append((flip,p,m,(a,b)))
    F=[(cube(y),cube(x))for _,_,x,y in rows]
    supports=defaultdict(int)
    for r,h in enumerate(F):
        for d in (0,1):
            for i in range(1,6):
                for a,b in combinations(range(1,6),2):
                    supports[d,i,h[d][i],a,h[1-d][a],b,h[1-d][b]]|=1<<r
                for a in range(1,6):supports[d,i,h[d][i],a,h[1-d][a]]|=1<<r
    def cover(k):
        d,i,h,a,x,*rest=k
        bits=0
        for flip,p,m,mapping in group:
            slots=[(mapping[1-d][a],act(p,m,x))]
            if rest:slots.append((mapping[1-d][rest[0]], act(p,m,rest[1])))
            dst=(d^flip,mapping[d][i],act(p,m,h))+sum(sorted(slots),())
            bits|=supports.get(dst,0)
        return bits
    target=(1<<len(F))-1
    for size in [7,5]:
        by=defaultdict(list)
        for k in supports:
            if len(k)==size:by[cover(k)].append(k)
        at=[[] for _ in F]
        for bits in by:
            for r in range(len(F)):
                if bits>>r&1:at[r].append(bits)
        @lru_cache(None)
        def optimum(mask):
            if mask==0:return 0
            return 1+min(optimum(mask&~x)for x in at[(mask&-mask).bit_length()-1])
        print("group",len(group),"records",len(F),"faces",(size-1)//2,"supports",len(by),
              "largest",max(x.bit_count()for x in by),"minimum",optimum(target))
    total=0
    for r,d,i,a,b in lines:
        h=F[r-1]
        key=(d,i,h[d][i],a,h[1-d][a])
        if b:key+=(b,h[1-d][b])
        mask=cover(key)
        print("key",r,d,i,a,b,"all",mask.bit_count(),"new",(mask&~total).bit_count())
        total|=mask
    if lines:assert total==target
    print("covered",total.bit_count())

if __name__=="__main__":
    rows=[s.split()for s in Path(sys.argv[1]).read_text().splitlines()]
    lines=[]
    if len(sys.argv)==3:
        lines=[tuple(map(int,s.split()))for s in Path(sys.argv[2]).read_text().splitlines()]
    groups=defaultdict(list)
    for j,row in enumerate(rows):groups[tuple(row[:2])].append(j)
    for r,d,i,a,b in lines:
        assert 1<=r<=len(rows) and d in (0,1) and 1<=i<=5 and 1<=a<=5 and 0<=b<=5 and a!=b
    for indices in groups.values():
        probes=[(indices.index(r-1)+1,d,i,a,b)for r,d,i,a,b in lines if r-1 in indices]
        if len(sys.argv)==3:assert probes
        verify([rows[j]for j in indices],probes)
