"""Normalize four-column slices containing three or more cyclic planes."""
import sys
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter,defaultdict
from functools import lru_cache
I=range(4)
V=range(1,7)
def read(s):
    assert len(s)==720 and set(s)<=set("012345")
    return frozenset(tuple(int(t)+1 for t in s[4*i:4*i+4])for i in range(180))
def with_star(r):
    r=set(r);assert len(r)==180
    for k in (2,3):
        for pos in combinations(I,k):
            cnt=Counter(tuple(u[j]for j in pos)for u in r)
            assert len(cnt)==(36 if k==2 else 180) and set(cnt.values())==({5} if k==2 else {1})
    for i in I:
        v={tuple(y for j,y in enumerate(t)if j!=i) for t in r}
        z=[t[:i]+(0,)+t[i:]for t in product(V,repeat=3)if t not in v]
        assert len(z)==36
        r.update(z)
    assert len(r)==324
    return r
@lru_cache(None)
def norm(t):
    assert len(t)==48
    L={(x,y):z for x,y,z in t}
    assert len(L)==48
    for f in permutations(range(2,7)):
        c=(0,1)+f
        a=(0,)+tuple(7-c[L[x,0]]for x in V)
        b=(0,)+tuple(7-c[L[0,x]]for x in V)
        assert sorted(a)==sorted(b)==list(range(7))
        if all((a[x]+b[y]+c[z])%7==0 for x,y,z in t):return a,b,c
def counts(r):
    w=with_star(r)
    return tuple(tuple(v for v in V if norm(frozenset(t[:i]+t[i+1:]for t in w if t[i]==v)))for i in I)
def canon(r):
    w=with_star(r);p=counts(r);ans=[]
    for q in permutations(I):
        i=q[0]
        if len(p[i])!=max(map(len,p)):continue
        u=[tuple(t[j] for j in q) for t in w]
        o=[t for t in u if 0 not in t]
        for x in p[i]:
            a,b,c=norm(frozenset(t[1:]for t in u if t[0]==x))
            for k in V:
                y=next(j for j in V if k*b[j]%7==1)
                d={z:7-k*c[l]%7 for z,j,h,l in u if z and not j and h==y}
                assert set(d.values())==set(V) and d[x]==1
                z=tuple(sorted((d[t]-1,k*a[m]%7-1,k*b[n]%7-1,k*c[l]%7-1)for t,m,n,l in o))
                ans.append(''.join(''.join(map(str,t))for t in z))
    u=min(ans)
    return u,ans.count(u)

def main(triples,fours,output):
    A=defaultdict(list)
    for l in Path(triples).read_text(encoding="ascii").splitlines():
        r=read(l.split()[-1]);a,t=canon(r)
        A[a].append((l.split()[0],t,tuple(map(len,counts(r)))))
    assert len(A)==4
    for i,v in enumerate(sorted(A)):
        assert len(A[v])==[6,6,4,6][i]
        assert all(sorted(x[2])==[0,0,0,3+(i==3)]for x in A[v])
        print(i, len(A[v]), sorted(A[v][0][2]), 'minimum multiplicity', A[v][0][1])
    Q=Path(fours).read_text(encoding="ascii").splitlines()
    assert len(Q)==2
    for l in Q:
        r=read(l.split()[-1])
        assert canon(r)[0]==sorted(A)[3]
    with open(output,'w',encoding="ascii")as f:
        for i,v in enumerate(sorted(A)):print(i,0,0,1,v,file=f)

if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=4:
        raise SystemExit('Use python check_plane_classes.py triples.dat fours.dat output.dat with assertions on')
    main(*sys.argv[1:])
