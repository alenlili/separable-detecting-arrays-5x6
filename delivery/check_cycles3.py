"""Check the 3-cycle inputs, raw hits, and retained pairs from their ordinary rows."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

X=range(6)
I=range(4)
triples=frozenset(product(X, repeat=3))

def act(x,d=1):
    return x-x%3+(x+d)%3

def shift(p):
    return tuple(map(act,p))

def collect():
    # Fill two representative rows by permutations, then expand those rows.
    vs=list(permutations(X))
    rows=[]
    for p in vs:
        r=tuple(tuple(act(p[act(j,-k)],k) for j in X) for k in range(3))
        if all(len(set(c))==3 for c in zip(*r)):
            rows.append((p,tuple(frozenset(c) for c in zip(*r))))
    candidates=[p+q for p,a in rows for q,b in rows
                if all(x.isdisjoint(y) for x,y in zip(a,b))]
    assert len(candidates)==len(set(candidates))==648
    return {v:i for i,v in enumerate(candidates)}

def parse(s):
    assert len(s)==720 and set(s)==set('012345')
    a=set(zip(*[iter(map(int,s))]*4))
    assert len(a)==180
    for i,j in combinations(I,2):
        m=Counter((x[i],x[j]) for x in a)
        assert len(m)==36 and set(m.values())=={5}
    b=[]
    for i in I:
        r=triples-{x[:i]+x[i+1:] for x in a}
        assert len(r)==36
        for j in range(3):
            assert len({x[:j]+x[j+1:] for x in r})==36
        b.append(r)
    return a,b

def sg(a,b):
    return all(shift(x) in a for x in a),all(shift(y) in h for h in b for y in h)

def mask(h):
    return tuple(z for x,y,z in sorted(h) if x%3==0)

def raw(path,n):
    result=[]
    for i,line in enumerate(path.read_text(encoding="ascii").splitlines()):
        data=line.split()
        assert len(data)==n and int(data[0])==i
        result.append((*map(int,data[1:-1]),data[-1]))
    return result

def basic(root,l):
    sets=raw(root/'dg_all.dat',3)
    ids={};stats=Counter()
    for k,s in sets:
        a,b=parse(s)
        equiv,g=sg(a,b)
        assert g
        v=tuple(l[mask(h)] for h in b)
        assert ids.setdefault(k,v)==v
        stats[equiv]+=1
    assert len(ids)==len(set(ids.values()))
    print('gap sets',len(ids),'ordinary',len(sets),'invariant',stats[True],'non-invariant',stats[False])
    return sets

def pairs(root,file,t,marked=False):
    rows=raw(root/(file+'.dat'),5)
    tab=[]
    for k,j,aut,s in rows:
        if t is not None:
            assert t[j]==(k,s) and aut>0
        a,b=parse(s)
        tab.append(a|{x[:i]+(6,)+x[i:] for i in I for x in b[i]})
    group=sorted(permutations(X), key=lambda p:any(p[i]%3!=p[i+3]%3 for i in range(3)))
    count=0
    seen=0
    for line in (root/(file+'.pairs')).open(encoding="ascii"):
        count+=1
        if count>100 and count%997:continue
        seen+=1
        i,j,*w=map(int,line.split())
        assert 0<=i<=j<len(rows) and len(w)==8 and sorted(w[:4])==list(I)
        p=w[:4];g=[group[z]+(6,) for z in w[4:]]
        if not marked:
            assert any(all(f[act(x)]==act(f[x],d) for f in g for x in X) for d in (1,2))
        v=frozenset(tuple(g[k][x[p[k]]] for k in I) for x in tab[j])
        assert len(v)==324 and tab[i].isdisjoint(v)
    print(file,'representatives',len(rows),'pairs',count,'sample verified',seen)

def three(root,l):
    table=raw(root/'fixed3.dat',5)
    stats=Counter()
    for kind,h,c,s in table:
        a,b=parse(s)
        assert l[mask(b[0])]==h and all(shift(x) in b[0] for x in b[0])
        m=[{x[1:] for x in a if x[0]==i} for i in X]
        assert all({shift(x) for x in u}==u for u in m[:3])
        if all({shift(x) for x in u}==u for u in m[3:]):
            assert kind==1
        elif all({shift(x) for x in m[i]}==m[act(i)] for i in range(3,6)):
            assert kind==2
        else:
            assert kind==0
            assert any({shift(x) for x in m[i]}!=m[act(i,-1)] for i in range(3,6))
        stats[h,kind]+=1
    print('fixed triples',len(table),sorted(stats.items()))

if __name__=='__main__':
    p=Path(sys.argv[1])
    l=collect()
    t=basic(p,l)
    if '--pairs' in sys.argv:pairs(p,'dgpair',t)
    if '--fixed' in sys.argv:three(p,l)
