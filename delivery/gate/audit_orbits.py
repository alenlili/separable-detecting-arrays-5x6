from itertools import permutations,combinations,product
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
R=range(6)
def split(s):
    a=[set() for i in R]
    for k in range(0,len(s),4):
        i,x,y,z=map(int,s[k:k+4]);a[i].add((x,y,z))
    return tuple(map(frozenset,a))
def cube(s):
    return tuple(frozenset((x,y,int(s[i*36+x*6+y])) for x,y in product(R,repeat=2)) for i in R)
def missing(t,i):
    return [next(iter(set(R)-{v[i] for v in t if v[2]==z})) for z in R]
@lru_cache(None)
def act(p,m,t):
    return frozenset((m[0][v[p[0]]],m[1][v[p[1]]],m[2][v[p[2]]]) for v in t)
def group(B):
    C=B[0][0];assert C==B[1][0]
    target=[missing(C,i) for i in (0,1)]
    for p in permutations(range(3)):
        alt={tuple(t[j] for j in p) for t in C}
        inv=[list(map(missing(alt,i).index,R)) for i in (0,1)]
        for z in permutations(R):
            m=tuple(tuple(target[i][z[j]] for j in inv[i]) for i in (0,1))+(z,)
            if act(p,m,C)!=C:continue
            for flip in (0,1):
                try:slots=[[B[d^flip].index(act(p,m,t)) for t in B[d]] for d in (0,1)]
                except ValueError:continue
                yield p,m,flip,slots
def transform(g,W):
    p,m,flip,slots=g
    out=[[None]*6 for _ in (0,1)]
    for d in (0,1):
        for j in R:out[d^flip][slots[d][j]]=act(p,m,W[d][j])
    return tuple(tuple(a) for a in out)
def key(W,d,i,a,b=0):
    return (d,i,W[d][i],a,W[1-d][a]) + ((b,W[1-d][b]) if b else ())
for name,k in [('cross6',7),('xcheck20',5)]:
    groups=defaultdict(dict)
    for n,line in enumerate(Path(__file__).with_name(name+'.in').read_text().splitlines(),1):
        u,v,x,y=line.split();groups[u,v][n]=(cube(y),cube(x))
    proof=[tuple(map(int,line.split())) for line in Path(__file__).with_name('double%d.dat'%k).read_text().splitlines()]
    assert len(proof)==k
    orbits=0
    for (u,v),data in groups.items():
        G=list(group((split(v),split(u))))
        table=defaultdict(set);families=set()
        for n,W in data.items():
            images=frozenset(transform(g,W) for g in G)
            assert W in images
            families.add(images)
            for T in images:
                assert all(T[d][0]==W[d][0] for d in (0,1))
                for d,i,a in product((0,1),range(1,6),range(1,6)):
                    for b in [0,*range(a+1,6)]:table[key(T,d,i,a,b)].add(n)
        orbits+=len(families)
        print(name,min(data),'group',len(G),'flips',sum(g[2] for g in G),'orbits',len(families))
        for sz in (5,7):
            supports={frozenset(v) for key0,v in table.items() if len(key0)==sz}
            print('support sizes',sz,sorted(Counter(map(len,supports)).items()))
            assert max(map(len,supports))==(20 if k==7 else 4)
            if k==7:assert len(supports)==34
        covered=set()
        for n,d,i,a,b in proof:
            if n not in data:continue
            hit=table[key(data[n],d,i,a,b)]
            assert b==0 and not covered&hit and n in hit
            print('certificate',n,sorted(hit));covered.update(hit)
        assert covered==set(data)
    assert orbits==(18 if k==7 else 16)
    print('total orbits',orbits)
