"""Small independent reconstruction from quadratic.md literals only."""
from itertools import product,combinations,permutations
s='241305324150105432450213013524532041'
T={tuple(map(int,p)) for p in """001 012 013 022 025 030 031 043 102 110 114 121
123 132 140 144 151 202 203 213 230 232 240 245""".split()}
U=set(product(range(7),repeat=2))-{(6,6)}
H=[{(y,int(s[6*x+y])) for y in range(6)} for x in range(6)]+[set()]
assert set.union(*H)==set(product(range(6),repeat=2))
assert all(len({z for y,z in h})==6 for h in H[:6])
def perfect(t):
    return len(t)==7 and all(len({p[d] for p in t})==7 for d in range(2))
def masks(x):
    base={(y,z) for i,y,z in T if i==x}
    assert not base&H[x]
    for ext in combinations(set(product(range(6),repeat=2))-H[x]-base,10-len(base)):
        m=base|set(ext)
        for j in range(6):
            if sum(y==j for y,z in m)==1: m.add((j,6))
            if sum(z==j for y,z in m)==1: m.add((6,j))
        if all(sum(p[d]==i for p in m)==2 for d in range(2) for i in range(7)):
            yield m
def splits(m):
    for v in product(*[[(y,z) for y,z in m if y==i] for i in range(7)]):
        a=set(v)
        if perfect(a): yield a,m-a
M=[list(masks(i)) for i in range(3)]
print('masks',list(map(len,M)))
options=[]
for part in product(*M):
    for a,b,c in product(*map(splits,part)):
        if min(part[0]) in a[0] and all(len(a[k]|b[k]|c[k])==21 for k in range(2)):
            options.append((a,b,c))
print('prefixes modulo swap',len(options))
assert len(options)==1
prefix=options[0]
def tails(k):
    rem=U-set.union(*(p[k] for p in prefix))
    def rec(x,r,t):
        if x==6:
            if len(r)==6 and all({p[d] for p in r}==set(range(6)) for d in range(2)): yield t+[r]
            return
        for v in product(*[[(y,z) for y,z in r-H[x] if y==i] for i in range(7)]):
            a=set(v)
            if perfect(a): yield from rec(x+1,r-a,t+[a])
    return list(rec(3,rem,[]))
A,B=map(tails,range(2))
pairs=[(a,b) for a in A for b in B if all(not (u&v) for u,v in zip(a,b))]
print('tails',len(A),len(B),'pairs',len(pairs))
print('542 and 620 separately',*[sum((y,z) in a[x-3]|b[x-3] for a,b in pairs) for x,y,z in [(5,4,2),(6,2,0)]])
