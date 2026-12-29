"""Independent enumeration of n=4 colorings and preparation of n=6 known witnesses."""
from itertools import permutations, combinations, product
import sys
from pathlib import Path
from collections import Counter

def check(u, n):
    assert len(set(u)) == len(u) == n*n*(n-1)
    for t in (2, 3):
        for coords in combinations(range(4), t):
            assert set(Counter(tuple(r[j] for j in coords) for r in u).values()) == {n-1 if t == 2 else 1}
    assert all(0 <= j < n for r in u for j in r)

def read(s,n):
    assert len(s)%4==0
    u = [tuple(map(int, s[k:k+4])) for k in range(0,len(s),4)]
    check(u,n)
    return u

def prefix(u,n,keep):
    words = {tuple(j+1 for j in r) for r in u}
    original = words.copy()
    for i in range(4):
        covered = {r[:i]+r[i+1:] for r in original}
        for r in product(range(1,n+1),repeat=3):
            if r not in covered:
                words.add(r[:i]+(0,)+r[i:])
    assert len(words) == n*n*(n-1)+4*n*n
    grid = {(a,b,c):str(d) for a,b,c,d in words}
    return ' '.join(''.join(grid.get((i,x,y),'-') for x in range(n+1) for y in range(n+1)) for i in [0,*keep])

def small_count(n):
    r=range(n+1)

    def bit(x,y,z):
        return 1 << ((n+1)*((n+1)*x+y)+z)
    options=[[sum(bit(x,y,p[y]) for y in r if x or y)
            for p in permutations(r)
            if (p[0]==0)==(x==0) and (not x or all(p[y]!=(x+y-2)%n+1 for y in range(1,n+1)))] for x in r]
    layers=[]
    def rec(x, busy,mask):
        if x>n:
            layers.append(mask)
            return
        for p in options[x]:
            q=p>>(x*(n+1)**2)
            if not q&busy:
                rec(x+1, busy|q, mask|p)
    rec(0,0,0)
    parts=[[a for a in layers if a & bit(0,1,i)] for i in range(1,n+1)]
    def search(depth,u):
        if depth==n:
            return 1
        return sum(search(depth+1,u|p) for p in parts[depth] if not u&p)
    return len(layers),search(0,0)

if __name__ == "__main__":
    if sys.argv[1]=='prefix':
        u=read(Path(sys.argv[2]).read_text().splitlines()[0].strip(),6)
        for keep in combinations(range(1,7),2):
            print(prefix(u,6,keep))
    elif sys.argv[1]=='small':
        print(small_count(4))
    elif sys.argv[1]=='check':
        for file in sys.argv[2:]:
            p=n=None
            nlines=0
            for line in Path(file).read_text(encoding='utf-8-sig').splitlines():
                if line.startswith('P '):
                    p=line[2:]
                    n=int(len(p.split()[0])**0.5)-1
                elif line.startswith('U '):
                    u=read(line.split()[1],n)
                    assert prefix(u,n,range(1,n-3))==p
                    nlines+=1
                elif line.startswith('C,D'):
                    nh=int(line.split()[4])
                    if n==4:
                        assert nh==small_count(4)[1]
            print(file,nlines)


