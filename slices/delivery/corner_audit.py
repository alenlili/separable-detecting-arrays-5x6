from collections import Counter
from itertools import combinations, product
from pathlib import Path
from sys import argv
from audit import read, prefix

def verify(words,n):
    assert len(words) == len(set(words)) == n**3*(n-1)
    assert all(0<=v<n for r in words for v in r)
    for size in (3,4):
        for coords in combinations(range(5),size):
            got=Counter(tuple(r[j] for j in coords) for r in words)
            assert set(got.values())=={n-1 if size==3 else 1}

def five():
    words=[p for p in product(range(5),repeat=5)
        if sum(p)%5==0 and sum(i*v for i,v in enumerate(p))%5!=0]
    verify(words,5)
    return words

def block(words,n,s,t):
    if s*t:
        v=[r[2:] for r in words if r[:2]==(s-1,t-1)]
        w={(x+1,y+1):str(z+1) for x,y,z in v}
        for i in range(1,n+1):
            w[i,0]=str(next(iter(set(range(1,n+1))-{z+1 for x,y,z in v if x+1==i})))
            w[0,i]=str(next(iter(set(range(1,n+1))-{z+1 for x,y,z in v if y+1==i})))
            for j in range(1,n+1):
                w.setdefault((i,j),'0')
        return ''.join(w.get((i,j),'-') for i in range(n+1) for j in range(n+1))
    v=[(r[int(s>0)],)+r[2:] for r in words if r[int(t>0)]==s+t-1]
    return prefix(v,n,[])

def corner(words,n,opened):
    return [block(words,n,s,t) if s*t or not opened else '?' for s,t in
            product(range(3),repeat=2) if s+t]

if __name__=="__main__":
    if argv[1]=='five':
        print(*corner(five(),5,len(argv)>2),sep='\n')
    elif argv[1]=='check':
        n=int(argv[2])
        givens=Path(argv[3]).read_text().split()
        assert len(givens)==8
        hits=0
        for line in Path(argv[4]).read_text().splitlines():
            if line.startswith('D '):
                p=line[2:]
                words=[tuple(map(int,p[j:j+5])) for j in range(0,len(p),5)]
                verify(words,n)
                got=corner(words,n,False)
                assert all(g=='?' or g==v for g,v in zip(givens,got))
                hits+=1
        print('verified',hits)
        assert hits
    elif argv[1]=='six':
        # Diagonal repetition gives an artificial locally disjoint ordinary corner.
        line=next(line for line in Path(argv[2]).read_text().splitlines() if line.startswith('U '))
        u=read(line[2:],6)
        k,a,b=prefix(u,6,[1,2]).split()
        print('?', '?', '?',a,b,'?',b,a,sep='\n')
