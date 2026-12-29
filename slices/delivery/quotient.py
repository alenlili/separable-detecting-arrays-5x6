"""Recover all ordered K,A,B from their union, i.e. from the four-face residual."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

def decode(s):
    assert len(s)==49
    return frozenset((k//7,k%7,int(v)) for k,v in enumerate(s) if v!='-')

def encode(points):
    a=['-']*49
    for x,y,z in points:
        assert a[7*x+y]=='-'
        a[7*x+y]=str(z)
    return ''.join(a)

def choose_k(y):
    # Use ordinary x,y,z only. Each of x-y, y-z, x-z projections must be bijective.
    options={}
    for a,b,c in y:
        if a*b*c:
            options.setdefault((a,b),[]).append(c)
    n=range(1,7)
    lists=[]
    for a in n:
        v=[]
        for p in product(*(options[a,b]for b in n)):
            if len(set(p))==6:
                pts=frozenset((a,b,c)for b,c in zip(n,p))
                mask=sum(1<<(6*(b-1)+c-1)for _,b,c in pts)
                v.append((pts,mask))
        assert len(v)<=3**6
        lists.append(v)
    lists.sort(key=len)
    def search(i,us,ban):
        if i==6:
            yield us
            return
        for pts,mask in lists[i]:
            if not mask&ban:
                yield from search(i+1,us|pts,ban|mask)
    yield from search(0,frozenset(),0)

def split(rest):
    assert len(rest)==96
    adj={p:[]for p in rest}
    for i in range(3):
        by={}
        for p in rest:
            by.setdefault(p[:i]+p[i+1:],[]).append(p)
        assert len(by)==48 and all(len(z)==2 for z in by.values())
        for a,b in by.values():
            adj[a].append(b);adj[b].append(a)
    left=set(rest);components=[]
    while left:
        seed=min(left)
        sides=[{seed},set()]
        left.remove(seed)
        queue=[(seed,0)]
        for p,c in queue:
            for q in adj[p]:
                if q in sides[c]:return []
                if q in left:
                    left.remove(q)
                    sides[c^1].add(q)
                    queue.append((q,c^1))
        components.append(sides)
    assert 1<=len(components)<=7
    return components

def catalog(y):
    assert len(y)==132
    return [(k,split(y-k))for k in choose_k(y)]

def all_prefixes(data):
    for k,parts in data:
        if not parts:continue
        for pick in product(range(2),repeat=len(parts)):
            a=set().union(*(p[j]for p,j in zip(parts,pick)))
            b=set().union(*(p[1-j]for p,j in zip(parts,pick)))
            yield encode(k),encode(a),encode(b)

def profile(w):
    y=frozenset().union(*map(decode,w))
    data=catalog(y)
    seen=set(all_prefixes(data))
    assert tuple(w)in seen
    assert len(seen)==sum(2**len(parts)for k,parts in data if parts)
    return len(data),sum(bool(a)for k,a in data),len(seen)

if __name__=='__main__':
    if sys.argv[1]=='recover':
        s=Path(sys.argv[2]).read_text().splitlines()[0].split()
        if s[0]=='P':s=s[1:]
        assert len(s)==3
        y=frozenset().union(*map(decode,s))
        for k,a,b in all_prefixes(catalog(y)):
            if a<b:print(k,a,b)
    else:
        counts=Counter()
        for name in sys.argv[1:]:
            for line in Path(name).read_text().splitlines():
                if line.startswith('P '):
                    counts[profile(line.split()[1:])]+=1
        print('ordinary squares / viable squares / ordered colorings',sorted(counts.items()))

