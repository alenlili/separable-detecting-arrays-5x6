from audit import read,prefix
from switch import hole_profile
from quotient import decode,catalog,split
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import sys

def first_planes(y):
    # Demand one chosen point on the line (*,1,z).
    options={}
    for a,b,c in y:
        options.setdefault((a,b),[]).append(c)
    vec=[]
    for a in range(7):
        cols=range(0 if a else 1,7)
        domain=[options[a,b] for b in cols]
        if a==0:
            domain[0]=[min(domain[0])]
        masks=[]
        for p in product(*domain):
            if len(set(p))==len(cols):
                m=sum(1<<(7*b+c)for b,c in zip(cols,p))
                masks.append((m,tuple((a,b,c)for b,c in zip(cols,p))))
        vec.append(masks)
    vec.sort(key=len)
    def visit(i,used,points):
        if i==7:
            yield frozenset(points);return
        for m,p in vec[i]:
            if not m&used:yield from visit(i+1,used|m,points+p)
    yield from visit(0,0,())

def ways(y,star):
    if star:
        v=catalog(y)
    else:
        v=[(p,split(y-p))for p in first_planes(y)]
    splits=[2**(len(c)-1) for q,c in v if c]
    assert splits
    return len(v),len(splits),sum(splits)

def profile3(u):
    h=[Counter(),Counter()]
    for d in range(4):
        v=[r[d:d+1]+r[:d]+r[d+1:]for r in u]
        p=list(map(decode,prefix(v,6,range(1,7)).split()))
        for i,j,k in combinations(range(7),3):
            sig=ways(p[i]|p[j]|p[k],i==0)
            h[i==0][sig]+=1
            if sig[2]>1:print('extra',d,i,j,k,sig,flush=True)
    return h

if __name__=='__main__':
    if sys.argv[1]=='audit4':
        keys={}
        for name in sys.argv[2:]:
            for line in Path(name).read_text().splitlines():
                if line.startswith('calls '):continue
                d,i,j,r,label,num,label2,h=line.split()
                assert label=='K' and label2=='hits' and h=='1'
                key=(int(d),tuple(sorted(map(int,(i,j,r)))))
                assert key not in keys and int(num)>0
                keys[key]=int(num)
        assert set(keys)==set(product(range(4),combinations(range(7),3)))
        for d in range(4):
            a=[n for (axis,tr),n in keys.items() if d==axis and 0 not in tr]
            b=[n for (axis,tr),n in keys.items() if d==axis and 0 in tr]
            assert len(a)==20 and b==[1]*15
            print(d,sum(a),min(a),max(a),sum(b))
        assert sum(keys.values())==4993
        print('verified',len(keys))
        sys.exit(0)
    if sys.argv[1]=='export':
        s=next(s for s in Path(sys.argv[2]).read_text().split() if len(s)==720 and s.isdigit())
        u=read(s,6)
        for d in range(4):
            v=[r[d:d+1]+r[:d]+r[d+1:]for r in u]
            print(prefix(v,6,range(1,7)))
        sys.exit(0)
    for name in sys.argv[1:]:
        s=next(s for s in Path(name).read_text().split()if len(s)==720 and s.isdigit())
        u=read(s,6)
        print(name,hole_profile(u),flush=True)
        h=profile3(u)
        for c in h:print(sorted(c.items()),sum(x[0]*k for x,k in c.items()),'extra',sum(v for x,v in c.items()if x[2]>1),flush=True)


