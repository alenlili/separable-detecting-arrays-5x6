"""Projections of exceptionally disconnected pairs of star-augmented 30-row tables."""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter

def possibilities(s):
    a=[v for k in range(2,8) if k*2<=s
        for v in combinations_with_replacement(range(2,8),k) if sum(v)==s]
    for u in combinations_with_replacement(a,3):
        if all(max(u[i])<=min(len(u[j]) for j in range(3) if i!=j) for i in range(3)):
            yield u

def odd(u):
    return sum(t%2 for z in u for t in z)

def profiles():
    types={s:list(possibilities(s)) for s in range(4,17)}
    assert types[4]==[((2,2),)*3] and not types[5]
    for h in range(9,13):
        for sizes in combinations_with_replacement([4]+list(range(6,49-4*(h-1))),h):
            if sum(sizes)!=48:continue
            special=tuple(n for n in sizes if n>4)
            for c in product(*(types[s] for s in special)):
                if sum(map(odd,c))<18 or tuple(sorted(c,key=lambda p:(sum(p[0]),p)))!=c:continue
                # Axis permutations are already factored out of each component.
                # Restore all relative orientations on subsequent components.
                for z in product(*(sorted(set(permutations(p))) for p in c[1:])):
                    oriented=(c[0],*z)
                    if all(sum(x%2 for C in oriented for x in C[i])>=6 for i in range(3)):
                        yield h,special,oriented

@lru_cache(None)
def placements(shape):
    vec=shape+(0,)*(7-len(shape))
    return tuple(sorted(set(permutations(vec))))

@lru_cache(None)
def axes(shapes):
    # The six ordinary symbols on each axis can be sorted independently.
    limit=(6,7,7,7,7,7,7)
    def rec(i,taken,prefix,equal):
        if i==len(shapes):
            if all((m-g)%2==0 for m,g in zip(limit,taken)):
                yield prefix
        else:
            for a in placements(shapes[i]):
                if any(a[t]>a[t+1] for t in equal):continue
                new=tuple(h+k for h,k in zip(taken,a))
                if any(h>k for h,k in zip(new,limit)):continue
                yield from rec(i+1,new,prefix+(a,),tuple(t for t in equal if a[t]==a[t+1]))
    return tuple(rec(0,(0,)*7,(),range(1,6)))

@lru_cache(None)
def matrices(a,b):
    def rec(i,cols,edges):
        if i==7:
            if not any(cols):yield edges
            return
        for row in combinations([j for j,k in enumerate(cols) if k and (i or j)],a[i]):
            left=list(cols)
            for j in row:left[j]-=1
            if max(left)<=6-i:
                yield from rec(i+1,tuple(left),edges|sum(1<<(7*i+j) for j in row))
    return tuple(rec(0,b,0))

ALL=(1<<49)-2
pairs=list(combinations(range(7),2))
rect=[[sum(1<<(7*x+y) for x in a for y in b) for b in pairs]for a in pairs]
containing=[[(i,j,r) for i,row in enumerate(rect) for j,r in enumerate(row) if r>>k&1] for k in range(49)]
@lru_cache(None)
def tileable(m):
    if not m:return True
    e=(m&-m).bit_length()-1
    return any(tileable(m^r) for i,j,r in containing[e] if m&r==r)

@lru_cache(None)
def residual(a,b):
    out={}
    for gs in product(*(matrices(x,y) for x,y in zip(a,b))):
        m=ALL
        for g in gs:
            if g&m!=g:break
            m^=g
        else:
            if tileable(m):out.setdefault(m,[]).append(gs)
    return out

def boxes(xy,xz,yz):
    if not xy:
        assert not xz and not yz
        yield ()
        return
    e=(xy&-xy).bit_length()-1
    for i,j,r in containing[e]:
        if xy&r!=r:continue
        for k,s in enumerate(rect[i]):
            t=rect[j][k]
            if xz&s==s and yz&t==t and tileable(xy^r) and tileable(xz^s) and tileable(yz^t):
                for z in boxes(xy^r,xz^s,yz^t):
                    yield ((pairs[i],pairs[j],pairs[k]),)+z

def check():
    for h,special,u in profiles():
        print('degree',h,special,u,flush=True)
        ways=[axes(a) for a in zip(*u)]
        print('placements',list(map(len,ways)),flush=True)
        hist=Counter();hits=0
        for a,b,c in product(*ways):
            t=tuple(len(residual(p,q)) for p,q in [(a,b),(a,c),(b,c)])
            hist[t]+=1
            if min(t):
                for masks in product(residual(a,b),residual(a,c),residual(b,c)):
                    for z in boxes(*masks):
                        hits+=1
                        if hits<=1:print('first',a,b,c,z)
        print('boxes',hits,flush=True)
        print('overlaps',sum(count for t,count in hist.items() if min(t)),
              'total',sum(t[0]*t[1]*t[2]*count for t,count in hist.items()),
              hist.most_common(4),flush=True)

if __name__=='__main__':
    check()

