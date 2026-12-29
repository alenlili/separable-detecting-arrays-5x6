"""Set-based local covers for the A/B cases; read only support hex codes."""
from itertools import permutations, product
from functools import lru_cache
from pathlib import Path
import sys
def orbit(w):
    return {w[i:]+w[:i] for i in range(5)}
letters=set(range(7))
words=sorted({min(orbit(w)) for w in permutations(range(7),5)})
@lru_cache(None)
def blocks(a,s):
    pool={}
    for w in product(range(7),repeat=5):
        if w.count(a)<2 or w.count(s)>1 or max(orbit(w))!=w:continue
        cells={v[:4] for v in orbit(w)}
        pool[w]=cells,{v for v in cells if v.count(a)>=2}
    return pool
def local(W,a,b,s):
    live={w:c for w,(t,c) in blocks(a,s).items() if not W&t}
    todo={k for k in product(range(7),repeat=4) if k.count(a)>=2 and k.count(s)<2}
    by={k:set() for k in todo}
    for w,c in live.items():
        for k in c:by[k].add(w)
    def visit(left,available,shared):
        if not left:
            yield shared
            return
        best=None
        for k in left:
            options=available&by[k]
            if not options:return
            if best is None or len(options)<len(best):best=options
        for w in best:
            kill=set().union(*(by[k] for k in live[w]))
            yield from visit(left-live[w],available-kill,shared|{w} if w.count(b)>=2 else shared)
    return list(visit(todo,set(live),frozenset()))
count=0
for line in Path(sys.argv[1]).read_text().splitlines():
    if ' 0x' not in line:continue
    i,wt,n,tags,_,code=line.split()
    Z={w for j,w in enumerate(words) if int(code,16)>>j&1}
    W={v[:4] for w in Z for v in orbit(w)}
    assert len(W)*2==len(Z)*5
    for s,tag in enumerate(tags):
        if tag=='H':
            assert Z=={w for w in words if s not in w}
        if tag not in 'AB':continue
        a,b=sorted(letters-{s})[:2] if tag=='A' else (0,3)
        x=local(W,a,b,s)
        if tag=='A':
            assert not x
            count+=1
        else:
            y=local(W,b,a,s)
            print('B',i,s,len(x),len(y),len(set(x)),len(set(y)),len(set(x)&set(y)))
            assert (len(x),len(y),len(set(x)),len(set(y)),len(set(x)&set(y)))==(144,144,26,26,0)
print('A exclusions',count)
assert count==31
