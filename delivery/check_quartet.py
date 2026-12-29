"""Check slice intersection profiles without using the reconstruction code."""
from collections import Counter
from itertools import product, combinations
import sys
from pathlib import Path

AX=tuple(range(4))
WORDS=list(product(range(6),repeat=4))
def drop(w,i):
    return w[:i]+w[i+1:]

def check(s):
    assert len(s)==720 and set(s)<=set("012345")
    u={tuple(map(int,s[i:i+4])) for i in range(0,len(s),4)}
    assert len(u)==180
    for i,j in combinations(AX,2):
        values=Counter((w[i],w[j]) for w in u)
        assert set(values.values())=={5} and len(values)==36
    used=[{drop(w,i) for w in u} for i in AX]
    assert all(len(m)==180 for m in used)
    h=0
    triple=[0]*4
    for w in WORDS:
        a=[i for i in AX if drop(w,i) in used[i]]
        if not a:
            h+=1
            for i in AX:
                triple[i]+=1
        if len(a)==1:
            triple[a[0]]+=1
    S=sum(triple)
    assert 3*S<=144+8*h
    return (5*S-8*h,h,*sorted(triple))

def examples():
    base=Path(__file__).resolve().parent
    if not (base/'intersection30.dat').is_file():
        base=Path('delivery')
    examples=Counter(check(line.split()[-1]) for line in
                   (base/'intersection30.dat').read_text(encoding='ascii').splitlines() if line)
    assert examples=={(360,30,30,30,30,30):4,(202,6,6,6,8,30):12}
    print('intersection30', examples)
    near=check((base/'near5.dat').read_text(encoding='ascii').split()[-1])
    assert near==(352,21,26,26,26,26)
    print('near5',near)
    best=0
    for s in range(117):
        for h in range(31):
            if 3*s<=144+8*h and 4*h<=s:
                best=max(best,5*s-8*h)
    assert best==372

if __name__=='__main__':
    examples()
    for arg in sys.argv[1:]:
        profiles=Counter()
        for line in Path(arg).read_text(encoding='ascii').splitlines():
            fields=line.split()
            if fields:
                t=check(fields[-1])
                assert t==tuple(map(int,fields[:-1]))
                profiles[t]+=1
        print(arg,profiles)
