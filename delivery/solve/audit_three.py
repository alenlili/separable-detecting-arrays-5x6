from pathlib import Path
from itertools import product,combinations
import runpy
root=Path(__file__).resolve().parent
import sys
src=root
root=Path(sys.argv[1])
def read(s):
    assert len(s)==144
    a={tuple(map(int,s[i:i+3])) for i in range(0,144,3)}
    for i in range(3):
        assert {p[:i]+p[i+1:] for p in a}==univ
    assert len(a)==48
    return a
univ=set(product(range(7),repeat=2))-{(6,6)}
w,x,y=(src/'faces.dat').read_text().splitlines()[1].split()
h={(i,j,int(w[6*i+j])) for i,j in product(range(6),repeat=2)}
x,y=read(x),read(y)
assert len(h|x|y)==132
target={p for p in x|y if p[0]<3 and 6 not in p}
assert len(target)==30
lost=[]
for line in (src/'minimum.dat').read_text().splitlines():
    a,b=map(read,line.split())
    assert len(h|a|b)==132
    gap=target-(a|b)
    assert gap
    lost.append(gap)
assert len(lost)==35
print('witnesses',len(lost),'distinct defects',len(set(map(frozenset,lost))))
# Branch on an unhit defect, adding any one of its points.
solutions=set()
def hit(s):
    left=[d for d in lost if not d&s]
    if not left:
        solutions.add(frozenset(s))
    elif len(s)<24:
        for p in min(left,key=len): hit(s|{p})
hit(set())
best,=solutions
assert len(best)==24
print('unique minimum',len(best))
z=runpy.run_path(str(src/'prefix_masks.py'))
assert best==z['T'] and w[:36]==z['s']
assert all({(i,*p) for i,t in enumerate(z['prefix']) for p in t[k]}=={p for p in group if p[0]<3} for k,group in enumerate((x,y))) or all({(i,*p) for i,t in enumerate(z['prefix']) for p in t[k]}=={p for p in group if p[0]<3} for k,group in enumerate((y,x)))
def pack(m):return sum(1<<(7*i+j) for i,j in m)
masks=sorted(tuple(pack(z['H'][i]|u|v) for i,(u,v) in enumerate(list(z['prefix'])+list(zip(a,b)))) for a,b in z['pairs'])
rows=(root/'three.in').read_text().splitlines()
assert [tuple(map(int,r.split())) for r in rows if len(r.split())==7]==masks
assert [r for r in rows if len(r.split())==2]==['3 64']*4+['3 31']
print('all 287 input masks match')
for v in range(128):
    packed=sum(((v>>j)&1)<<(7*j) for j in range(7))
    assert ((packed*0x1041041041)>>36)&127==v
print('all 128 column extractions OK')
offset=0
hits=[]
for line in (root/'three.out').read_text().splitlines():
    t=line.split()
    if t[0]=='batch':
        counts=list(map(int,t[t.index('hits')+1:]))
        assert len(counts)==int(t[2])
        hits.extend(counts)
        offset+=len(counts)
        continue
    idx=offset+int(t[1])
    vals=list(map(int,t[2:]))
    assert len(vals)==28
    m=masks[idx]
    def decode(blocks):
        return {(i,j,k) for i,r in enumerate(blocks) for j,k in univ if r>>(7*j+k)&1}
    a,b=z['pairs'][next(j for j,(a,b) in enumerate(z['pairs']) if tuple(pack(z['H'][i]|u|v) for i,(u,v) in enumerate(list(z['prefix'])+list(zip(a,b))))==m)]
    groups=[{(i,*p) for i,t in enumerate(list(z['prefix'])+list(zip(a,b))) for p in t[k]} for k in range(2)]
    assert best<=groups[0]|groups[1]
    assert not ({(5,4,2),(6,2,0)} & (groups[0]|groups[1]))
    groups.extend(decode(vals[k::4]) for k in range(4))
    assert set.union(*groups)=={p for p in product(range(7),repeat=3) if p.count(6)<=1}-h
    for g in groups:
        assert len(g)==48 and all({p[:i]+p[i+1:] for p in g}==univ for i in range(3))
    print('face',idx,'all 288 cells OK, 542 and 620 outside')
assert len(hits)==287 and hits==[int(i in (2,274)) for i in range(287)]
