"""Independent column construction, binary ranks, exported checks and kernel."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
def shift(w):
    return {w[j:]+w[:j] for j in range(5)}
def valid(n):
    return (bytes(w) for w in product(range(7),repeat=n) if w.count(6)<2)
def insert(basis,x):
    while x:
        bit=x&-x
        if bit not in basis:
            basis[bit]=x
            return True
        x^=basis[bit]
    return False
def rank(xs):
    b={}
    for x in xs:insert(b,x)
    return len(b)
ws=sorted(valid(4),key=lambda w:(len(set(w))==4,w))
pos={w:i for i,w in enumerate(ws)}
words=sorted({max(shift(w)) for w in valid(5)},reverse=True)
idx={w:k for k,w in enumerate(words)}
D={w:sum(1<<pos[t[:4]] for t in shift(w)) for w in words}
A=[1<<len(words) for _ in ws]
for w in words:
    for t in shift(w):A[pos[t[:4]]]|=1<<idx[w]
low=(1<<1320)-1
assert len(ws)==2160 and len(words)==2856 and sum(len(set(w))<4 for w in ws)==1320
H=[v for w,v in D.items() if len(set(w))==5]
assert len(H)==504 and all(x&low==0 for x in H)
assert (rank(D.values()),rank(v&low for v in D.values()),rank(H))==(1602,1104,484)
print('column ranks all R H',1602,1104,484)
b={}
for v in A[:1320]:insert(b,v)
assert len(b)==1104
checks=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith('test '):
        _,rhs,*terms=line.split()
        assert rhs=='0'
        keys=[max(shift(bytes(map(int,t)))) for t in terms]
        assert len(set(keys))==len(keys) and all(len(set(k))==4 for k in keys)
        checks.append(sum(1<<idx[k] for k in keys))
assert len(checks)==14 and all(insert(b,x) for x in checks)
assert rank(A+checks)==rank(A)==1602
print('14 independent modulo R, each in augmented row span, RHS zero')
for n in range(7):
    cols=[x for w,x in D.items() if len(set(w))==4 and any(w.count(a)==2 for a in range(n))]
    d=rank(cols+H)-rank(x&low for x in cols)-484
    assert d==[0,5,10,13,14,14,14][n]
    print('vary',n,d)
b={}
rels=[]
for j,v in enumerate(H):
    x=v|(1<<(2160+j))
    while x.bit_length() and (x&-x)<(1<<2160):
        p=x&-x
        if p not in b:
            b[p]=x
            break
        x^=b[p]
    else:rels.append(x>>2160)
assert rank(rels)==len(rels)==20
hist=Counter()
z=0
for j in range(1,1<<20):
    z^=rels[(j&-j).bit_length()-1]
    if z.bit_count()<=200:hist[z.bit_count()]+=1
assert hist=={144:217,168:960,192:2835,200:2520}
print('Gray code sweep',sorted(hist.items()))
