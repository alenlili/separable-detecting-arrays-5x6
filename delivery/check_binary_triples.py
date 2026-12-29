"""Three parallel slices with four prescribed binary hole parities."""
from itertools import permutations, product
from collections import defaultdict
from pathlib import Path
import sys

AX = tuple(range(4))
BITS = tuple(range(8))
S3 = tuple(product(range(3), repeat=3))
POSITIONS = tuple(tuple(2*j+bit for j,bit in zip(cols,pattern))
                  for i in AX
                  for cols in (tuple(j for j in AX if j!=i),)
                  for pattern in product(range(2),repeat=3)
                  if sum(pattern)%2)
FULL = (1 << 6561)-1

def read(file):
    rows = []
    for line in Path(file).read_text(encoding="ascii").splitlines():
        n, _, _, _, s = line.split()
        assert int(n)==len(rows) and len(s)==720 and set(s)<=set("012345")
        words = {tuple(map(int,s[k:k+4])) for k in range(0,len(s),4)}
        assert len(words)==180
        for i in AX:
            q = {w[:i]+w[i+1:] for w in words}
            assert len(q)==180
            for j in range(3):
                a = [0]*36
                for w in q:
                    x,y=w[:j]+w[j+1:]
                    a[6*x+y]+=1
                assert a==[5]*36
        rows.append(tuple(sorted(words)))
    return rows

def planes(rows):
    H = []
    for e in POSITIONS:
        cols = tuple(a//2 for a in e)
        q = {tuple(w[i]%3 for i in cols) for w in rows
             if all(w[t//2]//3==t%2 for t in e)}
        m = set(S3)-q
        assert len(m)==9
        candidates = [((1,b,c),d) for b,c in product((1,2),repeat=2)
                      for d in range(3)
                      if all((x+b*y+c*z)%3==d for x,y,z in m)]
        assert len(candidates)==1
        H.append(candidates[0])
    return H

def all_tags():
    deltas = []
    for signs in product((1,2),repeat=8):
        # Sign 2 stands for -1 in F_3. The 32-bit integer stores
        # the two relative coefficient signs of each plane.
        k = 0
        for x,y,z in POSITIONS:
            k=4*k+2*(signs[x]!=signs[y])+(signs[x]!=signs[z])
        deltas.append((k,signs))
    return deltas

def signature(h):
    k=0
    for (_,b,c),_ in h:
        k=4*k+2*(b-1)+(c-1)
    return k

def moved(p,h):
    v = []
    for e in POSITIONS:
        t = tuple(2*p[a//2]+a%2 for a in e)
        s = tuple(sorted(t))
        g,b = h[POSITIONS.index(s)]
        r = tuple(g[s.index(u)] for u in t)
        v.append((tuple(x*r[0]%3 for x in r),b*r[0]%3))
    return v

def enumerate_translations():
    vectors = list(product(range(3),repeat=8))
    # table[triple of half-indices, coefficient triple, target sum]
    table = {}
    for e in POSITIONS:
        for b,c in product((1,2),repeat=2):
            x,y,z=e
            M=[0,0,0]
            for i,v in enumerate(vectors):
                M[(v[x]+b*v[y]+c*v[z])%3] |= 1<<i
            for j,m in enumerate(M):
                table[e,(1,b,c),j]=FULL^m
    return vectors,table

def extra(words):
    s=set(words)
    all_triples=set(product(range(6),repeat=3))
    for j in AX:
        for u in all_triples-{w[:j]+w[j+1:] for w in words}:
            s.add(u[:j]+(6,)+u[j:])
    assert len(s)==324
    return s

def transform(w,p,g,t):
    v = []
    for j,k in enumerate(p):
        a=w[k]
        if a==6:
            v.append(a)
        else:
            z=2*j+a//3
            v.append(3*(a//3)+(g[z]*a+t[z])%3)
    return tuple(v)

def main(file):
    rows = read(file)
    holes = [planes(w) for w in rows]
    sets = [extra(w) for w in rows]
    tags = all_tags()
    vectors,table=enumerate_translations()
    by_tag=defaultdict(list)
    for i,h in enumerate(holes):
        q=signature(h)
        for u,g in tags:
            by_tag[q^u].append((i,g))
    adjacent=[[] for _ in rows]
    align=trans=pairs=triples=0
    for j,w in enumerate(rows):
        for p in permutations(AX):
            v=moved(p,holes[j])
            for i,g in by_tag[signature(v)]:
                align+=1
                choices=FULL
                for e,(c,a),(_,b) in zip(POSITIONS,holes[i],v):
                    choices &= table[e,c,(a-g[e[0]]*b)%3]
                trans+=choices.bit_count()
                while choices:
                    t=vectors[(choices&-choices).bit_length()-1]
                    choices &= choices-1
                    if any(transform(u,p,g,t) in sets[i] for u in w):
                        continue
                    x={transform(u,p,g,t) for u in sets[j]}
                    assert len(x)==324 and x.isdisjoint(sets[i])
                    pairs+=1
                    triples+=sum(x.isdisjoint(y) for y in adjacent[i])
                    adjacent[i].append(x)
    print("classes",len(rows),"signs",align,"shifts",trans,
          "oriented pairs",pairs,"triples",triples)
    assert triples==0

if __name__=="__main__":
    main(sys.argv[1])
