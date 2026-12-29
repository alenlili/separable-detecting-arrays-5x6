"""Reproducible inputs from public small constructions and read-only local examples."""
from itertools import permutations, product, combinations
from pathlib import Path
from random import Random
import sys
here=Path(__file__).resolve().parents[2]
origin=here.parent
orig=origin/'delivery'
scratch=here/'tools'/'inputs'
tmp=here/'tools'/'tmp'
tmp.mkdir(parents=True, exist_ok=True)
def rows(s,w=4):
    assert len(s)%w==0
    return [tuple(map(int,s[j:j+w])) for j in range(0,len(s),w)]
def packed(tab):return ''.join(''.join(map(str,x)) for x in sorted(tab))
def aug(tab,n):
    raw=set(tab)
    assert len(raw)==n*(n-1)
    for j in range(3):
        seen={x[:j]+x[j+1:] for x in tab}
        assert len(seen)==len(tab)
        for t in product(range(n),repeat=2):
            if t not in seen:raw.add(t[:j]+(n,)+t[j:])
    for j in range(3):
        assert len(raw)==len({x[:j]+x[j+1:] for x in raw})==n*n+2*n
    return raw
def slice6(U,j):
    return tuple(packed([x[:j]+x[j+1:] for x in U if x[j]==a]) for a in range(6))
def inputs():
    for path in ['tri_reps.dat','near_triangle_fillings.dat','near_cycle.dat']:
        for k,line in enumerate((orig/path).read_text().splitlines()):
            yield path[:-4]+str(k),rows(line.split()[-1])
    for path in ['s3_180.csv','triangle180.csv']:
        yield path[:-4],rows(''.join((orig/path).read_text().replace(',','').split()))
    yield 'near5',rows((orig/'near5.dat').read_text().splitlines()[1].split()[-1])
def positive5():
    return [w for w in product(range(5),repeat=5) if not sum(w)%5 and sum(i*x for i,x in enumerate(w))%5]
def grid(n,D):
    return [[packed([x[2:] for x in D if x[:2]==(a,b)]) for b in range(n)] for a in range(n)]
def dict6():
    seen=set()
    for label,tab in inputs():
        for j in range(4):
            a=slice6(tab,j)
            for b in combinations(range(6),3):
                key=tuple(sorted(a[i] for i in b))
                if key in seen:continue
                seen.add(key)
                yield label,j,''.join(map(str,b)),key,tuple(sorted(a[i] for i in range(6) if i not in b))
def triples(d,k):
    if d=='dg':
        def sortid(p):return any(p[j]%3!=p[j+3]%3 for j in range(3))
        group=sorted(permutations(range(6)),key=sortid)
        from zipfile import ZipFile
        with ZipFile(orig/'cyclic'/'upstream.zip') as z:
            deck=[rows(l.split()[-1]) for l in z.read('tools/scratch/dgpair.dat').decode('ascii').splitlines()]
        with (scratch/'dgt.dat').open() as f:
            for i,l in enumerate(f):
                if i>=k:break
                z=list(map(int,l.split()))
                def trans(r):
                    o=3+8*(r-1)
                    return [tuple(group[z[o+4+j]][w[z[o+j]]] for j in range(4)) for w in deck[z[r]]]
                yield [deck[z[0]],trans(1),trans(2)]
    else:
        with (scratch/d).open() as f:
            for i,l in enumerate(f):
                if i>=k:break
                yield [rows(u) for u in l.split()[3:]]
def main():
    with (tmp/'pos.in').open('w') as raw, (tmp/'pos.meta').open('w') as meta:
        for label,j,t,key,mate in dict6():
            print(6,0,*key,file=raw)
            print(label,j,t,*mate,file=meta)
    # Prefix only. No claim of uniformity.
    with (tmp/'fail.in').open('w') as raw, (tmp/'fail.meta').open('w') as meta:
        for d in ['dg','fxp2.trips','fxr1.trips']:
            for z,three in enumerate(triples(d,120)):
                assert len(three)==3
                for j in range(4):
                    for i,k in enumerate(zip(*(slice6(a,j) for a in three))):
                        print(6,0,*k,file=raw)
                        print(d,z,j,i,file=meta)
    rng=Random(37017)
    samples_meta=list(dict6())
    rng.shuffle(samples_meta)
    with (tmp/'mut.in').open('w') as raw,(tmp/'mut.meta').open('w') as meta:
        count=0
        for lab,j,k,u,v in samples_meta:
            f=set.union(*(aug(rows(x,3),6) for x in u[:2]))
            z=aug(rows(u[2],3),6)
            # Make a single intercalate switch wholly on ordinary coordinates.
            sq={(x,y):t for x,y,t in z}
            choices=[]
            for a,b in combinations(range(6),2):
                for c,d in combinations(range(6),2):
                    p,r=sq[a,c],sq[b,c]
                    if p==6 or r==6 or sq[b,d]!=p or sq[a,d]!=r:continue
                    s=z.symmetric_difference(product([a,b],[c,d],[p,r]))
                    if f.isdisjoint(s):choices.append(s)
            if choices:
                print(6,0,*u[:2],packed(x for x in rng.choice(choices) if max(x)<6),file=raw)
                print(lab,j,k,file=meta)
                count+=1
                if count==300:break
if __name__=='__main__':
    main()

