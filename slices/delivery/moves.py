from audit import read,prefix
from switch import hole_profile,words
from quotient import decode,catalog,all_prefixes
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys

def moves(u):
    for d in range(4):
        rotated=[r[d:d+1]+r[:d]+r[d+1:]for r in u]
        k,*a=prefix(rotated,6,range(1,7)).split()
        for i,j in combinations(range(6),2):
            z=decode(k)|decode(a[i])|decode(a[j])
            for f,b,c in all_prefixes(catalog(z)):
                if b>c or (f==k and {b,c}=={a[i],a[j]}):continue
                v=a.copy()
                v[i],v[j]=b,c
                out=[r[1:d+1]+r[:1]+r[d+1:]for r in words(v)]
                yield (d,i,j,len(set(u)&set(out))),out

if __name__=='__main__':
    for name in sys.argv[1:]:
        for s in Path(name).read_text().split():
            if len(s)!=720 or not s.isdigit():continue
            u=read(s,6)
            n=0;count=Counter()
            for key,v in moves(u):
                n+=1;count[tuple(hole_profile(v))]+=1
                if n>=10:break
            print(name,hole_profile(u),n,count)
            break
