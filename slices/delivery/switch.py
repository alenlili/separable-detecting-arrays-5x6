"""Construct the two four-face completions and distinguish them by their star faces."""
from itertools import combinations
from pathlib import Path
import sys
from audit import check,read,prefix
from quotient import decode,catalog,all_prefixes

def hole_profile(u):
    def score(s):
        return sum(s[7*a+b]==s[7*c+d] and s[7*a+d]==s[7*c+b] for a,c in combinations(range(1,7),2)
                   for b,d in combinations(range(1,7),2))
    return sorted(score(prefix([r[i:i+1]+r[:i]+r[i+1:] for r in u],6,[]))for i in range(4))

def words(planes):
    u=[(i,x-1,y-1,z-1)for i,p in enumerate(planes)for x,y,z in sorted(decode(p))if x*y*z]
    check(u,6)
    return u

if __name__=='__main__':
    u=read(Path(sys.argv[1]).read_text().splitlines()[0].strip(),6)
    k,*a=prefix(u,6,range(1,7)).split()
    for i,j in combinations(range(6),2):
        z=decode(k)|decode(a[i])|decode(a[j])
        for q,b,c in all_prefixes(catalog(z)):
            if b>c or q==k:continue
            v=a.copy()
            v[i],v[j]=b,c
            u2=words(v)
            assert prefix(u2,6,[])==q
            assert prefix(u2,6,range(1,7)).split()[1:]==v
            print('changed layers',i,j,'gap overlap',len(decode(k)&decode(q)))
            print('star profiles',hole_profile(u),hole_profile(u2))
            print('rows in common',len(set(u)&set(u2)))
            print(''.join(''.join(map(str,r)) for r in u2))
