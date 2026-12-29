import math
from components_check import sizes
from collections import Counter
from quotient import profile
import sys
from pathlib import Path
from fractions import Fraction as Q

def stats(name):
    rows=[];colours=[];counts=Counter();material=[]
    for line in Path(name).read_text().splitlines():
        s=line.split()
        if s[0]=='W':
            assert int(s[1]) == len(rows)
            wt=math.prod(map(int,s[3:]))
            h=1;factor=2
        if s[0]=='P':
            h=len(sizes(*(a.replace('-','0') for a in s[2:4])))
            counts[h]+=1
            factor=profile(s[1:4])[-1]
            assert 1<=h<=7
        if s[0]=='C,D,EF,hits':
            colours.append(1<<h);material.append(factor)
            rows.append([wt,*map(int,s[1:5])])
    n=len(rows)
    assert n>0
    print('N,prefix,C,D,EF,hits',n,sum(w>0 for w,*_ in rows),*[sum(v[j] for v in rows) for j in range(1,5)])
    K=9408*720*120
    G=720**3 * 6
    for title,values in [
            ('K,A,B unordered / group',[w*Q(K,2*G) for w,*rest in rows]),
            ('K, union / group',[z[0]*Q(K,r*G) for z,r in zip(rows,colours)]),
            ('K+A+B as single union / group',[z[0]*Q(K,r*G) for z,r in zip(rows,material)]),
            ('U classes',[w*v*Q(K,30*4*G) for w,_,_,_,v in rows])]:
        mean=sum(values)/n
        print(title,'mean',float(mean),'Markov 1/40',int(mean/40),'max',float(max(values)))
    print('components',counts)
    print('positives',[j for j,(*_,v) in enumerate(rows) if v])

stats(sys.argv[1])


