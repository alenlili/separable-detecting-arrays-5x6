"""Reconstruct the common omission graphs from ordinary rows only."""
from collections import Counter
from pathlib import Path
from check_four_links import C,G,derive,measure,unpack,read
import sys

def prepare(d):
    old = read(d/'k4rep.dat')
    assert len(old) == 16 and all(int(line[0])==i for i,line in enumerate(old))
    full = [s[-1] for s in old]
    profiles = Counter()
    groups = set()
    for part in ('k5a','k5b'):
        for sig,s in read(d/(part+'.dat')):
            extra,gs=derive(unpack(s))
            assert ''.join(str(z) for z in sorted(map(measure,gs))) == sig
            assert sig[0]<'4'<=sig[1] and len(gs)==6
            profiles[sig]+=1
            groups.add(frozenset(t for t in extra if 6 in t))
            full.append(s)
    print('new slices',len(full)-16,'sets of omissions',len(groups),'profiles',sorted(profiles.items()))
    with (d/'k5U.dat').open('w',encoding='ascii') as f:
        for i,s in enumerate(full):
            print(i,0,0,0,s,file=f)

def audit(d):
    rep=[]
    for i,_,_,_,s in read(d/'k5rep.dat'):
        assert int(i)==len(rep)
        rows=unpack(s)
        profile=tuple(sorted(map(measure,derive(rows)[1])))
        assert profile[1]>=4 and (profile[0]>=4)==(len(rep)<16)
        rep.append(rows)
    assert rep[:16]==[unpack(x[-1]) for x in read(d/'k4rep.dat')]
    print('slices',len(rep))
    src=read(d/'k4pairs.dat')
    assert len(src)==881
    src+=read(d/'k5pairs.dat')
    A=list(map(derive,rep))
    seen=Counter()
    good=Counter()
    with (d/'k5links.dat').open('w',encoding='ascii') as f:
        for row,line in enumerate(src):
            i,j,*q=map(int,line)
            assert 0<=i<=j<len(rep) and (row<881)==(j<16)
            assert len(q)==8 and sorted(q[:4])==list(C) and all(0<=z<720 for z in q[4:])
            x,gs=A[i]
            y,hs=derive([tuple(G[q[4+k]][r[q[k]]] for k in C) for r in rep[j]])
            assert not x&y
            sel=sum(measure(g|h)>=4 for g,h in zip(gs,hs))
            seen[sel]+=1
            if sel==5:
                good[i,j]+=1
                print(*line,file=f)
    with (d/'k5more.dat').open('w',encoding='ascii') as f:
        prior=set(map(tuple,read(d/'k4links.dat')+read(d/'k5links.dat')))
        assert len(prior)==23
        for row in src:
            if tuple(row) not in prior:
                print(*row,file=f)
    assert seen[6]==22
    print('pairs',len(src),'frequencies',sorted(seen.items()),'kept',seen[5],sorted(good.items()))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    {'prepare':prepare,'audit':audit}[sys.argv[1]](Path(sys.argv[2]))
