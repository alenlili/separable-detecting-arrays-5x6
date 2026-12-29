"""Exact completion from an (n-3) x (n-3) corner of 30-row (n=6) tables.
All local domains are computed, not sampled. Stop on the first complete array.
"""
import sys,subprocess
from tempfile import NamedTemporaryFile
from collections import Counter
from itertools import product,permutations,combinations
from functools import lru_cache
from pathlib import Path
from fixtures import aug,rows,packed,positive5,grid,orig,slice6,tmp
from replay import build

class Oracle:
    def __init__(self,n,exe):
        self.n=n
        self.k=n-3
        self.full=(1<<(n**3))-1
        self.p=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        self.stats=Counter()
    def stop(self):
        self.p.stdin.close()
        assert self.p.wait()==0
    @lru_cache(4096)
    def ordinary(self,t):
        n=self.n
        return sum(1<<((a*n+b)*n+c) for a,b,c in rows(t,3))
    @lru_cache(4096)
    def cover(self,t):
        q=self.n+1
        return sum(1<<((a*q+b)*q+c) for a,b,c in aug(rows(t,3),self.n))
    def disjoint(self,line):
        u=0
        for t in line:
            w=self.cover(t)
            if w&u:return False
            u|=w
        return True
    def domain(self,line):
        return self.solve(tuple(sorted(line)))
    @lru_cache(2048)
    def solve(self,line):
        assert len(line)==self.k
        if not self.disjoint(line):return ()
        print(self.n,1,*line,file=self.p.stdin,flush=True)
        nh,nch,ns,_,_=map(int,self.p.stdout.readline().split())
        self.stats['calls']+=1
        self.stats['local_partitions']+=ns
        out=[]
        for i in range(ns):
            h,*v=self.p.stdout.readline().split()
            assert len(v)==3 and self.disjoint(line+tuple(v))
            H=self.ordinary(h)
            z=0
            for t in (*line,*v):z|=self.ordinary(t)
            assert H==self.full^z and H.bit_count()==self.n**2
            out.append((H,tuple(sorted(v))))
        assert len(set(out))==ns and len(set(h for h,v in out))==nch<=nh
        return tuple(out)
    def corners(self,core):
        k=self.k;n=self.n
        assert len(core)==k and all(len(line)==k for line in core)
        row=[self.domain(r) for r in core]
        col=[self.domain(r) for r in zip(*core)]
        if not all(row+col):return
        self.stats['all_local']+=1
        zero=self.full;allfull=self.full
        for r in core:
            u=0
            for t in r:u|=self.ordinary(t)
            zero&=~u;allfull&=u
        colgaps=[sorted(set(h for h,_ in d)) for d in col]
        unions=set()
        for hh in product(*colgaps):
            z=0
            for h in hh:
                if z&h:break
                z|=h
            else:unions.add(z)
        if not unions:return
        self.stats['cols_disjoint']+=1
        if not any(self.capacity(hh,unions,zero,allfull) for hh in
                   product(*(sorted(set(h for h,_ in d)) for d in row))):return
        self.stats['capacity']+=1
        for chosen in product(*row):
            holes,v=zip(*chosen)
            if not self.capacity(holes,unions,zero,allfull):continue
            for q in product(*([permutations(t) for t in v[1:]])):
                tail=(v[0],)+q   # last three columns may be relabelled together
                top=[tuple(core[i])+tail[i] for i in range(k)]
                cs=list(zip(*top))
                if not all(self.disjoint(c) for c in cs[k:]):continue
                more=[self.domain(c) for c in cs[k:]]
                if not all(more):continue
                self.stats['top']+=1
                yield from self.complete(cs,col+more)
    def capacity(self,hh,unions,zero,allfull):
        r=0
        for h in hh:
            if r&h:return False
            r|=h
        for z in unions:
            if self.n==6 and zero&~(r|z):continue
            if allfull&r&z:continue
            return True
        return False
    def complete(self,cs,domains):
        n=self.n
        order=sorted(range(n),key=lambda i:len(domains[i]))
        base=[None]*n
        def search(depth,hmask,used):
            if depth==n:
                assert hmask==self.full
                yield [list(t) for t in zip(*base)]
                return
            i=order[depth]
            for h,tail in domains[i]:
                if hmask&h:continue
                seq=[tail] if depth==0 else permutations(tail)
                for v in seq:
                    masks=[self.cover(t) for t in v]
                    if any(a&b for a,b in zip(used,masks)):continue
                    base[i]=cs[i]+v
                    yield from search(depth+1,hmask|h,[a|b for a,b in zip(used,masks)])
        yield from search(0,0,[0]*3)
def unpack(n,g):
    D=sorted((a,b)+t for a in range(n) for b in range(n) for t in rows(g[a][b],3))
    assert len(D)==n**3*(n-1)
    for j in (3,4):
        for I in combinations(range(5),j):
            v=Counter(tuple(t[q] for q in I) for t in D)
            assert set(v.values())==({n-1} if j==3 else {1})
    return D
def examples(exe):
    for n in (5,6):
        o=Oracle(n,exe)
        try:
            if n==5:
                g=grid(n,positive5());c=[r[:2] for r in g[:2]]
            else:
                u=rows((orig/'near5.dat').read_text().splitlines()[1].split()[-1])
                a=slice6(u,0);c=[[a[(i+j)%3] for j in range(3)] for i in range(3)]
                h=o.domain(c[0]);gaps=set(z for z,_ in h)
                good=[x|y|z for x,y,z in combinations(gaps,3) if not ((x&y)|(y&z)|(z&x))]
                print('n6 one line: partitions',len(h),'gaps',len(gaps),'disjoint triples',len(good))
                assert len(good)==1
                left=o.full^good[0]
                for t in c[0]:left&=~o.ordinary(t)
                assert left.bit_count()==18
            ans=next(o.corners(c),None)
            assert (ans is not None)==(n==5)
            if ans:print('verified rows',len(unpack(n,ans)))
            print(n,dict(o.stats))
        finally:o.stop()
def main():
    exe=build('faces')
    if len(sys.argv)==1:return examples(exe)
    c=[r.split() for r in Path(sys.argv[1]).read_text().splitlines() if r.strip()]
    n=len(c)+3
    assert n in (5,6)
    o=Oracle(n,exe)
    try:
        ans=next(o.corners(c),None)
        print('domain stats',dict(o.stats))
        if ans:
            with NamedTemporaryFile('w',prefix='completed_',suffix='.csv',dir=tmp,delete=False) as w:
                path=w.name
                for t in unpack(n,ans):print(*t,sep=',',file=w)
            print('found',path)
        else:print('No completion of the supplied corner.')
    finally:o.stop()
if __name__=='__main__':main()

