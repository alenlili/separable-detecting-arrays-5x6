"""Invariant missing Latin cube under the stabilizer in the alternating group.
The ordinary table completing a cube family is never required to be invariant.
"""
from collections import Counter, defaultdict
from itertools import permutations,product
from pathlib import Path
import argparse
import time

K=range(5)
J=range(6)
I=range(4)
G=tuple(p for p in permutations(K)
        if sum(p[i]>p[j] for i in K for j in K if i<j)%2==0)
H=tuple(g for g in G if g[0]==0)
rot=tuple(tuple((i+j)%5 for i in K) for j in K)
part=tuple(frozenset((frozenset((1,i)),frozenset(set(range(2,5))-{i}))) for i in (2,3,4))
edges=tuple(frozenset((i,j)) for i in range(1,5) for j in range(i+1,5))
def mul(p,q):
    return tuple(p[i] for i in q)
def image(p,g):
    return frozenset(g[x] for x in p)

def rho(h,kind):
    assert h[0]==0
    if kind==0:return tuple(J)
    if kind==1:return tuple(part.index(frozenset(image(p,h) for p in t)) for t in part)+(3,4,5)
    if kind==2:return tuple(h[i]-1 for i in range(1,5))+(4,5)
    if kind==3:
        z=rho(h,1)
        return z[:3]+tuple(3+j for j in z[:3])
    if kind==4:return tuple(edges.index(image(p,h)) for p in edges)
    raise ValueError(kind)

def action(g,kind):
    return tuple((g[i],rho(mul(rot[-g[i]],mul(g,rot[i])),kind)) for i in K)

def act(h,w):
    v=[-1]*len(w)
    for i,c in enumerate(w):
        j,r=h[i+1]
        v[j-1]=r[c]
    return tuple(v)

def actions(kind):
    rep={g:action(g,kind) for g in G}
    for a in G:
        for b in G:
            c=rep[mul(a,b)]
            for i in K:
                j,t=rep[b][i]
                k,u=rep[a][j]
                assert c[i]==(k,mul(u,t))
    return [rep[g] for g in H]

def line(w,i):
    return w[:i]+(6,)+w[i+1:]

def bits(mask):
    while mask:
        m=mask&-mask
        yield m.bit_length()-1
        mask-=m

class Cover:
    def __init__(self,kind,reduce=True):
        mats=actions(kind)
        byword={}
        words=[]
        cov=[]
        qid={}
        for w in product(J,repeat=4):
            if w in byword:continue
            orb=sorted(set(act(h,w) for h in mats))
            keys={line(x,i) for x in orb for i in I}
            valid=len(keys)==4*len(orb)
            for x in orb: byword[x]=len(words) if valid else -1
            if not valid:continue
            words.append(orb)
            cov.append(keys)
        # Group requests having identical candidate lists.
        ask={line(w,i):0 for w in product(J,repeat=4) for i in I}
        assert len(ask)==864
        for i,req in enumerate(cov):
            for k in req:
                ask[k]|=1<<i
        self.choices=sorted(set(ask.values()),key=int.bit_count)
        self.hit=[0]*len(words)
        self.ban=[0]*len(words)
        for j,m in enumerate(self.choices):
            for i in bits(m):
                self.hit[i]|=1<<j
                self.ban[i]|=m
        self.words=words
        self.count=self.nodes=self.leaves=0
        self.aut=[]
        if reduce:
            for p in permutations(J):
                if any(mul(p,m)!=mul(m,p) for m in {rho(g,kind) for g in H}):continue
                def f(w):return tuple(p[x] for x in w)
                z=[]
                for orb in words:
                    u={byword[f(w)] for w in orb}
                    assert len(u)==1 and -1 not in u
                    z.append(next(iter(u)))
                assert sorted(z)==list(range(len(words)))
                self.aut.append(tuple(z))
        self.kind=kind
        self.cache={}
        self.root=0
        self.comps=0

    def walk(self,need,left,taken):
        self.nodes+=1
        if not need:
            self.leaves+=1
            key=tuple(sorted(taken))
            if any(tuple(sorted(p[i] for i in key)) < key for p in self.aut):return
            w=sorted(x for i in key for x in self.words[i])
            assert len(w)==216
            for i in I:assert len({line(x,i) for x in w})==216
            self.count+=1
            yield "".join(str(x[3]) for x in w)
            return
        n=8
        for i in bits(need):
            u=self.choices[i]&left
            m=u.bit_count()
            if m<n:
                if not m:return
                n=m
                choices=u
                if m==1:break
        for k in bits(choices):
            taken.append(k)
            yield from self.walk(need^self.hit[k],left&~self.ban[k],taken)
            taken.pop()

    def run(self):
        yield from self.walk((1<<len(self.choices))-1,(1<<len(self.words))-1,[])

def main():
    p=argparse.ArgumentParser()
    p.add_argument("out",type=Path)
    p.add_argument("--kinds",type=int,nargs="+",default=list(range(5)))
    p.add_argument("--raw",action="store_true")
    args=p.parse_args()
    t=time.perf_counter()
    with args.out.open("w",encoding="ascii") as f:
        for k in args.kinds:
            c=Cover(k,not args.raw)
            print("kind",k,"variables",len(c.words),"constraints",len(c.choices),"aut",len(c.aut),
                  "by-size",sorted(Counter(m.bit_count() for m in c.choices).items()),flush=True)
            for s in c.run():
                print(k,s,file=f)
                if c.count%10000==0:
                    print(c.count,c.leaves,c.nodes,round(time.perf_counter()-t,2),flush=True)
            f.flush()
            print("result",k,c.count,c.leaves,c.nodes,round(time.perf_counter()-t,2),flush=True)

if __name__=="__main__":main()
