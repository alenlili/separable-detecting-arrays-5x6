"""Independent tail check on saved selectors (standard-library Python)."""
from collections import Counter,defaultdict
from itertools import product, combinations, permutations
from replay import D,O,catalog

def colorable(V):
    lines=defaultdict(list)
    pts=sorted(V)
    for j,t in enumerate(pts):
        for i in range(3):
            lines[i,t[:i]+t[i+1:]].append(j)
    assert len(pts)==len(lines)==144 and all(len(l)==3 for l in lines.values())
    # Select the first of the three color classes by exact cover, then the
    # remaining pairs must have an alternating 2-coloring.
    ls=list(lines.values())
    masks=[sum(1<<p for p in l) for l in ls]
    conflict=[0]*144
    for l,m in zip(ls,masks):
        for p in l:conflict[p]|=m
    def bip(sol):
        adj=[[] for _ in pts]
        for l in ls:
            p,q=[v for v in l if not (sol>>v&1)]
            adj[p].append(q);adj[q].append(p)
        seen={}
        for p in range(144):
            if p in seen:continue
            seen[p]=0;stack=[p]
            while stack:
                u=stack.pop()
                for v in adj[u]:
                    if v in seen:
                        if seen[v]==seen[u]:return False
                    else:
                        seen[v]=1-seen[u];stack.append(v)
        return True
    def rec(todo,allowed,sol):
        if not todo:return bip(sol)
        m=min((l&allowed for l in todo),key=int.bit_count)
        while m:
            p=m&-m;m^=p
            if rec([l for l in todo if not l&p],allowed&~conflict[p.bit_length()-1],sol|p):
                return True
        return False
    u=ls[0][0]
    return rec([l for l in masks if not (l>>u&1)],((1<<144)-1)&~conflict[u],1<<u)
def augment(R):
    assert len(R)==90
    P=set(R)
    for i in range(3):
        c=Counter(t[:i]+t[i+1:] for t in R)
        assert len(c)==36 and set(c.values())=={2,3}
        for t,v in c.items():
            if v==2:P.add(t[:i]+(6,)+t[i:])
    return P
def main():
    # Independent positive examples are ordinary cells on the first three levels.
    u=(O/'delivery'/'tri_reps.dat').read_text().splitlines()
    for k in (0,15,71):
        s=u[k].split()[-1]
        assert colorable(augment({tuple(map(int,s[i+1:i+4])) for i in range(0,720,4) if int(s[i])<3}))
    raw=catalog();ctr=Counter();seen=set();tests=0
    with raw.open('rb') as f:
        for line in (D/'half18.txt').read_text().splitlines():
            tag,st,mark=line.split()
            i=int(st);ctr[i]+=1
            assert tag=='half' and len(mark)==216 and mark[0]=='0' and set(mark)=={'0','1'}
            assert (i,mark) not in seen
            seen.add((i,mark))
            f.seek(i*216);r=f.read(216)
            rows=[t+(x-48,) for t,x in zip(product(range(6),repeat=3),r)]
            A={t for t,c in zip(rows,mark) if c=='1'}
            assert len(A)==108
            for p,q in combinations(range(4),2):
                cnt=Counter((t[p],t[q]) for t in A)
                assert len(cnt)==36 and set(cnt.values())=={3}
            for e in range(4):
                # Both sides are required, so either orientation can reject.
                R={t[:e]+t[e+1:] for t in A if t[e]!=0}
                assert not colorable(augment(R))
                tests+=1
    assert len(seen)==44
    print('catalog IDs',sorted(ctr.items()),'rejected',tests,'controls 3')
if __name__=='__main__':main()

