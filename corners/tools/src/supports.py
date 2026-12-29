"""Recover one legal 3-by-3 core from six supports, then attempt full completion.
Input: six rows of 270 digits (90 distinct ordinary triples), rows before columns.
The matching CSP uses exact 2-SAT after assigning any non-binary variables.
"""
from collections import Counter,defaultdict
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import sys
from fixtures import orig,rows,packed,aug,slice6
from replay import TMP
from corner import main as finish

def lines(p):
    for i in range(3):
        yield (i,p[:i]+p[i+1:])

def support(s):
    assert len(s)==270 and all(c in "012345" for c in s)
    a=set(rows(s,3));assert len(a)==90
    count=Counter(l for p in a for l in lines(p))
    assert len(count)==108 and set(count.values())=={2,3}
    for (i,z),c in count.items():
        if c==2:a.add(z[:i]+(6,)+z[i:])
    count=Counter(l for p in a for l in lines(p))
    assert len(a)==len(count)==144 and set(count.values())=={3}
    return a

def sat2(dom,edges):
    # A node represents a value. Its negation is the other value.
    # A duplicated singleton gets two Boolean encodings of the same assignment.
    keys=list(dom)
    ids={p:2*i for i,p in enumerate(keys)}
    pairs={p:(a[0],a[-1]) for p,a in dom.items()}
    size=2*len(keys);g=[[] for _ in range(size)];r=[[] for _ in range(size)]
    for p,q in edges:
        for i,a in enumerate(pairs[p]):
            for j,b in enumerate(pairs[q]):
                if a&b:
                    u=ids[p]+i;v=ids[q]+j
                    g[u].append(v^1);g[v].append(u^1)
                    r[v^1].append(u);r[u^1].append(v)
    order=[];seen=set()
    for root in range(size):
        if root in seen:continue
        st=[root]
        while st:
            u=st.pop()
            if u<0:order.append(~u);continue
            if u in seen:continue
            seen.add(u);st.append(~u);st.extend(g[u])
    comp=[-1]*size
    for c,u in enumerate(reversed(order)):
        if comp[u]>=0:continue
        st=[u]
        while st:
            v=st.pop()
            if comp[v]>=0:continue
            comp[v]=c;st.extend(r[v])
    if any(comp[i]==comp[i+1] for i in range(0,size,2)):return None
    return {p:pairs[p][int(comp[i]<comp[i+1])] for p,i in ids.items()}

def solve(data,stats):
    assert len(data)==6
    A,B=data[:3],data[3:]
    if Counter(p for a in A for p in a)!=Counter(p for b in B for p in b):return None
    by=defaultdict(list);dom={}
    for p in sorted(set.union(*A)):
        I=[i for i,a in enumerate(A) if p in a]
        J=[j for j,b in enumerate(B) if p in b]
        stats['t'+str(len(I))]+=1
        dom[p]=tuple(sum(1<<(3*i+j) for i,j in zip(I,w)) for w in permutations(J))
        for l in lines(p):by[l].append(p)
    assert len(by)==144
    edges=[e for L in by.values() for e in combinations(L,2)]
    adj=defaultdict(list)
    for p,q in edges:adj[p].append(q);adj[q].append(p)
    def search(d,work):
        while work:
            p=work.pop()
            for q in adj[p]:
                v=tuple(b for b in d[q] if any(not a&b for a in d[p]))
                if not v:return None
                if len(v)<len(d[q]):d[q]=v;work.append(q)
        p=min((p for p in d if len(d[p])>2),key=lambda t:len(d[t]),default=None)
        if p is None:
            stats["2sat"]+=1
            return sat2(d,edges)
        for a in d[p]:
            t=d.copy();t[p]=(a,);stats["branches"]+=1
            z=search(t,[p])
            if z is not None:return z
        return None
    v=search(dom,list(dom))
    if v is None:return None
    assert all(v[p] in dom[p] for p in v) and all(not v[p]&v[q] for p,q in edges)
    out=[]
    for i in range(9):
        full={p for p in dom if v[p]>>i&1}
        o={p for p in full if 6 not in p}
        assert aug(o,6)==full
        out.append(packed(o))
    return [out[i:i+3] for i in (0,3,6)]

def local(a,b):
    # Fill a single line with three labels per row and per column.
    def fill(k,rem):
        if k==3:return True
        for w in permutations(a[k]):
            if all(x in t for x,t in zip(w,rem)) and fill(k+1,[set(t)-{x} for x,t in zip(w,rem)]):return True
        return False
    return fill(0,b)

def test():
    for n in [6,7]:
        groups=defaultdict(list);freq=Counter()
        for v in combinations_with_replacement(combinations(range(n),3),3):
            groups[tuple(sum(i in t for t in v) for i in range(n))].append(v)
        for vs in groups.values():
            for a,b in combinations_with_replacement(vs,2):
                ok=local(a,b);nonempty=all(set(x)&set(y) for x in a for y in b)
                freq[ok,nonempty]+=1
        assert (freq[True,True],freq[False,False],freq[False,True])=={6:(3980,740,660),7:(28105,14210,5985)}[n]
        print("line length",n,dict(freq))
    u=rows((orig/'near5.dat').read_text().splitlines()[1].split()[-1])
    tab=slice6(u,0)
    def make(t):
        return support(''.join(tab[i] for i in t))
    for v,expected in [([(0,1,2),(1,3,4),(2,4,5)],True),
                       ([(0,1,2),(0,1,2),(0,3,4)],False),
                       ([(0,1,2)]*3,True)]:
        c=Counter();w=[make(t) for t in v]*2
        ans=solve(w,c);assert (ans is not None)==expected
        print("core",v,"found",expected,dict(c))
    # For a common labeled partition, a solution on just one line is also
    # sufficient: extend each label to the entire small table of that label.
    from random import Random
    rng=Random(718)
    deck=list(combinations(range(6),3));m={k:make(k) for k in deck}
    hist=Counter()
    for _ in range(70):
        a=rng.choices(deck,k=3)
        b=list(a)
        for i in range(5):
            x,y=rng.sample(range(3),2)
            d=sorted(set(b[x])-set(b[y]));e=sorted(set(b[y])-set(b[x]))
            if not d:continue
            j=rng.choice(d);k=rng.choice(e)
            b[x]=tuple(sorted((set(b[x])-{j})|{k}));b[y]=tuple(sorted((set(b[y])-{k})|{j}))
        ok=local(a,b);ans=solve([m[t] for t in a+b],Counter())
        assert ok==(ans is not None)
        hist[ok]+=1
    print("cross-check",dict(hist))

if __name__=='__main__':
    assert __debug__
    if len(sys.argv)==1:test()
    else:
        data=[support(x) for x in Path(sys.argv[1]).read_text().split()]
        stats=Counter();core=solve(data,stats)
        print("core stats",dict(stats))
        if core is None:print("No compatible core for the supplied supports.")
        else:
            TMP.mkdir(exist_ok=True,parents=True)
            from tempfile import NamedTemporaryFile
            with NamedTemporaryFile('w',dir=TMP,suffix='.txt',prefix='core_',delete=False) as f:
                for row in core:print(*row,file=f)
            print("one core",f.name,flush=True)
            sys.argv[1]=f.name
            finish()

