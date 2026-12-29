"""Partial arrays over five letters with at least 121 rows and strength three at most one."""
from itertools import product, permutations, combinations
from collections import Counter

F = range(5)
I = range(4)
W = list(product(F,repeat=4))
P = list(permutations(F))

def synd(r):
    return sum(r) % 5, sum((j+1)*x for j,x in enumerate(r)) % 5

def distance(a,b):
    return sum(x!=y for x,y in zip(a,b))

def tag(a):
    return sum(1<<(25*k+5*a[i]+a[j]) for k,(i,j) in enumerate(combinations(I,2)))

def reduced():
    L=[]
    def visit(a):
        if len(a)==5:
            L.append(tuple(x for row in a for x in row))
            return
        for p in P:
            if all(all(x!=y for x,y in zip(p,t)) for t in a):
                visit(a+[p])
    visit([tuple(F)])
    simple=[q for q in L if q[::5]==tuple(F)]
    assert (len(L),len(simple))==(1344,56)
    return {(a,b) for a in simple for b in L if len(set(zip(a,b)))==25}

C = [a for a in W if synd(a)==(0,0)]
assert len(C)==25
def normalized():
    """Models for the two squares are x+y and x+k*y, k = 2,3,4."""
    targets=set()
    for k in (2,3,4):
        # First identify this pair with the linear code C.
        T=sorted((x,y,(x+y)%5,(x+k*y)%5) for x,y in product(F,repeat=2))
        found=False
        for p in permutations(I):
            for scale in product(range(1,5),repeat=3):
                m=(1,)+scale
                if all(synd(tuple(r[j]*m[i] for i,j in enumerate(p)))==(0,0)
                       for r in T):
                    found=True
                    break
            if found:break
        assert found
        for tr in P:
            if tr[0]!=0:continue
            # Relabel x and y by the same tr, then normalize output 2.
            a=tuple(tr[(tr.index(x)+tr.index(y))%5] for x,y in product(F,repeat=2))
            b=tuple(tr[(tr.index(x)*pow(k,-1,5)+tr.index(y))%5] for x,y in product(F,repeat=2))
            targets.add((a,b))
    return targets

def partial(E,need):
    slots=[]
    byword=[tag(a) for a in E]
    for k in range(150):
        slots.append(sum(1<<i for i,m in enumerate(byword) if m>>k&1))
    allow=[sum(1<<j for j,m in enumerate(byword) if not m&n) for n in byword]
    out=[]
    def rec(active,t):
        if len(t)==need:
            out.append(t)
            return
        d=need-len(t)
        best=(26,1000)
        for i in range(6):
            z=0
            o=1000
            for j in range(i*25,(i+1)*25):
                v=active&slots[j]
                if not v:continue
                z+=1
                if v.bit_count()<o:
                    u=v
                    o=v.bit_count()
            if z<d:return
            if (z,o)<best:
                best=(z,o)
                chosen=u
        left=chosen
        while left:
            v=left&-left
            h=v.bit_length()-1
            rec(active&allow[h],t+(h,))
            left-=v
        if best[0]>d:rec(active&~chosen,t)
    rec((1<<len(E))-1,())
    return [tuple(E[j] for j in t) for t in out]

def homogeneous(x):
    return len({synd(u) for u in x})==1

def verify():
    A=normalized()
    B=reduced()
    print("Normalized orthogonal pairs",len(A),len(B))
    assert A==B
    E=[p for p in W if min(distance(p,c) for c in C)>=2]
    assert len(E)==200
    assert all(bool(a)^bool(b) for a,b in map(synd,E))
    full=partial(E,25)
    assert len(full)==8 and all(homogeneous(t) for t in full)
    almost=partial(E,24)
    mis=[x for x in almost if not homogeneous(x)]
    def proj(x):
        return {(k,p[:k]+p[k+1:]) for p in x for k in I}
    sets=[proj(x) for x in almost]
    hist=Counter()
    for x in mis:
        M=proj(x)
        hist[sum(M.isdisjoint(y) for y in sets)]+=1
    assert (len(almost), len(mis)) == (250,50) and hist == {0:50}
    print("Four columns, 25,24, nonparallel 24, compatible 24",len(full),len(almost),len(mis),hist)
    for n in (2,3):
        for T in combinations(range(1,5),n):
            S=[v for v in E if synd(v)[0]==0 and synd(v)[1] in T]
            result=partial(S,20+n)
            assert len(result)==(4600 if n==2 else 900)
            assert all(homogeneous(t) for t in result)
            print(T,20+n,len(result),"all in one coset")


def ordinary(text):
    assert len(text)==720 and set(text)<=set("012345")
    a={tuple(map(int,text[i:i+4])) for i in range(0,720,4)}
    assert len(a)==180
    for n,count in [(2,5),(3,1)]:
        for cols in combinations(I,n):
            c=Counter(tuple(v[j] for j in cols) for v in a)
            assert set(c.values())=={count}
    return a

def read_clean(path):
    row=(path/'root5.dat').read_text().splitlines()[32].split()
    assert row[:4]==["32","13","600","20"]
    assert row[-1]==''.join(str(sum(x)%5) for x in product(F,repeat=3))
    for stem,expected in [('u5case_32',(49200,111,61,0)),('five_full_32',(292240,536,304,3))]:
        res=[s for s in (path/(stem+'.log')).read_text().splitlines() if s.startswith("result ")]
        assert len(res)==1 and tuple(map(int,res[0].split()[1:]))==(32,)+expected
        data=(path/(stem+'.dat')).read_text().splitlines()
        assert len(data)==expected[-1]
        for line in data:
            table=ordinary(line.split()[-1])
            a=[v for v in table if 5 not in v]
            assert len(a)==90 and all((x+y+z-t)%5==0 for x,y,z,t in a)
            yield { (x,y,z,5 if t==5 else -t%5) for x,y,z,t in table }

def find_forms(raw):
    result=set()
    for a in raw:
        for p in permutations(I):
            q={tuple(v[t] for t in p) for v in a}
            for k in range(1,5):
                prepared=[tuple(k*b%5 if b<5 else 5 for b in u) for u in q]
                inside={z for z in prepared if 5 not in z}
                for b in W:
                    if sum(b)%5 or any(tuple((z[j]-b[j])%5 for j in I) not in inside for z in C):
                        continue
                    result.add(frozenset(tuple((a+b[j])%5 if a<5 else 5
                                      for j,a in enumerate(u)) for u in prepared))
    return result

def faces(forms):
    ans={}
    for i in F:
        order=[(i+k)%5 for k in range(1,5)]
        block={j:set() for j in order}
        for t in forms:
            sheet=[tuple(0 if j==i else u[order.index(j)] for j in F) for u in t]
            for j in order:
                T=frozenset(v for v in sheet if not v[j])
                assert len(T)==30
                block[j].add(T)
        for j in order:ans[i,j]=block[j]
    return ans

def cross(forms):
    T=faces(forms)
    for i,j in combinations(F,2):
        assert len(T[i,j])==len(T[j,i])==100
        assert T[i,j].isdisjoint(T[j,i]),(i,j)
    print("4-column forms:",len(forms),"faces per ordered pair:",[len(T[0,j]) for j in range(1,5)])
    print("10 position pairs, no common 30-row face")


# In a slice at the complete value x in position i, a possible exception
# comes from one missing row p by replacing its i-th coordinate by x.
# Put columns in order of their offsets from i.
A = [p for p in product(F, repeat=5)
     if sum(p) % 5 == sum(j*v for j,v in enumerate(p)) % 5 == 0]
BASE = (0, 0, 4, 2)


def patterns_at(i, x, keep):
    """Images of a subset of the deleted words after normalizing a pivot."""
    images = []
    for p in keep:
        k = pow(x-p[i], -1, 5)
        for m in (1,2,3,4):
            cols = [(i + t*m) % 5 for t in (1,2,3,4)]
            part = [tuple((k*(u[c]-p[c])+b)%5 for c,b in zip(cols, BASE))
                    for u in keep]
            assert all(synd(a)[0] and not synd(a)[1] for a in part)
            images.append("".join(str(d) for a in sorted(part) for d in a))
    return min(images)


def short_patterns():
    choices = [p for p in A if p[0]!=0]
    base = (4,)+BASE
    return {patterns_at(0,0,(base,p)) for p in choices if p!=base}


def check_large(known):
    checked = hard = 0
    for z in combinations(A[1:],3):
        S=(A[0],)+z
        checked+=1
        ls=[{p[i] for p in S} for i in F]
        good=sum(len(l)<4 for l in ls)
        if good>=2:continue
        hard+=1
        for i,l in enumerate(ls):
            if len(l)!=4:continue
            x=10-sum(l)
            if all(patterns_at(i,x,d) in known for n in (3,4) for d in combinations(S,n)):
                good+=1
                if good>=2:break
        assert good>=2,S
    assert (checked, hard)==(310124, 2164)
    print("Translated sets of four, and sets needing sizes 3 or 4:", checked,hard)


def check_records(path,keys):
    totals=Counter()
    for word in keys:
        lines=(path/f"giv_{word}.log").read_text().splitlines()
        counts=[]
        for j in range(5):
            t=lines[j].split()
            assert int(t[0])==j and t[1]=="fixed" and t[3]=="size"
            assert int(t[2])==sum(int(c)==j for c in word[::4])
            counts.append(int(t[4]))
        h=lines[-1].split()
        assert h[:5]==["pattern",word,"interval","0",str(counts[0])]
        assert h[5:14:2]==["edges","cd","quints","got","checked"]
        assert h[12]=="0" and h[13:15]==["checked",str(counts[0])]
        assert not (path/f"giv_{word}.dat").read_bytes().strip()
        n=len(word)//4
        totals[n,"patterns"]+=1
        totals[n,"first"]+=counts[0]
        totals[n,"triples"]+=int(h[6])
        totals[n,"five"]+=int(h[10])
    expected = [(1,11896,11823102,0), (21,131493,43609070,8),
                (31,74030,5390552,0), (20,28008,579385,0)]
    for n, correct in enumerate(expected, 1):
        computed = tuple(totals[n,k] for k in ("patterns","first","triples","five"))
        assert computed == correct
        print("errors, forms, first, triples, five", n, *computed)


def main():
    from argparse import ArgumentParser
    from pathlib import Path
    if not __debug__: raise RuntimeError("keep assertions enabled")
    ap=ArgumentParser()
    ap.add_argument('folder',type=Path)
    ap.add_argument('--patterns-only', action='store_true')
    args=ap.parse_args()
    path=args.folder
    runs=(Path(__file__).with_name("deltas5.dat")).read_text(encoding="utf-8-sig").split()
    keys=set(runs)
    assert len(keys)==len(runs)
    assert {u for u in keys if len(u)<=8}==short_patterns()|{"0042"}
    assert all(len(t) in (4,8,12,16) for t in keys)
    check_large(keys)
    if args.patterns_only:return
    check_records(path, runs)
    verify()
    forms=find_forms(list(read_clean(path)))
    assert len(forms)==100
    cross(forms)
if __name__=="__main__":main()
