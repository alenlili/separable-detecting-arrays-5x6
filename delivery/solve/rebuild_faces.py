"""Recreate the three fixed inputs, in order, without changing the archive."""
from collections import Counter
from itertools import combinations
from itertools import permutations,product
from pathlib import Path
here=Path(__file__).resolve().parent
src=here/'origin'
def parse(filename):
 return [s.split() for s in (src/filename).read_text().splitlines()]
def decode(s):
 assert len(s)==720
 return [tuple(map(int,s[i:i+4]))for i in range(0,len(s),4)]
def expand(A):
 out=set(A)
 for i in range(4):
  q=set(product(range(6),repeat=3))-{w[:i]+w[i+1:]for w in A}
  out.update(v[:i]+(6,)+v[i:] for v in q)
 assert len(out)==324
 return out
def trans(A,p,s):
 return {tuple(s[i][w[p[i]]] for i in range(4)) for w in A}
def cases():
 rep=[expand(decode(s[-1]))for s in parse('k4rep.dat')]
 G=sorted([p+(6,) for p in permutations(range(6))],key=lambda q:any(q[i]%3!=q[i+3]%3 for i in range(3)))
 pairs=[]
 for v in parse('k4links.dat'):
  a,b,*t=map(int,v)
  A=rep[a]
  B=trans(rep[b],t[:4],[G[i] for i in t[4:]])
  assert not (A&B)
  pairs.append((A,B))
 for n,h in parse('k4holes.dat'):
  A,B=pairs[int(n)]
  H={p+(int(d),) for p,d in zip(product(range(6),repeat=3),h)}
  assert not ((A|B)&H)
  yield A,B,H
def encode(t):
 return ''.join(''.join(map(str,w))for w in sorted(t))
def rows(H):
 return [tuple(z for i,y,z in sorted(H) if i==x)for x in range(6)]
def profile(A):
 c=Counter()
 for i,j in combinations(range(6),2): c[sum(A[i][a]==A[j][b]and A[i][b]==A[j][a]for a,b in combinations(range(6),2))]+=1
 return tuple(sorted(c.items()))
def iso(A,B):
 if profile(A)!=profile(B):return
 s=set(B)
 for p in permutations(range(6)):
  P=[tuple(row[j]for j in p)for row in A]
  for r in B:
   g=dict(zip(P[0],r))
   if all(tuple(g[x]for x in row)in s for row in P[1:]):
    return ([B.index(tuple(g[x]for x in row))for row in P],[p.index(i)for i in range(6)],g)
def get(word):
 A=expand(decode(word))
 for p in permutations(range(4)):
  v={tuple(w[i]for i in p)for w in A}
  h={w[:3]for w in v if w[3]==6}
  g=iso(rows(h),target)
  if g:
   u={tuple(t if t==6 else q[t]for t,q in zip(w,g))+(w[-1],)for w in v}
   yield sorted(x for x in u if 6 not in x)

data=[]
for j,(a,b,h)in enumerate(cases()):
 if j not in (0,2):continue
 order=(0,1,2,3,4,5) if j==0 else (0,3,4,1,2,5)
 U,V=[{(order.index(x) if x<6 else 6,y,z)for w,x,y,z in c if w==0} for c in (a,b)]
 H={(w,order.index(x),y):z for w,x,y,z in h}
 data.append(' '.join((''.join(str(H[p])for p in product(range(6),repeat=3)),encode(U),encode(V))))

target=rows({p[1:] for p in next(cases())[2] if p[0]==0})
def find_control():
    for path in (here.parent/'moments_local_slices.dat', src/'k4rep.dat', here.parent/'tri_reps.dat'):
        for i,s in enumerate(path.read_text(encoding='ascii').splitlines()):
            sol=next(get(s.split()[-1]),None)
            if sol:
                print('control',path.name,i)
                return encode(sol)
    raise ValueError('missing control')
data.append(find_control())
assert data==(here/'faces.dat').read_text(encoding='ascii').splitlines()
print('verified all three input records')
