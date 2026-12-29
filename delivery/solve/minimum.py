"""Small positive membership sets that force the three initial planes."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from argparse import ArgumentParser
from supports import A, Q, examples, halves, layers, one_colour, unroll, validate, read


def fill(s):
    # The union of two matchings in a 7 by 7 plane avoids the *-* corner.
    if len(s)!=10:
        return None
    u = set(s)
    for j in (0,1):
        for i in A:
            k = sum(p[j]==i for p in s)
            if k not in (1,2):
                return None
            if k==1:
                u.add((i,6) if j==0 else (6,i))
    return frozenset(u)


def word(points):
    return "".join("".join(map(str,p)) for p in sorted(points))


def generate(h,t):
    H = layers(h)
    T = layers(t)

    @lru_cache(None)
    def variants(i,removed):
        # Exactly the indicated points of the target are absent.
        return tuple(z for a in combinations(sorted(Q-H[i]-T[i]),len(removed))
                     if (z:=fill((T[i]-removed)|set(a))) is not None)

    def alternative(r):
        lost = layers(r)
        for a,b,c in product(*(variants(i,lost[i]) for i in range(3))):
            if a&b&c:
                continue
            for u,v in halves(unroll((a,b,c))):
                for x in one_colour(u,H):
                    for y in one_colour(v,H):
                        if not x&y:
                            assert t-(x|y)==r
                            return x,y
        return None

    # A larger deletion containing a witnessed ambiguity cannot be unique.
    prev = {frozenset()}
    pool = sorted(t)
    for k in range(1,len(t)+1):
        good = set()
        for r in combinations(pool,k):
            if any(frozenset(s) not in prev for s in combinations(r,k-1)):
                continue
            witness = alternative(frozenset(r))
            if witness:
                yield witness
            else:
                good.add(frozenset(r))
        if not good:
            break
        if k==1:
            pool = sorted(set().union(*good))
        prev = good


def verify(h,t,rows):
    # Lower bound by explicit alternatives, no reliance on the generator's pruning.
    defects = []
    for x,y in rows:
        validate(x)
        validate(y)
        assert not (x&y or x&h or y&h)
        r = t-(x|y)
        assert r
        defects.append(r)
    must = set().union(*(r for r in defects if len(r)==1))
    pool = sorted(t-must)
    assert len(defects)==35 and len(must)==20
    best = []
    for k in range(len(pool)+1):
        best = [must|set(z) for z in combinations(pool,k)
                if all(r & (must|set(z)) for r in defects)]
        if best:
            break
    selected, = best
    assert len(selected)==24
    # Upper bound by enumerating only masks containing the selected observations.
    H = layers(h)
    lists = []
    for i,s in enumerate(layers(selected)[:3]):
        lists.append([m for a in combinations(sorted(Q-H[i]-s),10-len(s))
                      if (m:=fill(s|set(a))) is not None])
    masks = []
    for a,b,c in product(*lists):
        if not a&b&c:
            w = unroll((a,b,c))
            if next(halves(w),None):
                masks.append(w)
    target = unroll([fill(s) for s in layers(t)[:3]])
    assert masks==[target] and len(list(halves(target)))==1
    print("witnesses",len(defects),"forced singletons",len(must),
          "minimum",len(selected),"plane lists",list(map(len,lists)),"compatible",len(masks))
    print("selected",word(selected))
    return selected


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--save",type=Path)
    ap.add_argument("--read",type=Path)
    args = ap.parse_args()
    _,h,x,y = examples()[0][1]
    t = {p for p in x|y if p[0]<3 and 6 not in p}
    assert len(t)==30
    if args.read:
        pairs = [tuple(read(token,3) for token in s.split())
                 for s in args.read.read_text(encoding="ascii").splitlines()]
    else:
        pairs = list(generate(h,t))
    verify(h,t,pairs)
    if args.save:
        args.save.write_text("".join(word(x)+" "+word(y)+"\n" for x,y in pairs),encoding="ascii")

