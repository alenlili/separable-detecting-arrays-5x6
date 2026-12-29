"""At most one binary dependency survives the repeated cyclic words.

This proof uses no data files. Indices are zero based. The letter
representing the star is chosen separately after taking orbits.
"""
from collections import Counter
from itertools import permutations, product

ALPHABET = range(7)

def shifts(w):
    return tuple(w[i:]+w[:i] for i in range(5))

def canonical(w):
    return min(shifts(w))

def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low

WORDS = [v for v in permutations(ALPHABET,5) if v == canonical(v)]
INDEX = {v:i for i,v in enumerate(WORDS)}
WINDOWS = list(permutations(ALPHABET,4))
H = [sum(1 << INDEX[canonical(w+(x,))] for x in ALPHABET if x not in w)
     for w in WINDOWS]

def kernel():
    pivots = {}
    for z in H:
        while z:
            k = z.bit_length()-1
            if k not in pivots:
                pivots[k] = z
                break
            z ^= pivots[k]
    assert len(pivots)==484
    basis = []
    for i in range(len(WORDS)):
        if i in pivots:
            continue
        z = 1 << i
        for k in sorted(pivots):
            if (pivots[k]&z).bit_count() & 1:
                z |= 1 << k
        assert all((r&z).bit_count() in (0,2) for r in H)
        basis.append(z)
    assert len(basis)==20
    return basis

def span(basis):
    vectors = [0]
    for z in basis:
        vectors += [v^z for v in vectors]
    return vectors

def small_differences():
    basis = kernel()
    left,right = span(basis[:10]),span(basis[10:])
    return {u^v for u in left for v in right if 0 < (u^v).bit_count() <= 200}

def representatives(pool):
    # S7 generators and a generator of the nonzero changes of step.
    maps = []
    for s in [(1,0,2,3,4,5,6),(1,2,3,4,5,6,0)]:
        maps.append([1 << INDEX[canonical(tuple(s[i] for i in w))] for w in WORDS])
    maps.append([1 << INDEX[canonical(tuple(w[2*i%5] for i in range(5)))] for w in WORDS])
    for p in maps:
        assert len(set(p))==504
    while pool:
        z = min(pool)
        pool.remove(z)
        orbit = [z]
        for w in orbit:
            indices = list(bits(w))
            for p in maps:
                v = sum(p[i] for i in indices)
                if v in pool:
                    orbit.append(v)
                    pool.remove(v)
        assert 20160 % len(orbit)==0
        yield z,len(orbit)

def touched(z):
    assert all((r&z).bit_count() in (0,2) for r in H)
    used = {w for w,r in zip(WINDOWS,H,strict=True) if r&z}
    assert len(used)*2 == z.bit_count()*5
    return used

def latin_bound(used,s):
    for a in ALPHABET:
        if a==s:
            continue
        others = [i for i in ALPHABET if i!=a]
        for gap in (1,2):
            allowed = []
            for x,y,z in permutations(others,3):
                w = (a,a,x,y,z) if gap==1 else (a,x,a,y,z)
                t = w+w
                # The two windows obtained by deleting one of the two a's.
                if t[1:5] not in used and t[gap+1:gap+5] not in used:
                    allowed.append((x,y,z))
            for d in range(3):
                if len({v[:d]+v[d+1:] for v in allowed})<14:
                    return 'P'
            for omit in others:
                if omit!=s and sum(omit not in v for v in allowed)<2:
                    return 'L'
    return None

def one_letter(used,s,a,b):
    """Relax to covering only windows with at least two a's.

    Each solution gives a signature on the six windows with two a's
    and two b's. Only the indicated primary windows are constrained.
    """
    assert len({a,b,s})==3
    demand = {w:0 for w in product(ALPHABET,repeat=4) if w.count(s)<=1 and w.count(a)>=2}
    shared = sorted(w for w in demand if w.count(b)==2)
    assert len(shared)==6
    picks = []
    for v in product(ALPHABET,repeat=4):
        w = (a,)+v
        if w.count(s)>1 or w.count(a)<2:
            continue
        turns = shifts(w)
        if min(t for t in turns if t[0]==a)!=w:
            continue
        blocks = {t[:4] for t in turns}
        if not blocks.isdisjoint(used):
            continue
        for h in blocks:
            if h in demand:
                demand[h] |= 1<<len(picks)
        picks.append(w)
    by = list(demand.values())
    cover,conflicts = [0]*len(picks),[0]*len(picks)
    for k,choices in enumerate(by):
        for i in bits(choices):
            cover[i] |= 1<<k
            conflicts[i] |= choices
    marks = [1<<i if w.count(b)>=2 else 0 for i,w in enumerate(picks)]
    records = {}
    nodes = leaves = 0
    def dfs(unmet,avail,selected):
        nonlocal nodes,leaves
        nodes += 1
        if not unmet:
            leaves += 1
            rows = [picks[i] for i in bits(selected)]
            labels = {t[:4]:t[4] for w in rows for t in shifts(w) if t[:4] in shared}
            code = tuple(labels[k] for k in shared)
            # Cross-check the signature against the sets of entire cyclic words.
            normal = tuple(sorted(canonical(w) for w in rows))
            assert normal==tuple(sorted({canonical(v+(x,)) for v,x in zip(shared,code,strict=True)}))
            assert records.setdefault(code,normal)==normal
            return
        best = 8
        for k in bits(unmet):
            candidates = by[k]&avail
            size = candidates.bit_count()
            if not size:
                return
            if size<best:
                best,branch = size,candidates
        for i in bits(branch):
            assert cover[i]&unmet==cover[i]
            dfs(unmet^cover[i],avail&~conflicts[i],selected|marks[i])
    dfs((1<<len(by))-1,(1<<len(picks))-1,0)
    return nodes,leaves,records

def classify(z,used,s):
    weight = z.bit_count()
    # Exceptional dependency. Its support is every ordinary distinct cycle.
    if not any(s in w for w in used):
        assert z==sum(1<<i for i,w in enumerate(WORDS) if s not in w)
        assert len(used)==360 and weight==144
        return 'H',0
    value = latin_bound(used,s)
    if value:
        return value,0
    a,b = [i for i in ALPHABET if i!=s][:2]
    if weight==144 and s==6:
        a,b = 0,3
    nodes,count,first = one_letter(used,s,a,b)
    if not count:
        return 'A',nodes
    other,leaves,second = one_letter(used,s,b,a)
    assert set(first).isdisjoint(second)
    assert set(first.values()).isdisjoint(second.values())
    assert (count,leaves,len(first),len(second))==(144,144,26,26)
    print('intersection',a,b,s,count,leaves,len(first),len(second),0)
    return 'B',nodes+other

def main():
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    assert (len(WORDS),len(H))==(504,840)
    pool = small_differences()
    sizes = Counter(z.bit_count() for z in pool)
    assert sizes=={144:217,168:960,192:2835,200:2520}
    print('rank 484 dimension 20 small',sorted(sizes.items()))
    total = cases = 0
    for k,(z,n) in enumerate(representatives(pool)):
        total += n
        cases += 1
        used = touched(z)
        results = [classify(z,used,s) for s in ALPHABET]
        print(k,z.bit_count(),n,''.join(r for r,_ in results),sum(v for _,v in results),hex(z))
    assert (cases,total)==(13,6532)
    print('PASS distinct',total,cases)

if __name__=='__main__':
    main()
