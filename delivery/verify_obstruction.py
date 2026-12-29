"""Independent verifier for the one partially specified binary split, Python 3.10+."""
from itertools import combinations, product
from pathlib import Path
from collections import defaultdict

BASE = Path(__file__).resolve().parent


def data(name):
    return (BASE / name).read_text("ascii").strip()


def positions(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1


def eliminate(rows):
    # Least-bit pivots. Augmented rows put a possible constant in the top bit.
    basis = {}
    for x in rows:
        while x:
            j = (x & -x).bit_length()-1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return basis


def nullspace(cols, rows):
    piv = eliminate(rows)
    w = []
    for j in range(cols):
        if j not in piv:
            z = 1 << j
            for i in sorted(piv, reverse=True):
                if (piv[i] & z).bit_count() & 1:
                    z |= 1 << i
            assert all(not ((r & z).bit_count()%2) for r in rows)
            w.append(z)
    assert len(piv)+len(w)==cols
    return w


def check_separate(x, c, space, lines):
    # Verify the individual alternating systems using the actual bases.
    k = len(space)
    val = [sum((z>>i&1)<<j for j,z in enumerate(space)) for i in range(len(x))]
    assert all(val[i] for i,t in enumerate(x) if t!=str(1-c))
    def rows():
        for ln in lines:
            v = [val[i] for i in ln if x[i]!=str(1-c)]
            assert len(v)==len(set(v))
            for a,b in combinations([val[i] for i in ln if x[i]==str(c)],2):
                s = 1 << (k*(k-1)//2)
                for j in range(1,k):
                    m = (a if b>>j&1 else 0) ^ (b if a>>j&1 else 0)
                    s ^= (m & ((1<<j)-1)) << (j*(j-1)//2)
                yield s
    piv = eliminate(rows())
    assert k*(k-1)//2 not in piv
    return len(piv)


def main():
    codes = data("cycle.hole")
    assert len(codes)==216
    hole = {q+(int(d),) for q,d in zip(product(range(6),repeat=3),codes)}
    assert all(0<=x<6 for p in hole for x in p)
    assert all(len({p[:j]+p[j+1:] for p in hole})==216 for j in range(4))
    points = [p for p in product(range(7),repeat=4) if p not in hole and p.count(6)<=1]
    x = data("open.mask")
    assert len(x)==len(points)==1944 and set(x)==set("01?") and x.count("?")==246
    axes = defaultdict(list)
    for i,p in enumerate(points):
        for j in range(4):
            axes[j,p[:j]+p[j+1:]].append(i)
    lines = list(axes.values())
    assert len(lines)==1296 and all(len(L)==6 for L in lines)
    lm = [sum(1<<i for i in L) for L in lines]
    assert len(eliminate(lm))==1035
    # Check there is no additive binary labelling even on the specified parts
    # of any of the four star faces.
    for j in range(4):
        eq = [(int(c)<<24) | sum(1<<(6*d+t) for d,t in enumerate(p) if t<6)
              for p,c in zip(points,x) if p[j]==6 and c!='?']
        assert 24 in eliminate(eq)
    # The 16 box indicators form a basis of the unknown-only nullspace.
    records = data("boxes.dat").splitlines()
    b = records[0]
    assert len(b)==1944 and set(b)==set("01")
    assert all(t=='?' or t==d for t,d in zip(x,b))
    assert all(sum(int(b[i]) for i in L)==3 for L in lines)
    boxes = []
    for line in records[1:]:
        t = set(map(int,line.split()))
        assert len(t)==16 and all(0<=i<len(b) and x[i]=='?' for i in t)
        assert all(len({points[i][j] for i in t})==2 for j in range(4))
        assert all(sum(1-2*int(b[i]) for i in L if i in t)==0 for L in lines)
        boxes.append(t)
    assert len(boxes)==16 and len(set().union(*boxes[:15]))==240
    assert sorted(len(a & boxes[15]) for a in boxes[:15])==[0]*13+[2,8]
    assert len(eliminate(sum(1<<i for i in t) for t in boxes))==16
    assert len(eliminate(lm + [1<<i for i,c in enumerate(x) if c!='?']))==1944-16
    print("valid line-count extensions",2**15+2**13)
    # The bases are recomputed independently. Bit j of a basis word records
    # its evaluation on point j.
    spaces = [nullspace(1944,lm + [1<<i for i,v in enumerate(x) if v==str(1-c)])
              for c in (0,1)]
    assert list(map(len,spaces))==[66,66]
    print("dimensions",list(map(len,spaces)))
    print("separate alternating ranks",
          [check_separate(x,c,space,lines) for c,space in enumerate(spaces)])
    # Collect the linear arguments of each Q in the sum of the displayed
    # certificate equations. Q_1(u+v)+Q_1(u)+Q_1(v) is its polarization.
    terms = [[],[]]
    cert = data("obstruction.dat").splitlines()
    assert len(cert)==1525 and len(cert)%2
    for record in cert:
        kind,*args = record.split()
        ids = list(map(int,args))
        if kind=='P':
            i, = ids
            assert 0<=i<1944
            for z in terms:
                z.append(1<<i)
        elif kind=='L':
            j, = ids
            assert 0<=j<1296
            terms[0].extend(1<<i for i in lines[j])
        else:
            assert kind=='E'
            i,j = ids
            assert 0<=i<j<1944
            assert sum(p!=q for p,q in zip(points[i],points[j]))==1
            u,v = 1<<i,1<<j
            terms[0].append(u|v)
            terms[1].extend((u,v,u|v))
    for w,ts in zip(spaces,terms):
        # All diagonal and off-diagonal monomial coefficients must cancel.
        images = [sum(((z & t).bit_count()%2)<<j for j,t in enumerate(ts)) for z in w]
        assert all((u & v).bit_count()%2==0 for u in images for v in images)
    print("coupled contradiction",len(cert),"equations, all coefficients zero, RHS odd")


if __name__ == "__main__":
    main()

