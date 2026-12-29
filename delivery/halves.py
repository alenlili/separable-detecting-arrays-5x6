"""Half-colouring and rank-two lifting for q=6. Pure Python 3.10+."""
from itertools import combinations, product
from collections import defaultdict
from pathlib import Path
import argparse
import csv


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def binary(n, rows):
    """Return affine forms (coefficients, constant) on a free basis, or None."""
    piv = {}
    for x, rhs in rows:
        while x:
            j = x.bit_length() - 1
            if j not in piv:
                piv[j] = (x ^ (1 << j), rhs)
                break
            y, a = piv[j]
            x ^= y | (1 << j)
            rhs ^= a
        else:
            if rhs:
                return None
    expr, free = [], []
    for j in range(n):
        if j not in piv:
            expr.append((1 << len(free), 0))
            free.append(j)
        else:
            x, v = piv[j]
            c = 0
            for i in bits(x):
                z, w = expr[i]
                c ^= z
                v ^= w
            expr.append((c, v))
    return expr, free


def evaluate(forms, z):
    return [(z & f).bit_count() % 2 ^ c for f, c in forms]


def without(p, i):
    return p[:i] + p[i + 1:]


class Domain:
    def __init__(self, hole, d=4):
        self.d = d
        self.hole = set(hole)
        if (len(self.hole) != 6**(d-1) or
            any(len(p) != d or not all(0 <= x < 6 for x in p) for p in hole) or
            any(len({without(p, j) for p in hole}) != len(hole) for j in range(d))):
            raise ValueError("bad Latin hole")
        self.points = [p for p in product(range(7), repeat=d)
                       if p.count(6) <= 1 and p not in self.hole]
        self.n = len(self.points)
        self.index = {p:j for j,p in enumerate(self.points)}
        by = defaultdict(list)
        for j,p in enumerate(self.points):
            for i in range(d):
                by[i,without(p,i)].append(j)
        self.lines = list(map(tuple, by.values()))
        assert all(len(line) == 6 for line in self.lines)
        self.m = len(self.lines)
        assert self.m * 6 == self.n * d
        self.masks = [sum(1 << j for j in line) for line in self.lines]
        self.parity, self.free = binary(self.n, ((x, 1) for x in self.masks))
        if d == 4:
            assert (self.n, self.m, len(self.free)) == (1944, 1296, 909)

    def expand(self, code):
        if len(code) != len(self.free) or set(code)-set("01"):
            raise ValueError("invalid free code")
        x = sum((c == '1') << i for i,c in enumerate(code))
        return evaluate(self.parity, x)

    def encode(self, f):
        code = ''.join(str(f[i]) for i in self.free)
        if self.expand(code) != list(f):
            raise ValueError("bad parity")
        return code

    def balanced(self, f):
        return len(f) == self.n and all(c in (0,1) for c in f) and all(
            sum(f[i] for i in line) == 3 for line in self.lines)

    def decode(self, colours):
        assert len(colours) == self.n
        for line in self.lines:
            assert {colours[i] for i in line} == set(range(6))
        result = [p + (colours[i],) for i,p in enumerate(self.points) if 6 not in p]
        assert len(result) == 5 * 6**(self.d - 1)
        for cols in combinations(range(self.d+1), self.d):
            assert len({tuple(p[i] for i in cols) for p in result}) == len(result)
        for cols in combinations(range(self.d+1), self.d-1):
            h = defaultdict(int)
            for p in result:
                h[tuple(p[i] for i in cols)] += 1
            assert len(h) == 6**(self.d-1) and set(h.values()) == {5}
        return result


def kernel(b, allowed):
    """Point evaluations in the shortened binary line kernel, zeros outside."""
    keep = sum(1 << i for i in allowed)
    rows = [(x & keep, 0) for x in b.masks]
    rows.extend((1 << i, 0) for i in range(b.n) if i not in allowed)
    v, free = binary(b.n, rows)
    a = [x for x,c in v]
    assert not any(c for x,c in v)
    return a, len(free)


def wedge(x, y):
    """Coefficient vector for the alternating product of two linear forms."""
    v = 0
    for i in bits(x | y):
        z = (y if x >> i & 1 else 0) ^ (x if y >> i & 1 else 0)
        v ^= (z & ((1 << i)-1)) << (i*(i-1)//2)
    return v


def alternating_test(b, f, colour, a):
    # Check consistency only. A solution of rank greater than two is inconclusive.
    piv = {}
    for line in b.lines:
        known = [i for i in line if f[i] == colour]
        for i,j in combinations(known, 2):
            x, bit = wedge(a[i], a[j]), 1
            while x:
                k = x.bit_length()-1
                if k not in piv:
                    piv[k] = x, bit
                    break
                u, z = piv[k]
                x ^= u
                bit ^= z
            if not x and bit:
                return False
    return True


def monomials(x):
    """Linear coefficients first in each triangular block, then mixed terms."""
    v = 0
    for i in bits(x):
        v |= ((x & ((1 << i)-1)) * 2 + 1) << (i*(i+1)//2)
    return v


def coupled(b, f, forms, dims):
    """Linear consequences of the two quadratic forms. No rank assumptions."""
    a, c = forms
    offset = dims[0]*(dims[0]+1)//2
    qa = [monomials(x) for x in a]
    qc = [monomials(x) << offset for x in c]
    piv = {}
    def reduce(x, rhs):
        while x:
            k = x.bit_length()-1
            if k not in piv:
                break
            y, d = piv[k]
            x ^= y
            rhs ^= d
        return x, rhs

    def add(x):
        z, t = reduce(x,1)
        if z:
            piv[z.bit_length()-1] = z,t
        return z or not t

    def stats(why):
        return why,len(piv),offset+dims[1]*(dims[1]+1)//2

    for i in range(b.n):
        if not add(qa[i] ^ qc[i]):
            return stats("point")
    for line in b.lines:
        u = 0
        for i in line:
            u ^= qa[i]
        if not add(u):
            return stats("line")
    for line in b.lines:
        for i,j in combinations(line,2):
            # Q_0(a_i+a_j)+B_1(c_i,c_j)=1
            x = monomials(a[i]^a[j])
            if c[i] and c[j]:
                x ^= (monomials(c[i]^c[j]) << offset) ^ qc[i] ^ qc[j]
            if not add(x):
                return stats("pair")
    for i,v in enumerate(f):
        if v < 0:
            x,t = reduce(qa[i],0)
            if not x:
                f[i] = 1-t
    return stats(None)


def close(b, initial, exterior=72, joint=72):
    """Return (fixed values, reason, two kernel dimensions). -1 is unknown."""
    f = list(initial)
    if len(f) != b.n or set(f) - {-1,0,1}:
        raise ValueError("bad partial mask")
    while True:
        changed = False
        for line in b.lines:
            for c in (0,1):
                n = sum(f[i] == c for i in line)
                if n > 3:
                    return f, "capacity", ()
                if n == 3:
                    for i in line:
                        if f[i] == -1:
                            f[i] = 1-c
                            changed = True
        if changed:
            continue
        dims, forms = [], []
        for c in (0,1):
            allowed = {i for i in range(b.n) if f[i] != 1-c}
            a, k = kernel(b, allowed)
            dims.append(k)
            forms.append(a)
            if k < 2:
                return f, "dimension", tuple(dims)
            excluded = set()
            for line in b.lines:
                where = {}
                for i in line:
                    if i in allowed:
                        if not a[i]:
                            excluded.add(i)
                        if a[i] in where:
                            excluded.update((i, where[a[i]]))
                        where[a[i]] = i
            if any(f[i] == c for i in excluded):
                return f, "equal evaluations", tuple(dims)
            if excluded:
                for i in excluded:
                    f[i] = 1-c
                changed = True
                break
            if k <= exterior and not alternating_test(b, f, c, a):
                return f, "alternating", tuple(dims)
        if not changed and max(dims) <= joint:
            before = f.count(-1)
            why,_,_ = coupled(b,f,forms,dims)
            if why:
                return f,"coupled " + why,tuple(dims)
            changed = f.count(-1) < before
        if not changed:
            return f, None, tuple(dims)


def _cover(data, force):
    """Input forms have the constant term in bit 0. Branch only in colour bit 0."""
    pivots = []
    while True:
        if not force:
            if not data:
                ans = [1,1]
                break
            # Both coordinates are still free at every unresolved point.
            x = min(t[0] for t in data)
            for bit in (0,1):
                ans = _cover(data, [(0,x ^ bit)])
                if ans is not None:
                    break
            if ans is None:
                return None
            break
        side, eq = force.pop()
        if eq < 2:
            if eq:
                return None
            continue
        mask = 1 << (eq.bit_length()-1)
        pivots.append((side,mask,eq ^ mask))
        force = [(s,e ^ eq if s==side and e & mask else e) for s,e in force]
        rest = set()
        for a,b in data:
            if side == 0 and a & mask:
                a ^= eq
            if side == 1 and b & mask:
                b ^= eq
            if a == 1 or b == 1:
                continue
            if a == 0:
                force.append((1,b ^ 1))
            elif b == 0:
                force.append((0,a ^ 1))
            else:
                rest.add((a,b))
        data = rest
    for side,mask,eq in reversed(pivots):
        if (ans[side] & eq).bit_count() % 2:
            ans[side] |= mask
    return ans


def lift(b, support, maxdim=None):
    """Exact test. Enumerate the first bit after fixing the first line."""
    a, k = kernel(b, support)
    if k < 2 or any(not a[i] for i in support):
        return None
    if maxdim is not None and k > maxdim:
        raise TimeoutError("kernel dimension exceeds the requested bound")
    assert k*3**b.d <= len(support)*2**b.d
    i, j, _ = [i for i in b.lines[0] if i in support]
    # Fix the first three colours to (1,0), (0,1), (1,1).
    if a[i] == a[j]:
        return None
    data = {(a[v] << 1, a[v] << 1) for v in support}
    force = [(0,2*a[i]+1),(0,2*a[j]),(1,2*a[i]),(1,2*a[j]+1)]
    ans = _cover(data,force)
    if ans is None:
        return None
    x,y = [v >> 1 for v in ans]
    labels = {v: (a[v]&x).bit_count()%2 + 2*((a[v]&y).bit_count()%2) - 1
              for v in support}
    for line in b.lines:
        assert {labels[j] for j in line if j in support} == {0,1,2}
    return labels


def solve(b, f, maxdim=None):
    if not b.balanced(f):
        raise ValueError("not three points of each kind per line")
    z = [-1] * b.n
    for c in (0,1):
        vals = lift(b, {i for i in range(b.n) if f[i] == c}, maxdim)
        if vals is None:
            return None
        for i,v in vals.items():
            z[i] = v+3*c
    return b.decode(z)


def read_hole(s):
    if len(s) != 216 or not set(s) <= set("012345"):
        raise ValueError("expected 216 digits for the Latin cube")
    return {x+(int(c),) for x,c in zip(product(range(6),repeat=3),s)}


def text(path):
    return "".join(Path(path).read_text(encoding="ascii").split())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("hole", help="216 digits, first three inputs in lexical order")
    p.add_argument("mask", help="909 free bits or 1944 chars with ? marking unknown")
    p.add_argument("--out")
    p.add_argument("--limit", type=int, help="only try exact lifts up to this dimension")
    q = p.parse_args()
    b = Domain(read_hole(text(q.hole)))
    u = text(q.mask)
    f = b.expand(u) if len(u) == len(b.free) else [
        {'?':-1,'0':0,'1':1}[c] for c in u]
    v, reason, dims = close(b, f)
    print("known before, after", b.n-f.count(-1), b.n-v.count(-1),
          "dimensions", dims)
    if reason:
        print("REJECT this mask:", reason)
    elif -1 in v:
        print("partial mask undecided")
    else:
        try:
            ans = solve(b,v,q.limit)
        except TimeoutError as err:
            print("undecided:", err)
            return
        if ans is None:
            print("REJECT this mask: no rank-two lift")
        else:
            print("solution verified", len(ans))
            if q.out:
                with open(q.out, "w", encoding="ascii", newline="") as stream:
                    csv.writer(stream).writerows(ans)


if __name__ == "__main__":
    main()

