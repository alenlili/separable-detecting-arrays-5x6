"""One binary support and two independent linear nonvanishing problems.
Standard library. All field operations use integers and exact arithmetic.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path


def signs(bits):
    """Indices of set bits, from least to greatest."""
    while bits:
        t = bits & -bits
        yield t.bit_length()-1
        bits ^= t


def tadd(x, y):
    """Vector sum modulo 3. The pair of bitmaps marks +1 and -1."""
    a, b = x
    c, d = y
    i, j = ~(a | b), ~(c | d)
    return (a & j) | (c & i) | (b & d), (b & j) | (d & i) | (a & c)


def tneg(x):
    return x[1], x[0]


def ternary_forms(n, lines):
    pivots = {}
    for line in lines:
        w = sum(1 << i for i in line), 0
        while w != (0, 0):
            k = (w[0] | w[1]).bit_length()-1
            if (w[1] >> k) & 1:
                w = tneg(w)
            if k not in pivots:
                pivots[k] = w[0] ^ (1 << k), w[1]
                break
            a, b = pivots[k]
            w = tadd(w, (b, a | (1 << k)))
    values, free = [], []
    for k in range(n):
        if k in pivots:
            a, b = pivots[k]
            w = (0, 0)
            for i in signs(a):
                w = tadd(w, tneg(values[i]))
            for i in signs(b):
                w = tadd(w, values[i])
            values.append(w)
        else:
            values.append((1 << len(free), 0))
            free.append(k)
    for line in lines:
        s = (0, 0)
        for j in line:
            s = tadd(s, values[j])
        assert s == (0, 0)
    return values, free


def binary_forms(n, lines):
    pivots = {}
    for line in lines:
        v = sum(1 << i for i in line)
        while v:
            k = v.bit_length()-1
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    values, free = [], []
    for k in range(n):
        if k in pivots:
            v = 0
            for i in signs(pivots[k] ^ (1 << k)):
                v ^= values[i]
            values.append(v)
        else:
            values.append(1 << len(free))
            free.append(k)
    for line in lines:
        v = 0
        for i in line:
            v ^= values[i]
        assert not v
    return values, free


class Factor:
    """Coordinates in a line kernel, with a list of linear forms to be nonzero."""

    def __init__(self, area, lines, four, omit_zero):
        self.points = [i for i, a in enumerate(area) if a]
        n = len(self.points)
        idx = {k:i for i, k in enumerate(self.points)}
        self.lines = [tuple(idx[i] for i in line if area[i]) for line in lines]
        self.four = four
        self.q = 4 if four else 3
        if four:
            assert not omit_zero
            assert all(len(line) == 4 for line in self.lines)
            self.val, self.free = binary_forms(n, self.lines)
            self.avoid = {self.val[line[0]] ^ self.val[j]
                          for line in self.lines for j in line[1:]}
        else:
            assert all(len(line) == 3 or (omit_zero and len(line) == 2)
                       for line in self.lines)
            self.val, self.free = ternary_forms(n, self.lines)
            self.avoid = set()
            for line in self.lines:
                t = tadd(self.val[line[0]], tneg(self.val[line[1]]))
                self.avoid.add(min(t, tneg(t)))
        self.dim = len(self.free)
        self.impossible = (0 if four else (0, 0)) in self.avoid

    def display(self, name):
        print(name, "field", self.q, "points", len(self.points),
              "rank", len(self.points)-self.dim, "dimension", self.dim,
              "distinct tests", len(self.avoid), "zero test", self.impossible)

    def word(self, value, coeff):
        if self.four:
            w = 0
            for i in signs(value):
                w ^= coeff[i]
            return w
        return (sum(coeff[i] for i in signs(value[0])) -
                sum(coeff[i] for i in signs(value[1]))) % 3

    def decode(self, coeff):
        if len(coeff) != self.dim or not all(0 <= x < self.q for x in coeff):
            raise ValueError("coefficient outside the field or wrong length")
        if any(not self.word(v, coeff) for v in self.avoid):
            raise ValueError("a required nonzero test failed")
        ans = [self.word(v, coeff) for v in self.val]
        for line in self.lines:
            assert {ans[i] for i in line} == set(range(self.q-len(line), self.q))
        return ans

    def encode(self, vector):
        a = [vector[i] for i in self.points]
        b = [a[i] for i in self.free]
        if a != self.decode(b):
            raise ValueError("vector outside the line kernel")
        return b

    def first(self, limit=None):
        """Solve the nonvanishing tests by finite exhaustive branching.

        A node limit is optional. Exceeding it raises TimeoutError, never
        an infeasibility verdict. Search works in the prime field for q=3
        and in the additive two-bit representation for q=4.
        """
        self.nodes = 0
        if self.impossible:
            return None
        # Choose a basis of forms in which many tests are sparse.
        basis = {}
        remaining = []
        def plus(a, b):
            return a ^ b if self.four else tadd(a, b)
        def neg(a):
            return a if self.four else tneg(a)
        def supp(a):
            return a if self.four else a[0] | a[1]
        def minus(a, i):
            return not self.four and ((a[1] >> i) & 1)
        zero = 0 if self.four else (0, 0)
        for t in sorted(self.avoid, key=lambda a: (supp(a).bit_count(), a)):
            u, v = t, zero
            while supp(u):
                j = supp(u).bit_length()-1
                if j not in basis:
                    k = len(basis)
                    bit = (1 << k) if self.four else (1 << k, 0)
                    v = plus(bit, neg(v))
                    if minus(u, j):
                        u, v = neg(u), neg(v)
                    basis[j] = (u, v)
                    v = bit
                    break
                y, z = basis[j]
                if minus(u, j):
                    u, v = plus(u, y), plus(v, neg(z))
                else:
                    u, v = plus(u, neg(y)), plus(v, z)
            assert supp(v)
            remaining.append(v)
        # Variables in this basis are all nonzero. Any solution can be
        # scaled to start with 1. The first distinct GF(4) value can be 2.
        n = len(basis)
        buckets = [[] for i in range(n)]
        for v in remaining:
            j = supp(v).bit_length()-1
            if minus(v, j):
                v = neg(v)
            if supp(v).bit_count() > 1:
                buckets[j].append(v)
        z = [0]*n
        def walk(i, high):
            self.nodes += 1
            if limit is not None and self.nodes > limit:
                raise TimeoutError(f"undecided at {limit} nodes")
            if i == n:
                return True
            z[i] = 0
            mask = 2 if i == 0 else ((1 << self.q) - 2)
            if self.four and not high:
                mask &= 7
            for v in buckets[i]:
                h = self.word(v, z)
                mask &= ~(1 << (h if self.four else (-h) % 3))
                if not mask:
                    return False
            for h in signs(mask):
                z[i] = h
                if walk(i+1, high or h > 1):
                    return True
            return False
        if not walk(0, False):
            return None
        coeff = [0]*self.dim
        for j in sorted(basis):
            u, v = basis[j]
            a = self.word(v, z)
            b = self.word(u, coeff)
            coeff[j] = (a ^ b) if self.four else (a-b) % 3
        self.decode(coeff)
        return coeff

def drop(x, i):
    return x[:i] + x[i+1:]


class Geometry:
    def __init__(self, q, d):
        self.q = q
        self.d = d
        self.points = [p for p in product(range(q+1), repeat=d)
                       if p.count(q) <= 1]
        by = defaultdict(list)
        for j, p in enumerate(self.points):
            for i in range(d):
                by[(i, drop(p, i))].append(j)
        self.lines = list(map(tuple, by.values()))
        self.free = [i for i, p in enumerate(self.points) if q-1 not in p]
        self.pivots = []
        for j in sorted((i for i, p in enumerate(self.points) if q-1 in p),
                        key=lambda i: self.points[i].count(q-1)):
            p = self.points[j]
            i = p.index(q-1)
            self.pivots.append((j, tuple(v for v in by[(i, drop(p, i))] if v != j)))

    def expand(self, x):
        if len(x) != len(self.free) or any(i not in (0, 1) for i in x):
            raise ValueError("bad mask")
        b = [None]*len(self.points)
        for i, v in zip(self.free, x):
            b[i] = v
        for j, v in self.pivots:
            b[j] = self.q-2-sum(b[i] for i in v)
            if not 0 <= b[j] <= 1:
                raise ValueError("nonbinary forced value")
        if not all(sum(b[i] for i in line) == self.q-2 for line in self.lines):
            raise ValueError("incorrect line sum")
        return b

    def compress(self, b):
        x = [b[i] for i in self.free]
        if self.expand(x) != b:
            raise ValueError("wrong collection of points")
        return x

    def factors(self, b):
        # Last two ordinary output symbols are assigned to Y. The extra
        # value 0 in Y is a star. Colors of X are numbered from zero.
        assert self.q in (5, 6)
        self.compress(b)
        y = Factor([not v for v in b], self.lines, False, True)
        x = Factor(b, self.lines, self.q == 6, False)
        return x, y

    def rebuild(self, x, y, u, v):
        q = self.q
        w = [-1]*len(self.points)
        for i, a in zip(x.points, x.decode(u)):
            w[i] = a
        for i, a in zip(y.points, y.decode(v)):
            w[i] = q-3+a if a else q
        for line in self.lines:
            assert {w[i] for i in line} == set(range(len(line)))
        return [p+(c,) for p, c in zip(self.points, w) if q not in p and c != q]

    def prepare(self, rows):
        q, d = self.q, self.d
        rows = set(rows)
        assert len(rows) == (q-1)*q**(d-1)
        extended = dict((r[:-1], r[-1]) for r in rows)
        assert len(extended) == len(rows)
        for j in range(d+1):
            seen = {drop(r, j) for r in rows}
            assert len(seen) == len(rows)
            for p in product(range(q), repeat=d):
                if p not in seen:
                    w = p[:j]+(q,)+p[j:]
                    assert w[:-1] not in extended
                    extended[w[:-1]] = w[-1]
        assert len(extended) == len(self.points)
        vector = [extended[p] for p in self.points]
        for line in self.lines:
            assert {vector[i] for i in line} == set(range(len(line)))
        b = [int(i < q-2) for i in vector]
        c = [0 if i == q else i if i < q-2 else i-(q-3) for i in vector]
        x, y = self.factors(b)
        u, v = x.encode(c), y.encode(c)
        assert set(self.rebuild(x, y, u, v)) == rows
        return b, x, y, u, v


def q5example():
    return [p for p in product(range(5), repeat=5) if not sum(p) % 5
            and sum(i*j for i, j in enumerate(p)) % 5]


def localexample():
    s = Path(__file__).with_name("tri_reps.dat").read_text(encoding="ascii")
    t = s.splitlines()[0].split()[-1]
    assert len(t) == 720
    return [tuple(map(int, t[i:i+4])) for i in range(0, 720, 4)]


def check_small(f):
    # Independently count the nonvanishing assignments when feasible.
    if f.dim > 12:
        return
    k = 0
    for a in product(range(f.q), repeat=f.dim):
        if all(f.word(v, a) for v in f.avoid):
            f.decode(a)
            k += 1
    z = f.first()
    assert (z is not None) == (k > 0)
    print("small factor", f.q, "assignments", k, "nodes", f.nodes)


def check():
    for q, d, example in ((5, 4, q5example()), (6, 3, localexample())):
        geom = Geometry(q, d)
        b, x, y, u, v = geom.prepare(example)
        print("q", q, "d", d, "rows", len(example), "bits", len(geom.free))
        x.display("X")
        y.display("Y")
        check_small(x)
        check_small(y)
        for f, a in ((x, u), (y, v)):
            try:
                f.decode([0]*len(a))
            except ValueError:
                pass
            else:
                raise AssertionError("zero vector incorrectly accepted")
        # A changed free bit with the remaining points unchanged is invalid.
        k = geom.free[0]
        b[k] ^= 1
        try:
            geom.compress(b)
        except ValueError:
            pass
        else:
            raise AssertionError("bad support accepted")
        print("round trip passed, wrong coefficients and bad support rejected")
    # Small solvable and inconsistent systems for each of the two fields.
    for four, n in ((False, 3), (True, 4)):
        for m in (n, n+1):
            f = Factor([1]*m, list(combinations(range(m), n)), four, False)
            z = f.first()
            assert (z is None) == (n < m)
            check_small(f)
    geom = Geometry(6, 4)
    print("q 6 d 4 vertices", len(geom.points), "line lengths",
          dict(Counter(map(len, geom.lines))), "free bits", len(geom.free))
    assert len(geom.free) == 1125


def main():
    ap = ArgumentParser()
    ap.add_argument("--mask", type=Path, help="1125 free bits for the requested q=6 instance")
    ap.add_argument("--output", type=Path, help="solve both factors, write a complete table only on success")
    ap.add_argument("--limit", type=int, help="optional node budget for each factor")
    args = ap.parse_args()
    if args.mask is None:
        check()
        return
    geom = Geometry(6, 4)
    bits = list(map(int, "".join(args.mask.read_text(encoding="ascii").split())))
    b = geom.expand(bits)
    x, y = geom.factors(b)
    x.display("X")
    y.display("Y")
    if args.output:
        coeff = []
        for name, f in (("Y", y), ("X", x)):
            try:
                h = f.first(args.limit)
            except TimeoutError as e:
                print(name, e)
                return
            print(name, "nodes", f.nodes, "solved", h is not None)
            if h is None:
                print("This support has no completion.")
                return
            coeff.append(h)
        rows = geom.rebuild(x, y, coeff[1], coeff[0])
        assert len(rows) == 1080
        args.output.write_text("".join(",".join(map(str, r))+"\n" for r in rows),
                               encoding="ascii")
        print("written", args.output, len(rows))


if __name__ == "__main__":
    main()
