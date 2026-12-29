"""Binary critical number for the 1,080-row problem. No external packages."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
from split import Geometry


def parity(v):
    return v.bit_count() & 1


def vector(columns, u):
    return sum(parity(a & u) << i for i, a in enumerate(columns))


def xor(seq):
    t = 0
    for j in seq:
        t ^= j
    return t


def rank(words):
    basis = {}
    for x in words:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def rank_four(p):
    """Output a four-bit symbol. The coordinate order is high bit first."""
    k = sum(x // 3 for x in p if x != 6)
    z = [x % 3 for x in p if x != 6]
    if 6 in p:
        return 8 | (k % 2 << 2) | xor(x+1 for x in z)
    u = xor(x+1 for x in z) if k % 2 else 1+sum(z) % 3
    return (k % 2 << 3) | (comb(k, 2) % 2 << 2) | u


class Problem:
    def __init__(self):
        geo = self.g = Geometry(6, 4)
        self.dim = len(geo.free) + 1
        val = [0]*len(geo.points)
        for i, j in enumerate(geo.free, 1):
            val[j] = 1 << i
        for j, rest in geo.pivots:
            val[j] = xor(val[i] for i in rest) ^ int(len(rest) == 5)
        edges = []
        for line in geo.lines:
            assert xor(val[i] for i in line) == (len(line) == 6)
            edges.extend(val[i] ^ val[j] for i, j in combinations(line, 2))
        assert 0 not in edges
        assert len(edges) == len(set(edges)) == 24624
        assert rank(edges) == self.dim == 1126
        self.vectors = val
        self.edges = edges

    def encode(self, v, target, d):
        inputs = [target]+[v[j] for j in self.g.free]
        coeff = [sum(((a >> r) & 1) << i for i, a in enumerate(inputs))
                 for r in range(d)]
        assert [vector(coeff, w) for w in self.vectors] == v
        return coeff

    def check(self):
        v = [rank_four(p) for p in self.g.points]
        s = self.encode(v, 4, 4)
        for line in self.g.lines:
            values = [v[i] for i in line]
            assert 0 not in values and len(set(values)) == len(line)
            assert xor(values) == (0 if len(line) == 7 else 4)
        histogram = Counter(vector(s, w) for w in self.edges)
        assert not histogram[0] and rank(s) == 4
        assert set(histogram) == set(range(1, 16))
        print("ambient dimension", self.dim, "edges", len(self.edges),
              "distinct", len(set(self.edges)), "rank", rank(self.edges))
        print("four-bit line sums and distinctness", len(self.g.lines),
              "nonzero vertices", len(v))
        print("counts for images 1..15", *(histogram[i] for i in range(1, 16)))
        # Two-bit prefixes. The last bit must solve one linear system.
        best = min(histogram.values())
        for t in range(1, 16):
            assert histogram[t] >= best > 0
        print("fewest collisions projecting these four bits to three", best)
        for u, v in combinations(range(1, 16), 2):
            a = xor(s[i] for i in range(4) if u >> i & 1)
            b = xor(s[i] for i in range(4) if v >> i & 1)
            if self.third(a, b) is not None:
                print("a three-bit solution was found for masks", u, v)
                return [a, b, self.third(a, b)]
        print("all 105 independent pairs in the displayed span failed to extend")
        return None

    def third(self, a, b):
        """Return one completing linear form, or None with no node cutoff."""
        basis = {}
        for w in self.edges:
            if parity(a & w) or parity(b & w):
                continue
            x, c = w, 1
            while x:
                i = x.bit_length()-1
                if i not in basis:
                    basis[i] = (x, c)
                    break
                z, t = basis[i]
                x ^= z
                c ^= t
            else:
                if c:
                    return None
        h = 0
        for i in sorted(basis):
            x, c = basis[i]
            if parity(x & h) != c:
                h |= 1 << i
        assert all(vector([a, b, h], w) for w in self.edges)
        return h

    def decode(self, s):
        if len(s) != 3 or any(x < 0 or x >= (1 << self.dim) for x in s):
            raise ValueError("three 1126-bit binary forms required")
        if not all(vector(s, w) for w in self.edges):
            raise ValueError("some edge has zero image")
        v = [vector(s, w) for w in self.vectors]
        h = vector(s, 1)
        assert h and all(1 <= a <= 7 for a in v)
        colors = [x for x in range(1, 8) if x != h]
        for line in self.g.lines:
            assert {v[j] for j in line} == (set(range(1, 8))
                                           if len(line) == 7 else set(colors))
        rows = [p + (colors.index(a),) for p, a in zip(self.g.points, v)
                if 6 not in p and a != h]
        assert len(rows) == 1080
        self.g.prepare(rows)
        return rows


def main():
    p = ArgumentParser()
    p.add_argument("--export", type=Path, help="binary vectors as hexadecimal integers")
    p.add_argument("--forms", type=Path, help="two or three hexadecimal linear forms")
    p.add_argument("--out", type=Path, help="CSV destination for a verified solution")
    args = p.parse_args()
    g = Problem()
    coeff = g.check()
    if args.export:
        args.export.write_text("".join(f"{w:x}\n" for w in g.edges), encoding="ascii")
    if args.forms:
        coeff = [int(s, 16) for s in args.forms.read_text(encoding="ascii").split()]
        if len(coeff) == 2:
            c = g.third(*coeff)
            if c is None:
                print("this pair has no completion")
                return
            coeff.append(c)
    if coeff:
        rows = g.decode(coeff)
        print("solution", len(rows), "rows")
        if args.out:
            args.out.write_text("".join(",".join(map(str, r))+"\n" for r in rows),
                                encoding="ascii")
        else:
            print("linear forms", *(f"{x:x}" for x in coeff))


if __name__ == "__main__":
    main()
