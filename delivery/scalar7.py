"""Exact scalar model over F_7 for the 1080-row question. Python standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
import argparse
import csv
import json

ORD = tuple(range(1, 7))
Q = tuple(range(7))


def at(v, i, b):
    return v[:i] + (b,) + v[i + 1:]


def line(v, i):
    return [at(v, i, z) for z in Q if z or v.count(0) == 0]


def words(k):
    return [v for v in product(Q, repeat=k) if v.count(0) <= 1]


class Scalar:
    def __init__(self, k):
        self.k = k
        self.points = words(k)
        self.free = [v for v in self.points if 6 not in v]
        self.pivots = []
        self.forms = {v: {v: 1} for v in self.free}
        for v in sorted(self.points, key=lambda x: x.count(6)):
            if v in self.forms:
                continue
            i = v.index(6)
            total = Counter()
            row = line(v, i)
            for w in row:
                if w != v:
                    total.update(self.forms[w])
            self.forms[v] = {w: -n % 7 for w, n in total.items() if n % 7}
            self.pivots.append(row)
        self.boundary = [at((1,) * k, i, 0) for i in range(k)]
        self.slices = [[(a,) + v for v in product(ORD, repeat=k - 1)] for a in ORD]
        self.target = (5 * 6 ** (k - 2)) % 7

    def all_lines(self):
        for i in range(self.k):
            for v in self.points:
                if v[i] == 6:
                    yield line(v, i)

    def audit(self):
        total = 0
        for L in self.all_lines():
            s = Counter()
            for v in L:
                s.update(self.forms[v])
            assert all(n % 7 == 0 for n in s.values())
            total += 1
        print(f"arity {self.k}, {len(self.points)} points, {len(self.free)} free, "
              f"{len(self.pivots)} selected of {total} lines")

    def evaluate(self, d):
        if len(d) != len(self.free) or set(d) - set(Q):
            raise ValueError("wrong number or range of coefficients")
        u = dict(zip(self.free, d))
        return {v: sum(u[w] * c for w, c in f.items()) % 7
                for v, f in self.forms.items()}

    def necessary(self, f):
        if not all(f[v] for v in self.boundary):
            return False
        return all(sum(pow(f[v], k, 7) for v in L) % 7 == 0
                   for k in (2, 3) for L in self.pivots)

    def residues(self, f):
        return [sum(pow(f[v], 6, 7) for v in S) % 7 for S in self.slices]

    def exact(self, f):
        return self.necessary(f) and self.residues(f) == [self.target] * 6

    def decode(self, d):
        f = self.evaluate(d)
        if not self.exact(f):
            raise ValueError("moment conditions failed")
        for L in self.all_lines():
            assert set(f[v] for v in L) == set(Q if len(L) == 7 else ORD)
        rows = [tuple(b - 1 for b in v + (f[v],))
                for v in product(ORD, repeat=self.k) if f[v]]
        verify_projection(self.k, rows)
        return rows

    def encode(self, rows):
        k = self.k
        verify_projection(k, rows)
        f = {v: 0 for v in product(ORD, repeat=k)}
        for row in rows:
            f[tuple(z + 1 for z in row[:-1])] = row[-1] + 1
        for i in range(k):
            for v in product(ORD, repeat=k):
                if v[i] == 1:
                    f[at(v, i, 0)] = -sum(f[at(v, i, b)] for b in ORD) % 7
        d = [f[v] for v in self.free]
        assert self.evaluate(d) == f and sorted(self.decode(d)) == sorted(rows)
        return d

    def export(self, file):
        pos = {v: i for i, v in enumerate(self.points)}
        ind = {v: i for i, v in enumerate(self.free)}
        def ids(row):
            return [pos[v] for v in row]
        data = dict(points=self.points, free=ids(self.free),
                    forms=[sorted((ind[u], a) for u, a in self.forms[v].items())
                           for v in self.points],
                    exponents=[2, 3], zero_sum_lines=list(map(ids, self.pivots)),
                    nonzero=ids(self.boundary), sixth_power_target=self.target,
                    sixth_power_sets=list(map(ids, self.slices)))
        file.write_text(json.dumps(data, separators=(",", ":")), encoding="ascii")


def verify_projection(k, rows):
    if len(rows) != 5 * 6 ** (k - 1) or any(len(r) != k + 1 or
            any(a not in range(6) for a in r) for r in rows):
        raise ValueError("wrong array dimensions or alphabet")
    for s in (k - 1, k):
        for I in combinations(range(k + 1), s):
            counts = Counter(tuple(r[i] for i in I) for r in rows)
            if s == k - 1 and (len(counts) != 6 ** s or set(counts.values()) != {5}):
                raise ValueError("unequal small projections")
            if s == k and len(counts) != len(rows):
                raise ValueError("repeated projection")


def read(path):
    with path.open(encoding="ascii", newline="") as f:
        return [tuple(map(int, r)) for r in csv.reader(f)]


def controls(model):
    bags = list(combinations_with_replacement(Q, 7))
    good = [b for b in bags if all(sum(x ** j for x in b) % 7 == 0 for j in (1, 2, 3))]
    assert len(bags) == 1716 and set(good) == {Q} | {(a,) * 7 for a in Q}
    print(f"{len(bags)} multisets: 1 permutation multiset, {len(good)-1} constants")
    b = Scalar(3)
    b.audit()
    rows = read(Path(__file__).with_name("s3_180.csv"))
    for j in range(4):
        permuted = [r[:j] + r[j + 1:] + (r[j],) for r in rows]
        d = b.encode(permuted)
        assert sorted(b.decode(d)) == sorted(permuted)
    print("positive control: four choices of output, 180 rows recovered")
    k = model.k
    for v in (0, 1):
        def form(x):
            return (sum(prod(x[:i] + x[i + 1:]) for i in range(k)) + v * prod(x)) % 7
        f = model.evaluate(list(map(form, model.free)))
        assert all(f[x] == form(x) for x in model.points)
        assert model.necessary(f) and not model.exact(f)
        constant = sum(len(set(f[w] for w in L)) == 1 for L in model.all_lines())
        assert constant == 4 * (30 + v)
        print(f"negative control b={v}: {constant} constant lines, residues {model.residues(f)}")
    assert not model.exact(model.evaluate([0] * len(model.free)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--encode", type=Path, nargs=2, metavar=("CSV", "VALUES"))
    g.add_argument("--decode", type=Path, nargs=2, metavar=("VALUES", "CSV"))
    g.add_argument("--export", type=Path)
    a = p.parse_args()
    m = Scalar(4)
    m.audit()
    if a.encode:
        values = m.encode(read(a.encode[0]))
        a.encode[1].write_text("".join(map(str, values)) + "\n", encoding="ascii")
    elif a.decode:
        v = "".join(a.decode[0].read_text(encoding="ascii").split())
        rows = m.decode(list(map(int, v)))
        with a.decode[1].open("w", encoding="ascii", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
    else:
        controls(m)
        if a.export:
            m.export(a.export)


if __name__ == "__main__":
    main()
