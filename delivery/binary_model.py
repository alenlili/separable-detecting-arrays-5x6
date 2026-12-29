"""Exact binary polynomial model for the five-column problem (standard library)."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path


def insist(condition, message):
    if not condition:
        raise ValueError(message)


def projection(t, i):
    return t[:i] + t[i+1:]


class Model:
    """The color is 0 for the last star, and 1..q for its ordinary values."""

    def __init__(self, q=6):
        insist(q in [5, 6], "use q=5 or q=6")
        self.q = q
        self.pivot = q-1
        self.points = [v for v in product(range(q+1), repeat=4) if v.count(q) <= 1]
        self.index = {v: i for i, v in enumerate(self.points)}
        self.lines = []
        along = {}
        for i in range(4):
            for r in product(range(q+1), repeat=3):
                if r.count(q) > 1:
                    continue
                seq = [self.index[r[:i]+(a,)+r[i:]] for a in range(q+1-r.count(q))]
                along[i, r] = len(self.lines)
                self.lines.append(seq)
        self.free = [k for k, v in enumerate(self.points) if self.pivot not in v]
        self.step = []
        self.reduced = []
        self.constant = [0]*len(self.points)
        self.linear = [0]*len(self.points)
        for b, k in enumerate(self.free):
            self.linear[k] = 1 << b
        for k in sorted(range(len(self.points)), key=lambda j: self.points[j].count(self.pivot)):
            v = self.points[k]
            if self.pivot not in v:
                continue
            i = v.index(self.pivot)
            line = along[i, projection(v, i)]
            self.step.append((k, line))
            self.reduced.append(line)
            self.constant[k] = 1
            for u in self.lines[line]:
                if u != k:
                    self.constant[k] ^= self.constant[u]
                    self.linear[k] ^= self.linear[u]
        self.target = {mask: sum((a & mask) == mask for a in range(1, q+1)) % 2
                       for mask in range(1, 8)}
        # Check all coefficients in every line, including those eliminated.
        for seq in self.lines:
            c = m = 0
            for k in seq:
                c ^= self.constant[k]
                m ^= self.linear[k]
            insist((c, m) == (1, 0), "invalid affine reduction")
        insist(len(set(self.reduced)) == len(self.step), "repeated pivot line")
        self.bit_sum = self.target[1] + 2*self.target[2] + 4*self.target[4]

    def report(self):
        print("q", self.q, "vertices", len(self.points), "lines", len(self.lines),
              "rank", len(self.step), "free words", len(self.free),
              "binary variables", len(self.free)*3,
              "quadratics", 3*len(self.step), "cubics", len(self.step))

    def expand(self, core):
        insist(len(core) == len(self.free), "wrong number of three-bit entries")
        colors = [-1]*len(self.points)
        for k, c in zip(self.free, core):
            insist(isinstance(c, int) and 0 <= c < 8, "entries must be in 0..7")
            colors[k] = c
        for k, line in self.step:
            c = self.bit_sum
            for u in self.lines[line]:
                if u != k:
                    insist(colors[u] >= 0, "unassigned dependency")
                    c ^= colors[u]
            colors[k] = c
        return colors

    def equations(self, colors, reduced=True):
        lines = self.reduced if reduced else range(len(self.lines))
        masks = [3, 5, 6, 7] if reduced else range(1, 8)
        for i in lines:
            for mask in masks:
                if sum((colors[u] & mask) == mask for u in self.lines[i]) % 2 != self.target[mask]:
                    raise ValueError(f"equation failed at line {i}, mask {mask}")

    def decode(self, core):
        colors = self.expand(core)
        self.equations(colors)
        self.equations(colors, reduced=False)
        for i, seq in enumerate(self.lines):
            expected = list(range(0 if len(seq) > self.q else 1, self.q+1))
            insist(sorted(colors[u] for u in seq) == expected, f"color condition at {i}")
        rows = [t+(c-1,) for t, c in zip(self.points, colors) if self.q not in t and c]
        verify(rows, self.q)
        return rows

    def encode(self, rows):
        q = self.q
        verify(rows, q)
        extended = {r[:4]: r[4]+1 for r in rows}
        for i in range(5):
            covered = {projection(r, i) for r in rows}
            for h in set(product(range(q), repeat=4)) - covered:
                w = h[:i] + (q,) + h[i:]
                insist(w[:4] not in extended, "projection duplicated")
                extended[w[:4]] = 0 if w[4] == q else w[4]+1
        insist(set(extended) == set(self.points), "incomplete star extension")
        colors = [extended[x] for x in self.points]
        core = [colors[i] for i in self.free]
        insist(self.expand(core) == colors, "extension roundtrip failed")
        return core

    def write(self, file):
        # Each variable x[3*i+j] is bit j (least significant first) of free word i.
        forms = []
        for c, mask in zip(self.constant, self.linear):
            terms = []
            while mask:
                terms.append((mask & -mask).bit_length()-1)
                mask &= mask-1
            forms.append([c*self.bit_sum, terms])
        data = {"q": self.q, "free_words": [self.points[k] for k in self.free],
                "vertices": self.points, "forms": forms, "line_masks": self.target,
                "pivot_lines": [self.lines[i] for i in self.reduced]}
        file.write_text(json.dumps(data, separators=(",", ":"))+"\n", encoding="ascii")


def verify(rows, q):
    insist(len(rows) == (q-1)*q**3, "bad row count")
    insist(all(len(r) == 5 and all(0 <= x < q for x in r) for r in rows), "bad symbol")
    for idx in combinations(range(5), 3):
        c = Counter(tuple(r[i] for i in idx) for r in rows)
        insist(len(c) == q**3 and set(c.values()) == {q-1}, "bad triple count")
    for i in range(5):
        insist(len({projection(r, i) for r in rows}) == len(rows), "duplicate quadruple")


def distributions(n, k):
    if k == 1:
        yield (n,)
    else:
        for j in range(n+1):
            for v in distributions(n-j, k-1):
                yield (j,) + v


def selftest():
    for q in [5, 6]:
        model = Model(q)
        model.report()
        for n in [q, q+1]:
            allowed = []
            total = 0
            for v in distributions(n, 8):
                total += 1
                if all(sum(v[j] for j in range(8) if (j & mask) == mask) % 2 == target
                       for mask, target in model.target.items()):
                    allowed.append(v)
            insist(total == comb(n+7, 7), "distribution count")
            insist(allowed == [(n-q,)+(1,)*q+(0,)*(7-q)], "local characterization")
            print("line length", n, "distributions", total, "allowed", allowed[0])
    example = [r for r in product(range(5), repeat=5)
               if sum(r) % 5 == 0 and sum(i*x for i, x in enumerate(r)) % 5]
    small = Model(5)
    test = small.encode(example)
    insist(small.decode(test) == example, "positive control failure")
    print("q=5 positive control reconstructed", len(example), "rows")
    bad = test[:]
    bad[0] = 7
    try:
        small.decode(bad)
    except ValueError as err:
        insist("equation failed" in str(err), "unexpected rejection")
        print("damaged control rejected")
    else:
        raise ValueError("invalid control was accepted")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--export", type=Path)
    parser.add_argument("--decode", nargs=2, type=Path, metavar=("DIGITS", "CSV"))
    parser.add_argument("--encode", nargs=2, type=Path, metavar=("CSV", "DIGITS"))
    args = parser.parse_args()
    selftest()
    m = Model(6)
    if args.export:
        m.write(args.export)
    if args.decode:
        src, dst = args.decode
        core = [int(a) for a in "".join(src.read_text(encoding="ascii").split())]
        rows = m.decode(core)
        dst.write_text("".join(",".join(map(str, w))+"\n" for w in rows), encoding="ascii")
    if args.encode:
        src, dst = args.encode
        rows = [tuple(map(int, r.split(","))) for r in src.read_text(encoding="ascii").splitlines()]
        dst.write_text("".join(map(str, m.encode(rows)))+"\n", encoding="ascii")


if __name__ == "__main__":
    main()
