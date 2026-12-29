"""Recover an array from the rows avoiding the last ordinary symbol in all five columns."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from pathlib import Path
import argparse

I = tuple(range(5))


class Impossible(ValueError):
    pass


def change(w, i, x):
    return w[:i] + (x,) + w[i+1:]


def project(w, i):
    return w[:i] + w[i+1:]


def check(rows, q):
    if len(rows) != (q-1)*q**3 or len(set(rows)) != len(rows):
        raise ValueError("size or repetition")
    if any(len(w) != 5 or any(x not in range(q) for x in w) for w in rows):
        raise ValueError("alphabet")
    for i in I:
        if len({project(w, i) for w in rows}) != len(rows):
            raise ValueError("repeated 4-tuple")
    for inds in combinations(I, 3):
        c = Counter(tuple(w[i] for i in inds) for w in rows)
        if len(c) != q**3 or set(c.values()) != {q-1}:
            raise ValueError("wrong triple counts")


def blocks(q):
    e = q-1
    for t in range(1, 6):
        for s in combinations(I, t):
            for a in product(range(e), repeat=5-t):
                f = iter(a)
                yield tuple(e if i in s else next(f) for i in I), s


def counts(core, q):
    """Count legal augmented words when the deleted symbol and the star are merged."""
    e = q-1
    if len(core) != len(set(core)) or any(len(w) != 5 or any(x not in range(e) for x in w)
                                        for w in core):
        raise ValueError("core must consist of different words on the first q-1 symbols")
    b = {w: 1 for w in core}
    for w, s in blocks(q):
        k = len(s)
        z = k - sum(b.get(change(w, s[0], x), 0) for x in range(e))
        if not 0 <= z <= k:
            raise Impossible(f"block {w} has impossible count {z}")
        if z:
            b[w] = z
    return b


def components(e, b, i):
    """Vertices are length-five words whose only merged entry is at i."""
    vertices = {w for w in b if w[i] == e and w.count(e) == 1}
    graph = {w: [] for w in vertices}
    for j in I:
        if j == i:
            continue
        seen = {}
        for w in vertices:
            key = project(w, j)
            if key in seen:
                v = seen[key]
                if v is None:
                    raise Impossible("a line has more than two vertices")
                graph[w].append(v)
                graph[v].append(w)
                seen[key] = None
            else:
                seen[key] = w
    sides = {}
    for w in sorted(vertices):
        if w in sides:
            continue
        sides[w] = 0
        queue = [w]
        for v in queue:
            for u in graph[v]:
                if u not in sides:
                    sides[u] = 1 - sides[v]
                    queue.append(u)
                elif sides[u] == sides[v]:
                    raise Impossible(f"odd cycle at column {i}")
        yield {u: sides[u] for u in queue}


# An integer affine form is a pair (constant, coefficient dictionary).
ZERO = (0, {})


def minus(c, terms):
    coefs = defaultdict(int)
    for a, m in terms:
        c -= a
        for j, d in m.items():
            coefs[j] -= d
    return c, {j: d for j, d in coefs.items() if d}


def value(form, bits):
    c, m = form
    return c + sum(d*bits[j] for j, d in m.items())


class Constraints:
    """Bounds on sums of binary variables. Equal left sides share their tightest bounds."""
    def __init__(self):
        self.bounds = {}
        self.nodes = 0

    def require(self, form, lo, hi):
        c, d = form
        left = tuple(sorted(d.items()))
        lo, hi = lo-c, hi-c
        if left and left[0][1] < 0:
            left = tuple((j, -x) for j, x in left)
            lo, hi = -hi, -lo
        mn = sum(min(a, 0) for _, a in left)
        mx = sum(max(a, 0) for _, a in left)
        if lo <= mn and mx <= hi:
            return
        l, h = self.bounds.get(left, (mn, mx))
        l, h = max(lo, l), min(hi, h)
        if l > h:
            raise Impossible("inconsistent affine bounds")
        self.bounds[left] = l, h

    def find(self, n):
        eq = [(s, lo, hi) for s, (lo, hi) in self.bounds.items()]
        at = [[] for _ in range(n)]
        for k, (s, lo, hi) in enumerate(eq):
            for j, _ in s:
                at[j].append(k)
        priority = sorted(range(n), key=lambda j: -len(at[j]))
        self.nodes = 0

        def visit(x, changes):
            self.nodes += 1
            jobs = deque(changes)
            while jobs:
                s, lo, hi = eq[jobs.popleft()]
                low = high = 0
                todo = []
                for j, a in s:
                    if x[j] == -1:
                        todo.append((j, a))
                        low += min(a, 0)
                        high += max(a, 0)
                    else:
                        low += a*x[j]
                        high += a*x[j]
                if high < lo or low > hi:
                    return None
                for j, a in todo:
                    can0 = low-min(a, 0) <= hi and high-max(a, 0) >= lo
                    can1 = low+max(a, 0) <= hi and high+min(a, 0) >= lo
                    if not can0 and not can1:
                        return None
                    if can0 != can1:
                        x[j] = int(can1)
                        jobs.extend(at[j])
            j = next((j for j in priority if x[j] == -1), None)
            if j is None:
                return x
            for bit in (0, 1):
                y = x.copy()
                y[j] = bit
                z = visit(y, at[j])
                if z is not None:
                    return z
            return None

        return visit([-1]*n, range(len(eq)))


class Core:
    def __init__(self, core, q=6):
        self.q = q
        self.core = set(core)
        self.b = b = counts(core, q)
        self.e = e = q-1
        self.comp = [list(components(e, b, i)) for i in I]
        self.n = sum(map(len, self.comp))
        if q == 6 and len(core) == 435:
            assert all(len(c) <= 68 for c in self.comp)
        self.problem = Constraints()
        self.h = h = [{} for i in I]
        self.d = d = {}
        self.base = []
        for i in I:
            for part in self.comp[i]:
                j = len(self.base)
                self.base.append((i, next(w for w, a in part.items() if not a)))
                for w, side in part.items():
                    h[i][w] = side, {j: 1-2*side}
        for w, s in blocks(q):
            z = b.get(w, 0)
            if len(s) > 1:
                for i in s:
                    t = next(j for j in s if j != i)
                    g = minus(1, (h[i].get(change(w, t, x), ZERO) for x in range(e)))
                    self.problem.require(g, 0, int(z != 0))
                    if g != ZERO:
                        h[i][w] = g
            g = minus(z, (h[i].get(w, ZERO) for i in s))
            self.problem.require(g, 0, int(z == 1))
            if z == 1:
                d[w] = g

    def bits(self, rows):
        check(rows, self.q)
        if {w for w in rows if self.e not in w} != self.core:
            raise ValueError("different core")
        used = [{project(w, i) for w in rows} for i in I]
        return [int(project(w, i) not in used[i]) for i, w in self.base]

    def decode(self, x):
        if len(x) != self.n or not set(x) <= {0, 1}:
            raise ValueError("assignment")
        for lhs, (lo, hi) in self.problem.bounds.items():
            if not lo <= sum(x[j]*d for j, d in lhs) <= hi:
                raise ValueError("violated bound")
        out = self.core | {w for w, g in self.d.items() if value(g, x)}
        check(out, self.q)
        return sorted(out)

    def solve(self):
        x = self.problem.find(self.n)
        return self.decode(x) if x is not None else None


def field_example(q, mark):
    # On q prime >= 5, deleting the words with second sum zero removes
    # exactly one of the q extensions of each ordered triple.
    rows = [w for w in product(range(q), repeat=5)
            if sum(w) % q == 0 and sum(i*x for i, x in enumerate(w)) % q != 0]
    return sorted(tuple((x-a-1) % q for x, a in zip(w, mark)) for w in rows)


def selftest():
    for q, tag, mark, target in (
            (5, "all five holes", (0, 0, 0, 0, 0), 160),
            (5, "one hole", (1, 0, 0, 0, 0), 164),
            (5, "ordinary row", (1, 4, 0, 0, 0), 164),
            (7, "no hole or row", (3, 5, 0, 0, 0), 953)):
        rows = field_example(q, mark)
        check(rows, q)
        core = [w for w in rows if max(w) < q-1]
        assert len(core) == target
        model = Core(core, q)
        assert model.decode(model.bits(rows)) == rows
        found = model.solve()
        assert found is not None and [w for w in found if q-1 not in w] == core
        print(q, tag, "core", len(core), "components", list(map(len, model.comp)),
              "bounds", len(model.problem.bounds), "nodes", model.problem.nodes,
              "rows", len(found))
    try:
        counts(core+[next(w for w in product(range(q-1), repeat=5)
                          if w not in core and any(r[1:] == w[1:] for r in core))], q)
    except Impossible as err:
        print("repeated projection rejected:", err)
    else:
        raise AssertionError("damaged array passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, metavar="FILE")
    parser.add_argument("--q", type=int, default=6)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    if not args.files:
        selftest()
        return
    if len(args.files) != 2:
        parser.error("expected CORE.csv RESULT.csv")
    src, dst = args.files
    core = [tuple(map(int, line.split(","))) for line in src.read_text("ascii").splitlines()]
    try:
        model = Core(core, args.q)
        print("components", list(map(len, model.comp)), "bounds", len(model.problem.bounds))
        ans = model.solve()
    except Impossible as err:
        print("this core cannot be extended:", err)
        return
    if ans is None:
        print("this core cannot be extended after", model.problem.nodes, "nodes")
        return
    with dst.open("x", encoding="ascii", newline="\n") as f:
        for w in ans:
            f.write(",".join(map(str, w))+"\n")
    print("verified rows", len(ans), "written to", dst)


if __name__ == "__main__":
    main()
