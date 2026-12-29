"""Verify the two integral upper bounds in overlap.md. Only the standard library."""
import csv
from itertools import combinations, permutations, product
from pathlib import Path


HERE = Path(__file__).resolve().parent
ORDER = ((0, 1, 2, 3, 4), (1, 0, 3, 2, 4), (2, 3, 0, 1, 4), (3, 2, 1, 0, 4))
SCALE, STEP = 10_000_000, 200_000


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def orbit(pattern):
    """Expand labels used in the certificate, never the array under test."""
    if pattern.startswith("L"):
        w = pattern[1:]
        require(len(w) == 5 and set(w) <= set("017") and w.count("7") <= 1, pattern)
        return {"L" + "".join(w[j] for j in p) for p in ORDER}
    w = tuple(map(int, pattern))
    require(len(w) == 5 and set(w) <= set(range(6)) | {7} and w.count(7) in (1, 2), pattern)
    return {
        tuple(7 if w[j] == 7 else (w[j] // 3) * 3 + s[w[j] % 3] for j in p)
        for p in ORDER for s in permutations(range(3))
    }


def read_certificate():
    price = {}
    for line in (HERE / "overlap.dat").read_text(encoding="ascii").splitlines():
        key, left, right = line.split()
        for image in orbit(key):
            require(image not in price, "overlapping price orbits")
            price[image] = (int(left), int(right))
    return price


def make_cube(n):
    vertices = list(range(1 << n))
    neighbors = [sum(1 << (x ^ (1 << j)) for j in range(n)) for x in vertices]
    return vertices, neighbors


def local_max(f, g):
    # f has 32 vertex prices, g consists of five groups of 16 gap prices.
    v4, n4 = make_cube(4)
    v5, n5 = make_cube(5)
    best = []
    for weights in g:
        table = [0] * 65536
        for allowed in range(1, 65536):
            bit = allowed & -allowed
            x = bit.bit_length() - 1
            other = allowed ^ bit
            table[allowed] = max(table[other], weights[x] + table[other & ~n4[x]])
        best.append(table)
    drop = [
        [1 << ((x & ((1 << i) - 1)) | ((x >> (i + 1)) << i)) for i in range(5)]
        for x in v5
    ]
    value = count = 0

    def visit(left, score, free):
        nonlocal value, count
        count += 1
        total = score + sum(tab[m] for tab, m in zip(best, free))
        value = max(value, total)
        while left:
            bit = left & -left
            left ^= bit
            x = bit.bit_length() - 1
            visit(left & ~n5[x], score + f[x], [m & ~p for m, p in zip(free, drop[x])])

    visit((1 << 32) - 1, 0, [65535] * 5)
    require(count == 254475, "binary cube count")
    print("binary independent sets", count, "maximum", value)
    return value


def bits(x, n):
    return "".join(str((x >> j) & 1) for j in range(n))


def check(price, data, event, sign):
    def val(w):
        return price.get(w, (0, 0))[int(sign > 0)]

    def gap(i, s):
        return val("L" + s[:i] + "7" + s[i:])

    f = [val("L" + bits(x, 5)) for x in range(32)]
    g = [[gap(i, bits(x, 4)) for x in range(16)] for i in range(5)]
    bound = 3 * (local_max(f, g) - sum(map(sum, g)))
    for z in price:
        if isinstance(z, tuple):
            if z.count(7) == 1:
                require(val(z) >= 0, "negative price on a four-coordinate pattern")
                bound += val(z)
            else:
                bound += 5 * val(z)
    count = tight = 0
    for w in product(range(6), repeat=5):
        cost = 0
        for d in (1, 2):
            for skipped in combinations(range(5), d):
                cost += val(tuple(7 if k in skipped else x for k, x in enumerate(w)))
        s = "".join(str(x // 3) for x in w)
        if len({x % 3 for x in w}) == 1:
            cost += val("L" + s)
        for i in range(5):
            if len({x % 3 for x in w[:i] + w[i + 1:]}) == 1:
                cost -= gap(i, s[:i] + s[i + 1:])
        target = SCALE * (w in data) + sign * STEP * (w in event)
        require(cost >= target, f"insufficient price for {w}")
        count += 1
        tight += cost == target
    print("sign", sign, "checked", count, "tight", tight, "bound", bound)
    require(bound - (STEP if sign > 0 else 0) < 985 * SCALE, "does not exclude 985")
    return bound


def main():
    price = read_certificate()
    with (HERE / "upper_1086.csv").open(encoding="ascii", newline="") as src:
        data = {tuple(map(int, row)) for row in csv.reader(src)}
    require(len(data) == 1086 and all(len(w) == 5 and set(w) <= set(range(6))
                                      for w in data), "bad reference")
    w = (0, 4, 0, 4, 5)
    event = {tuple(s[w[j] % 3] + 3 * (w[j] // 3) for j in p)
             for p in ORDER for s in permutations(range(3))}
    require(len(event) == 12 and not event & data, "bad split")
    low = check(price, data, event, -1)
    high = check(price, data, event, 1)
    print("upper", max(low, high - STEP) // SCALE)


if __name__ == "__main__":
    main()
