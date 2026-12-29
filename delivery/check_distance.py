"""Check an integer weighted inequality on ALL 6^5 words. Python standard library only."""
from functools import lru_cache
from itertools import combinations, product

S = range(1, 7)
DEN = 3408
C4 = (1620, 2046, 1902, 0, 0, 0, 0, 0, 0, 0, 1644,
      0, 3186, 0, 90, 0, 0, 0, 0, 0, 1041, 0)
C3 = (-486, -98, -646, 130, 2222, 54, -410, 1992, 30, -978)


@lru_cache(None)
def orbit(x):
    return min(tuple(sorted(a * z % 7 for z in x)) for a in S)


def expand(k, weights):
    keys = sorted({orbit(x) for x in product(S, repeat=k)})
    if len(keys) != len(weights):
        raise ValueError("Wrong number of coefficients")
    lookup = dict(zip(keys, weights))
    return {x: lookup[orbit(x)] for x in product(S, repeat=k)}


def main():
    w4 = expand(4, C4)
    w3 = expand(3, C3)
    if min(w4.values()) < 0:
        raise ValueError("Negative coefficient on a capacity constraint")
    tight = [0, 0]
    count = [0, 0]
    for x in product(S, repeat=5):
        p = int(sum(x) % 7 == 0)
        cost = sum(w4[t] for t in combinations(x, 4))
        cost += sum(w3[t] for t in combinations(x, 3))
        if cost < p * DEN:
            raise ValueError(f"Failed at {x}")
        count[p] += 1
        tight[p] += cost == p * DEN
    rhs4 = 5 * sum(w4.values())
    rhs3 = 50 * sum(w3.values())
    q, r = divmod(rhs4 + rhs3, DEN)
    print("Outside P, inside P:", count, "tight:", tight)
    print("RHS contributions:", rhs4, rhs3, "total:", rhs4 + rhs3)
    print("Overlap <=", q, "+", r, "/", DEN)
    print("At least", count[1] - q, "deletions and", 1080 - q, "insertions")
    if count != [6666, 1110] or (q, r) != (922, DEN // 2):
        raise ValueError("Unexpected totals")


if __name__ == "__main__":
    main()
