"""Check the last, small graph obstruction for binary affine eight-row blocks."""
from collections import Counter
from itertools import combinations, product

P = list(combinations(range(5), 2))
neighbors = [[j for j, q in enumerate(P) if set(p).isdisjoint(q)] for p in P]


def has_odd_cycle(active):
    colors = {}
    for a in active:
        if a in colors:
            continue
        colors[a] = 0
        queue = [a]
        for i in queue:
            for j in neighbors[i]:
                if j not in active:
                    continue
                if j in colors and colors[j] == colors[i]:
                    return True
                if j not in colors:
                    colors[j] = 1 - colors[i]
                    queue.append(j)
    return False


def resources(d, must_match):
    # Give each active pair p two positive numbers of labels, one per endpoint.
    # Products bound its number of marks. When a matching is forced, both
    # numbers individually bound it as well.
    free = [3] * 5
    active = [i for i, n in enumerate(d) if n]

    def place(k):
        if k == len(active):
            return True
        i = active[k]
        u, v = P[i]
        for a in range(1, free[u] + 1):
            for b in range(1, free[v] + 1):
                cap = min(a, b) if i in must_match else a * b
                if cap < d[i]:
                    continue
                free[u] -= a
                free[v] -= b
                ok = place(k + 1)
                free[u] += a
                free[v] += b
                if ok:
                    return True
        return False

    return place(0)


def classify():
    table = {q: Counter() for q in range(9, 14)}
    for d in product(range(4), repeat=10):
        k = sum(d)
        if k > 9 or k % 2 == 0:
            continue
        q = (27 - k) // 2
        t = table[q]
        t["total"] += 1
        active = {i for i, n in enumerate(d) if n}
        if not has_odd_cycle(active):
            continue
        t["cycle"] += 1
        weights = {i: sum(d[j] for j in neighbors[i]) for i in active}
        if min(weights.values()) < 3:
            continue
        t["degree"] += 1
        if not resources(d, set()):
            continue
        t["slots"] += 1
        match = set()
        if q == 9:
            for i in active:
                if weights[i] == 3:
                    match.update(neighbors[i])
        if not resources(d, match):
            continue
        t["kept"] += 1
        print("survivor", q, d)
    fields = ["total", "cycle", "degree", "slots", "kept"]
    print("q", *fields)
    for q, t in table.items():
        print(q, *(t[f] for f in fields))
    return table


if __name__ == "__main__":
    rows = classify()
    assert not any(t["kept"] for t in rows.values())
