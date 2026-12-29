"""Check the raw rank run summaries and the positive control. Standard library."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import re
import sys


def control(path):
    line, = (ln[6:] for ln in path.read_text(encoding="ascii").splitlines()
             if ln.startswith("slice "))
    assert re.fullmatch("[0-5]{720}", line)
    rows = [line[j:j + 4] for j in range(0, 720, 4)]
    for i, j in combinations(range(4), 2):
        assert sorted(Counter((r[i], r[j]) for r in rows).values()) == [5] * 36
    for i in range(4):
        assert len({r[:i] + r[i + 1:] for r in rows}) == 180
    print("control OK 180 rows")


def check(folder):
    coeff = sorted((a for a in combinations_with_replacement(range(7), 6)
                    if sum(a) % 7 == 1), key=lambda a: a[::-1])
    assert len(coeff) == 132
    total = Counter()
    for i, a in enumerate(coeff):
        t = (folder / f"{i}.log").read_text(encoding="ascii").splitlines()
        result = re.fullmatch(r" *(\d+) (\d{6}) n (\d+) latins (\d+) \[\d+,\d+\] "
                              r"used \d+ lines (\d+) .*", t[0])
        k, tag, n, count, lines = result.groups()
        assert int(k) == i and tag == "".join(map(str, a))
        n, count, lines = int(n), int(count), int(lines)
        freq = Counter(sum(x * y for x, y in zip(a, p)) % 7
                       for p in permutations(range(1, 7)))
        assert freq[0] + 6 * freq[6] == 720
        assert n == (max(freq[0], freq[6]) if freq[0] * freq[6] else 0)
        total["latins"] += count
        total["lines"] += lines
        assert all("slice " not in ln for ln in t)
        if not lines:
            assert len(t) == 1
            total["no boundary" if not freq[0] else
                  "constant" if not freq[6] else "no line"] += 1
            continue
        assert count > 0
        total["searched"] += 1
        nplan = int(re.search(r" need (\d+) ", t[1])[1])
        assert t[-1] == f"checked type {i} plans [0,{nplan}) of {nplan}: no grid"
        total["plans"] += nplan
        done = [ln.split() for ln in t if ln.startswith("done ")]
        assert [int(r[1]) for r in done] == list(range(nplan))
        assert all(r[r.index("sols") + 1] == "0" for r in done)
        for name in ("base", "orient", "two", "filled"):
            total[name] += int(done[-1][done[-1].index(name) + 1])
        assert int(done[-1][done[-1].index("filled") + 1]) == (1004 if i == 8 else 0)
    print(dict(sorted(total.items())))
    assert total == Counter({"latins": 117320, "lines": 11044008, "plans": 769,
                             "no boundary": 9, "constant": 1, "no line": 11,
                             "searched": 111, "base": 454672108, "orient": 917323637,
                             "two": 513659239, "filled": 1004})
    print("OK 132 profiles")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    control(Path(sys.argv[2]))
    check(Path(sys.argv[1]))
