"""Check the cyclic-hole enumeration totals and, if present, resumed logs."""
import argparse
from pathlib import Path
import re

SUMMARY = re.compile(
    r"seen (\d+) subgroups (\d+) cases (\d+) expanded (\d+) trial (\d+) visits (\d+) "
    r"pass (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) full (\d+) controls (\d+) time "
)
EXPECTED = re.compile(r"expected (\d+) generator orbits (\d+)")
TYPE = re.compile(r"type (\d+) reps (\d+) expanded (\d+) pass (\d+)")
DATA = {
    "translate2": (8, 5338, 5750, 25300, 1234387560, 118286548992),
    "c3check": (1, 622, 723, 2719, 4856178, 221604336),
    "refl": (16, 33073, 62992, 104907, 3299766596, 4743064811520),
}

def read(path):
    b = path.read_bytes()
    txt = b.decode("utf-16" if b[:2] == b'\xff\xfe' else "utf-8-sig")
    assert "FOUND" not in txt
    return (list(map(lambda z: tuple(map(int, z)), pat.findall(txt)))
            for pat in (SUMMARY, EXPECTED, TYPE))


def check(folder, tag):
    shards, cubes, groups, axes, reps, labelled = DATA[tag]
    total = [0] * 12
    types = [0] * 4
    for j in range(shards):
        name = tag if shards == 1 else f"{tag}_{j}"
        records, exp, detail = read(folder / f"{name}.log")
        first_pass = 0
        if not exp:
            assert tag == "refl" and j in (12, 13)
            more, exp, detail = read(folder / f"{name}tail.log")
            assert more[0][:4] == records[-1][:4] and not any(more[0][4:])
            assert more[1] == records[-1]
            first_pass = records[-1][6]
            records.extend(more[2:])
        assert exp == [(labelled, axes)]
        prev = (0,) * 14
        for row in records:
            assert len(row) == len(prev) and all(a >= b for a, b in zip(row, prev))
            assert row[4] == row[2] + sum(row[6:11])
            assert row[6] <= row[2] and all(a >= b for a, b in zip(row[6:12],row[7:13]))
            assert row[13] == min(row[2],10) + row[2] // 100003
            prev = row
        assert prev[:2] == (cubes, groups) and not any(prev[7:13])
        total = [a+b for a,b in zip(total,prev[2:])]
        if tag == "refl":
            assert [i for i,*_ in detail] == list(range(4))
            assert sum(a[1] for a in detail) == prev[2]
            assert sum(a[2] for a in detail) == prev[3]
            assert sum(a[3] for a in detail) + first_pass == prev[6]
            assert [a[2] for a in detail] == [detail[0][2] * h for h in (1,15,45,15)]
            for i, n, *_ in detail:
                types[i] += n
        else:
            assert not detail and not prev[6]
    assert total[:2] == [reps, labelled]
    if tag == "refl":
        assert types == [43743818, 651160860, 1952919764, 651942154]
        print("reflection by number of two-cycles:", *types)
    print(tag, "reps, labelled, slices, nodes, first pass, controls:",
          *total[:5], total[-1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--translations", action="store_true")
    options = parser.parse_args()
    for label in DATA:
        if label != "refl" or not options.translations:
            check(options.folder, label)
