"""Audit the fifteen marked cube runs and the parallel-slice comparison."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from sys import argv

# root : (#allowed anchors, #orbits tried, #compatible quintuples, #slices)
base = {
    5: (49296, 16432, 8, 0), 21: (49296, 740, 48, 1),
    23: (49200, 2530, 4, 0), 32: (49200, 111, 61, 0),
    33: (49200, 1271, 55, 0),
}
rest = {
    1: (348288, 29072, 586, 0), 2: (348288, 116096, 84, 0),
    5: (298992, 99664, 58, 0), 8: (348288, 116096, 74, 0),
    11: (348288, 116096, 45, 0), 15: (348288, 116096, 60, 0),
    20: (348288, 19740, 77, 5), 21: (298992, 4311, 228, 19),
    23: (292240, 14740, 23, 0), 27: (341440, 85456, 496, 1),
    29: (348288, 14721, 106, 0), 30: (348288, 87120, 77, 8),
    31: (341440, 14539, 85, 0), 32: (292240, 536, 304, 3),
    33: (292240, 7388, 385, 2),
}


def lines(path):
    return path.read_text(encoding="ascii").splitlines()


def check(data, marked, mode):
    assert len(data) == 720 and set(data) == set("012345")
    rows = [tuple(map(int, data[i:i+4])) for i in range(0, 720, 4)]
    for k, mult in [(2, 5), (3, 1)]:
        for group in combinations(range(4), k):
            counts = Counter(tuple(w[i] for i in group) for w in rows)
            assert set(counts.values()) == {mult}
    assert mode == 2 or ((0, 5, 5, 5) in rows) == (mode == 0)
    inside = [w for w in rows if 5 not in w]
    for a, b, c, d in inside:
        assert int(marked[a*25 + b*5 + c]) == d
    return len(inside)


def main(path, prefix):
    assert __debug__ and len(argv) == 3
    roots = [s.split() for s in lines(path / 'root5.dat')]
    assert [int(roots[k][1]) for k in rest] == list(range(15))
    inside = Counter()
    inputs = []
    for dataset, stem in [(base, 'u5case_'), (rest, 'five_full_')]:
        for k, info in dataset.items():
            mode = 0 if dataset is base else (1 if k in base else 2)
            i, h, order, _, marked = roots[k]
            assert int(i) == k and len(marked) == 125
            f = path / (stem + str(k))
            log = lines(f.with_suffix('.log'))
            assert [s for s in log if s.startswith('type ')] == [
                f'type {k} group {order} anchors {info[0]} starts {info[1]}']
            intervals = [s for s in log if s.startswith('mode ')]
            assert (mode == 0 and not intervals) or intervals == [
                f'mode {mode} interval 0 {info[1]}']
            assert [s for s in log if s.startswith('result ')] == [
                'result ' + ' '.join(map(str, [k, *info]))]
            data = [s.split()[-1] for s in lines(f.with_suffix('.dat'))]
            assert len(data) == info[-1]
            for t in data:
                inside[check(t, marked, mode)] += 1
            inputs.extend(data)
    assert len(inputs) == 39
    print('15 cube classes, 39 slices; finite sizes:', sorted(inside.items()))
    log = lines(path / (prefix + '.log'))
    ids = [int(s.split()[-1]) for s in log if s.startswith('input ')]
    assert len(ids) == 39 and set(ids) == set(range(14))
    pairs = [s.split() for s in log if s.startswith('pair ')]
    assert [(int(s[1]), int(s[2])) for s in pairs] == list(
        combinations_with_replacement(range(14), 2))
    counts = list(map(int, pairs[-1][4:11]))
    assert counts == [337, 53158776, 31330297, 118350315, 28688, 0, 0]
    assert not (path / (prefix + '.pairs')).read_bytes()
    rep = lines(path / (prefix + '.dat'))
    assert len(rep) == 14
    for i, s in enumerate(rep):
        assert int(s.split()[0]) == i and s.split()[-1] == inputs[ids.index(i)]
    assert rep == lines(Path(__file__).with_name('five_reps.dat'))
    print('14 representatives, 105 unordered pairs, no parallel placement')


if __name__ == '__main__':
    main(Path(argv[1]), argv[2])
