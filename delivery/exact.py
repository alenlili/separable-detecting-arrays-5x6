"""Generate the unrestricted 1,080-row decision problem, or decode a SAT model."""
import argparse
from itertools import combinations, product
from pathlib import Path


def number(digits):
    v = 0
    for x in digits:
        v = 6 * v + x
    return v


def hole(i, four):
    return 7777 + 1296 * i + number(four)


def insert(word, i, x):
    return word[:i] + (x,) + word[i:]


def one(choices):
    yield [*choices]
    for a, b in combinations(choices, 2):
        yield [-a, -b]


def clauses():
    for i in range(5):
        # Every four-tuple is covered by one row or is a hole.
        for four in product(range(6), repeat=4):
            yield from one([1 + number(insert(four, i, x)) for x in range(6)]
                           + [hole(i, four)])
        # The holes of one projection cover every internal triple once.
        for j in range(4):
            for three in product(range(6), repeat=3):
                yield from one([hole(i, insert(three, j, x)) for x in range(6)])


def write_cnf(path):
    count = 6480 * 22 + 4320 * 16
    with path.open("w", encoding="ascii", newline="\n") as out:
        print("p cnf", 7776 + 6480, count, file=out)
        written = 0
        for clause in clauses():
            print(*clause, 0, file=out)
            written += 1
    if written != count:
        raise RuntimeError("clause count mismatch")


def decode(model, path):
    selected = set()
    with model.open(encoding="ascii") as src:
        for line in src:
            fields = line.split()
            if fields and fields[0] == "v":
                selected.update(x for x in map(int, fields[1:]) if x > 0)
    if not selected or max(selected) > 14256:
        raise ValueError("expected DIMACS solution lines starting with 'v'")
    for clause in clauses():
        if not any((abs(x) in selected) == (x > 0) for x in clause):
            raise ValueError(f"unsatisfied clause {clause}")
    data = [word for i, word in enumerate(product(range(6), repeat=5), 1) if i in selected]
    if len(data) != 1080:
        raise ValueError("row count mismatch")
    path.write_bytes("".join(",".join(map(str, x)) + "\n" for x in data).encode("ascii"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--decode", type=Path, metavar="MODEL")
    args = parser.parse_args()
    if args.decode:
        decode(args.decode, args.output)
    else:
        write_cnf(args.output)
