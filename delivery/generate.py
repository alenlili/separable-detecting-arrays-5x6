"""Write the 1,110-row upper bound, with symbols 0 to 5, as headerless CSV."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path


def rows():
    for prefix in product(range(6), repeat=4):
        last = (-sum(prefix) - 4) % 7
        if last:
            yield (*prefix, last - 1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?",
                        default=Path(__file__).with_name("upper_1110.csv"))
    out = parser.parse_args().path
    data = "".join(",".join(map(str, row)) + "\n" for row in rows())
    out.write_bytes(data.encode("ascii"))
    print(out, data.count("\n"), "rows")
