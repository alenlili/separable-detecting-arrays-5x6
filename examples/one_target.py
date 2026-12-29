"""Worst residual for one interaction in the published construction."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "delivery"))
from verify import project, read

rows = read(root / "delivery/upper_1086.csv")
supports = project(rows, 3)
target = ((0, 1, 2), (0, 0, 0))
a = supports[target]
parts = {a & v for key, v in supports.items() if key != target} - {0}
unions = {0}
for _ in range(3):
    unions |= {x | p for x in unions for p in parts}
size = a.bit_count()
covered = max(x.bit_count() for x in unions)
print("support", size, "covered", covered, "survivors", size - covered)
assert (size, covered) == (6, 3)
