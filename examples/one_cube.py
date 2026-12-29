"""Read the first local census record after running reproduce.py prepare."""
from collections import Counter
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parents[1]
with (root / "tools/census/c0.bin").open("rb") as source:
    word = source.read(216)
assert len(word) == 216 and set(word) == set(b"012345")
points = [(x, y, z, word[36*x + 6*y + z] - 48)
          for x, y, z in product(range(6), repeat=3)]
for axis in range(4):
    assert len({p[:axis] + p[axis+1:] for p in points}) == 216
levels = Counter(p[3] for p in points)
assert levels == {j: 36 for j in range(6)}
print("four bijections, level sizes", [levels[j] for j in range(6)])
