"""Only count repeated keys. No completion search."""
from collections import Counter
from pathlib import Path
import sys
rows=[ln.split() for ln in Path(sys.argv[1]).read_text().splitlines()]
assert all(len(r)==4 and [len(v)for v in r]==[720,720,216,216] for r in rows)
def key(row,indices):
    a,b,x,y=row
    return (a,b,*(row[side][36*j:36*j+36] for side,j in indices))
for indices in [((3,1),(2,5)),((3,1),(2,5),(2,3)),((3,4),(2,5),(2,4))]:
    c=Counter(key(row,indices) for row in rows)
    print(indices,'entries',len(rows),'keys',len(c),'multiplicities',sorted(Counter(c.values()).items()))
