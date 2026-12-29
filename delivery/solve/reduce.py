"""A shared binary eliminator for one or two fully labelled faces."""
from pathlib import Path
from argparse import ArgumentParser
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from halves import binary
from check_frame import dot, swap


def eliminate(f, restrictions):
    """The same positions must be specified in each alternative.

    Input map keys are point indices, values are labels in the reference order
    1,2,3,4,8,12. Output is a row-major affine substitution for X.
    """
    assert len(restrictions) in (1,2)
    left,right = restrictions[0],restrictions[-1]
    assert left.keys()==right.keys()
    if len(restrictions)==2:
        assert left!=right
    eqs = []
    for i,a in sorted(left.items()):
        m = f.coords[i]
        b = right[i]
        assert {a,b}<={1,2,3,4,8,12}
        rhs = swap(a^(m&15)) | (swap(a^b)<<4)
        eqs.append((m>>4,rhs))
    n = len(f.tail)
    data = binary(n,eqs)
    if data is None:
        raise ValueError("at least one alternative is inconsistent with the anchored X")
    forms,free = data
    return dict(reference=f.ref, free=free,
                selector=len(restrictions)==2, bits=4*len(free)+len(restrictions)-1,
                columns=[[format(t,'x'),k&15,k>>4] for t,k in forms])


def expand(mapdata, bits):
    if len(bits)!=mapdata["bits"] or set(bits)-{"0","1"}:
        raise ValueError("wrong number of binary digits")
    n = len(mapdata["free"])
    selector = mapdata["selector"] and int(bits[-1])
    rows = []
    for i in range(4):
        a = sum(int(c)<<j for j,c in enumerate(bits[i*n:(i+1)*n]))
        rows.append("".join(str(dot(int(t,16),a)^((u^(v if selector else 0))>>i&1))
                            for t,u,v in mapdata["columns"]))
    return "".join(rows)


def check_map(f,data,restrictions):
    """Check coefficients, constants and selector separately, for all free inputs."""
    forms = [(int(t,16),u,v) for t,u,v in data["columns"]]
    for j,k in enumerate(data["free"]):
        assert forms[k]==(1<<j,0,0)
    for i in restrictions[0]:
        w = f.coords[i]
        t = w>>4
        h,a,b = 0,w&15,0
        while t:
            k = (t&-t).bit_length()-1
            z,u,v = forms[k]
            h ^= z
            a ^= swap(u)
            b ^= swap(v)
            t &= t-1
        assert not h and a==restrictions[0][i] and a^b==restrictions[-1][i]
    for j,labels in enumerate(restrictions):
        word = "".join(str(int((i*13%23)<8)) for i in range(4*len(data["free"])))
        if data["selector"]:
            word+=str(j)
        s = expand(data,word)
        n = len(f.tail)
        rows = [sum(int(c)<<k for k,c in enumerate(s[r*n:(r+1)*n])) for r in range(4)]
        for i,value in labels.items():
            m = f.coords[i]
            assert ((m&15)^swap(sum(dot(row,m>>4)<<r for r,row in enumerate(rows))))==value


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("substitution",type=Path)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    args = ap.parse_args()
    data = json.loads(args.substitution.read_text(encoding="ascii"))
    bits = "".join(args.input.read_text(encoding="ascii").split())
    args.output.write_text(expand(data,bits)+"\n",encoding="ascii")

