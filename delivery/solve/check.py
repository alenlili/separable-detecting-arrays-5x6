"""Check the individual branches, reconstructed faces and linear dimensions."""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from supports import D, examples, reference, batches, write_batch, unpack, validate
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from halves import Domain, binary
from check_frame import Frame, swap, dot
from sparse_frame import Sparse
from reduce import eliminate, check_map


def anchored(h,d):
    domain = Domain(h,d)
    # The reference is the long line through the origin, varying the last input.
    i = next(i for i,L in enumerate(domain.lines)
             if all(domain.points[j][:-1]==(0,)*(d-1) for j in L))
    domain.lines[i],domain.lines[0] = domain.lines[0],domain.lines[i]
    return Frame(domain)


def rank(n, rows):
    z = binary(n,rows)
    assert z is not None
    return n-len(z[1])


def partial(f, groups, more=()):
    """Substitute assigned colour vectors, plus the implied affine membership bit."""
    b = f.domain
    def ids(S):
        return {b.index[(0,)*(b.d-3)+p] for p in S}
    a,c = map(ids,groups)
    ref = set(f.ref)
    u, = a&ref
    v, = c&ref
    q,e = next((q,e) for q in range(1,16) for e in (0,1)
               if all((dot(q,swap(f.coords[i]))^e)==(i in {u,v}) for i in f.ref))
    def blocked(S):
        return {i for L in b.lines if S.intersection(L) for i in L}
    zeros = (blocked(a)-a)&(blocked(c)-c)
    ones = a|c|ids(more)
    assert not ones&zeros
    n = len(f.tail)
    labels = [(f.coords[i]>>4,swap((f.coords[i]&15)^f.coords[t]))
              for s,t in ((a,u),(c,v)) for i in s]
    flag = [(f.coords[i]>>4,(i in ones)^e^dot(q,swap(f.coords[i]&15)))
            for i in ones|zeros]
    r,k = rank(n,labels),rank(n,flag)
    return len(ones),len(zeros),r,k,4*(n-r),4*n-3*r-k


def recheck(triple, rest):
    h,u,v = triple
    validate(h,True)
    groups = [u,v] + rest
    assert len(groups)==6
    for s in groups:
        validate(s)
    assert set().union(*groups)==D-h
    f = anchored(h,3)
    colours = {p:i for i,s in enumerate(groups) for p in s}
    z = [colours[p] for p in f.domain.points]
    s = f.encode(z)
    assert Sparse(f).accepts(s)
    rows = f.decode(s)
    ref = [z[i] for i in f.ref]
    assert {w[:3]+(ref[w[-1]],) for w in rows} == set(f.domain.decode(z))
    # Normalized labels of the 288 cells, including stars.
    return {p:f.coords[f.ref[ref.index(c)]] for p,c in colours.items()}


def linear_projection(f, solutions, folder, name):
    b = f.domain
    ids = [i for i,p in enumerate(b.points) if p[0]==0]
    n = len(f.tail)
    rows = [(f.coords[i]>>4,0) for i in ids]
    r = rank(n,rows)
    assert r==159 and 4*(n-r)==2980
    for full in solutions:
        assert rank(n,((f.coords[i]>>4,swap((f.coords[i]&15)^full[b.points[i][1:]]))
                       for i in ids))==r
    assert len(solutions) in (1,2)
    if len(solutions)==2:
        assert solutions[0]!=solutions[1]
    maps = [{i:w[b.points[i][1:]] for i in ids} for w in solutions]
    reduction = eliminate(f,maps)
    check_map(f,reduction,maps)
    assert reduction["bits"]==4*(n-r)+len(solutions)-1
    (folder/(name+".map.json")).write_text(json.dumps(reduction),encoding="ascii")
    Sparse(f).export(folder/(name+".sparse.json"))
    return 4*(n-r)+len(solutions)-1


def reconstruct(keys, output):
    counts = []
    witnesses = {}
    offset = 0
    probes = 0
    for line in output.splitlines():
        t = line.strip().split()
        if t[0]=="witness":
            ix = offset+int(t[1])
            masks = list(map(int,t[2:]))
            assert len(masks)==28 and ix not in witnesses
            rest = [unpack(masks[c::4]) for c in range(4)]
            assert set().union(*rest)==D-unpack(keys[ix])
            witnesses[ix] = rest
        else:
            assert t[0]=="batch" and int(t[2])==min(64,len(keys)-offset)
            vals = list(map(int,t[t.index("hits")+1:]))
            assert len(vals)==int(t[2])
            counts.extend(vals)
            probes += int(t[t.index("probes")+1])
            offset += len(vals)
    assert offset==len(keys)
    assert set(witnesses)=={i for i,u in enumerate(counts) if u}
    return counts,witnesses,probes


def run(exe, folder, only=None, replay=False):
    cases,c = examples()
    expected = {"four":(16,4,6,[],0), "positive":(44,6,11,[13,30],4),
                "marked":(36,1,36,[],1205), "three":(287,1,287,[2,274],8899)}
    for name,d,cube,s in reference():
        if only and name!=only:
            continue
        path = folder / (name+".in")
        with path.open("w",encoding="ascii") as stream:
            for keys in batches(s,d):
                write_batch(stream,keys,d)
        cmd = [str(exe.resolve()),str(path.resolve())]
        record = folder/(name+".out")
        if replay:
            out = record.read_text(encoding="ascii")
        else:
            out = subprocess.check_output(cmd,text=True)
            record.write_text(out,encoding="ascii")
        keys = list(s)
        counts,ws,probes = reconstruct(keys,out)
        h = {p[1:] for p in cube if p[0]==0}
        assert all(len(ts)==1 for ts in s.values())
        triples = [ts[0] for ts in s.values()]
        summary = (len(s),len({z for z,u,v in triples}),sum(z==h for z,u,v in triples),
                   sorted(ws),probes)
        print(name,summary,flush=True)
        assert summary==expected[name] and all(x in (0,1) for x in counts)
        labels = {i:recheck(triples[i],t) for i,t in ws.items()}
        if name=="positive":
            a,b = ws
            assert list(keys[a][:4])==list(keys[b][:4])
            assert keys[a][4:]==(keys[b][5],keys[b][4],keys[b][6])
            assert sum(triples[i][0]==h for i in ws)==1
        if name=="three":
            a,b = ws
            valid = [unpack(keys[i])-h for i in ws]
            assert len(valid[0]&valid[1])==69 and len(valid[0]^valid[1])==54
            for p,k,wanted in [((5,4,2),189,[]),((6,2,0),233,[]),((5,0,4),213,[274])]:
                assert sum(p in u|v for _,u,v in triples)==k
                assert [i for i in ws if p in unpack(keys[i])]==wanted
                assert p in cases[1][2]|cases[1][3]
        if name in ("marked","three","positive"):
            _,_,u,v = cases[{"marked":0,"three":1,"positive":2}[name]]
            groups = [{p for p in z if p[0]<d} for z in (u,v)]
            if name=="marked":
                groups[0].add((3,2,1))
                groups[1].add((5,3,4))
            for k in (3,4):
                f = anchored(h if k==3 else cube,k)
                print(name,k,"ones zeros label-rank bit-rank free-label free-both",partial(f,groups))
                if name=="three":
                    print("ordinary trigger",partial(f,groups,{(5,4,2)}))
                if k==4 and labels:
                    good = [v for i,v in labels.items() if triples[i][0]==h]
                    print("linear projection dimension",linear_projection(f,good,folder,name))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("executable",type=Path)
    ap.add_argument("scratch",type=Path)
    ap.add_argument("--only", choices=("four","positive","marked","three"))
    ap.add_argument("--replay",action="store_true",
                    help="inspect saved solver output without rerunning its exhaustive search")
    opt = ap.parse_args()
    opt.scratch.mkdir(parents=True,exist_ok=True)
    run(opt.executable,opt.scratch,opt.only,opt.replay)

