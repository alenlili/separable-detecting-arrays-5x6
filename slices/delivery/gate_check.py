"""CLI contracts, mixed groups, budget handling and a full order-five solution."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("keep Python assertions enabled")

here=Path(__file__).resolve().parents[1]
scratch=here/"tools"/"scratch"
ref=here.parent/"delivery"/"gate"
six=ref/"cross6.in"
five=ref/"cross5.in"
twenty=ref/"xcheck20.in"
work=scratch/"gate_test.in"

def run(program,*args,code=0):
    result=subprocess.run([str(scratch/(program+".exe")),*map(str,args)],capture_output=True,text=True,cwd=here)
    assert result.returncode==code,(program,args,code,result.returncode,result.stderr[:250])
    return result.stdout,result.stderr

def write(rows):
    work.write_text("\n".join(rows)+"\n",encoding="ascii")

for arg in ("-1","0","6","abc","2x","+1","9999999999999999",""):
    run("prefix_probe",six,arg,code=2)
for args in ((0,1),(1,-1),(1,6),("x",1),(1,1,"bad")):
    run("probe6",six,*args,code=2)
run("link6",six,"-1",scratch/"unused.csv",code=2)
run("gate_run",6,six,"bad",code=2)
run("plan_run",6,six,"bad",code=2)
out,_=run("prefix_probe",six)
assert out.count("accept 0")==5 and "pairs 4 supported 3 third 0" in out
out,_=run("prefix_probe",six,1)
assert "pairs 633 supported 632 third 1 accept 0" in out
w=six.read_text().splitlines()[0]
u,v,x,y=w.split()
for bad in ("",u+" "+v+" "+x,"6"+w[1:],w[:4]+w[:4]+w[8:],
            " ".join([u,v,"6"+x[1:],y])," ".join([u,v,x[:36]*6,y])," ".join([u,v,y,x])):
    write([bad])
    run("gate_run",6,work,"orbit",code=2)
    run("prefix_probe",work,code=2)
print("CLI bounds, five three-face rows, two-face row, invalid crossings verified")

out,_=run("positive",here/"delivery"/"witness.dat")
assert "known 1 direct 1 forced 1 indexed 1" in out and "overlapping bans deferred" in out
write([w,w,twenty.read_text().splitlines()[0],w])
out,log=run("gate_run",6,work,"same")
assert not out and "groups 3 calls 4 hits 1 " in log
for file,n,hits,minimum in [(six,121,105,7),(twenty,20,10,5)]:
    out,log=run("gate_run",6,file,"representatives")
    assert len(out.splitlines())==(18 if file==six else 16)
    assert set(out.splitlines())<=set(file.read_text().splitlines())
    write(out.splitlines())
    raw,_=run("x7q6",file,0,0,scratch/"gate_pass6.csv")
    reduced,_=run("x7q6",work,0,0,scratch/"gate_pass6.csv")
    assert (("done 121 wins 83 0 0 0" in raw and "done 18 wins 14 0 0 0" in reduced) if file==six
            else ("done 20 wins 4 0 0 0" in raw and "done 16 wins 3 0 0 0" in reduced))
    out,log=run("gate_run",6,file,"orbit")
    assert not out and f"calls {n} hits {hits} " in log and "deferred 0 " in log
    for args in [(),("cheap",)]:
        out,log=run("plan_run",6,file,*args)
        assert not out and f"min_exact {minimum} " in log and "retained 0 " in log
out,log=run("gate_run",6,six,"fixed")
assert len(out.splitlines())==4 and "deferred 4 " in log
print("six-symbol positive line, group reset, orbit probes, projection plans, four deferrals verified")

for program,opts in (("gate_run",("representatives",)),("gate_run",("orbit",)),("gate_run",("same",)),("plan_run",()),("plan_run",("cheap",))):
    out,log=run(program,5,five,*opts)
    assert out.split()==five.read_text().split() and ("possible 1 " in log or "representatives 1" in log)
write(out.splitlines())
dst=scratch/"gate_pass5.csv"
out,_=run("x7q5",work,0,0,dst)
assert "FOUND 500" in out
table=[tuple(map(int,s.split(",")))for s in dst.read_text().splitlines()]
assert len(table)==500 and all(len(p)==5 and set(p)<=set(range(5))for p in table)
for size in (3,4):
    for cols in combinations(range(5),size):
        counts=Counter(tuple(p[j]for j in cols)for p in table)
        assert (len(counts),set(counts.values()))==((125,{4}) if size==3 else (500,{1}))
print("order-five retained, x7q returned 500 rows, every projection verified")
