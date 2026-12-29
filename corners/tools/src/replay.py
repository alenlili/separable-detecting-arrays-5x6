"""Run independent controls and (optionally) the full catalog checks in sequence."""
from pathlib import Path
import subprocess,os,sys,gzip,hashlib
ROOT=Path(__file__).resolve().parents[2]
SRC=ROOT/'tools'/'src'
TMP=ROOT/'tools'/'tmp'
D=ROOT/'delivery'
O=ROOT.parent
def build(name):
    TMP.mkdir(exist_ok=True,parents=True)
    os.environ['TEMP']=os.environ['TMP']=str(TMP)
    out=TMP/(name+'.exe')
    subprocess.run(['g++','-O3','-std=c++14','-march=native',str(SRC/(name+'.cpp')),'-o',str(out)],check=True)
    return str(out)
def check(name,*args,out=None):
    prog=build(name)
    with open(TMP/(name+'.log'),'wb') as log,open(out or TMP/(name+'.out'),'wb') as w:
        subprocess.run([prog,*map(str,args)],stderr=log,stdout=w,check=True)
    print(name,(TMP/(name+'.log')).read_text().splitlines()[-1],flush=True)
def catalog():
    gz=O/'tools/slices/mc666.txt.gz'
    raw=O/'tools/blocks/cubes.bin'
    if not gz.exists():gz=TMP/'mc666.txt.gz'
    if not raw.exists():raw=TMP/'cubes.bin'
    if not gz.exists() and raw.exists():
        pass
    elif gz.exists():
        assert hashlib.sha256(gz.read_bytes()).hexdigest()=='f3838d57a70ca5455a799b7a68b4450a9d66f6563ae780fb30777894fd5ede55'
        produce=not raw.exists()
        with gzip.open(gz,'rb') as f,raw.open('wb' if produce else 'rb') as w:
            for row in f:
                s=b''.join(row.split()[:-2])
                assert len(s)==216
                if produce:w.write(s)
                else:assert w.read(216)==s
    with raw.open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()=='fc477ab36072dbd559173a3bf31350360a6cd4088ccc80e6ce31f178bc52e5f8'
    return raw
if __name__=='__main__':
    assert __debug__
    TMP.mkdir(parents=True,exist_ok=True)
    os.environ['TEMP']=os.environ['TMP']=str(TMP)
    cube=catalog()
    for name in sys.argv[1:] or ['cut15','cut16','profile18','half18','audit']:
        if name=='audit':check(name,cube,O/'delivery/tri_reps.dat')
        else:check(name,cube)

