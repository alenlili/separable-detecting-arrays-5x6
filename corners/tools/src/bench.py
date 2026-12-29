"""Replay the fixed corpus, or build it once from read-only project records."""
import gzip,sys,subprocess
from collections import Counter,defaultdict
from pathlib import Path
from itertools import combinations
from replay import ROOT,TMP,build
DATA=ROOT/'tools'/'inputs'
def pack():
    import fixtures
    fixtures.main()
    DATA.mkdir(exist_ok=True)
    for z in ('pos','fail','mut'):
        src=(TMP/(z+'.in')).read_text().splitlines()
        labels=(TMP/(z+'.meta')).read_text().splitlines()
        assert len(src)==len(labels)
        lines=[' '.join(meta.split()[:(4 if z=='fail' else 3)])+' | '+t+'\n' for t,meta in zip(src,labels)]
        buf=gzip.compress(''.join(lines).encode(),mtime=0)
        path=DATA/(z+'.gz')
        if path.exists():assert gzip.decompress(path.read_bytes())==gzip.decompress(buf)
        else:path.write_bytes(buf)
def cliques(exe,fields,results):
    rows=[s.replace("6 0 ","6 1 ",1) for s,t in zip(fields,results) if t[1]>1]
    if exe:
        data=subprocess.run([exe],input=''.join(rows),text=True,stdout=subprocess.PIPE,check=True).stdout
    else:
        assert ''.join(rows)==(TMP/'possubset.in').read_text()
        data=(TMP/'possubset.out').read_text()
    lines=iter(data.splitlines())
    freq=Counter();n2=0
    for t in results:
        if t[1]<=1:freq[0]+=1;continue
        assert list(map(int,next(lines).split()))==t
        hs={next(lines).split()[0] for _ in range(t[2])}
        assert len(hs)==t[1]
        ss=[set(h[j:j+3] for j in range(0,len(h),3)) for h in hs]
        n2+=any(not a&b for a,b in combinations(ss,2))
        freq[sum(not (x&y or y&z or z&x) for x,y,z in combinations(ss,3))]+=1
    assert next(lines,None)==None and n2==80 and freq=={0:6776,1:40}
    print('disjoint pair possible',n2,'number of disjoint triples',dict(freq))
def process(z,prog):
    fields=[];labels=[]
    with gzip.open(DATA/(z+'.gz'),'rt') as f:
        for s in f:
            a,b=s.split(' | ')
            labels.append(a.split());fields.append(b)
    if prog:
        vals=subprocess.run([prog],input=''.join(fields),text=True,stdout=subprocess.PIPE,check=True).stdout
    else:
        vals=(TMP/(z+'.out')).read_text()
        assert [a.strip() for a in fields]==(TMP/(z+'.in')).read_text().splitlines()
    results=[list(map(int,a.split())) for a in vals.splitlines()]
    assert len(results)==len(labels)
    count=Counter(x[2] for x in results)
    b=[x[0] for x in results];ns=sum(x[2] for x in results)
    assert (len(b),sum(b),count[0],count[1],ns)=={
        'pos':(6816,502909,0,5161,17061),'fail':(8640,530677,8610,26,36),
        'mut':(300,19652,283,12,54)}[z]
    print(z,'records',len(b),'hole range',min(b),max(b),'total',sum(b),
          'no completion',count[0],'unique',count[1],'all partitions',ns,flush=True)
    if z=='pos':cliques(prog,fields,results)
    if z=='fail':
        d=Counter();g=Counter();first=0
        for (kind,num,axis,k),(_,_,v,*_) in zip(labels,results):
            if v:d[kind,num]+=1;g[kind]+=1;first+=axis==k=='0'
        assert max(d.values())==1 and first==10
        print('positive faces by group',dict(g),'first face positive',first,
              'distinct triples',len(set(tuple(sorted(s.split()[2:])) for s in fields)))
if __name__=='__main__':
    if '--pack' in sys.argv:pack()
    exe=None if '--saved' in sys.argv else build('faces')
    for name in ('pos','fail','mut'):process(name,exe)

