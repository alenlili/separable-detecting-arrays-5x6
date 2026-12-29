"""Replay one stage from this directory, without any sibling project."""
import argparse
from pathlib import Path
import os
import subprocess
import sys
import tempfile
from collections import Counter

HERE = Path(__file__).resolve().parent
EXPECTED = {
    # rows, aligned ends of the two triples, equal distinguished value,
    # all repeated zero tests pass, final search nodes
    'five_reps': (14,259,255,10,229),
    'near_triangle_fillings': (16,0,0,0,0),
    'tri_reps': (72,91,59,1,2),
    'intersection30': (16,264,264,0,0),
    'brep': (110,65,49,0,0),
    'roundN': (4,0,0,0,0),
    'turns_base': (4148,204,168,0,0),
    'c5reps': (146,1485,1310,20,314),
    'k5rep': (22,55,39,0,0),
    'q337_rep': (4,266,266,10,213),
    'core4': (18,0,0,0,0),
    'dgpair': (668,2343,1964,12,30),
    'fixed3': (20890,405,132,0,0),
    'twd_slices': (166197,1790,1138,56,197),
}

def summary(line):
    fields=line.split()
    return dict(zip(fields[::2],map(int,fields[1::2]),strict=True))

def check_quick(stats,group,file):
    expect={'4':(5672,763158,156),'0':(1904,695123,431)}[group]
    assert stats['group']==int(group)
    assert (stats['checked'],stats['nodes'],stats['full'])==expect,(group,stats)
    data=file.read_text(encoding='ascii').splitlines()
    assert len(data)==expect[-1]
    assert all(len(x)==720 and set(x)==set('012345') for x in data)

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('stage', choices=['quick','base','catalogs','regular','free','full'])
    cli.add_argument('parent',type=Path,help='a fresh output subdirectory will be made here')
    cli.add_argument('--compiler',default='g++')
    args=cli.parse_args()
    if not __debug__:
        raise RuntimeError('keep Python assertions enabled')
    args.parent.mkdir(parents=True,exist_ok=True)
    d=Path(tempfile.mkdtemp(dir=str(args.parent.resolve()),prefix='rings-'))
    print('output',d,flush=True)
    programs={}
    def call(label,*cmd,ok=0):
        logfile=d/(label+'.log')
        with logfile.open('xb') as f:
            rc=subprocess.call([sys.executable,'-B',HERE/'limited.py',*cmd],cwd=d,stdout=f,stderr=subprocess.STDOUT)
        lines=logfile.read_text(encoding='utf-8',errors='replace').splitlines()
        if (ok==0 and rc!=0) or (ok!=0 and rc==0):
            print('\n'.join(lines[-8:]),flush=True)
            raise RuntimeError((label,rc,logfile))
        print(label,lines[-1] if lines else 'OK',flush=True)
        return lines
    def py(label,script,*params,ok=0):
        return call(label,sys.executable,'-B',HERE/(script+'.py'),*params,ok=ok)
    def exe(name):
        if name not in programs:
            dest=d/(name+('.exe' if os.name=='nt' else ''))
            call('build_'+name,args.compiler,'-std=c++14','-O3','-march=native',HERE/(name+'.cpp'),'-o',dest)
            programs[name]=dest
        return programs[name]
    def frame(key,params,expected):
        rows=call('frames_'+key,exe('reframe'),'6','--out',d/('solution_'+key),*params)
        stats=summary(rows[-1])
        assert stats['full']==0
        assert tuple(stats[x] for x in ('records','iso','ends','pass','last'))==expected,(key,stats)
    quick=args.stage=='quick'
    if args.stage in ('quick','base','free','full'):
        model=call('model5',exe('model5'),d/'five')
        assert model[-1]=='total 6' and sum(x.startswith('hit ') for x in model)==6
        py('check5','check5',d/'five')
    if args.stage in ('quick','base','full'):
        call('control',exe('align'),'5','-1','1',d/'control')
        py('check_control','check_windows','5',d/'control.dat')
        z=call('control_frames',exe('reframe'),'5','--out',d/'positive',d/'control.dat')
        assert summary(z[-1])['full']==125
        old=(d/'positive_1.csv').read_bytes()
        call('collision',exe('reframe'),'5','--out',d/'positive',d/'control.dat',ok=1)
        assert (d/'positive_1.csv').read_bytes()==old
        call('control_mirror',exe('reflection'),'5','0','2','0','27',d/'ref5.dat','--out',d/'mirror5')
        a=call('alignment',exe('align'),'6','-1','0' if quick else '1',d/'fold')
        r=call('reflection',exe('reflection'),'6','0','-1' if quick else '2','0','50',d/'mirror.dat','--out',d/'reflection_hit')
        totals=Counter()
        for row in a:
            v=row.split()
            if v[:2]==['6','P']:
                for k,j in zip(v[3::2],v[4::2]):
                    totals[k]+=int(j)
        assert totals['pairs']==555748 and totals['reps']==27589
        assert r[-1].startswith('all 0 50 98848 ') and r[-1].endswith('reps 40641')
        if not quick:
            assert (totals['nodes'],totals['slices'],totals['last'],totals['full'])==(36003337,4,17,0)
            assert 'checked 40641 slices 54 full 0 nodes 72856875 last 327' in r[-1]
            for name in ('fold.dat','mirror.dat'):
                assert (d/name).read_text('ascii')==(HERE/name).read_text('ascii')
        py('check_windows','check_windows','6',HERE/'fold.dat',HERE/'mirror.dat')
        frame('saved',[HERE/'fold.dat',HERE/'mirror.dat'],(58,849,592,63,374))
    if args.stage in ('quick','catalogs','full'):
        py('axis','axis')
        py('catalog','catalog',HERE/'upstream.zip',d/'catalog')
        if quick:
            py('duplicate_catalog','catalog',HERE/'upstream.zip',d/'catalog',ok=1)
        for name,expected in EXPECTED.items():
            if quick and name not in ('brep','c5reps','dgpair','q337_rep'):
                continue
            params=['--twist',d/'catalog/twd_slices.raw'] if name=='twd_slices' else [d/'catalog'/(name+'.dat')]
            frame(name,params,expected)
    if args.stage in ('quick','regular','full'):
        d8=call('dihedral',exe('dihedral'),d/'d8.dat')
        assert len(d8)==2 and d8[0].endswith('slices 270') and d8[1].endswith('slices 52')
        frame('d8',[d/'d8.dat'],(322,5120,4854,44,298))
        for group,reps,nodes,expected in (
            ('4',567207,76542731,(13324,169484,166347,217,2048)),
            ('0',190472,70392968,(44570,59656,45450,140,694))):
            file=d/('reg'+group+'.dat')
            rows=call('regular_'+group,exe('regular'),group,'100' if quick else '0',file)
            stats=summary(rows[-1])
            assert stats['reps']==reps and stats['total']==812851200
            if quick:
                check_quick(stats,group,file)
            else:
                assert stats['nodes']==nodes and stats['checked']==reps and stats['full']==expected[0]
                frame('reg'+group,[file],expected)
        py('diagonal','diagonal')
    if args.stage in ('free','full'):
        dist=py('distinct','distinct')
        assert dist[-1]=='PASS distinct 6532 13'
        assert 'intersection 0 3 6 144 144 26 26 0' in dist
        py('ranks','reconstruct','ranks')
        rec=py('recover','reconstruct','control',*(d/f'five_{i}.csv' for i in range(1,7)))
        assert len(rec)==6 and all(x.startswith('recovered ') and x.endswith(' 500') for x in rec)
        for q,expected in (
            ('5',[(133,75789,5535744,58134),(22,327856,21206016,221808),(25,122176,3010560,33058)]),
            ('6',[(934,28809853744,11510487060480,23980566382),
                  (133,155448094720,56628935946240,117977560788),
                  (84,32274888704,5903283240960,12298713667)])):
            log=call('boundaries'+q,exe('pair_census'),q)
            totals=[summary(x) for x in log if x.startswith('q ')]
            keys=('boundaries','pairs','labelled','orbits')
            assert [tuple(v[k] for k in keys) for v in totals]==expected
        controls=call('joint5',exe('joint'),'5')
        stats=[summary(x.split(' cpu ')[0]) for x in controls]
        assert [(s['slices'],s['full'],s['last']) for s in stats]==[(12,1,121),(5,1,95),(66,4,479)]
        if args.stage=='free':
            sample=call('trial6',exe('joint'),'6',d/'boundaries6.log','2','512','2000000')
            groups=[summary(x.split(' pair_cpu ')[0]) for x in sample if x.startswith('b ')]
            assert [s['nodes'] for s in groups]==[2891720,1186047,1138828]
            assert all((s['joint'],s['stops'],s['slices'])==(4000000,2,0) for s in groups)
    print('PASS',args.stage,d,flush=True)

if __name__=='__main__':
    main()
