"""Parity tests and exact recovery from the repeated ordinary rows."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from distinct import canonical, shifts, bits, span

def valid(q,n):
    return (w for w in product(range(q+1),repeat=n) if w.count(q)<=1)

def reduce_row(rows,z):
    # Bit 0 is the right-hand side in an augmented system.
    while z>1:
        h = z.bit_length()-1
        if h not in rows:
            rows[h] = z
            return True
        z ^= rows[h]
    if z:
        raise ValueError('inconsistent projection parities')
    return False

def rank(data):
    rows = {}
    for z in data:
        reduce_row(rows,z << 1)
    return len(rows)

def algebra(export):
    # Windows that contain a repeated value have no all-distinct extension.
    orbits = [w for w in valid(6,5) if canonical(w)==w]
    high = [w for w in orbits if len(set(w))==5]
    low = [w for w in orbits if len(set(w))<5]
    assert (len(low),len(high))==(2352,504)
    index = {v:i for i,v in enumerate(low+high)}
    first,last = [],[]
    for w in valid(6,4):
        row = sum(1 << index[canonical(w+(x,))] for x in range(7) if x!=6 or x not in w)
        (first if len(set(w))<4 else last).append(row)
    assert (len(first),len(last))==(1320,840)
    r = rank(first)
    h = rank(z >> len(low) for z in last)
    full = rank(first+last)
    assert (r,h,full)==(1104,484,1602)
    print('ranks repeated distinct all extra',r,h,full,full-r-h)
    # First eliminate just the distinct columns. Save each dependent
    # equation in the original repeated variables before reducing by R.
    left = {}
    aux = {}
    for row in first:
        reduce_row(left,(row << 1)|1)
    choices = set()
    for row in last:
        z = (row << 1)|1
        while z.bit_length()>len(low)+1:
            k = z.bit_length()-1
            if k not in aux:
                aux[k] = z
                break
            z ^= aux[k]
        else:
            choices.add(z)
    assert len(aux)==484
    selected = []
    for z in sorted(choices,key=lambda z:(z.bit_count(),z)):
        if reduce_row(left,z):
            selected.append(z)
            assert all(len(set(low[i]))==4 for i in bits(z >> 1))
    assert len(selected)==14 and len(left)==1118
    print('checks rhs sizes',[(z&1,(z >> 1).bit_count()) for z in selected])
    if export:
        for z in selected:
            print('test',z&1,*(''.join(map(str,low[i])) for i in bits(z >> 1)))
    mask = ((1 << len(high))-1) << len(low)
    for n in range(7):
        if n:
            mask |= sum(1<<i for i,v in enumerate(low) if len(set(v))==4 and v.count(n-1)==2)
        base = rank(z&mask for z in first)
        allrows = rank(z&mask for z in first+last)
        delta = allrows-base-h
        assert (base,delta)==(146*n,(0,5,10,13,14,14,14)[n])
        print('vary',n,mask.bit_count(),base,allrows,delta)

def covered(orbits):
    blocks = set()
    for w in orbits:
        for t in set(shifts(w)):
            if t[:4] in blocks:
                raise ValueError('repeated four-column projection')
            blocks.add(t[:4])
    return blocks

def extend(q,repeated):
    """Input is the full set of ordinary repeated rows, including rotations."""
    if any(len(w)!=5 or not set(w)<=set(range(q)) or len(set(w))==5 or
           w[1:]+w[:1] not in repeated for w in repeated):
        raise ValueError('expected cyclic ordinary repeated rows')
    orbits = {canonical(w) for w in repeated}
    old = covered(orbits)
    orbits.update(canonical(w+(q,)) for w in product(range(q),repeat=4)
                  if len(set(w))<4 and w not in old)
    old = covered(orbits)
    free = {w for w in valid(q,4) if w not in old}
    if any(len(set(w))<4 for w in free) or len(free)%5:
        raise ValueError('incomplete repeated cover')
    if q==6:
        assert len(free)<=500
    pool = []
    lines = {w:0 for w in sorted(free)}
    for w in valid(q,5):
        if len(set(w))!=5 or w!=canonical(w):
            continue
        cells = [v[:4] for v in shifts(w)]
        if all(v in free for v in cells):
            for v in cells:
                lines[v] |= 1<<len(pool)
            pool.append(w)
    pivots = {}
    for row in lines.values():
        reduce_row(pivots,(row << 1)|1)
    variables = [j for j in range(1,len(pool)+1) if j not in pivots]
    assert len(variables)<=1
    if q==6:
        assert len(variables)==int(sum(q not in w for w in free)==360)
    answers = []
    for start in span([1<<j for j in variables]):
        z = start|1
        for j in sorted(pivots):
            if (z&pivots[j]).bit_count()&1:
                z |= 1<<j
        z >>= 1
        if 5*z.bit_count()!=len(free):
            continue
        assert all((line&z).bit_count()==1 for line in lines.values())
        complete = orbits | {pool[i] for i in bits(z)}
        assert covered(complete)==set(valid(q,4))
        rows = {t for w in complete if q not in w for t in shifts(w)}
        assert len(rows)==(q-1)*q**3
        for cols in combinations(range(5),3):
            margin = Counter(tuple(w[j] for j in cols) for w in rows)
            assert len(margin)==q**3 and set(margin.values())=={q-1}
        for cols in combinations(range(5),4):
            assert len({tuple(w[j] for j in cols) for w in rows})==len(rows)
        answers.append(rows)
    assert len(answers)<=1
    return answers

def main():
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    p = ArgumentParser()
    p.add_argument('mode',choices=['ranks','export','control','solve'])
    p.add_argument('files',nargs='*',type=Path)
    args = p.parse_args()
    if args.mode in ('ranks','export'):
        algebra(args.mode=='export')
        return
    if not args.files:
        p.error('missing CSV data')
    for f in args.files:
        data = [tuple(map(int,line.split(','))) for line in f.read_text('ascii').splitlines()]
        rows = set(data)
        if len(rows)!=len(data):
            raise ValueError('duplicate rows')
        if args.mode=='control':
            repeated = {w for w in rows if len(set(w))<5}
            assert extend(5,repeated)==[rows]
            print('recovered',len(repeated),len(rows))
        else:
            answers = extend(6,rows)
            print('solutions',len(answers))
            for answer in answers:
                for v in sorted(answer):
                    print(*v,sep=',')

if __name__=='__main__':
    main()
