"""Authenticate and convert the complete set of upstream slice catalogues."""
from pathlib import Path
from zipfile import ZipFile
from contextlib import nullcontext
from hashlib import sha256
import csv
import argparse

HERE = Path(__file__).resolve().parent
with (HERE/'inputs.tsv').open(encoding='ascii') as f:
    INPUTS = list(csv.DictReader(f, delimiter='\t'))
sources = [(item['path'],int(item['rows'])) for item in INPUTS if item['format']!='twist5']
if len(INPUTS)!=14 or len({v['path'] for v in INPUTS})!=14:
    raise ValueError('unexpected manifest')
ARCHIVE_SHA = '3760794EF469AA6EF719F7D1887C18FAD53DCE3C2E5C947E01784FD31A9F858E'

def digest(stream):
    h=sha256()
    for chunk in iter(lambda:stream.read(1<<17),b''):
        h.update(chunk)
    return h.hexdigest().upper()

def convert(line,kind):
    fields=line.split()
    if kind in ('cyclic7','twist5'):
        if len(fields)!=(7 if kind=='cyclic7' else 5):
            raise ValueError('wrong number of squares')
        missing,*squares=fields
        if (len(missing)!=36 or set(missing)!=set('012345')
                or any(len(s)!=36 or s.count('6')!=6 or not set(s)<=set('0123456') for s in squares)):
            raise ValueError('bad square encoding')
        if kind=='twist5':
            return ' '.join(fields)
        if any(sorted(s[h] for s in fields)!=list('0123456') for h in range(36)):
            raise ValueError('incompatible cyclic layers')
        return ''.join(f"{j}{k//6}{k%6}{c}" for j,s in enumerate(squares)
                       for k,c in enumerate(s) if c!='6')
    if len(fields)!={'index5':5,'index2':2,'slice2':2}[kind]:
        raise ValueError('wrong number of fields')
    if kind=='slice2':
        if fields[0]!='slice':
            raise ValueError('missing slice marker')
    elif any(not v.lstrip('-').isdigit() or len(v)>20 for v in fields[:-1]):
        raise ValueError('bad numeric header')
    if len(fields[-1])!=720 or set(fields[-1])!=set('012345'):
        raise ValueError('invalid 180-row record')
    return fields[-1]

def output_name(item):
    return 'twd_slices.raw' if item['format']=='twist5' else Path(item['path']).name

def unpack(project,dest):
    zipped=project.is_file()
    if zipped and project.resolve()==(HERE/'upstream.zip').resolve():
        with project.open('rb') as stream:
            if digest(stream)!=ARCHIVE_SHA:
                raise ValueError('bundled archive hash mismatch')
    with ZipFile(project,'r') if zipped else nullcontext() as z:
        def source(path):
            if zipped:
                if z.namelist().count(path)!=1:
                    raise ValueError(f'absent or duplicate member {path}')
                return z.open(path)
            return (project/path).open('rb')
        for item in INPUTS:
            path=item['path']
            if (dest/output_name(item)).exists():
                raise FileExistsError(dest/output_name(item))
            with source(path) as f:
                if digest(f)!=item['sha256']:
                    raise ValueError(f'{path} SHA-256 mismatch')
        dest.mkdir(parents=True,exist_ok=True)
        for item in INPUTS:
            path=item['path']
            out=dest/output_name(item)
            n=0
            h=sha256()
            with source(path) as raw,out.open('x',encoding='ascii',newline='\n') as dst:
                for n,line in enumerate(raw,1):
                    h.update(line)
                    try:
                        dst.write(convert(line.decode('ascii'),item['format'])+'\n')
                    except ValueError as exc:
                        raise ValueError(f'{path} line {n} {exc}') from exc
            if n!=int(item['rows']) or h.hexdigest().upper()!=item['sha256']:
                raise ValueError(f'{path} line count or digest changed')
            print(out,n)

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("project", type=Path)
    cli.add_argument("dest", type=Path)
    args = cli.parse_args()
    unpack(args.project,args.dest)

if __name__=="__main__":
    main()
