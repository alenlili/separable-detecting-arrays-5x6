"""Independently verify a pair of star-completed order-7 squares."""

from pathlib import Path
import sys

def graph(s):
    assert len(s)==49 and s[0]=='0'
    assert all(set(s[7*j:7*j+7])==set(s[j::7])==set('0123456') for j in range(7))
    return {(i//7,i%7,int(s[i]))for i in range(1,49)}
def sizes(left,right):
    u,v=graph(left),graph(right)
    assert not u&v
    adj={p:set()for p in u|v}
    for i in range(3):
        pieces={}
        for p in u|v:
            pieces.setdefault(p[:i]+p[i+1:],[]).append(p)
        assert len(pieces)==48
        for a,b in pieces.values():
            adj[a].add(b)
            adj[b].add(a)
    remaining=u|v
    result=[]
    while remaining:
        waiting=[remaining.pop()]
        vertices=[]
        while waiting:
            p=waiting.pop()
            vertices.append(p)
            waiting.extend(adj[p]&remaining)
            remaining-=adj[p]
        assert 2*len(set(vertices)&u)==len(vertices)
        result.append(len(vertices)//2)
    return sorted(result)

if __name__=='__main__':
    text=Path(sys.argv[1]).read_text().splitlines()
    a,b=text[0].split()
    n=sizes(a,b)
    print('component sizes',n,'colorings',2**len(n))
    assert n==[4]*6+[24]

