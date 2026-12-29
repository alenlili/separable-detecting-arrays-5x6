"""Count possible individual gap squares for a pair of commuting swaps."""
from collections import Counter
from math import factorial

def frequency(m):
    swap = tuple(i if i<m else i^1 for i in range(6))
    occupied = [0]*6
    hist = [0]*m
    totals = Counter()

    def fill(i,j):
        if i==6:
            totals[tuple(sorted(hist))] += 1
            return
        for x in range(m if i==j else 6):
            y = swap[x]
            if occupied[i]>>x&1 or occupied[j]>>y&1:
                continue
            occupied[i] |= 1<<x
            occupied[j] |= 1<<y
            if i==j:
                hist[x] += 1
            if j<5:
                fill(i,j+1)
            else:
                fill(i+1,i+1)
            if i==j:
                hist[x] -= 1
            occupied[i] &= ~(1<<x)
            occupied[j] &= ~(1<<y)
    fill(0,0)
    good = totals[(4-m,)+(6-m,)*(m-1)]
    c = factorial(m)*factorial((6-m)//2)*2**((6-m)//2)
    print(m,sorted(totals.items()),'total',sum(totals.values()),'allowed',good,'centralizer',c)
    expected = {2: {(0,6):3360, (2,4):10080},
                4: {(0,0,0,6):4800, (0,0,2,4):43200, (0,2,2,2):74880}}
    assert dict(totals)==expected[m]
    assert (good,c)=={2:(10080,16),4:(74880,48)}[m] and good%c==0
    return good//c

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    n = frequency(2)+frequency(4)
    assert n*n//2==2398050
    print('lower bound after diagonal test and equivalences',n*n//2)
