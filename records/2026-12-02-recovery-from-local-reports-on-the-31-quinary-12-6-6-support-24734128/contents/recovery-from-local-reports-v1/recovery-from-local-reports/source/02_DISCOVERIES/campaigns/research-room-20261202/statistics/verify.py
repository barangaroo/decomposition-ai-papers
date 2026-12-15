"""Independent upper certificate: use only the 12 physical question labels and G."""
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[2]/"results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"


def echelon(rows, cols):
    a = [list(r) for r in rows]
    pivots=[]
    for j in range(cols):
        i=len(pivots)
        h=next((h for h in range(i,len(a)) if a[h][j]),None)
        if h is None: continue
        a[h],a[i]=a[i],a[h]
        iv=pow(a[i][j],-1,5)
        a[i]=[(v*iv)%5 for v in a[i]]
        for t, r in enumerate(a):
            if t!=i and r[j]:
                m=r[j]
                a[t]=[(x-m*y)%5 for x,y in zip(r,a[i])]
        pivots.append(j)
    return a,pivots


def local_check(G, cols):
    M=[[r[c] for c in cols] for r in G]
    a,piv=echelon(M,6)
    if len(piv)==6:return None
    assert len(piv)==5
    free=next(iter(set(range(6))-set(piv)))
    h=[0]*12;h[cols[free]]=1
    for j,k in enumerate(piv):h[cols[k]]=-a[j][free]%5
    return h


def certify(G, queries, t):
    rows=[local_check(G,[c-1 for c in q]) for q in queries]
    assert len({tuple(sorted(q)) for q in queries})==len(rows)
    n=0
    for erased in combinations(range(len(rows)),t):
        remain=[r for i,r in enumerate(rows) if i not in erased]
        assert None in remain
        _,piv=echelon([r for r in remain if r is not None],12)
        assert len(piv)==6
        n+=1
    return n

if __name__=='__main__':
    menus=json.loads((HERE/'menus.json').read_text())
    data=json.loads(DATA.read_text())['classes']
    totals=[0,0]
    for c in data:
        asks=menus[c['name']]
        assert set(map(tuple,asks['one_loss']))<=set(map(tuple,asks['two_losses']))
        for i,key in enumerate(('one_loss','two_losses')):
            totals[i]+=certify(c['G'],asks[key],i+1)
    print(f'{len(data)} classes; all {totals[0]} one-loss and {totals[1]} two-loss choices passed')
