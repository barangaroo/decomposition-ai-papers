"""Local stabilizer generator ranks and six-party pure-state tomography."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
DISC = HERE.parents[2]
DATA = DISC / 'results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json'
PHASES = DISC / 'campaigns/discovery-web-20261201/formal/quadratic_phases.json'

def elimination(eq, n):
    rows = [[x%5 for x in row] for row in eq]
    piv = []
    for j in range(n):
        r = len(piv)
        i = next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[r],rows[i] = rows[i],rows[r]
        inv = pow(rows[r][j],-1,5)
        rows[r] = [(v*inv)%5 for v in rows[r]]
        for i,z in enumerate(rows):
            if i!=r and z[j]:
                a=z[j]
                rows[i]=[(x-a*y)%5 for x,y in zip(z,rows[r])]
        piv.append(j)
    return rows[:len(piv)],piv

def kernel(rows,n):
    red,piv = elimination(rows,n)
    out=[]
    for i in range(n):
        if i not in piv:
            v=[0]*n;v[i]=1
            for j,row in zip(piv,red):
                v[j]=(-row[i])%5
            out.append(v)
    return out

def generators(G, phase):
    # Translate u by a. Required Z coefficient is (polar(Q)*a,0)+v*H.
    B = [[0]*6 for _ in range(6)]
    for (i,j), c in zip(combinations_with_replacement(range(6),2),phase):
        B[i][j]+=c
        B[j][i]+=c
    H=[[-G[j][i+6]%5 for j in range(6)] + [int(j==i) for j in range(6)] for i in range(6)]
    return G+[[0]*12 for _ in range(6)],[r+[0]*6 for r in B]+H

def census(G,phase,k):
    X,Z=generators(G,phase)
    equations=[([xx[i] for xx in X],[zz[i] for zz in Z]) for i in range(12)]
    space=[]; hist=Counter()
    for outside in combinations(range(12),12-k):
        local=kernel([r for i in outside for r in equations[i]],12)
        hist[len(local)]+=1
        if len(space)<12:
            space = elimination(space+local,12)[0]
    return len(space),hist,space

def main():
    data=json.loads(DATA.read_text())['classes']
    phases=json.loads(PHASES.read_text())
    print("class,phase,rank6,rank7,n0,n1,n2")
    for item in data:
        name,G = item['name'],item['G']
        for label,Q in [('zero',[]),('quadratic',phases[name])]:
            r6,h,s=census(G,Q,6)
            r7,_,_=census(G,Q,7)
            print(','.join(map(str,(name,label,r6,r7,h[0],h[1],h[2]))), flush=True)
            if label=='quadratic' and name=='M_16':
                assert all(not any(v[:6]) for v in s)
            assert r7==12
if __name__=='__main__':main()
