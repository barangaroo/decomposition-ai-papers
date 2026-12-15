"""Independent codeword enumeration in different coordinates from locality.py."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import csv, json
import numpy as np

HERE=Path(__file__).resolve().parent
DISC=HERE.parents[2]
DATA=DISC/'results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json'
PHASES=DISC/'campaigns/discovery-web-20261201/formal/quadratic_phases.json'
msgs=(np.arange(15625)[:,None]//5**np.arange(6))%5
representatives=msgs[1:]
representatives=representatives[representatives[np.arange(len(representatives)),(representatives!=0).argmax(axis=1)]==1]

def span(rows):
    # Exact base-five digit encoding of the full linear span.
    points=np.zeros((1,6),dtype=int)
    basis_indices={0}
    for r in rows:
        if int(r@ (5**np.arange(6))) in basis_indices: continue
        points=np.concatenate([(points+k*r)%5 for k in range(5)])
        basis_indices=set((points@(5**np.arange(6))).tolist())
        if len(points)==15625: break
    return {5**k:k for k in range(7)}[len(points)]

def lines_at_six(G):
    words=(representatives@G)%5
    masks=(words!=0)@(2**np.arange(12))
    six=(words!=0).sum(axis=1)==6
    support={int(v):r for v,r in zip(masks[six],representatives[six])}
    assert len(support)==six.sum()
    return support

def polar(q):
    b=np.zeros((6,6),int)
    for (i,j),v in zip(combinations_with_replacement(range(6),2),q):
        b[i,j]+=v
        b[j,i]+=v
    return b%5

def replay():
    result={}
    phases=json.loads(PHASES.read_text())
    for d in json.loads(DATA.read_text())['classes']:
        name=d['name']
        G=np.array(d['G']);H=np.array(d['H'])
        primal=lines_at_six(G)
        dual=lines_at_six(H)
        assert span(primal.values())==span(dual.values())==6
        for label,Q in [('zero',[]),('quadratic',phases[name])]:
            B=polar(Q)
            good=[v for a,v in primal.items() if (4095^a) not in primal or v@B@primal[4095^a]%5==0]
            result[name,label]=6+span(good)
    for row in csv.DictReader((HERE/'locality.csv').open()):
        assert result[row['class'],row['phase']]==int(row['rank6'])
        assert int(row['rank7'])==12
    print(Counter(result.values()),'rank-6 and rank-7 census agrees on 62 cases')
if __name__=='__main__':replay()
