"""Reconstruct every surviving phase direction directly from physical coordinates."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
DATA = HERE.parents[2]/"results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"
classes = json.loads(DATA.read_text())["classes"]
panels = json.loads((BASE/"algebra/erasure_menus.json").read_text())
all_words = np.array(list(product(range(5), repeat=6)))
messages = all_words[1:]
lines = messages[messages[np.arange(len(messages)),(messages!=0).argmax(axis=1)]==1]
fixed = (0,1,2,3,4,7)
star = [sorted((*fixed,b)) for b in range(12) if b not in fixed]
totals = Counter()
for code in classes:
    name = code["name"]
    # For each projective message record which physical sites it affects.
    patterns = ((lines @ np.array(code["G"]) % 5)!=0) @ (1<<np.arange(12))
    dual_patterns = ((lines @ np.array(code["H"]) % 5)!=0) @ (1<<np.arange(12))
    for erased in range(4):
        ask = star if erased==0 else panels[name][str(erased)]["sites"]
        primal,dual=[],[]
        for A in ask:
            outside = 4095 ^ sum(1<<j for j in A)
            v, = lines[(patterns & outside)==0]
            w, = lines[(dual_patterns & outside)==0]
            primal.append(v);dual.append(w)
        assert len(set(map(tuple,primal)))==len(ask)
        # Hyperplanes evaluate to zero at the deleted origin. No nonzero
        # functional may vanish on all remaining primal/dual lines.
        for L in (primal,dual):
            assert min(np.count_nonzero(lines@np.array(L).T % 5,axis=1)) > erased
        totals[(len(ask),erased)]+=1
print("Supports with distinct lines and puncture-safe primal/dual spans:", sorted(totals.items()))

# Construct a sharp witness and disjoint routes independently in the six-basis
# case. Coordinate relabeling identifies each basis with the Hamming graph.
def hamming_paths(x,y):
    diff = [j for j in range(6) if x[j]!=y[j]]
    same = [j for j in range(6) if x[j]==y[j]]
    orders = []
    for i in range(len(diff)):
        orders.append([(j,y[j]) for j in diff[i:]+diff[:i]])
    for j in diff:
        for a in set(range(5))-{x[j],y[j]}:
            orders.append([(j,a)]+[(k,y[k]) for k in diff if k!=j]+[(j,y[j])])
    for j in same:
        for a in set(range(5))-{x[j]}:
            orders.append([(j,a)]+[(k,y[k]) for k in diff]+[(j,x[j])])
    assert len(orders)==24
    used=set()
    for order in orders:
        v=list(x)
        for index,(j,a) in enumerate(order):
            assert v[j]!=a
            v[j]=a
            if index+1<len(order):
                assert tuple(v) not in used and tuple(v)!=x and tuple(v)!=y
                used.add(tuple(v))
        assert tuple(v)==y
x=(0,)*6
for h in range(1,7):
    hamming_paths(x,(1,)*h+(0,)*(6-h))
assert np.sum(np.count_nonzero(all_words,axis=1)==1)==24
print("24 internally disjoint paths for every Hamming-distance class; 24 zero neighbors isolate one live amplitude.")
