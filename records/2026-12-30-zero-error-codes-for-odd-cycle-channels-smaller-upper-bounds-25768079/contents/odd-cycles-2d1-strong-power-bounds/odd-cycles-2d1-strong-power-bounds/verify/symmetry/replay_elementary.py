"""Replay order-81 upper certificates beyond the fixed seed kernel."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from fixed_size_duals import check_dual


def replay_quotient(cert):
    mod=tuple(cert['mod'])
    rows=cert['matrix']
    group=set(product(*(range(m) for m in mod)))
    zero=(0,)*len(mod)
    def phi(x):
        return tuple(sum(i*j for i,j in zip(x,r))%m for r,m in zip(rows,mod))
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,mod))
    generated={zero}
    for j in range(5):
        col=[r[j] for r in rows]
        generated={add(pt,[k*t for t in col]) for pt in generated for k in range(9)}
    assert len(generated)==len(group)==729
    steps=[phi(v) for v in product((-1,0,1),repeat=5)]
    assert steps.count(zero)==1
    box={phi(v) for v in product((0,1),repeat=5)}
    assert len(box)==32
    return check_dual(cert,group,set(steps),box)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    data=json.loads((HERE/'elementary_full.json').read_text())
    assert data['mod']==[9,3,3,3,3] and data['matrix']==[
        [1]*5,[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
    bound=replay_quotient(data)
    print('Elementary full-support conditional bound:',bound,float(bound))
