"""Replay the exhaustive mixed subgroup census and its conditional duals."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter,defaultdict
from itertools import permutations, product
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from replay_elementary import replay_quotient

E=list(product(range(3),repeat=5))
RAYS=((1,0),(0,1),(1,1),(1,2))
SHAPES=[(4,1),(3,2),(3,1,1),(2,2,1),(2,1,1,1)]


def check_shape(shape, rows):
    cols=[r for r,count in zip(RAYS,shape) for _ in range(count)]
    def parity(v):
        return tuple(sum(x*c[j] for x,c in zip(v,cols))%3 for j in (0,1))
    W=[v for v in E if parity(v)==(0,0)]
    assert len(W)==27
    # Independent classification by images of subspaces and cosets. The
    # two mod-3 forms have the same kernel iff their three independent
    # spanning checks stay zero under a signed coordinate permutation.
    # A span enumeration prevents incorrectly choosing dependent checks.
    span={(0,)*5}
    basis=[]
    for w in W:
        if w not in span:
            basis.append(w)
            span={tuple((x+k*y)%3 for x,y in zip(v,w)) for v in span for k in range(3)}
    assert len(basis)==3 and span==set(W)
    stabilizer=[]
    for perm in permutations(range(5)):
        for signs in product((-1,1),repeat=5):
            if all(parity([v[j]*s for j,s in zip(perm,signs)])==(0,0) for v in basis):
                stabilizer.append((perm,signs))
    Wcount=3840//len(stabilizer)
    assert Wcount*len(stabilizer)==3840
    def flag(g):
        # Give the first nonzero residue a fixed sign and use the ternary
        # syndrome of its lift. Adding 3W changes neither part.
        g=tuple(x%9 for x in g)
        if next(x%3 for x in g if x%3)==2: g=tuple(-x%9 for x in g)
        return tuple(x%3 for x in g),parity(tuple(x//3 for x in g))
    expected={flag(tuple(x+3*y for x,y in zip(v,u))) for v in W if any(v) for u in E}
    assert len(expected)==117
    seen=set()
    counts=Counter()
    winners=[]
    for case in rows:
        g=case['generator']
        assert flag(g)[0] in W
        orbit={flag([s*g[j] for j,s in zip(p,signs)]) for p,signs in stabilizer}
        assert len(orbit)==case['orbit'] and orbit<=expected and orbit.isdisjoint(seen)
        seen|=orbit
        mod=case['mod']
        matrix=case['matrix']
        assert mod==[9,9,3,3] and len(matrix)==4 and all(len(r)==5 for r in matrix)
        def phi(v):
            return tuple(sum(x*y for x,y in zip(r,v))%m for r,m in zip(matrix,mod))
        # Exhibit 81 distinct translations mapping to zero.
        H={tuple((k*x+3*y)%9 for x,y in zip(g,w)) for k in range(3) for w in W}
        assert len(H)==81 and {phi(h) for h in H}=={(0,0,0,0)}
        # Surjectivity proves equality. The same argument handles a looped case.
        image={(0,0,0,0)}
        for col in zip(*matrix):
            image={tuple((x+k*y)%m for x,y,m in zip(z,col,mod)) for z in image for k in range(9)}
        assert len(image)==729
        loops=sum(v in H for v in (tuple(x%9 for x in t) for t in product((-1,0,1),repeat=5)))-1
        assert loops==case['loops']
        label=case['case']
        if loops:
            counts['looped classes']+=1
            counts['looped subgroups']+=len(orbit)*Wcount
        else:
            cert=json.loads((HERE/'anchored'/f'{label}.json').read_text())
            assert cert['case']==label and cert['mod']==mod and cert['matrix']==matrix
            bound=replay_quotient(cert)
            assert not cert['boxes']
            counts['certified classes']+=1
            counts['certified subgroups']+=len(orbit)*Wcount
            winners.append((bound,label))
    assert seen==expected
    return Wcount,counts,winners


def main():
    if not __debug__: raise RuntimeError('assertions required')
    by_shape=defaultdict(list)
    for r in json.loads((HERE/'cases.json').read_text()):
        by_shape[tuple(r['shape'])].append(r)
    assert set(by_shape)==set(SHAPES)
    totals=Counter()
    howmany=0
    winners=[]
    for shape,rows in by_shape.items():
        n,counts,bounds=check_shape(shape,rows)
        howmany+=n
        totals.update(counts)
        winners.extend(bounds)
        print(shape,n,'ternary torsion spaces;',dict(counts),flush=True)
    # Rank-two ternary parity matrices, before changes of row basis.
    all_torsion=(3**5-1)*(3**5-3)//((3**2-1)*(3**2-3))
    axis_free=(8**5-4*2**5)//48
    assert howmany==axis_free==680 and all_torsion==1210
    assert totals['certified subgroups']+totals['looped subgroups']==axis_free*117
    assert totals['certified classes']==96 and totals['looped classes']==23
    print(dict(totals), 'axis-containing subgroups:',(all_torsion-axis_free)*117)
    bound,label=max(winners)
    print('Largest exact mixed conditional bound',bound,'in',label,float(bound))


if __name__=='__main__':
    main()
