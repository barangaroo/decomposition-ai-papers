"""Exact polynomial cones in dimensions 6, 7 and 8 for the six-cycle crossing."""
if not __debug__:
    raise RuntimeError('Assertions required')
from pathlib import Path
from collections import Counter
from itertools import combinations
from math import factorial,prod
import sys,json
from flint import fmpz_mpoly_ctx
from joblib import Parallel,delayed
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cone_screen import graph_cases,forests,orderings
from order import prove_coverage

TARGETS={(5,6):253,(6,6):630,(6,7):635,(6,8):639}
def pure(m,j,k):
    return tuple(k*int(q==j) for q in range(m))

def polynomial(y,n,basis,price):
    w=[p*p for p in y]
    tree=sum(prod(w[j] for j in sub) for sub,val in basis if len(sub)==n-1)
    forest=sum(val*prod(w[j] for j in sub) for sub,val in basis if len(sub)==n-2)
    return sum(y)**2*forest-price*tree

def cut(y,c,n,m,basis,level,nodes):
    nodes[level]+=1
    assert level<90 and sum(nodes.values())<10000
    p=polynomial(y,n,basis,c)
    degree=2*n-2
    assert all(p[pure(m,j,degree)]>0 for j in range(m))
    if all(v>=0 for v in p.coeffs()):return None
    # Select a pair sharing a negative monomial. Any pair could be split.
    scores=Counter()
    for x,a in p.to_dict().items():
        if a<0:
            ids=[k for k,j in enumerate(x) if j]
            assert len(ids)>=2
            for i,j in combinations(ids,2):
                scores[i,j]+=int(-a)*prod(factorial(v) for v in x)
    i,j=max(scores,key=lambda k:(scores[k],k))
    branches=[]
    for alpha,beta in [(i,j),(j,i)]:
        child=[v+v[pure(m,alpha,1)]*v.context().gen(beta) for v in y]
        branches.append(cut(child,c,n,m,basis,level+1,nodes))
    return [i,j,*branches]

def ring(z,g,basis):
    m=len(z)
    u=[sum(z[i:]) for i in range(m)]
    y=[sum(u)+(10-m)*a for a in u]
    count=0
    for ordering in orderings(g):
        rank={j:i for i,j in enumerate(ordering)}
        p=polynomial([y[rank[j]] for j in range(m)],6,basis,630)
        assert p and all(v>0 for v in p.coeffs())
        assert p[pure(m,m-1,10)]==0
        for j in range(m-1):
            exp=list(pure(m,m-1,8));exp[j]=2
            assert p[tuple(exp)]>0
        count+=1
    assert count==60
    return count

def run(g,target):
    n=len(g);m=g.number_of_edges()
    R=fmpz_mpoly_ctx.get(tuple('q'+str(i) for i in range(m)))
    z=R.gens()
    basis=list(forests(g))
    edges=sorted(tuple(sorted(e)) for e in g.edges)
    state={'n':n,'edges':edges}
    if all(d==2 for _,d in g.degree):
        assert (n,m)==(6,6)
        leaves=ring(z,g,basis)
        state['rule']='cycle'
        depth=0
    else:
        y=[(10-m)*a+sum(z) for a in z]
        nodes=Counter()
        state['rule']=cut(y,TARGETS[n,m],n,m,basis,0,nodes)
        leaves=(sum(nodes.values())+1)//2
        depth=max(nodes)
    temp=target.with_suffix('.tmp')
    temp.write_text(json.dumps(state)+'\n')
    temp.replace(target)
    return n,m,leaves,depth

def main(base):
    base.mkdir(exist_ok=True,parents=True)
    jobs=[]
    for n,m in TARGETS:
        cases=list(graph_cases(n,m))
        actual=prove_coverage(n,m,cases)
        print(n,m,len(cases),'graphs',actual,'labelled')
        for idx,g in enumerate(cases):
            jobs.append(delayed(run)(g,base/f'g-{n}-{m}-{idx}.json'))
    results=Parallel(n_jobs=16)(jobs)
    assert len(jobs)==59
    for case in TARGETS:
        rows=[row for row in results if row[:2]==case]
        print(*case,'leaves',sum(r[2] for r in rows),'depth',max(r[3] for r in rows),
              'subdivided supports',sum(r[3]>0 for r in rows))
    print('total support count',len(results),'cones',sum(r[2] for r in results))
if __name__=='__main__':main(Path(sys.argv[1]))
