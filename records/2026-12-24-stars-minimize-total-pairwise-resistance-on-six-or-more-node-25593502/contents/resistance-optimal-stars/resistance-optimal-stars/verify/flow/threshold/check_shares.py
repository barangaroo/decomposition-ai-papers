"""Rebuild every coefficient from Laplacian minors. No graph library."""
if not __debug__:
    raise RuntimeError('Assertions required')
from itertools import combinations,permutations
from pathlib import Path
from joblib import Parallel,delayed
from flint import fmpz_mpoly_ctx
import json,sys,time

def orderings(n,m):
    pairs=list(combinations(range(n),2))
    result=set()
    for edges in combinations(pairs,m):
        component={0}
        for i in range(n):
            for a,b in edges:
                if a in component or b in component:component.update([a,b])
        if len(component)==n:result.add(edges)
    return result

def match(base):
    full={(5,6):205,(6,6):3660,(6,7):5700,(6,8):6165}
    remain={key:orderings(*key) for key in full}
    assert {k:len(v) for k,v in remain.items()}==full
    cases=[]
    for path in sorted(base.glob('g-*.json')):
        state=json.loads(path.read_text())
        n=state['n']
        edges=tuple(tuple(e) for e in state['edges'])
        m=len(edges)
        assert (n,m) in remain and edges in remain[n,m]
        for perm in permutations(range(n)):
            image=tuple(sorted(tuple(sorted((perm[i],perm[j]))) for i,j in edges))
            remain[n,m].discard(image)
        cyc=all(sum(v in edge for edge in edges)==2 for v in range(n))
        assert cyc==(state['rule']=='cycle')
        cases.append((n,edges,state['rule']))
    assert all(not v for v in remain.values()) and len(cases)==59
    return cases

def verify(n,edges,form):
    m=len(edges)
    ctx=fmpz_mpoly_ctx.get(tuple('x'+str(i) for i in range(m)))
    z=ctx.gens()
    def test(u,cycle=False):
        Y=[(10-m)*v+sum(u) for v in u]
        L=[[ctx.constant(0) for _ in range(n)] for _ in range(n)]
        for (a,b),p in zip(edges,Y):
            w=p**2
            L[a][a]+=w;L[b][b]+=w
            L[a][b]-=w;L[b][a]-=w
        def det(rows,cols):
            if len(rows)==1:return L[rows[0]][cols[0]]
            return sum((-1)**k*L[rows[0]][c]*det(rows[1:],cols[:k]+cols[k+1:])
                       for k,c in enumerate(cols) if L[rows[0]][c])
        tree=det(tuple(range(n-1)),tuple(range(n-1)))
        num=sum(det(v,v) for v in combinations(range(n),n-2))
        minimum=253 if n==5 else (630,635,639)[m-6]
        total=sum(Y)
        poly=total*total*num-minimum*tree
        terms=poly.to_dict()
        degree=2*n-2
        assert terms and all(c>0 and sum(x)==degree for x,c in terms.items())
        for j in range(m):
            key=[0]*m
            if cycle:
                key[-1]=degree
                assert tuple(key) not in terms
                if j+1==m:break
                key[-1]-=2;key[j]=2
            else:key[j]=degree
            assert tuple(key) in terms
        return 1
    if isinstance(form,tuple):
        # Check all 6! edge rankings. Form is a word of ranks with no quotient.
        assert len(form)==m==n==6 and sorted(form)==list(range(m))
        return test([sum(z[i:]) for i in form],True)
    assert form!='cycle'
    queue=[(form,list(z))]
    count=0
    while queue:
        item,v=queue.pop()
        if item is None:
            count+=test(v)
            continue
        assert type(item) is list and len(item)==4
        a,b,left,right=item
        assert type(a)==type(b)==int and 0<=a<b<m
        for low,high,branch in ((b,a,left),(a,b,right)):
            # In this child the old high variable equals new high + new low.
            child=[t+z[low]*(t[tuple(int(i==high) for i in range(m))]) for t in v]
            queue.append((branch,child))
    return count

def main(base):
    start=time.monotonic()
    cases=match(base)
    jobs=[]
    for n,edges,form in cases:
        if form=='cycle':jobs.extend(delayed(verify)(n,edges,word) for word in permutations(range(n)))
        else:jobs.append(delayed(verify)(n,edges,form))
    totals=Parallel(n_jobs=16)(jobs)
    assert len(totals)==778 and sum(totals)==933
    print('supports',len(cases),'unreduced ring orders',720,'other cones',sum(totals)-720,
          'elapsed',round(time.monotonic()-start,3))
if __name__=='__main__':main(Path(sys.argv[1]))
