"""Exact coefficient test for the all-pairs unit budget with alpha=1/2.

Uses the labelled graph count as a coverage check on atlas representatives.
Multiplication by the largest share is optional and tested exactly. This
program does not prove the mathematical reduction to the polynomial test.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import hashlib, json, os, sys
from math import comb, factorial
from functools import lru_cache
from joblib import Parallel, delayed
from cone_screen import nx, np, build, forests, orderings, graph_cases

ROOT=Path(__file__).resolve().parents[1]
VALUES={4:80,5:250,6:625}
WORKERS=16

@lru_cache(None)
def connected(n,m):
    if m<0 or m>comb(n,2):return 0
    # Subtract by the order and edge count of the component containing vertex zero.
    return comb(comb(n,2),m)-sum(comb(n-1,k-1)*connected(k,j)*comb(comb(n-k,2),m-j)
                                 for k in range(1,n) for j in range(m+1))

def prove_coverage(n,m,cases):
    expected=connected(n,m)
    expanded=0
    for j,g in enumerate(cases):
        assert len(g)==n and nx.is_connected(g) and g.number_of_edges()==m
        assert all(not nx.is_isomorphic(g,h) for h in cases[:j])
        aut=sum(1 for _ in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        assert factorial(n)%aut==0 and factorial(m)%aut==0
        expanded+=factorial(n)//aut
    assert expanded==expected,(expanded,expected)
    return expected

def add_unit(e,k,delta):
    v=list(e);v[k]+=delta;return tuple(v)

def certify(p,exp,pos,m,n,cycle):
    # z_m=x_m is strictly positive. The pure last term excludes equality
    # unless this is a winning cycle. Mixed terms force equal cycle shares.
    d=2*n-2
    last=(0,)*(m-1)+(d,)
    assert int(p[pos[last]])>=0 and (int(p[pos[last]])==0)==cycle
    def lifted(v):
        return sum(int(p[pos[t]]) for i in range(m) if v[i] and (t:=add_unit(v,i,-1)) in pos)
    if cycle:
        for i in range(m-1):
            test=add_unit(add_unit(last,m-1,-1),i,2)
            assert lifted(test)>0
    negatives=np.flatnonzero(p<0)
    # All other coefficients of (sum z) P are sums of nonnegative terms.
    for j in negatives:
        e=exp[j]
        for k in range(m):
            child=add_unit(e,k,1)
            value=lifted(child)
            assert value>=0,(n,m,child,value,[(exp[q],int(p[q])) for q in negatives[:6]])
    return len(negatives)

def graph_run(g,n,m,idx,exp,pos,features,cache):
    code=nx.to_graph6_bytes(g,header=False).strip().decode()
    name=hashlib.sha256(code.encode()).hexdigest()[:14]
    target=cache/(name+'.json')
    if target.exists():return json.loads(target.read_text())
    k=VALUES[n]
    cycle=(n<=5 and all(d==2 for _,d in g.degree()))
    data=list(forests(g))
    orders=list(orderings(g))
    assert len(orders)>0
    neg_orders=neg_terms=0
    minraw=0
    # Each Gi represents connected graphs only. All permutations are visited.
    for start in range(0,len(orders),96):
        chunk=orders[start:start+96]
        mat=np.zeros((len(chunk),len(idx)),dtype=np.int32)
        for i,order in enumerate(chunk):
            inv={e:j for j,e in enumerate(order)}
            for sub,v in data:
                j=idx[tuple(sorted(inv[e] for e in sub))]
                mat[i,j]=v if len(sub)==n-2 else -k
        polys=mat@features
        minraw=min(minraw,int(polys.min()))
        for order,p in zip(chunk,polys):
            try:
                count=certify(p,exp,pos,m,n,cycle)
            except AssertionError as err:
                raise AssertionError((code,order,*err.args)) from err
            neg_orders+=int(count>0);neg_terms+=count
    row=dict(code=code,orders=len(orders),negative_orders=neg_orders,
             negative_terms=neg_terms,min_raw=minraw,winning_cycle=cycle)
    tmp=target.with_suffix('.tmp')
    tmp.write_text(json.dumps(row))
    tmp.replace(target)
    return row

def main(sizes,checkpoints=False):
    dig=hashlib.sha256(b''.join((Path(__file__).parent/f).read_bytes()
                              for f in ['order.py','cone_screen.py'])).hexdigest()
    out={}
    for n in sizes:
        for m in range(n,2*n-3):
            cases=list(graph_cases(n,m))
            labelled=prove_coverage(n,m,cases)
            idx,exp,F=build(n,m)
            pos={e:j for j,e in enumerate(exp)}
            assert all(v>=0 for v in F.min(axis=1))
            # All products are of nonnegative integer-coefficient forms. For
            # fixed m,n every feature polynomial evaluated at ones has value
            # <= (m(m+1)/2)^2 m^(2n-4), so it fits even before this check.
            assert (m*(m+1)//2)**2*m**(2*n-4)<2**63
            bound=(n*n//4)*F[:comb(m,n-2)].sum(axis=0)+VALUES[n]*F[comb(m,n-2):].sum(axis=0)
            assert int(bound.max())<2**31
            G=np.ascontiguousarray(F.T,dtype=np.int32).T
            cache=ROOT/'scratch'/('order-'+dig[:12])/f'{n}-{m}'
            if not checkpoints:cache=cache/('fresh-'+str(os.getpid()))
            cache.mkdir(parents=True,exist_ok=False if not checkpoints else True)
            rows=Parallel(n_jobs=WORKERS,prefer='threads')(delayed(graph_run)(g,n,m,idx,exp,pos,G,cache) for g in cases)
            total=sum(r['orders'] for r in rows)
            assert total*factorial(n)==labelled*factorial(m)
            assert sum(int(r['winning_cycle']) for r in rows)==int(n<=5 and n==m)
            out[f'{n}-{m}']=dict(n=n,m=m,ordered=total,labelled=labelled,absolute_bound=int(bound.max()),graphs=rows)
            print(n,m,len(rows),labelled,total,sum(r['negative_orders'] for r in rows),
                  sum(r['negative_terms'] for r in rows),min(r['min_raw'] for r in rows),flush=True)
    if checkpoints:
        (ROOT/'logs'/'order.json').write_text(json.dumps(dict(source=dig,results=out),indent=1)+'\n')
    return out

if __name__=='__main__':
    main([int(a) for a in sys.argv[1:] if a.isdigit()] or list(VALUES),'--resume' in sys.argv)
