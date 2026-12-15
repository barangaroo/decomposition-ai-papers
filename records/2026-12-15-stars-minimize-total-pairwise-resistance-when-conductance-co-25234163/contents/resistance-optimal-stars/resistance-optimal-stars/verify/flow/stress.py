"""Recompute special cases and reject deliberately damaged proof inputs."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
from pathlib import Path
import copy, sys, subprocess
import numpy as np
from flint import fmpq_mat

import order as A
import stability as B
import minors
from cone_screen import graph_cases, forests
from check_witness import check, star, cycle

HERE=Path(__file__).resolve().parent
LOG=HERE.parent/'logs'
CASES={(4,4):(2,15,15,3,4,-14), (5,5):(5,222,222,12,18,-132),
       (5,6):(5,205,1230,60,90,-132), (6,6):(13,3660,3660,60,96,-372),
       (6,7):(19,5700,39900,660,1290,-2184), (6,8):(22,6165,345240,5280,10320,-2184)}

def records():
    return {name:(LOG/(name+'.log')).read_text().splitlines()
            for name in ('order-clean','independent','stability','minors')}

def coverage(log):
    main=[tuple(map(int,l.split())) for l in log['order-clean'] if l and l[0].isdigit()]
    assert main==[(*p,*v) for p,v in CASES.items()]
    c1=[l.split() for l in log['independent'] if l.startswith('begin ')]
    c2=[l.split() for l in log['independent'] if l.startswith('done ')]
    a=[l.split() for l in log['stability'] if l.startswith('stability ')]
    b=[l.split() for l in log['minors'] if l.startswith('minors ')]
    assert len(c1)==len(c2)==6 and len(a)==len(b)==3
    for j,((n,m),(_,labelled,total,*_)) in enumerate(CASES.items()):
        assert total*factorial(n)==labelled*factorial(m)
        assert tuple(map(int,c1[j][1:5]))==(n,m,total,comb(2*n+m-2,m-1))
        assert tuple(map(int,c2[j][1:4]))==(n,m,total) and c2[j][4]=='fresh'
        if n<6:
            assert tuple(map(int,a[j][1:]))==(n,m,total,comb(2*n+m-1,m-1))
            assert tuple(map(int,b[j][1:]))==(n,m,total,factorial(n-1)//2 if m==n else 0)
    return sum(v[2] for v in CASES.values())

def rational_test(g,y):
    n=len(g)
    edges=sorted(tuple(sorted(e)) for e in g.edges)
    assert len(y)==len(edges) and all(x>0 for x in y)
    L=[[0]*n for i in range(n)]
    for (i,j),x in zip(edges,y):
        L[i][i]+=x*x
        L[j][j]+=x*x
        L[i][j]-=x*x
        L[j][i]-=x*x
    ground=fmpq_mat([a[:-1] for a in L[:-1]]).inv()
    def a(i,j):
        return F(str(ground[i,j])) if max(i,j)<n-1 else F(0)
    raw=sum(a(i,i)+a(j,j)-2*a(i,j) for i,j in combinations(range(n),2))
    num=den=0
    for sub,fac in forests(g):
        weight=fac
        for t in sub:weight*=y[t]**2
        if len(sub)==n-2:num+=weight
        else:den+=weight
    assert raw==F(num,den)
    k=80 if n==4 else 250 if n==5 else 625
    equal=n<=5 and len(set(y))==1 and all(d==2 for _,d in g.degree())
    total=sum(y)
    assert raw*total**2>=k and (raw*total**2==k)==equal
    if n<6 and min(y)*8>=total:
        gap=8*total**4*raw-k*(7*total**2+n*sum(x*x for x in y))
        assert gap>=0 and (gap==0)==equal

def reject(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return 1
    raise AssertionError('accepted a corrupted certificate')

def control():
    cases=list(graph_cases(4,4))
    assert len(cases)==2
    p,q=cases
    bad=reject(A.prove_coverage,4,4,[p])
    bad+=reject(A.prove_coverage,4,4,[p,p])
    bad+=reject(check,4,cycle(4),81)
    bad+=reject(check,5,star(5),250)
    bad+=reject(check,6,cycle(6)[:-2],625)
    bad+=reject(check,4,cycle(4)+[(0,1)],80)
    idx,exp,features=A.build(4,4)
    pos={e:i for i,e in enumerate(exp)}
    def coefficients(g,k):
        return sum((v if len(sub)==2 else -k)*features[idx[sub]] for sub,v in forests(g))
    original=coefficients(p,80)
    assert original[pos[1,0,0,5]]==-8
    assert A.certify(original,exp,pos,4,4,False)>0
    bad+=reject(A.certify,coefficients(q,81),exp,pos,4,4,True)
    # Corrupt a mixed coefficient and force a negative child of a raw term.
    valid=coefficients(q,80)
    A.certify(valid,exp,pos,4,4,True)
    altered=valid.copy()
    altered[pos[2,0,0,4]]=-valid[pos[1,0,0,5]]
    bad+=reject(A.certify,altered,exp,pos,4,4,True)
    altered=original.copy()
    altered[pos[1,0,0,5]]=-100000
    bad+=reject(A.certify,altered,exp,pos,4,4,False)
    idx,exp,arr=B.data(4,4)
    coeff=sum((v if len(sub)==2 else -80)*arr[idx[sub]] for sub,v in forests(q))[None,:]
    B.certify(coeff,exp,4,4,True)
    for key,val in [((0,0,0,8),1), ((0,2,0,6),0), ((1,3,4,0),-1)]:
        altered=coeff.copy()
        altered[0,exp.index(key)]=val
        bad+=reject(B.certify,altered,exp,4,4,True)
    d=records()
    for name in d:
        changed=copy.deepcopy(d)
        index=next(i for i,l in enumerate(changed[name]) if '345240' in l or '1230' in l)
        changed[name].pop(index)
        bad+=reject(coverage,changed)
    return bad

def main():
    count=coverage(records())
    assert count==390267
    assert F(3,5)*(1-F(179,200)**2/F(379,200))**2-F(7,12)**3==F(568829843,387830700000)
    assert F(21,40)**3<F(3,20) and 12**12>7**7*25**5 and F(7,48)**17>F(1,8)**16
    for n,k in [(4,F(9,5)),(5,F(8,5))]:
        assert F(n,n-1)**16<k**8<F(n,n-1)**17
    finite=0
    for n,m in CASES:
        for g in graph_cases(n,m):
            for y in ([1]*m, [9-m]+[1]*(m-1), list(range(m,0,-1)), [10**12]+[1]*(m-1),
                      [10**12+1]+[10**12]*(m-1),[17,13]+[15]*(m-2)):
                rational_test(g,y)
                finite+=1
    bad=control()
    assert finite==396 and bad==16
    files=('stress.py','order.py','cone_screen.py','check_witness.py','stability.py','minors.py')
    for f in files:
        out=subprocess.run([sys.executable,'-O',str(HERE/f)],text=True,capture_output=True)
        assert out.returncode!=0 and 'Verification requires assertions' in out.stderr
    print(f'orders={count} stability=1467 rational_inputs={finite} rejected={bad} opt_refusals={len(files)}')

if __name__=='__main__':
    main()
