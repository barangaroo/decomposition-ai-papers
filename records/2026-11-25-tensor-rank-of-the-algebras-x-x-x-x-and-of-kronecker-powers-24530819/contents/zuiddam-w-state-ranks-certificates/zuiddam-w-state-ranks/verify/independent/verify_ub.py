#!/usr/bin/env python3
"""Independent exact verifier for upper-bound decompositions of the structure tensor
of A_{d,n} = F[x1..xn]/(x1^d..xn^d)  (W_3^{boxtimes n} = A_{2,n}).
Target: T[I,J,K] = 1 iff I+J = K (componentwise, all exps < d); 0 otherwise.
Also tries the symmetric (complemented third factor) convention and both digit orders.
Coefficients: int, Fraction, or pairs [p,q] meaning p + q*sqrt(D) (exact arithmetic in Q(sqrt D))."""
import json, sys, itertools
from fractions import Fraction as Fr

class QD:
    __slots__=('a','b')
    D=None
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): o=o if isinstance(o,QD) else QD(o); return QD(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __mul__(s,o): o=o if isinstance(o,QD) else QD(o); return QD(s.a*o.a+QD.D*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def __eq__(s,o): o=o if isinstance(o,QD) else QD(o); return s.a==o.a and s.b==o.b
    def iszero(s): return s.a==0 and s.b==0

def parse(x, D):
    if isinstance(x,list):
        return QD(Fr(x[0]),Fr(x[1]))
    return Fr(x)

def target(d,n,order,sym):
    N=d**n
    def digits(i):
        ds=[]
        for _ in range(n): ds.append(i%d); i//=d
        return ds if order=='little' else ds[::-1]
    def index(ds):
        ds = ds if order=='little' else ds[::-1]
        i=0
        for t in reversed(ds): i=i*d+t
        return i
    T={}
    for i in range(N):
        I=digits(i)
        for j in range(N):
            J=digits(j)
            K=[a+b for a,b in zip(I,J)]
            if max(K)<d:
                if sym: K=[d-1-k for k in K]
                T[(i,j,index(K))]=1
    return T

def check(path,d,n,D=None,ring='Q',permute=None):
    QD.D=D
    js=json.load(open(path))
    terms=js['terms']; R=len(terms)
    N=d**n
    A=[[parse(x,D) for x in t['a']] for t in terms]
    B=[[parse(x,D) for x in t['b']] for t in terms]
    C=[[parse(x,D) for x in t['c']] for t in terms]
    assert all(len(v)==N for v in A+B+C)
    if ring=='ZT':
        allv=[x for v in A+B+C for x in v]
        assert all(x in (-1,0,1) for x in allv), "non-ternary entry"
    # compute sum tensor sparse
    S={}
    for r in range(R):
        nzA=[(i,x) for i,x in enumerate(A[r]) if not (x.iszero() if isinstance(x,QD) else x==0)]
        nzB=[(i,x) for i,x in enumerate(B[r]) if not (x.iszero() if isinstance(x,QD) else x==0)]
        nzC=[(i,x) for i,x in enumerate(C[r]) if not (x.iszero() if isinstance(x,QD) else x==0)]
        for i,a in nzA:
            for j,b in nzB:
                ab=a*b
                for k,c in nzC:
                    key=(i,j,k); S[key]=S.get(key,0)+ab*c
    def nz(v): return not (v.iszero() if isinstance(v,QD) else v==0)
    S={k:v for k,v in S.items() if nz(v)}
    results={}
    for order in ('little','big'):
        for sym in (False,True):
            T=target(d,n,order,sym)
            for perm in itertools.permutations(range(3)):
                Tp={tuple(k[p] for p in perm):1 for k in T}
                ok = set(S)==set(Tp) and all(S[k]==1 for k in Tp)
                if ok: results[(order,sym,perm)]=True
    return R, results, len(S)

if __name__=='__main__':
    path=sys.argv[1]; d=int(sys.argv[2]); n=int(sys.argv[3])
    D=int(sys.argv[4]) if len(sys.argv)>4 and sys.argv[4]!='-' else None
    ring=sys.argv[5] if len(sys.argv)>5 else 'Q'
    if ring=='ZT':
        # for ternary, verify exactly over Z (integers), which implies every commutative ring
        pass
    R,res,ns=check(path,d,n,D,ring)
    print(f"{path}\n  A_{{{d},{n}}} dim {d**n}, rank {R}, ring {ring}{' D='+str(D) if D else ''}, nonzeros in sum {ns}")
    print("  matching conventions:", list(res.keys()) if res else "NONE -> FAIL")
    print("  RESULT:", "PASS" if res else "FAIL")
