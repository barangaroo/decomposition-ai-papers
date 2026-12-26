"""Extra novelty filter: Shmalo (Zenodo 24645933) Lemma 2.6 (weighted cut, lambda=0,1,2, T = t rows of largest degree, both orientations) applied to every
pair (column sequence, row sequence) that survives iterated one-sided counting at e=z+1.  shmalo.py iter.json m,n,z ..."""
import sys,json; ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import seqs,level1,C2
def cut(D,r,m):
    """D column degrees, r sorted row degrees (rows: m). True = contradiction"""
    for lam in (0,1,2):
        W=sorted(i+lam*(d-1) for d in D for i in range(d)); p=[0]
        for w in W: p.append(p[-1]+w)
        s=0
        for t in range(1,m+1):
            s+=r[t-1]
            if p[s]>C2(t)+lam*t*(m-1): return True
    return False
I={tuple(map(int,k.split(','))):v for k,v in json.load(open(ARG[1])).items()}
for x in ARG[2:]:
    m,n,z=map(int,x.split(',')); e=z+1; ub=dict(I); ub[m,n]=min(ub[m,n],10**9); Z.UB.clear(); Z.UB.update(ub); P=[]
    for A,B in ((m,n),(n,m)): P.append([s for s in seqs(A,B,e,Z.UB,60000)[0] if level1(A,B,e,s) is None])
    left=[(c,r) for c in P[0] for r in P[1] if not cut(c,r,m) and not cut(r,c,n)]
    print((m,n),'z',z,'survivors col/row',len(P[0]),len(P[1]),'pairs',len(P[0])*len(P[1]),'after weighted cuts',len(left),'-> COUNTS' if left else '-> closed by published counting',flush=True)
