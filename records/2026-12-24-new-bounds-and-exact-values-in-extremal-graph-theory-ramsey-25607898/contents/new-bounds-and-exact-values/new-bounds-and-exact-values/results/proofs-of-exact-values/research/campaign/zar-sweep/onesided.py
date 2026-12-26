"""One-sided test: is e=z+1 refuted by level-1 certificates alone, on one side, with only PUBLISHED upper bounds (base.csv) as inputs?
Also the iterated version (all cells swept to a fixpoint, elementary results feeding each other).
Certificates are integer vectors checked with exact integers (certify.farkas).  onesided.py ubfile out.csv procs"""
import csv,json,sys,os
ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import level1,seqs,Stuck
from multiprocessing import Pool
S='/tmp/claude-0/s/905588967860/scratchpad/'
def test(a):
    k,e,ub=a; Z.UB.clear(); Z.UB.update(ub)
    for P,L in ((k[0],k[1]),(k[1],k[0])):
        q,ok=seqs(P,L,e,Z.UB,20000)
        if not ok: continue
        try:
            if all(level1(P,L,e,s) is not None for s in q): return k,f'columns={L}' if q else 'empty'
        except Stuck: pass
    return k,''
if __name__=='__main__':
    B={(int(r['m']),int(r['n'])):(int(r['lb']),int(r['ub'])) for r in csv.DictReader(open('base.csv'))}
    ours={tuple(map(int,k.split(','))):v for k,v in json.load(open(ARG[1])).items()}; W={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb2.json')).items()}
    pub={k:v[1] for k,v in B.items()}
    new=[k for k in sorted(B) if k[0]>=18 and k in ours and ours[k]==W[k] and B[k][0]<B[k][1]]
    with Pool(int(ARG[3])) as p:
        A=dict(p.map(test,[(k,ours[k]+1,pub) for k in new],chunksize=1))
        json.dump({f'{a},{b}':v for (a,b),v in A.items()},open(ARG[2]+'.first.json','w'))
        # iterated: lower every published bound as far as one-sided counting goes, in order of m+n, until n<=N
        it=dict(pub); N=max(k[1] for k in new)
        for t in range(20,2*N+1):
            K=[(m,t-m) for m in range(max(10,t-N),t//2+1) if (m,t-m) in it and ((m,t-m) not in W or it[m,t-m]>W[m,t-m])]
            for k in K:
                m,n=k; it[k]=min(it[k],it.get((m-1,n),10**9)*m//(m-1),it[min(m,n-1),max(m,n-1)]*n//(n-1) if (min(m,n-1),max(m,n-1)) in it else 10**9)
            while K:
                R=p.map(test,[(k,it[k],it) for k in K if k not in W or it[k]>W[k]],chunksize=1); K=[k for k,r in R if r]
                for k in K: it[k]-=1
    w=csv.writer(open(ARG[2],'w')); w.writerow('m n z base_lb base_ub onesided_from_published onesided_iterated_ub'.split())
    for k in new: w.writerow([*k,ours[k],*B[k],A[k] or ('ub published' if B[k][1]==ours[k] else 'no'),it[k]])
    json.dump({f'{a},{b}':v for (a,b),v in it.items()},open(ARG[2]+'.iter.json','w'))
