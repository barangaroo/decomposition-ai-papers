"""per value: U1 (one-sided from convexity), U2 (two-sided LP, no SAT anywhere), and at e=z+1 with the U2 ledger: surviving sequences, pairs, LP-closed pairs, SAT leaves"""
import json,sys; AV=sys.argv; sys.argv=['x']
from audit import *; from satproofs import leaves
from multiprocessing import Pool
rd=lambda f:{tuple(map(int,k.split(','))):v for k,v in json.load(open(f)).items()}
T=[(20,32,125),(21,37,142),(22,35,143),(26,32,158),(26,33,161),(29,34,180),(30,33,183),(31,35,194),(20,37,137),(20,33,127),(22,32,136),(22,44,164),(24,32,147)]
A=rd(AV[1]); B=rd(AV[2])
def f(x):
    m,n,z=x; e=z+1; Z.UB.clear(); Z.UB.update(B); Z.UB[m,n]=max(e,B[m,n]); C=surv(m,n,e); R=surv(n,m,e); L=[];st=0;lp0=lp1=0; ls=0
    for c in C:
        for r in R:
            try:
                t=tree(m,n,e,c,r,False)
                if t: lp0+=1; continue
                t=tree(m,n,e,c,r,True)
            except Stuck: st+=1; continue
            q=list(leaves(t)); ls+=len(q)
            if not q: lp1+=1
            else: L.append((dict(zip(*cls(c))),dict(zip(*cls(r))),len(q)))
    return x,A[m,n],B[m,n],len(C),len(R),lp0,lp1,st,ls,L
if __name__=='__main__':
    print('cell z | U1 one-sided | U2 two-sided no SAT | col seqs, row seqs, pairs | closed by LP without/with flows | stuck | SAT leaves',flush=True)
    with Pool(2) as p:
        for x,a,b,c,r,l0,l1,st,ls,L in p.imap(f,T): print(x[:2],x[2],'|',a,'|',b,'|',c,r,c*r,'|',l0,l1,'|',st,'|',ls,'|',L[:3],flush=True)
