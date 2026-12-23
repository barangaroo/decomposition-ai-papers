# check LR enumeration against character inner products for all shapes up to size 9
# Written by an AI model (independently of the author); the final assertion was added for the archive (lr_route carries the -O guard).
import sys; sys.path.insert(0,'.')
from lr_route import skew_lr, table, parts
from math import factorial
bad=0; tot=0
for n in range(1,10):
    P,idx,X,cs=table(n)
    for k in range(0,n+1):
        for lam in parts(k):
            for mu in parts(n-k):
                # chi^lam x chi^mu induced: value at class c = sum over splittings; use restriction instead:
                pass
# simpler: c^nu_{lam,mu} = <Res_{S_k x S_{n-k}} chi^nu, chi^lam x chi^mu> via class sums on S_k x S_{n-k}
from collections import Counter
for n in range(1,10):
    P,idx,X,cs=table(n)
    for k in range(0,n+1):
        Pk,ik,Xk,csk=table(k); Pl,il,Xl,csl=table(n-k)
        for nu in P:
            sk={}
            for lam in Pk:
                res=skew_lr(nu,lam)
                for mu in Pl:
                    s=0
                    for c1 in range(len(Pk)):
                        for c2 in range(len(Pl)):
                            cc=tuple(sorted(Pk[c1]+Pl[c2],reverse=True))
                            s+=csk[c1]*csl[c2]*X[idx[nu]][idx[cc]]*Xk[ik[lam]][c1]*Xl[il[mu]][c2]
                    assert s%(factorial(k)*factorial(n-k))==0
                    s//=factorial(k)*factorial(n-k)
                    tot+=1
                    if s!=res.get(mu,0): bad+=1
print("LR checks",tot,"bad",bad)
assert bad == 0 and tot > 0
