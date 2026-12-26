"""cells closed by our ledger vs best published UB closure (Tan/Kay/Roman table merged by Borsik + Roman + one-step deletions iterated)"""
import json,sys
sys.argv=[sys.argv[0]]+sys.argv[1:]
from sweep1 import roman
S='/tmp/claude-0/s/905588967860/scratchpad/'
D='/home/user/balazsborsik/zarankiewicz/scripts/util/latex/best_known_results/K22/'
pub={};fix={}
for f,d in (('merged_results.txt',pub),('merged_fix_results.txt',fix)):
    for i,l in enumerate(open(D+f)):
        for j,x in enumerate(l.split()):
            if j>=i and int(x): d[i+2,j+2]=int(x)
LB={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb.json')).items()}
UB={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+(sys.argv[1] if len(sys.argv)>1 else 'ub1.json'))).items()}
cl={}
for (m,n) in sorted(LB,key=lambda x:(sum(x),x)):
    u=min(pub.get((m,n),10**9),fix.get((m,n),10**9),roman(m,n),roman(n,m))
    if m>2: u=min(u,cl[m-1,n]*m//(m-1))
    if n>m: u=min(u,cl[m,n-1]*n//(n-1))
    cl[m,n]=u
if __name__=='__main__':
    for k in LB:
        if k in fix and fix[k]!=LB[k]: print('LB below published exact',k,LB[k],fix[k])
        if UB[k]<LB[k] or (k in fix and UB[k]<fix[k]): print('CONTRADICTION',k)
    A=[k for k in LB if pub[k]>LB[k]]; print('open in published tables',len(A))
    B=[k for k in A if UB[k]==LB[k]]; print('closed by us',len(B))
    B2=[k for k in B if cl[k]>LB[k]]; print('not by trivial closure of published tables',len(B2))
    for k in sorted(B2): print(k,LB[k],'pub UB',pub[k],'closure',cl[k])
    print('closed by closure only:',[(k,LB[k]) for k in sorted(set(B)-set(B2))])
    print('still open:',len(A)-len(B)); print('published exact but unproved by us:',[k for k in LB if pub[k]==LB[k] and UB[k]>LB[k]])
