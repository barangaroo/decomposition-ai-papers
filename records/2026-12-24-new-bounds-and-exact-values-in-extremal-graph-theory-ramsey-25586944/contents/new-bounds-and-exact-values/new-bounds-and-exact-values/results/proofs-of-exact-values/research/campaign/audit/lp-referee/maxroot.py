#!/usr/bin/env python3
"""maxroot.py DIR m n e PAIR SIDE : own case split of one degree pair (PAIR = index in gaps_m_n_e.json) by the LARGEST root type on one side (0 rows, 1 columns).
w(T) = number of vertices of the root's side at distance 4... precisely: sum over the root's neighbours w and the other vertices x of w of (deg x - 1) = opposite-side vertices at distance 3.
Order the possible types of that side by (w, degree, list position).  In any graph some type T is the largest that occurs; then a vertex of type T exists and no larger type occurs.  So the pair is impossible
if for every T: either the LP (own rows) for the other vertices, without the larger types, has an integer Farkas certificate, or a CNF with root T (and 'no vertex has larger w') is refuted.
Writes max_m_n_e_PAIR_SIDE.json: certificates and the list of types left to SAT."""
import os,sys
A0=sys.argv; K,SD=int(A0[5]),int(A0[6]); sys.argv=A0[:5]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lpcheck2.py')).read().split("\nif __name__=='__main__':")[0])
from scipy.optimize import linprog
def parse(f): return tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split())
wt=lambda f:sum(d-1 for _,q in parse(f) for d in q)
def farkas(row,A,h,live):
    ks=list(row); ine=[k[0] in('two','three') for k in ks]; H=np.array(h,float)
    r=linprog(H,A_ub=-A[:,live].T.tocsr(),b_ub=np.zeros(len(live)),bounds=[(0 if q else -1,1) for q in ine],method='highs')
    if r.status!=0 or r.fun>-1e-7: return None
    for mu in (60,1000,10**5,10**7):
        y=np.array([int(round(x*mu)) for x in r.x],dtype=np.int64); val=A.T@y; low={}
        for i in live: q=names[i][:2]; low[q]=min(low.get(q,0),int(val[i]))
        for q,v in low.items(): y[row['cnt',int(q[0]=='col'),q[1]]]-=v
        if sum(int(a)*int(b) for a,b in zip(y,h))<0 and min((A.T@y)[live],default=0)>=0: return [int(x) for x in y]
    return None
if __name__=='__main__':
    R,C=json.load(open(f'gaps_{t}.json'))[K]; names,row,A,rhs=table(tuple(R),tuple(C)); A=A.tocsc(); h=[rhs(k) for k in row]; ks=list(row); al=set(range(len(names)))
    s='col' if SD else 'row'; mine=sorted((i for i in al if names[i][0]==s),key=lambda i:(wt(names[i][2]),names[i][1],i)); res=[]; sat=[]
    for p,i in enumerate(mine):
        live=sorted(al-set(mine[p+1:])); hh=[int(a-b) for a,b in zip(h,A[:,[i]].toarray().ravel())]; y=farkas(row,A,hh,live)
        if y is None: sat.append(i)
        res.append([*names[i],wt(names[i][2]),None if y is None else [[list(k),v] for k,v in zip(ks,y) if v]])
    print('pair',K,'side',s,'types on it',len(mine),'excluded by LP',len(mine)-len(sat),'left to SAT',len(sat),Counter((names[i][1],wt(names[i][2])) for i in sat),flush=True)
    json.dump(dict(R=R,C=C,side=SD,order=res),open(f'max_{t}_{K}_{SD}.json','w'))
