import sys,json,csv,time,numpy as np,scipy.sparse as sp
from combo import *
sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g10-a')
import rowtypes as RT,certify2 as c2
OPEN=["4x3;5x20","4x4;5x18;6x1","4x5;5x16;6x2","4x6;5x14;6x3","4x7;5x12;6x4"]
def main():
    c=load(); dead={r['config'] for r in json.load(open('/tmp/claude-0/s/351210180451/scratchpad/partial_840.json'))['sat']}
    bad={i for i,(t,ch,sl) in enumerate(c.cf) if any(q[0] not in(2,3) for q in ch)}; L=c.live(bad|dead)
    tid={tuple(sorted(cs)):t for t,(d,cs,_) in enumerate(c.ty)}; ts=sorted({c.cf[i][0] for i in L}); print('live',len(L),'types',[c.ty[t][1] for t in ts],flush=True)
    qs=sorted({q for i in L for q in c.cf[i][1]}); ks=[2,3]; rid={}; r=len(ts)+2
    for q in qs:
        for t in sorted(set(c.members(q))): rid[t,q]=r; r+=1
    R=[];C=[];V=[];j=0
    for i in L:
        t,ch,_=c.cf[i]; R.append(ts.index(t));C.append(j);V.append(1)
        for q in ch: R.append(rid[t,q]);C.append(j);V.append(1)
        j+=1
    for q in qs:
        R.append(len(ts)+ks.index(q[0]));C.append(j);V.append(1);g=c.members(q)
        for t in set(g): R.append(rid[t,q]);C.append(j);V.append(-g.count(t))
        j+=1
    M=sp.csc_matrix((np.array(V,float),(R,C)),shape=(r,j)); Mi=M.astype(np.int64); cls=np.array([ts.index(c.cf[i][0]) for i in L]+[len(ts)+ks.index(q[0]) for q in qs])
    E=sp.identity(r,format='csc'); El=sp.csc_matrix(sp.hstack([M,E,-E])); RT.assume_table(); c2.minimal_assumptions(23,32,76)
    p,s,T,o=next(x for x in c2.plan(23,32,76) if x[0]==(3,)*12); D=[]
    for w in OPEN:
        d=next(x for x in o if c2.pfmt(x)==w)
        for l in c2.split(23,32,p,s,T,d): D.append((w,{tid[(2,)*T[i][0][0]+(3,)*T[i][0][1]]:k for i,k in l.items()}))
    print('distributions',len(D),flush=True); certs=[]; feas=[]; t0=time.time(); n0=len(D); triv=[x for x in D if any(t not in ts for t in x[1])]; D=[x for x in D if x not in triv]; print('use a type with no live configuration',len(triv),flush=True)
    while D:
        w,n=D[len(D)//2]; b=np.zeros(r); 
        for t,k in n.items(): b[ts.index(t)]=k
        b[len(ts)]=20; b[len(ts)+1]=12; h=solve(El,b,[0]*j+[1]*(2*r)); y=np.array(h.getSolution().row_dual); ob=h.getInfo().objective_function_value; new=None
        if ob>1e-6:
            for sc in(1,2,3,4,6,12,60,10**3,10**5):
                z=np.rint(y*sc).astype(np.int64); v=Mi.T@z
                for a in range(len(ts)+2):
                    m_=v[cls==a]
                    if len(m_): z[a]-=int(m_.max())        # shift up as well as down: strongest valid value
                if (Mi.T@z).max()<=0 and int(z@b.astype(np.int64))>0: new=z; break
        if new is None: feas.append((w,n)); D.pop(len(D)//2); 
        else:
            certs.append(new); D=[x for x in D if sum(int(new[ts.index(t)])*k for t,k in x[1].items())+20*int(new[len(ts)])+12*int(new[len(ts)+1])<=0]
        if (len(certs)+len(feas))%20==0: print('certs',len(certs),'feasible',len(feas),'left',len(D),'%.0fs'%(time.time()-t0),flush=True)
    print('DONE certs',len(certs),'closed',n0-len(feas),'feasible',len(feas),{w:sum(x[0]==w for x in feas) for w in OPEN},'%.0fs'%(time.time()-t0),flush=True)
    json.dump(dict(types=[[t,list(c.ty[t][1])] for t in ts],certs=[dict(a=[int(x) for x in z[:len(ts)]],b=[int(x) for x in z[len(ts):len(ts)+2]],delta=[[t,q[0],q[1],int(z[k])] for (t,q),k in rid.items() if z[k]]) for z in certs],feasible=[[w,[[list(c.ty[t][1]),k] for t,k in n.items()]] for w,n in feas]),open('typecerts.json','w'))
main()
