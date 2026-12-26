import sys,json,csv,collections,pickle,os
import numpy as np,highspy,scipy.sparse as sp
INF=highspy.kHighsInf
def load():
    if os.path.exists('combo.pkl'): return pickle.load(open('combo.pkl','rb'))
    import shard
    e,cells,refs,prior,live,lp,dead,x0=shard.setup('imp_23_32',23,32,'-'); c=cells[0]; pickle.dump(c,open('combo.pkl','wb')); return c
def cases():
    d={}
    for r in csv.reader(open('/home/user/decomposition.ai/research/campaign/g10-a/runs_23_32.csv')):
        if r[0]=='coarse': d[r[1],r[2]]=r[7]
    out=[]
    for (p,q),v in d.items():
        if v!='s VERIFIED UNSAT':
            big=collections.Counter(map(int,p.split('/'))); kc=dict(big); kc[2]=32-sum(big.values()); out.append((kc,{int(x.split('x')[0]):int(x.split('x')[1]) for x in q.split(';')},p[:3]+' '+q))
    return out
def sys_(c,kc,pd,dead):
    bad={i for i,(t,ch,sl) in enumerate(c.cf) if c.ty[t][2] not in pd or any(q[0] not in kc for q in ch)}
    bad|={i for i,(t,ch,sl) in enumerate(c.cf) if any(c.ty[u][2] not in pd for q in ch for u in c.members(q))}
    L=c.live(bad|dead)
    if not L: return L,None
    qs=sorted({q for i in L for q in c.cf[i][1]}); ps=sorted(pd); ks=sorted(kc); rid={}; r=len(ps)+len(ks)
    for q in qs:
        for t in sorted(set(c.members(q))): rid[t,q]=r; r+=1
    R=[];C=[];V=[];j=0
    for i in L:
        t,ch,_=c.cf[i]; R.append(ps.index(c.ty[t][2])); C.append(j); V.append(1)
        for q in ch: R.append(rid[t,q]);C.append(j);V.append(1)
        j+=1
    for q in qs:
        R.append(len(ps)+ks.index(q[0]));C.append(j);V.append(1); g=c.members(q)
        for t in set(g): R.append(rid[t,q]);C.append(j);V.append(-g.count(t))
        j+=1
    b=np.zeros(r); b[:len(ps)]=[pd[p] for p in ps]; b[len(ps):len(ps)+len(ks)]=[kc[k] for k in ks]
    return L,(sp.csc_matrix((np.array(V,float),(R,C)),shape=(r,j)),b,qs,rid,ps,ks)
def solve(M,b,cost=None,integer=False,tl=60):
    n=M.shape[1];P=highspy.HighsLp();P.num_col_=n;P.num_row_=len(b);P.col_cost_=np.zeros(n) if cost is None else np.array(cost,float);P.col_lower_=np.zeros(n);P.col_upper_=np.full(n,INF)
    P.row_lower_=b;P.row_upper_=b;P.a_matrix_.format_=highspy.MatrixFormat.kColwise;P.a_matrix_.start_=M.indptr;P.a_matrix_.index_=M.indices;P.a_matrix_.value_=M.data
    if integer: P.integrality_=[highspy.HighsVarType.kInteger]*n
    h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('time_limit',float(tl));h.passModel(P);h.run();return h
if __name__=='__main__':
    c=load(); dead={r['config'] for r in json.load(open('imp_23_32/23_32.partial'))['sat']}; print('configs',len(c.cf),'dead',len(dead),flush=True)
    for kc,pd,nm in cases():
        L,X=sys_(c,kc,pd,dead)
        if X is None: print(nm,'live 0 -> closed',flush=True); continue
        st=solve(X[0],X[1]).getModelStatus(); s=str(st).split('.k')[-1]; t=''
        if 'Infeas' not in s: t='ILP '+str(solve(X[0],X[1],integer=True,tl=20).getModelStatus()).split('.k')[-1]
        print(nm,'live',len(L),'LP',s,t,flush=True)
