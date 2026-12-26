"""Certificate generator.  certify.py cells.. | all N   (tag of ledger: argv[1])
Writes certs/<m>_<n>.json.gz : list of refutations {e, C:{seq:cert}, R:{...}, pairs:[...]}.
cert = {'w':[...]} integer multipliers of the level-1 system (order: total, eq, le) ; see README for the exact inequality.
pair cert = tree: {'w':[[row,mult],..]} leaf | {'v':name,'a':int,'lo':tree,'hi':tree} | {'sat':{rows,cols,order}} """
import json,sys,time,gzip,os
A=sys.argv; sys.argv=["x"]
import numpy as np, highspy
import sweep1; from sweep1 import roman,seqs,types,C2
from joint import build,cls; import sattype as Q
from multiprocessing import Pool
S='/tmp/claude-0/s/905588967860/scratchpad/'; HERE=os.path.dirname(os.path.abspath(__file__)); UB=sweep1.UB; inf=highspy.kHighsInf
class Stuck(Exception): pass
def lp(n,eq,le,lo,hi):
    """feasibility LP; returns ('INF', multipliers(eq+le)) or ('SOL',x)"""
    h=highspy.Highs(); h.silent(); h.setOptionValue('threads',1); h.setOptionValue('presolve','off')
    # phase-1 as explicit LP so that duals are always available: min sum s, rows relaxed by s>=0
    ne=len(eq); nl=len(le); N=n+2*ne+nl; l=highspy.HighsLp(); l.num_col_=N; l.num_row_=ne+nl
    l.col_cost_=np.array([0.]*n+[1.]*(2*ne+nl)); l.col_lower_=np.array([float(x) for x in lo]+[0.]*(2*ne+nl)); l.col_upper_=np.array([float(x) for x in hi]+[inf]*(2*ne+nl))
    l.row_lower_=np.array([float(b) for q,b in eq]+[-inf]*nl); l.row_upper_=np.array([float(b) for q,b in eq]+[float(b) for q,b in le])
    st=[0];ix=[];va=[]
    for i,(q,b) in enumerate(eq): ix+=list(q)+[n+2*i,n+2*i+1]; va+=list(q.values())+[1,-1]; st.append(len(ix))
    for i,(q,b) in enumerate(le): ix+=list(q)+[n+2*ne+i]; va+=list(q.values())+[-1]; st.append(len(ix))
    M=l.a_matrix_; M.format_=highspy.MatrixFormat.kRowwise; M.start_=np.array(st,np.int32); M.index_=np.array(ix,np.int32); M.value_=np.array(va,float)
    h.passModel(l); h.run()
    if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: raise Stuck('lp status')
    s=h.getSolution()
    if h.getInfo().objective_function_value>1e-6: return 'INF',[-x for x in s.row_dual]
    return 'SOL',list(s.col_value)[:n]
def margin(y,n,eq,le,lo,hi):
    """y integer multipliers (>=0 on le).  For feasible z: sum y_i(A_i z) <= y.b .  Contradiction iff min over box of y.A z > y.b"""
    c=[0]*n; b=0
    for w,(q,r) in zip(y,eq+le):
        if w:
            b+=w*r
            for j,a in q.items(): c[j]+=w*a
    return sum(x*(l if x>0 else u) for x,l,u in zip(c,lo,hi) if x)-b
def farkas(n,eq,le,lo,hi):
    s,y=lp(n,eq,le,lo,hi)
    if s=='SOL': return None,y
    ne=len(eq)
    for D in (1,2,6,12,60,840,10**4,10**6,10**8,10**10):
        w=[round(x*D) for x in y]; w=w[:ne]+[max(0,x) for x in w[ne:]]
        if margin(w,n,eq,le,lo,hi)>0: return [[i,x] for i,x in enumerate(w) if x],None
    raise Stuck('rounding')
def level1(P,L,e,s):
    ks,ns=cls(s); T=types(P,L,e,ks,ns,UB); K=len(ks)
    eq=[({i:1 for i in range(len(T))},P)]+[({i:t[k] for i,t in enumerate(T) if t[k]},ks[k]*ns[k]) for k in range(K)]
    le=[({i:C2(t[k]) for i,t in enumerate(T) if t[k]>1},C2(ns[k])) for k in range(K)]+[({i:t[a]*t[b] for i,t in enumerate(T) if t[a]*t[b]},ns[a]*ns[b]) for b in range(K) for a in range(b)]
    return farkas(len(T),eq,le,[0]*len(T),[P]*len(T))[0]
def tree(m,n,e,c,r,flows):
    names,eq,le=build(m,n,e,c,r,UB,flows); N=len(names); ks,ns=cls(c); rs,Ns=cls(r); cnt=[0]
    lo=[0]*N; hi=[m if v[0]=='x' else n if v[0]=='y' else e for v in names]; XY=[i for i,v in enumerate(names) if v[0]!='f']
    def rec(lo,hi):
        cnt[0]+=1
        if cnt[0]>4000: raise Stuck('tree')
        w,z=farkas(N,eq,le,lo,hi)
        if w is not None: return {'w':w}
        fr=[(abs(z[i]-round(z[i])),i) for i in XY]; f,i=max(fr)
        if f<1e-5:
            fr=[i for i in XY if lo[i]<hi[i]]
            if not fr: return {'sat':{names[i][0]+str(list(names[i][1])):lo[i] for i in XY if lo[i]}}
            i=max(fr,key=lambda i:(round(z[i]),hi[i]-lo[i])); v=round(z[i])
            a=v if v<hi[i] and v==lo[i] else v-1
        else: a=int(z[i]//1)
        h2=list(hi); h2[i]=a; l2=list(lo); l2[i]=a+1
        return {'v':[names[i][0],list(names[i][1])],'a':a,'lo':rec(lo,h2),'hi':rec(l2,hi)}
    if not flows:
        w,_=farkas(N,eq,le,lo,hi); return None if w is None else {'w':w}
    return rec(lo,hi)
def cell(a):
    m,n,ub=a; UB.clear(); UB.update(ub); t0=time.time(); goal=UB[m,n]; del UB[m,n]; UB.update({(m,n):10**9}); 
    try:
        u=min(roman(m,n),roman(n,m))
        if m>2: u=min(u,UB(m-1,n)*m//(m-1))
        if n>m: u=min(u,UB(m,n-1)*n//(n-1))
        out=[]; u0=u
        while u>goal:
            UB[m,n]=u; ref={'e':u}; rest={}
            for tag,P,L in (('C',m,n),('R',n,m)):
                q,ok=seqs(P,L,u,UB,20000)
                if not ok: raise Stuck('many')
                ref[tag]={}; rest[tag]=[]
                for s in q:
                    w=level1(P,L,u,s)
                    if w is None: rest[tag].append(s)
                    else: ref[tag][','.join(map(str,s))]=w
                if not rest[tag]: ref={'e':u,tag:ref[tag]}; break
            else:
                ref['pairs']=[]
                for c in rest['C']:
                    for r in rest['R']:
                        t=tree(m,n,u,c,r,False); fl=0
                        if t is None: t=tree(m,n,u,c,r,True); fl=1
                        ref['pairs'].append({'c':c,'r':r,'flows':fl,'tree':t})
            out.append(ref); u-=1
        with gzip.open(f'{HERE}/certs/{m}_{n}.json.gz','wt') as f: json.dump({'m':m,'n':n,'start':u0,'ub':goal,'ref':out},f,separators=(',',':'))
        return m,n,goal,len(out),'ok',round(time.time()-t0,1)
    except Stuck as x: return m,n,goal,0,'STUCK '+str(x),round(time.time()-t0,1)
if __name__=='__main__':
    os.makedirs(HERE+'/certs',exist_ok=True)
    ub={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+f'ub{A[1]}.json')).items()}
    K=[k for k in sorted(ub,key=lambda k:(sum(k),k)) if k[1]<=int(A[3])] if A[2]=='all' else [tuple(map(int,x.split(','))) for x in A[2:]]
    if A[2]=='all':       # keep certificate files that already end at the same bound
        def have(m,n):
            f=f'{HERE}/certs/{m}_{n}.json.gz'
            return os.path.exists(f) and json.load(gzip.open(f,'rt'))['ub']==ub[m,n]
        K=[k for k in K if not have(*k)]; print(len(K),'cells to certify',flush=True)
    with Pool(int(os.environ.get('PROCS','4'))) as p:
        for r in p.imap_unordered(cell,[(m,n,ub) for m,n in K]):
            if r[4]!='ok' or r[5]>5 or len(K)<20: print(*r,flush=True)
