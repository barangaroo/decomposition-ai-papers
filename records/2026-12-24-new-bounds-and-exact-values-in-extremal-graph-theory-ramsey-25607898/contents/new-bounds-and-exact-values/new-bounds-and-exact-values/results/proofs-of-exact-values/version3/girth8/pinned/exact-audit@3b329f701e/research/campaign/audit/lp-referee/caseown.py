#!/usr/bin/env python3
"""caseown.py DIR m n e PAIR CLASSES FOLDER CASE[,CASE..] JOBS LIMIT : own replay of g8-c's case files (case_m_n_e_PAIR_CASE.json, CASE.md), no code of maxcase.py or livegen.py.
Own: list of cases (all multisets of types of the classes, e.g. col2 or col2,row5), LP steps in python integers, states.  Every step Q is NOT looked up but solved again: maxsat.cnf2 with the limit w0 = largest w of the root's side in K,
plus "all types in K" by the second encoding livethree.atmost, with cadical + cake_lpr.  A case passes if its last step closes it and all its CNFs are verified.  LIMIT 0: replay without solving (says so)."""
import os,sys,json,itertools
from collections import Counter
A1=sys.argv; D0,m0,n0,e0,PK,CLS,FO=A1[1:8]; PK=int(PK); HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); import livethree as L3
sys.argv=['maxroot.py',D0,m0,n0,e0,str(PK),'0']; exec(open(HERE+'/maxroot.py').read().split("\nif __name__=='__main__':")[0]); sys.argv=['maxsat.py',D0,m0,n0,e0]; exec(open(HERE+'/maxsat.py').read().split("\nif __name__=='__main__':")[0])
pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split()); W1=W; tp=lambda k:tuple(tp(x) if isinstance(x,list) else x for x in k)
R,C=json.load(open(f'{FO}/gaps_{t}.json'))[PK]; names,row,A,rhs=table(tuple(R),tuple(C)); A=A.tocsc(); ks=list(row); h={k:rhs(k) for k in ks}; inv={i:k for k,i in row.items()}; ALL={(q[0],q[2]):j for j,q in enumerate(names)}
col={v:{inv[int(i)]:int(x) for i,x in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]])} for v,j in ALL.items()}; deg=lambda v:len(pt(v[1])); num={'row':Counter(R),'col':Counter(C)}
cls=[(c[:3],int(c[3:])) for c in CLS.split(',')]; assert len(set(cls))==len(cls) and all(num[s][d]>0 for s,d in cls)
own=[sorted(sum((list(x) for x in q),[])) for q in itertools.product(*[itertools.combinations_with_replacement(sorted(v for v in ALL if v[0]==s and deg(v)==d),num[s][d]) for s,d in cls])]
def replay(c):
    J=json.load(open(f'{FO}/case_{t}_{PK}_{c}.json')); assert [J['R'],J['C'],J['classes']]==[R,C,CLS]; case=sorted(tuple(v) for v in J['case']); assert case==own[c]
    M={v for v in ALL if (v[0],deg(v)) not in cls}; H=[frozenset(M)]; left=dict(h); todo=[]; end=False
    for v in case:
        for k,x in col[v].items(): left[k]-=x
    for kind,v,y in J['steps']:
        assert not end; v=tuple(v) if v else None
        if kind=='P':
            assert v is None or v in M; Y={tp(k):x for k,x in y}; assert len(Y)==len(y) and all(type(x) is int and k in h and (x>=0 or k[0] not in('two','three')) for k,x in Y.items())
            assert all(sum(Y.get(k,0)*x for k,x in col[u].items())>=0 for u in M); tot=sum(x*left[k] for k,x in Y.items())-(sum(Y.get(k,0)*x for k,x in col[v].items()) if v else 0); assert tot<0; end=v is None
        else: assert kind=='Q' and 0<=y[0]<len(H) and (v in M or v in case); todo.append((c,v,y[0],H[y[0]]|set(case))); end=v in case
        M.discard(v); H.append(frozenset(M))
    return end,len(J['steps']),todo
def cnf_own(K,v):
    global W
    s=v[0]; T=pt(v[1]); assert v in K; cap=max(W1(pt(f)) for a,f in K if a==s); W=lambda _:cap
    try: F,X,dg=cnf2(R,C,int(s=='col'),len(T),T,e)
    finally: W=W1
    ds=sorted(num['col' if s=='row' else 'row']); L3.both('own',None,F,X,dg,[L3.exact(F,g,ds) for g in F.cols],{pt(f) for a,f in K if a==s},{pt(f) for a,f in K if a!=s}); return F
if __name__=='__main__':
    want=[int(x) for x in A1[8].split(',')]; J1,lim=int(A1[9]),int(A1[10]); print(t,'pair',PK,'classes',CLS,'cases on my list',len(own),flush=True); Z={c:replay(c) for c in want}
    for c,(end,k,todo) in Z.items(): print('case',c,'closed' if end else 'NOT CLOSED','steps',k,'CNFs',len(todo),flush=True)
    if not lim: print('CNFs not solved'); sys.exit()
    def go(q):
        c,v,k,K=q; r=drive.solve(cnf_own(K,v),lim)
        with drive.CL: print('case',c,*v,'state',k,'types',len(K),r['status'],r.get('verdict'),r['solve_s'],r['cnf_sha'][:16],flush=True)
        return c,r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
    jobs=[q for c in want for q in Z[c][2]]
    # cnf2 reads the global W while it builds, so the formulas are built one after another; only the solving is parallel
    import threading; LK=threading.Lock(); b0=cnf_own
    def cnf_own(K,v):
        with LK: return b0(K,v)
    with ThreadPoolExecutor(J1) as ex: ok=list(ex.map(go,jobs))
    for c in want: print('case',c,'PASS' if Z[c][0] and all(g for a,g in ok if a==c) else 'OPEN')
