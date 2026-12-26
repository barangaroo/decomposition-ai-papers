#!/usr/bin/env python3
"""subown.py DIR m n e PAIR FOLDER PARENT JOBS LIMIT : own replay of g8-c's sub-cases (maxsub.py): an open case with one column of degree 2, split by the types of the two rows on it.  No code of maxsub.py, maxcase.py, livegen.py.
Own: the parent's steps, the list of sub-cases (all unordered pairs of live row types that fit the two elements of the column's type), LP steps in integers; all CNFs, the parent's too, solved again as in caseown.py.  LIMIT 0: no solving."""
import os,sys
AA=sys.argv; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['caseown.py',*AA[1:6],'col2',AA[6]]; SRC=open(HERE+'/caseown.py').read(); exec(SRC[:SRC.rindex("if __name__=='__main__':\n    want")]); par=int(AA[7]); J1,lim=int(AA[8]),int(AA[9])
def run(tag,case,M,left):
    """replays the steps of one file; returns (closed, steps, CNFs, state at the end)"""
    J=json.load(open(f'{FO}/case_{t}_{PK}_{tag}.json')); assert [J['R'],J['C'],J['classes']]==[R,C,CLS] and sorted(tuple(v) for v in J['case'])==sorted(case); M=set(M); H=[frozenset(M)]; end=False; todo=[]
    for kind,v,y in J['steps']:
        assert not end; v=tuple(v) if v else None
        if kind=='P':
            assert v is None or v in M; Y={tp(k):x for k,x in y}; assert len(Y)==len(y) and all(type(x) is int and k in h and (x>=0 or k[0] not in('two','three')) for k,x in Y.items()) and all(sum(Y.get(k,0)*x for k,x in col[u].items())>=0 for u in M)
            assert sum(x*left[k] for k,x in Y.items())-(sum(Y.get(k,0)*x for k,x in col[v].items()) if v else 0)<0; end=v is None
        else: assert kind=='Q' and 0<=y[0]<len(H) and (v in M or v in case); todo.append((tag,v,y[0],H[y[0]]|set(case))); end=v in case
        M.discard(v); H.append(frozenset(M))
    return end,len(J['steps']),todo,M
def minus(left,vs):
    left=dict(left)
    for v in vs:
        for k,x in col[v].items(): left[k]-=x
    return left
assert num['col'][2]==1 and cls==[('col',2)]; Tv=own[par][0]; el=pt(Tv[1]); left=minus(h,[Tv]); r0=run(str(par),[Tv],{v for v in ALL if (v[0],deg(v)) not in cls},left); M=r0[3]; assert not r0[0]
two=[v for v in M if v[0]=='row' and any(k==2 for k,_ in pt(v[1]))]; assert all(sum(k==2 for k,_ in pt(v[1]))==1 for v in two)
fit=lambda v,x:deg(v)==x[0] and sorted(k for k,_ in pt(v[1]) if k!=2)==sorted(x[1]); subs=sorted({tuple(sorted((a,b))) for a in two for b in two if fit(a,el[0]) and fit(b,el[1])}); rest={v for v in M if v not in two}; Z={'parent':r0[:3]}
for i,q in enumerate(subs): Z[i]=run(f'{par}_s{i}',[Tv,*q],rest,minus(left,q))[:3]
print(t,'pair',PK,'case',par,Tv[1],'sub-cases on my list',len(subs),{k:('closed' if z[0] else 'open',z[1],len(z[2])) for k,z in Z.items()},'replay','PASS' if all(Z[i][0] for i in range(len(subs))) else 'OPEN',flush=True)
if lim:
    import threading; LK=threading.Lock()
    def go(q):
        tag,v,k,K=q
        with LK: F=cnf_own(K,v)
        r=drive.solve(F,lim)
        with drive.CL: print(tag,*v,'state',k,'types',len(K),r['status'],r.get('verdict'),r['solve_s'],flush=True)
        return r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
    with ThreadPoolExecutor(J1) as ex: ok=list(ex.map(go,[q for z in Z.values() for q in z[2]]))
    print('CNFs',len(ok),'verified',sum(ok),'PASS' if all(ok) and all(Z[i][0] for i in range(len(subs))) else 'OPEN')
