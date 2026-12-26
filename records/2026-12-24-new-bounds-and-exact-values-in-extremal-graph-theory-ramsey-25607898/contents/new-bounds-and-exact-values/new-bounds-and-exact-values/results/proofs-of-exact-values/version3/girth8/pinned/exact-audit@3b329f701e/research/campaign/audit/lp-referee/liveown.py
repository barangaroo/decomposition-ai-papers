#!/usr/bin/env python3
"""liveown.py DIR m n e PAIR FOLDER JOBS LIMIT : own replay of g10-c's proofs with live types (live_m_n_e_PAIR.json, LIVEGEN.md), no code of livegen.py.
Steps P: python integers against the own state.  Steps R: solved again, not looked up: maxsat.cnf2 with the ball limit = largest w of the root's side in L_k, plus "all types in L_k" by livethree.atmost, cadical + cake_lpr.
If m = n, R = C and the bounds are symmetric, a removal is made on both sides.  End: a degree that occurs on a side has no type left.  Steps C (cubes on types of two neighbours of the root) are treated as R: the whole CNF is solved.
Steps after the end are replayed and solved as well, and counted.  LIMIT 0: no solving."""
import os,sys,json
AA=sys.argv; D0,m0,n0,e0,PK,FO=AA[1:7]; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['caseown.py',D0,m0,n0,e0,PK,'none1',FO]; SRC=open(HERE+'/caseown.py').read()
exec(SRC[:SRC.index("cls=[(c[:3]")]); SRC=open(HERE+'/caseown.py').read(); exec(SRC[SRC.index("def cnf_own("):SRC.rindex("if __name__=='__main__':\n    want")])
SYM=m==n and sorted(R)==sorted(C) and all(U(a,b)==U(b,a) for a in range(m+1) for b in range(n+1)); J=json.load(open(f'{FO}/live_{t}_{PK}.json')); assert [J['R'],J['C']]==[R,C]; L=set(ALL); H=[frozenset(L)]; todo=[]
def fin(): return [(s,d) for s in num for d in num[s] if not any(v[0]==s and deg(v)==d for v in L)]
cnt=Counter()
for s,f,kind,y in J['steps']:
    v=(s,f); assert v in L; cnt['steps after the end']+=bool(fin())
    if kind=='P':
        Y={tp(k):x for k,x in y}; assert len(Y)==len(y) and all(type(x) is int and k in h and (x>=0 or k[0] not in('two','three')) for k,x in Y.items()) and all(sum(Y.get(k,0)*x for k,x in col[u].items())>=0 for u in L)
        assert sum(x*h[k] for k,x in Y.items())-sum(Y.get(k,0)*x for k,x in col[v].items())<0
    else: k=y[0] if kind=='R' else y; assert kind in('R','C') and 0<=k<len(H); todo.append((v,k,H[k]))
    cnt[kind]+=1; L.discard(v)
    if SYM: L.discard(('col' if s=='row' else 'row',f))
    H.append(frozenset(L))
print(t,'pair',PK,'symmetric' if SYM else 'not symmetric','types',len(ALL),'steps',dict(cnt),'no type left for',fin(),'replay','PASS' if fin() else 'OPEN',flush=True)
if int(AA[8]):
    import threading; LK=threading.Lock()
    def go(q):
        v,k,K=q
        with LK: F=cnf_own(K,v)
        r=drive.solve(F,int(AA[8]))
        with drive.CL: print(*v,'state',k,'types',len(K),r['status'],r.get('verdict'),r['solve_s'],r['cnf_sha'][:16],flush=True)
        return r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
    with ThreadPoolExecutor(int(AA[7])) as ex: ok=list(ex.map(go,todo))
    print('PASS' if all(ok) and fin() else 'OPEN')
