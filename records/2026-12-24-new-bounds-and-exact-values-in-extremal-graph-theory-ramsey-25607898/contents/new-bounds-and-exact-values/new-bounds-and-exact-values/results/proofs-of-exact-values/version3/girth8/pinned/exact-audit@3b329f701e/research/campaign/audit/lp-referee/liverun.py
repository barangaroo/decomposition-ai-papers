#!/usr/bin/env python3
"""liverun.py DIR m n e PAIR JOBS LIMIT[,LIMIT..] ['side TYPE' ..] : close a degree pair by own steps P (LP, exact integers) and R (root of any type, all vertices with types in the current list, second encoding livethree.atmost).
Same method as g10-c's LIVEGEN.md / g8-c's step Q, refereed in MAXROOT.md; own code.  Named types are tried first, then the class (side, degree) with the fewest types.  Writes liverun_m_n_e_PAIR.json (steps) and .csv
(side;type;k;CNF sha256;proof sha256;bytes;verdict;seconds) in the format of livegen.py, so that liveown.py can replay it (copy to live_m_n_e_PAIR.json).  gaps_m_n_e.json gives the pair."""
import os,sys,json,time
AA=sys.argv; D0,m0,n0,e0,PK=AA[1:6]; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['maxtwo.py',D0,m0,n0,e0,PK]; SRC=open(HERE+'/maxtwo.py').read(); exec(SRC[:SRC.index("out=f'maxtwo_")])
import livethree as L3; W1=W; num={'row':Counter(R),'col':Counter(C)}; SRC=open(HERE+'/caseown.py').read(); exec(SRC[SRC.index("def cnf_own("):SRC.rindex("if __name__=='__main__':\n    want")])
deg=lambda v:len(pt(v[1])); J1=int(AA[6]); LIM=[int(x) for x in AA[7].split(',')]; first=[tuple(x.split(' ',1)) for x in AA[8:]]; steps=[]; H=[frozenset(L)]; out=f'liverun_{t}_{PK}'
def fin(): return [(s,d) for s in num for d in num[s] if not any(v[0]==s and deg(v)==d for v in L)]
def do(v,kind,y): steps.append([*v,kind,y]); drop(v); H.append(frozenset(L))
def lp():
    while not fin():
        k0=len(L)
        for v in sorted(L,key=lambda v:(-w(v),v)):
            if v not in L or fin(): continue
            y=cert(v)
            if y: assert exact(v,y); do(v,'P',y)
        if len(L)==k0: break
def save(): json.dump(dict(R=R,C=C,steps=steps),open(out+'.json','w'))
import threading
if os.path.exists(out+'.json'):                          # go on from an earlier run
    J0=json.load(open(out+'.json')); assert [J0['R'],J0['C']]==[R,C]
    for a,b,kind,y in J0['steps']: do((a,b),kind,y)
lp(); save(); show=lambda:{f'{s}{d}':sum(v[0]==s and deg(v)==d for v in L) for s in num for d in num[s]}; print(t,'pair',PK,'types',tot,'after LP',len(L),show(),flush=True); tried=Counter(); busy={}; LK=threading.Condition(); CLS=[(c[:3],int(c[3:])) for c in os.environ.get('CLASS','').split(',') if c]
def pick():
    """named types first; then the types of CLASS (default: the class with the fewest types); fewer tries first, larger w first"""
    k=CLS or [min(((s,d) for s in num for d in num[s]),key=lambda q:sum(v[0]==q[0] and deg(v)==q[1] for v in L))]; c=[(tried[v],v not in first,-w(v),v) for v in L if v not in busy and tried[v]<len(LIM) and (v in first or (v[0],deg(v)) in k)]; return min(c)[3] if c else None
def work():
    while True:
        with LK:
            while True:
                if fin(): return
                v=pick()
                if v: break
                if not busy: return
                LK.wait()
            k=len(steps); K=H[k]; busy[v]=1; lim=LIM[tried[v]]; F=cnf_own(K,v)
        r=drive.solve(F,lim)
        with LK:
            del busy[v]; tried[v]+=1; print(time.strftime('%H:%M:%S'),*v,'w',w(v),'state',k,'types',len(K),r['status'],r.get('verdict'),r['solve_s'],flush=True)
            if r['status']=='SAT': print('SAT!'); os._exit(1)
            if r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT':
                open(out+'.csv','a').write(';'.join(map(str,[*v,k,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
                if v in L and not fin(): do(v,'R',[k,r['cnf_sha']]); n0=len(L); lp(); save(); print('   left',len(L),show(),'by LP',n0-len(L),flush=True)
            LK.notify_all()
th=[threading.Thread(target=work) for _ in range(J1)]; [x.start() for x in th]; [x.join() for x in th]
save(); print('end','CLOSED' if fin() else 'OPEN','steps',len(steps),'no type left for',fin())
