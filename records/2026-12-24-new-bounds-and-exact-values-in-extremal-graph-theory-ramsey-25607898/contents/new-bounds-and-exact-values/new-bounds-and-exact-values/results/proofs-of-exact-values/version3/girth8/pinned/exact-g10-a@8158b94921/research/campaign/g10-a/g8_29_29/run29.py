"""run29.py AUDIT DIR m n e PAIR JOBS QUEUE : step R of livegen.py for named types.  QUEUE lines: 'LIMIT side type' (read again after each job).  Appends to live_m_n_e_PAIR.csv in livegen's format; when the state is finished the proof json is complete and `livegen check` replays it."""
import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
s=open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0]; exec(s)
steps=[]; hist=[frozenset(L)]; SYMP=sorted(R)==sorted(C)
for q in json.load(open(FJ))['steps']: steps.append(q); L.discard((q[0],q[1])); hist.append(frozenset(L))
cnt=Counter(); lock=threading.RLock(); taken=set(); say=lambda *a: print(time.strftime('%H:%M:%S'),*a,flush=True)
def save(): json.dump(dict(R=R,C=C,steps=steps),open(FJ+'.tmp','w')); os.replace(FJ+'.tmp',FJ)
def nxt():
    for l in open(AR[1]):
        l=l.strip()
        if l and l[0]!='#' and l not in taken: taken.add(l); return l
def work(_):
    while True:
        with lock:
            if finished(L): return
            l=nxt()
            if l is None: return
            lim,s0,f=l.split(' ',2); v=(s0,f)
            if v not in L: say('not live',l); continue
            k=len(steps); F,X=cnfR(v,hist[k])
        say('start',l,'w',w(v),'state',k,'clauses',len(F.cl)); r=drive.solve(F,int(lim))
        with lock:
            say(*v,'w',w(v),'state',k,r['status'],r.get('verdict',''),r['solve_s'],'s proof',r.get('proof_bytes'))
            if r['status']=='SAT': say('SAT!',acheck.check_matrix([[int(x in r['model']) for x in rw] for rw in X],'g8'))
            if r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT' and not finished(L):
                open(FC,'a').write(';'.join(map(str,[*v,k,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
                if v in L: steps.append([*v,'R',[k,r['cnf_sha']]]); L.discard(v); hist.append(frozenset(L)); cnt['n']+=1; (lp(L,steps,hist) if cnt['n']%3==0 else None); save(); say('live',len(L),show(L),'FINISHED' if finished(L) else '')
if __name__=='__main__':
    with ThreadPoolExecutor(int(AR[0])) as p: list(p.map(work,range(int(AR[0]))))
    lp(L,steps,hist); save(); say('END','PASS' if finished(L) else 'OPEN')
