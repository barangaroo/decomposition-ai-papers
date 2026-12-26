"""second_run.py AUDIT DIR m n e PAIR JOBS LIMIT [I/K]: second run of all R steps of live_m_n_e_PAIR.json (in the working folder; I/K = every K-th step from I).
Each CNF is made again, its sha256 asserted against the ledger, solved with cadical --lrat and checked by cake_lpr (audit's drive.solve).  Rows go to second_m_n_e_PAIR.csv: side;type;state;cnf_sha;proof_sha;same proof hash as the first run;verdict;seconds.  Finished rows are skipped on restart."""
import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
I,Kk=map(int,AR[2].split('/')) if AR[2:] else (0,1); out=f'{CWD}/second_{t}_{PK}.csv'; lg=ledger(); hist=[frozenset(L)]; todo=[]; lock=threading.Lock()
have={tuple(l.split(';')[:3]) for l in open(out) if ';s VERIFIED UNSAT;' in l} if os.path.exists(out) else set()
for s0,f,kind,y in json.load(open(FJ))['steps']:
    if kind=='R': todo.append((s0,f,*y))
    L.discard((s0,f)); hist.append(frozenset(L))
print('R steps',len(todo),flush=True); mine=[q for i,q in enumerate(todo) if i%Kk==I and (q[0],q[1],str(q[2])) not in have]; bad=[]
def go(q):
    s0,f,k,h0=q
    with lock: F,X=cnfR((s0,f),hist[k])
    assert hashlib.sha256(F.text().encode()).hexdigest()==h0==lg[s0,f,k][3]; r=drive.solve(F,int(AR[1])); ok=r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT' and r['cnf_sha']==h0
    with lock:
        if ok: open(out,'a').write(';'.join(map(str,[s0,f,k,h0,r['proof_sha'],r['proof_sha']==lg[s0,f,k][4],r['verdict'],r['solve_s']]))+'\n')
        else: bad.append(q)
        print(s0,f,k,r['status'],r.get('verdict',''),r['solve_s'],'same proof' if ok and r['proof_sha']==lg[s0,f,k][4] else '',flush=True)
with ThreadPoolExecutor(int(AR[0])) as p: list(p.map(go,mine))
print('END',len(mine),'run,',len(bad),'not verified',bad)
