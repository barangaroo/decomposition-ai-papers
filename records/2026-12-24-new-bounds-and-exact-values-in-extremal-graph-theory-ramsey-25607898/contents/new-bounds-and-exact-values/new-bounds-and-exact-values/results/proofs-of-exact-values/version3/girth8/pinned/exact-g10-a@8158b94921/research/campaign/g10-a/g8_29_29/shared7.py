"""shared7.py AUDIT DIR m n e PAIR JOBS LIMIT ORDER SKIPFILE : sweep of live types where every CNF uses a state of the SHARED steps file (another thread's append-only live_*.json, fetched from its branch).
A result is a standalone row extra.csv: side;type;k;cnf_sha;proof_sha;bytes;verdict;seconds, valid in every extension of the shared file: append [side,type,'R',[k,cnf_sha]] to the steps and the row to the csv.
merged.json = shared steps + own rows + LP steps (check with livegen.py after copying it over live_*.json).  ORDER: python key on (w,size,type)."""
import sys,os,subprocess; P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
REPO='/home/user/decomposition.ai'; BR,PA='claude/exact-c4star',f'research/campaign/c4star/g8_29_29/live_{t}_{PK}'
JB,LIM=int(AR[0]),int(AR[1]); key=eval('lambda w,s,f:'+AR[2]); lock=threading.RLock(); say=lambda *a: print(time.strftime('%H:%M:%S'),*a,flush=True); L00=frozenset(L)
base=[]; bcsv=''; hist=[L00]; tried=set(); busy=set(); live_=set(L00); merged=[]; last=0
def rows(): return [l.strip().split(';') for l in open('extra.csv')] if os.path.exists('extra.csv') else []
def refresh(force=False):
    """fetch the shared file; then merged state = shared steps, own rows not in it, LP steps"""
    global base,bcsv,hist,live_,merged,last
    new=base
    if time.time()-last>45 or force:
        last=time.time(); subprocess.run(['git','-C',REPO,'fetch','-q','origin',f'{BR}:refs/remotes/origin/{BR}'],capture_output=True); g=lambda x:subprocess.run(['git','-C',REPO,'show',f'origin/{BR}:{PA}.{x}'],capture_output=True,text=True).stdout
        try: new=json.loads(g('json'))['steps']
        except Exception as x: say('fetch',x)
        if new[:len(base)]!=base: say('WARNING shared file is not an extension of the old one')
        bcsv=g('csv')
    if new==base and not force: return
    base=new; M=TL(L00); hist=[frozenset(M)]
    for q in base: M.discard((q[0],q[1])); hist.append(frozenset(M))
    st=list(base); hm=list(hist)
    for r in rows():
        if (r[0],r[1]) in M: st.append([r[0],r[1],'R',[int(r[2]),r[3]]]); M.discard((r[0],r[1])); hm.append(frozenset(M))
    lp(M,st,hm); live_=set(M); merged=st; json.dump(dict(R=R,C=C,steps=st),open('merged.json','w')); say('shared',len(base),'steps; merged live',len(M),show(M),'FINISHED' if finished(M) else '')
def nxt():
    skip={l.strip() for l in open(AR[3])}; c=[v for v in live_ if v[0]=='row' and v not in busy and v not in tried and v[1] not in skip]; return min(c,key=lambda v:key(w(v),size[v],v[1])) if c else None
def work(_):
    while True:
        with lock:
            refresh()
            if finished(live_): return
            v=nxt()
            if v is None: return
            busy.add(v); k=len(base); F,X=cnfR(v,hist[k])
        say('start',*v,'w',w(v),'k',k); r=drive.solve(F,LIM)
        with lock:
            busy.discard(v); tried.add(v); say(*v,'w',w(v),'k',k,r['status'],r.get('verdict',''),r['solve_s'])
            if r['status']=='SAT': say('SAT!',acheck.check_matrix([[int(x in r['model']) for x in q] for q in X],'g8'))
            if r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT': open('extra.csv','a').write(';'.join(map(str,[*v,k,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n'); refresh(True)
refresh(True)
with ThreadPoolExecutor(JB) as p: list(p.map(work,range(JB)))
refresh(True); say('END','PASS' if finished(live_) else 'OPEN')
