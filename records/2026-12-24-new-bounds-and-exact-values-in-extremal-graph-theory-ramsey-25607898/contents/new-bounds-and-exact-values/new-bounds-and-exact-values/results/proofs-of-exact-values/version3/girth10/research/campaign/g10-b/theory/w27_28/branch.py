"""One branch of the case split of one root of (27,28)@77 (split.py of g10-theory; same branching rule, so branches from several machines combine into one complete case tree).
branch.py T CELLS CURRENT.json CONFIG 'START' NPROC LEAFSECONDS OUT.jsonl     T = g10-theory checkout with enc built; START = JSON list of choices, e.g. '[[5,0]]'
Every finished case is appended to OUT.jsonl as {config, after, choices, cnf_sha, ...}. Prints BRANCH COMPLETE when the whole subtree is refuted. Restart skips finished cases. ANPKL=file caches the cell."""
import sys,json,os,time,pickle,hashlib; T,CELLS,CUR,I,START,NP,TL,OUT=sys.argv[1:9]; sys.path.insert(0,T); import local,split
from multiprocessing import Pool
I=int(I);NP=int(NP);TL=int(TL);START=json.loads(START);log=lambda *a:print(time.strftime('%T'),*a,flush=True)
def run(a): ch,tl=a;return ch,tl,local.certify(split.case(SPEC,ch),tl,W,heap=1500)
if __name__=='__main__':
    refs=json.load(open(CUR))['sat'];pk=os.environ.get('ANPKL')
    if pk and os.path.exists(pk): c=pickle.load(open(pk,'rb'))
    else:
        import shard; c=shard.setup(CELLS,27,28,'-')[1][0]
        if pk: pickle.dump(c,open(pk,'wb'))
    L=c.live({r['config'] for r in refs});assert I in set(L);SPEC=c.spec(I,L);sha=hashlib.sha256(local.encode(SPEC)).hexdigest()
    log('configs',len(c.cf),'after',len(refs),'live',len(L),'hash',hashlib.sha256(json.dumps(sorted(L)).encode()).hexdigest()[:16],'root cnf',sha[:16],'start',START)
    W=os.path.abspath(OUT)+'.work';os.makedirs(W,exist_ok=True)
    _,_,cols,fb=split.sections(SPEC);bad=set(fb)|{(p,q,a,b) for a,b,p,q in fb};left=lambda j,ch:sum(all((j,z,a,b) not in bad for a,b in ch) for z in range(cols[j]))
    def kids(ch):
        fr=[j for j in cols if cols[j]>1 and j not in dict(ch)]
        if not fr: return None
        j=min(fr,key=lambda j:(left(j,ch)<2,left(j,ch)));return [ch+[[j,z]] for z in range(cols[j])]
    old=[json.loads(x) for x in open(OUT)] if os.path.exists(OUT) else [];assert all(r['root_sha']==sha for r in old);done={json.dumps(r['choices']) for r in old};n=len(done)
    pre=lambda ch:any(json.loads(d)[:len(ch)]==ch for d in done)
    todo=[];st=[START]
    while st:                                   # rebuild the open cases of an earlier run
        ch=st.pop()
        if json.dumps(ch) in done: continue
        if pre(ch): st+=kids(ch)
        else: todo.append((ch,TL))
    run_=[];t0=time.time()
    with Pool(NP) as P:
        while todo or run_:
            while todo and len(run_)<NP: run_.append(P.apply_async(run,(todo.pop(),)))
            for r in [r for r in run_ if r.ready()]:
                run_.remove(r);ch,tl,q=r.get()
                if q['rc']==10: log('SAT',ch);sys.exit(1)
                if q['rc']==20 and q['verdict']==split.LINE:
                    n+=1;open(OUT,'a').write(json.dumps(dict(config=I,after=len(refs),root_sha=sha,choices=ch,**q))+'\n');log('case',ch,q['seconds'],'done',n,'open',len(todo)+len(run_))
                else: k=kids(ch);todo+=[(x,tl) for x in k] if k else [(ch,2*tl)]
            time.sleep(.05)
    log('BRANCH COMPLETE',I,START,'cases',n,'seconds',round(time.time()-t0))
