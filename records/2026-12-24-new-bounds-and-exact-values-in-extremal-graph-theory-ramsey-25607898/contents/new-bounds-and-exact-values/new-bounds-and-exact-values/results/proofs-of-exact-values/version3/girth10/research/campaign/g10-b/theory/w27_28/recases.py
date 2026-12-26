"""Second run of the cases of a split root of (27,28)@77: rebuild each case CNF, compare its sha256 with the recorded one, solve again with cadical and cake_lpr, compare the proof hash.
recases.py T CELLS CURRENT.json CASES.jsonl I/K NPROC OUT.csv     share I of K = lines with number % K == I of CASES.jsonl. ANPKL caches the cell. Restart skips the lines already in OUT.csv.
EXCL=name leaves out the cases first solved by that machine (CASES_solvers.json next to CASES.jsonl); those go to another machine as their own list."""
import sys,json,os,time,pickle,hashlib; T,CELLS,CUR,CASES,IK,NP,OUT=sys.argv[1:8]; sys.path.insert(0,T); import local,split
from multiprocessing import Pool
I,K=map(int,IK.split('/'));W=os.path.abspath(OUT)+'.work'
def run(a):
    n,ch=a;t=split.case(SPEC,ch);q=local.certify(t,900,W,heap=1500);return n,q
if __name__=='__main__':
    os.makedirs(W,exist_ok=True);pk=os.environ.get('ANPKL')
    if pk and os.path.exists(pk): c=pickle.load(open(pk,'rb'))
    else:
        import shard; c=shard.setup(CELLS,27,28,'-')[1][0]
        if pk: pickle.dump(c,open(pk,'wb'))
    R=[json.loads(x) for x in open(CASES)];P=json.load(open(CUR))['sat'];i=R[0]['config'];k=R[0]['after'];assert all(r['config']==i and r['after']==k for r in R)
    L=c.live({r['config'] for r in P[:k]});SPEC=c.spec(i,L);root=hashlib.sha256(local.encode(SPEC)).hexdigest();assert all(r['root_sha']==root for r in R),'root CNF differs'
    done={int(x.split(',')[0]) for x in open(OUT)} if os.path.exists(OUT) else set();ex=os.environ.get('EXCL');O=json.load(open(CASES.replace('.jsonl','_solvers.json'))) if ex else None
    todo=[(n,R[n]['choices']) for n in range(I,len(R),K) if n not in done and not (ex and ex in O[n])]
    print(time.strftime('%T'),'root',i,'after',k,'live',len(L),'root cnf',root[:16],'cases',len(R),'share',len(todo)+len(done),'to do',len(todo),flush=True);bad=[];m=0
    with Pool(int(NP)) as P2:
        for n,q in P2.imap_unordered(run,todo,1):
            r=R[n];ok=q['rc']==20 and q['verdict']==split.LINE and q['cnf_sha']==r['cnf_sha'];m+=1
            open(OUT,'a').write(f"{n},{int(ok)},{q['rc']},{int(q['cnf_sha']==r['cnf_sha'])},{int(q.get('proof_sha')==r.get('proof_sha'))},{q['seconds']},{q['verdict'][:40]}\n")
            if not ok: bad.append(n);print('NOT OK',n,q['rc'],q['verdict'][:60],flush=True)
            if m%50==0: print(time.strftime('%T'),m,'of',len(todo),'bad',bad,flush=True)
    print('DONE share',IK,'failures',bad)
