"""Second run of the leaves of root 208147 of (31,32)@91.
second208147.py list LEAVES.jsonl NAME=PART.jsonl ...      write one line per leaf: choices, cnf_sha, proof_sha, first (solver), second (machine for the second run, never the first solver; balanced by solver seconds)
second208147.py run T SPEC LEAVES.jsonl NAME OUT.csv [procs]   solve the leaves with second == NAME again (rebuilt CNF, cadical, cake_lpr). Columns: line number, ok, rc, CNF equal, proof equal, seconds, verdict. Restartable. G10WORK = scratch
second208147.py count LEAVES.jsonl NAME=OUT.csv ...        count ok rows on a machine that is not the first solver"""
import sys,os,json,time,collections
LINE='s VERIFIED UNSAT'
def f(a): n,s,W=a;return n,local.certify(s,900,W,heap=1500)
if sys.argv[1]=='run': sys.path.insert(0,sys.argv[2]);import split,local
if __name__=='__main__':
    m=sys.argv[1]
    if m=='list':
        R=[]
        for a in sys.argv[3:]:
            w,p=a.split('=');R+=[dict(choices=x['choices'],cnf_sha=x['cnf_sha'],proof_sha=x['proof_sha'],seconds=x['seconds'],first=w) for x in map(json.loads,open(p)) if 'choices' in x]
        assert len({json.dumps(x['choices']) for x in R})==len(R);M=os.environ.get('MACH','g10-a g10-b g10-e g8-theory g8-a zar zar-sweep c4star').split();load=collections.Counter({w:0 for w in M})
        for x in sorted(R,key=lambda x:-x['seconds']): x['second']=min((w for w in M if w!=x['first']),key=lambda w:load[w]);load[x['second']]+=x['seconds']
        open(sys.argv[2],'w').writelines(json.dumps(x)+'\n' for x in R);print(len(R),'leaves',collections.Counter(x['first'] for x in R),dict(load))
    elif m=='run':
        from multiprocessing import Pool
        sp=open(sys.argv[3]).read();R=[json.loads(x) for x in open(sys.argv[4])];w,out=sys.argv[5:7];D={int(x.split(',')[0]) for x in open(out)} if os.path.exists(out) else set()
        J=[(n,split.case(sp,x['choices']),os.environ['G10WORK']) for n,x in enumerate(R) if x['second']==w and n not in D];print('to do',len(J),flush=True);bad=[]
        with Pool(int(sys.argv[7]) if len(sys.argv)>7 else 4) as P:
            for n,q in P.imap_unordered(f,J,1):
                x=R[n];c=q['cnf_sha']==x['cnf_sha'];ok=q['rc']==20 and q['verdict']==LINE and c
                open(out,'a').write(f"{n},{int(ok)},{q['rc']},{int(c)},{int(q.get('proof_sha')==x['proof_sha'])},{q['seconds']},{q['verdict'][:40]}\n")
                if not ok: bad.append(n);print('NOT OK',n,q['rc'],q['verdict'][:60],flush=True)
        print('DONE',len(J),'failures',bad)
    else:
        R=[json.loads(x) for x in open(sys.argv[2])];sec=set();bad=[];neq=0
        for a in sys.argv[3:]:
            w,p=a.split('=')
            for x in open(p):
                x=x.strip().split(',');n=int(x[0])
                if x[1:4]==['1','20','1'] and x[6]==LINE and R[n]['first']!=w: sec.add(n);neq+=x[4]!='1'
                else: bad.append((w,n))
        print('leaves',len(R),'second run',len(sec),'missing',[n for n in range(len(R)) if n not in sec][:40],'proof differs',neq,'bad',bad)
