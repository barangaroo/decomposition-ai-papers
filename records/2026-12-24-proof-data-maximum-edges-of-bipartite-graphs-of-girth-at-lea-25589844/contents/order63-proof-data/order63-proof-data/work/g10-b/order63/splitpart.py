"""One branch of the case split of a root given as an encoder input file. Same branching rule as split.split_parallel (g10-theory split.py), restartable, leaves of the branch appended to OUT.jsonl.
splitpart.py T SPEC PREFIX LEAF_SECONDS OUT.jsonl [procs]     T = checkout of research/campaign/g10-theory with enc built (g++ -O2 -std=c++17 -o enc enc.cpp); PREFIX e.g. '[[4,0],[8,1]]'; G10WORK = scratch
splitpart.py T SPEC join RESULT.json OUT1.jsonl OUT2.jsonl ...  join all branches and run split.check (hashes of all leaves, complete case tree)"""
import sys,os,json,time,hashlib;T=sys.argv[1];sys.path.insert(0,T);import split,local
from multiprocessing import Pool
import queue
def leaf(a): sp,ch,tl,w=a;return ch,tl,local.certify(split.case(sp,ch),tl,w,heap=1500)
if __name__=='__main__':
    sp=open(sys.argv[2]).read();_,_,cols,fb=split.sections(sp);bad=set(fb)|{(c,d,a,b) for a,b,c,d in fb};sha=hashlib.sha256(local.encode(sp)).hexdigest();print('root cnf',sha[:16],flush=True)
    left=lambda j,ch:sum(all((j,z,a,b) not in bad for a,b in ch) for z in range(cols[j]))
    def kids(ch):
        fr=[j for j in cols if cols[j]>1 and j not in dict(ch)]
        if not fr: return None
        j=min(fr,key=lambda j:(left(j,ch)<2,left(j,ch)));return [ch+[[j,z]] for z in range(cols[j])]
    if sys.argv[3]=='join':
        L=[json.loads(x) for f in sys.argv[5:] for x in open(f)];L=[x for x in L if 'choices' in x];r=dict(rc=20,verdict=split.ALL,cnf_sha=sha,leaves=L,seconds=round(sum(x['seconds'] for x in L),1))
        ok=split.check(r,sp);print('leaves',len(L),'check',ok)
        if ok: json.dump(r,open(sys.argv[4],'w'))
        sys.exit(not ok)
    pre=json.loads(sys.argv[3]);tl=int(sys.argv[4]);out=sys.argv[5];n=int(sys.argv[6]) if len(sys.argv)>6 else 4;W=os.environ['G10WORK']
    p=[]
    for z in pre: assert z in [k[-1] for k in kids(p)],'prefix is not a node of the tree';p.append(z)
    rows=[json.loads(x) for x in open(out)] if os.path.exists(out) else [];D={json.dumps(x['choices']) for x in rows if 'choices' in x};X={json.dumps(x['split']) for x in rows if 'split' in x}
    todo=[(pre,tl)];run=0;Q=queue.Queue();done=len(D);log=lambda *a:print(time.strftime('%T'),*a,flush=True);put=lambda r:open(out,'a').write(json.dumps(r)+'\n')
    with Pool(n) as P:
        while todo or run:
            while todo and run<n:
                ch,t=todo.pop();k=json.dumps(ch)
                if k in D: continue
                if (k in X or len(ch)<6) and kids(ch): todo+=[(c,tl) for c in kids(ch)];continue
                run+=1;P.apply_async(leaf,((sp,ch,t,W),),callback=Q.put,error_callback=Q.put)
            if not run: continue
            g=Q.get();run-=1
            if isinstance(g,BaseException): raise g
            ch,t,q=g
            if q['rc']==20 and q['verdict']==split.LINE: put(dict(choices=ch,**q));done+=1;log('leaf',ch,q['seconds'],done,'done',len(todo)+run,'open')
            elif q['rc']==10: log('SAT',ch);sys.exit(1)
            elif kids(ch): put(dict(split=ch));todo+=[(c,tl) for c in kids(ch)]
            else: todo.append((ch,2*t))
    log('DONE',pre,done)
