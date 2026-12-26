#!/usr/bin/env python3
"""count208147.py SPLIT.json LISTDIR LEDGERS.json : second-machine count for the case split of root 208147.  LEDGERS.json (g10-b): machine, branch, commit, path, list.  Rows: second208147.py's csv (line of the list, ok, rc, CNF equal, proof equal,
seconds, verdict: the comparison is the thread's own flag) or this audit's (; line, status, verdict, both hashes: compared here).  The lists must be the leaves of the split, hash by hash.  A row counts only on a machine other than the first solver."""
import sys,json,subprocess
from collections import Counter
V='s VERIFIED UNSAT'; key=lambda x:(json.dumps(x['choices']),x['cnf_sha'],x['proof_sha']); L={key(x) for x in json.load(open(sys.argv[1]))['leaves']}; got={}; lists={}; bad=0
for th,br,co,p,l in json.load(open(sys.argv[3])):
    if l not in lists: lists[l]=[json.loads(x) for x in open(sys.argv[2]+'/'+l)]; assert all(key(x) in L for x in lists[l])
    R=lists[l]; q=subprocess.run(['git','show',f'{co}:{p}'],capture_output=True,text=True); T=q.stdout.splitlines(); n=Counter()
    if q.returncode or not T: print('EMPTY OR MISSING',th,co[:8],p,q.stderr.strip()[:120]); bad+=1; continue
    anc=subprocess.run(['git','merge-base','--is-ancestor',co,'origin/'+br]).returncode==0
    for r in T:
        r=r.strip()
        if ';' in r: a=r.split(';'); i=int(a[0]); g=a[1]=='UNSAT' and a[2]==V and a[3]==R[i]['cnf_sha'] and len(a[4])==64; e=a[4]==R[i]['proof_sha']
        else: a=r.split(','); i=int(a[0]); g=a[1:4]==['1','20','1'] and a[6]==V; e=a[4]=='1'
        n['good' if g else 'NOT ok']+=1; n['proof equal']+=g and e; bad+=not g
        if g and th!=R[i]['first']: got.setdefault(key(R[i]),set()).add(th)
        elif g: n['on the first machine']+=1
    print(th,co[:8],p.split('/')[-1],dict(n),'' if anc else 'COMMIT NOT ON BRANCH')
print('leaves',len(L),'| second run on another machine',len(set(got)&L),'| open',len(L-set(got)),'| failed rows or missing files',bad,'->','COMPLETE' if L<=set(got) and not bad else 'NOT COMPLETE')
