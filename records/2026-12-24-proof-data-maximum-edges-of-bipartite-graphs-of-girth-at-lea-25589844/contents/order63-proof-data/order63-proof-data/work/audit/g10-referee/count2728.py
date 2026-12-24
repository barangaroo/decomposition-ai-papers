#!/usr/bin/env python3
"""count2728.py RECORD.json FIRST.json LEDGERS.txt : second-machine count for the record of (27,28)@77 (1568 roots, 8466 leaves of root 38002).
LEDGERS.txt: thread, ref, path [, case file of g10-b]; a .jsonl ledger needs no case file.  Root ledgers (reprove format) carry the proof hash: compared here with the record; hash_equal is their own flag for the CNF.  Leaf ledgers (recases.py) have only the line number in the
case file and flags: the line is translated to the leaf by its choices, and the hashes of the CASE FILE are compared with the record; 'CNF equal' and 'proof equal' are then the thread's own statement.
A row counts only if ok = 1, rc 20, the verdict is right and the CNF flag is 1.  Second machine = a thread that is NOT among the first solvers named for this entry (first_solvers.json); a repetition by a first solver is listed separately."""
import sys,json,csv,subprocess
from collections import Counter,defaultdict
git=lambda ref,p:subprocess.run(['git','show',f'{ref}:{p}'],capture_output=True,text=True,check=True).stdout.splitlines()
S=json.load(open(sys.argv[1]))['sat']; F=json.load(open(sys.argv[2])); V='s VERIFIED UNSAT'; B='research/campaign/g10-b/theory/w27_28/'
root={q['config']:i for i,q in enumerate(S) if 'leaves' not in q}; sp=[q for q in S if 'leaves' in q]; assert len(sp)==1 and len(root)==1568; sp=sp[0]; key=lambda ch:tuple(map(tuple,ch)); leaf={key(x['choices']):i for i,x in enumerate(sp['leaves'])}; assert len(leaf)==len(sp['leaves'])==8466
assert S[-1] is sp and len(F['roots'])==1568 and len(F['leaves'])==8466 and all(F['roots']) and all(F['leaves']); runs=defaultdict(set); differ=[]; st=Counter()
for l in open(sys.argv[3]):
    if not l.strip() or l[0]=='#': continue
    th,ref,p,*cf=l.split(); n=Counter()
    if th=='audit':                                   # leafrerun.py: position; status; verdict; CNF hash; proof hash; ..
        for r in (l.split(';') for l in git(ref,p)):
            i=int(r[0]); x=sp['leaves'][i]; good=r[1]=='UNSAT' and r[2]==V and r[3]==x['cnf_sha'] and len(r[4])==64; n['good' if good else 'NOT ok']+=1
            if good: runs['leaf',i].add(th); n['proof equal' if r[4]==x['proof_sha'] else 'proof differs']+=1
    elif p.endswith('.jsonl'):                          # g8-theory's format: choices and both hashes in every row, compared here
        for r in map(json.loads,git(ref,p)):
            i=leaf.get(key(r['choices']))
            if i is None: n['row not in the record']+=1; continue
            x=sp['leaves'][i]; good=r['ok'] is True and r['rc']==20 and r['verdict']==V and r['cnf_sha']==x['cnf_sha']; n['good' if good else 'NOT ok']+=1
            if good: runs['leaf',i].add(th); n['proof equal' if r['proof_sha']==x['proof_sha'] else 'proof differs']+=1
    elif cf:
        C=[json.loads(x) for x in git('ce34f5b1',B+cf[0])]; pos=[]
        for r in C:
            i=leaf.get(key(r['choices'])); pos.append(i); assert (r['config'],r['after'],r['root_sha'])==(sp['config'],sp['after'],sp['cnf_sha'])
            if i is not None: assert r['cnf_sha']==sp['leaves'][i]['cnf_sha']; n['case file: other proof hash than the record']+=r['proof_sha']!=sp['leaves'][i]['proof_sha']
        n['case file: lines that are no leaf of the record']=pos.count(None)
        for r in csv.reader(git(ref,p)):
            good=r[1]=='1' and r[2]=='20' and r[3]=='1' and r[6]==V; n['good' if good else 'NOT ok']+=1
            if good and pos[int(r[0])] is None: n['row not in the record']+=1; continue
            if good: runs['leaf',pos[int(r[0])]].add(th); n['proof equal' if r[4]=='1' else 'proof differs']+=1
    else:
        for r in csv.DictReader(git(ref,p)):
            i=root.get(int(r['config'])); good=i is not None and int(r['side'])==0 and int(r['after'])==S[i]['after'] and r['hash_equal']=='1' and r['ok']=='1' and r['rc']=='20' and r['verdict']==V; n['good' if good else 'NOT ok']+=1
            if good: runs['root',i].add(th); n['proof equal' if r['proof_sha']==S[i]['proof_sha'] else 'proof differs']+=1
    print(th,p.split('/')[-1],dict(n),flush=True)
for kind,N in (('root',1568),('leaf',8466)):
    first=F['roots' if kind=='root' else 'leaves']; two=[i for i in range(N) if runs[kind,i]-set(first[i])]; self_=[i for i in range(N) if runs[kind,i] and not runs[kind,i]-set(first[i])]; none=[i for i in range(N) if not runs[kind,i]]
    print(kind,'entries',N,'| second run on another machine',len(two),'| repeated only by a first solver',len(self_),self_[:10],'| no second run',len(none),none[:10],'| of the last two, already with two first solvers named',sum(len(first[i])>1 for i in self_+none),'| so two machines in all',len(two)+sum(len(first[i])>1 for i in self_+none))
