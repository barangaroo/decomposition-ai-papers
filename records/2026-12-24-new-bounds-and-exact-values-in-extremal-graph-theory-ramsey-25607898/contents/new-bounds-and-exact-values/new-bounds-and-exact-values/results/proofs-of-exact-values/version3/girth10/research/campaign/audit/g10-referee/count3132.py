#!/usr/bin/env python3
"""count3132.py STATE.json LEDGERS.txt : second-machine count for the refutations of (31,32) at 91 edges.  LEDGERS.txt: thread ref path.  Formats: this audit's rerun3132.py (; separated, both hashes) and reprove63.py (header line; proof hash; the CNF
comparison is the thread's own flag hash_equal).  A row counts if config and 'after' fit the entry, the verdict is right and the CNF is equal.  First solver: g10-theory unless FIRST (json: entry -> thread) says otherwise."""
import sys,json,csv,subprocess
from collections import Counter,defaultdict
S=json.load(open(sys.argv[1]))['sat']; FI=json.load(open(sys.argv[3])) if len(sys.argv)>3 else {}; V='s VERIFIED UNSAT'; pos={x['config']:i for i,x in enumerate(S)}; assert len(pos)==len(S); R=defaultdict(set)
for l in open(sys.argv[2]):
    if not l.strip() or l[0]=='#': continue
    th,ref,p=l.split(); T=subprocess.run(['git','show',f'{ref}:{p}'],capture_output=True,text=True,check=True).stdout.splitlines(); n=Counter()
    if ';' in T[0]:
        for r in (x.split(';') for x in T): i=int(r[0]); x=S[i]; g=int(r[1])==x['config'] and r[2]=='UNSAT' and r[3]==V and r[4]==x['cnf_sha'] and len(r[5])==64; n['good' if g else 'NOT ok']+=1; n['proof equal']+=g and r[5]==x['proof_sha']; g and R[i].add(th)
    else:
        for r in csv.DictReader(T):
            i=pos.get(int(r['config'])); x=S[i] if i is not None else None; g=x is not None and int(r['after'])==x['after'] and r['hash_equal']=='1' and r['ok']=='1' and r['rc']=='20' and r['verdict']==V and ('entry' not in r or int(r['entry'])==i); n['good' if g else 'NOT ok']+=1; n['proof equal']+=bool(g and r['proof_sha']==x['proof_sha']); g and R[i].add(th)
    print(th,p.split('/')[-1],dict(n))
two=[i for i in range(len(S)) if R[i]-{FI.get(str(i),'g10-theory')}]; no=[i for i in range(len(S)) if i not in set(two)]; print('entries',len(S),'second machine',len(two),'open',len(no),no[:12],'...' if len(no)>12 else '')
