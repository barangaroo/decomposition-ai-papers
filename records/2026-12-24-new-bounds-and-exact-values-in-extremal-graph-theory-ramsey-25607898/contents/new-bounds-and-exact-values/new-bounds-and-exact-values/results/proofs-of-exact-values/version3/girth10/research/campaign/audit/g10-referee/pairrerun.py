#!/usr/bin/env python3
"""pairrerun.py PLANDIR RECORDS.jsonl JOBS LIMIT : second run of the refutations of 'pair' records.  The CNF of every refuted configuration is made again with the thread's encoder (PLANDIR/pair_enc, compiled from pair_enc.cpp)
from the live set rebuilt here out of the recorded bounds and the EARLIER refutations only; the hash must equal the recorded one; then cadical + cake_lpr (../drive.py)."""
import sys,os,json,subprocess,types
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf')))        # LP solver of the thread, not used here
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); import drive; sys.path.insert(0,sys.argv[1]); import pairs as Q
bad=Counter()
for r in map(json.loads,open(sys.argv[2])):
    U={}
    for a,b,v in r['assumes']: U[a,b]=U[b,a]=v
    it=lambda p:{int(a):int(b) for a,b in p}; c=Q.RCell(r['m'],r['n'],r['e'],U,it(r['profile']),it(r['rprofile'])); seq=[(q['after'],q) for q in r['refuted']]; assert len(c.cf)==r['configs'] and all(0<=k<=i for i,(k,_) in enumerate(seq))
    lv={k:c.live({q['config'] for _,q in seq[:k]}) for k,_ in seq}; assert all(q['config'] in lv[k] for k,q in seq)
    txt=[subprocess.run([sys.argv[1]+'/pair_enc'],input=c.spec(q['config'],lv[k]).encode(),capture_output=True,check=True).stdout.decode() for k,q in seq]
    def go(z):
        (k,q),t=z; x=drive.solve(t,int(sys.argv[4])); g=(x['status'],'CNF equal' if x['cnf_sha']==q['cnf_sha'] else 'CNF DIFFERS','proof equal' if x.get('proof_sha')==q['proof_sha'] else 'proof differs'); print(q['config'],*g,x['solve_s'],flush=True); return g
    with ThreadPoolExecutor(int(sys.argv[3])) as ex: res=Counter(ex.map(go,zip(seq,txt)))
    print('record',r['profile'],r['rprofile'],'refutations',len(seq),dict(res),flush=True)
