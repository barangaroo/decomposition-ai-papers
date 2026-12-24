#!/usr/bin/env python3
"""widererun.py THEORYDIR CELLFILE JOBS LIMIT : second run of the refutations of a one-sided cell file of order63/out.  The CNF of every refuted configuration is made again with g10-theory's encoder (local.spec, enc) from the live set
rebuilt here out of the bounds named in the file and the EARLIER refutations only; the hash must equal the recorded one; then cadical + cake_lpr (../drive.py, without --unsat, so the proofs may differ)."""
import sys,os,json,types
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf')))
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
TD=os.path.abspath(sys.argv[1]); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); import drive; sys.path.insert(0,TD); import local,chain
Z=json.load(open(sys.argv[2])); m,n,e=Z['m'],Z['n'],Z['e']; assert Z['mode']=='one-sided' and Z['side']==0; IN=dict(chain.ledger())
for a,b in Z['prior']:
    p=f'{TD}/cells/{a}_{b}.json'; IN[a,b]=min([IN.get((a,b),999)]+[x[2] for l in ('assumed','inputs') for x in Z[l] if tuple(x[:2])==(a,b)]+([json.load(open(p))['ex']] if os.path.exists(p) else [])); assert IN[a,b]<999
c=local.Cell(m,n,e,chain.bounds(IN,m+n,62)); S=Z['sat']; assert len(c.cf)==Z['configs'][0] and all(q['side']==0 and 0<=q['after']<=i for i,q in enumerate(S)); print((m,n,e),'configurations',len(c.cf),'refutations',len(S),flush=True)
lv={k:c.live({q['config'] for q in S[:k]}) for k in {q['after'] for q in S}}
def go(q):
    t=local.encode(c.spec(q['config'],lv[q['after']])).decode(); x=drive.solve(t,int(sys.argv[4])); g=(x['status'],str(x.get('verdict')),'CNF equal' if x['cnf_sha']==q['cnf_sha'] else 'CNF DIFFERS','proof equal' if x.get('proof_sha')==q['proof_sha'] else 'proof differs')
    print(q['config'],*g,x['solve_s'],flush=True); return g
with ThreadPoolExecutor(int(sys.argv[3])) as ex: r=Counter(ex.map(go,S))
print((m,n,e),'refutations',len(S),dict(r),'PASS' if all(k[0]=='UNSAT' and k[1]=='s VERIFIED UNSAT' and k[2]=='CNF equal' for k in r) else 'FAIL')
