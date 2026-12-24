#!/usr/bin/env python3
"""last208147.py THEORYDIR ORDER63DIR LISTS.json LIMIT OUT.csv : second run of the direct refutation of root 208147 in the finished record out/31_32_e91.json (stage 2, last entry).  CNF from the own two-sided live lists without the first 'after'
roots of stage 2 (stage2rerun.py's closure), hash compared, cadical + cake_lpr."""
import sys,os
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'stage2rerun.py')).read(); exec(s[:s.index("for k,z in enumerate(json.load(open(O+'/two_sided_steps.json')))")])
S2=json.load(open(O+'/out/31_32_e91.json'))['sat2']; k=[i for i,x in enumerate(S2) if x['config']==208147]; assert len(k)==1; k=k[0]; x=S2[k]; assert x['after']<=k; X,_=live2(A-{back[y['config']] for y in S2[:x['after']]},B); assert back[208147] in X
t=local.encode(c.spec(208147,sorted(name[g] for g in X))).decode(); import hashlib; h=hashlib.sha256(t.encode()).hexdigest(); print('entry',k,'after',x['after'],'live rows',len(X),'CNF',h[:16],'equal' if h==x['cnf_sha'] else 'DIFFERS',flush=True); assert h==x['cnf_sha']
r=drive.solve(t,int(sys.argv[4])); open(sys.argv[5],'a').write(';'.join(map(str,(k,208147,r['status'],r['verdict'],r['cnf_sha'],r.get('proof_sha'),int(r.get('proof_sha')==x['proof_sha']),r['solve_s'])))+'\n'); print('done',r['status'],r['verdict'],r['solve_s'])
