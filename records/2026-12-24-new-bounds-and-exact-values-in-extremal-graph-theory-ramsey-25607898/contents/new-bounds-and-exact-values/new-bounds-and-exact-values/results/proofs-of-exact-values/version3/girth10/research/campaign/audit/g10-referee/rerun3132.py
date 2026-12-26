#!/usr/bin/env python3
"""rerun3132.py THEORYDIR ORDER63DIR PARITY JOBS LIMIT OUT.csv [END] [START] : second run of the finished refutations of (31,32) at 91 edges with entry number % 2 == PARITY (2: all), from START, below END.  CNF from the live set after the EARLIER refutations only (g10-theory's encoder), hash
compared with the state file, cadical + cake_lpr (../drive.py).  OUT: entry, config, status, verdict, CNF hash, proof hash, proof equal, seconds.  Restart skips finished entries."""
import sys,os,json,types,glob
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf')))
from concurrent.futures import ThreadPoolExecutor
from threading import Lock
TD,O,par,J,lim,OUT=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),*map(int,sys.argv[3:6]),sys.argv[6]; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); import drive; sys.path.insert(0,TD); import local,chain
S=json.load(open(O+'/state_31_32.json'))['sat']; IN=dict(chain.ledger())
for a,b,v in json.load(open(O+'/assumed.json'))+[[z['m'],z['n'],z['ex']] for z in (json.load(open(f)) for f in glob.glob(O+'/out/*_e*.json')+glob.glob(TD+'/cells/*.json')) if z.get('complete',True)]: IN[a,b]=min(v,IN.get((a,b),999))
c=local.Cell(31,32,91,chain.bounds(IN,63,62)); assert len(c.cf)==219648; done={int(l.split(';')[0]) for l in open(OUT) if ';UNSAT;s VERIFIED UNSAT;' in l} if os.path.exists(OUT) else set(); todo=[i for i in range(int(sys.argv[8]) if len(sys.argv)>8 else 0,int(sys.argv[7]) if len(sys.argv)>7 else len(S)) if par in (2,i%2) and i not in done]; print('entries',len(todo),flush=True); LV={}; LK=Lock()
def go(i):
    q=S[i]; k=q['after']; assert k<=i
    with LK:
        if k not in LV: LV[k]=c.live({z['config'] for z in S[:k]})
        t=local.encode(c.spec(q['config'],LV[k])).decode()
    r=drive.solve(t,lim); same=r['cnf_sha']==q['cnf_sha']
    with drive.CL: open(OUT,'a').write(';'.join(map(str,(i,q['config'],r['status'] if same else 'CNF DIFFERS',r['verdict'],r['cnf_sha'],r.get('proof_sha'),int(r.get('proof_sha')==q['proof_sha']),r['solve_s'])))+'\n')
    return same and r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
with ThreadPoolExecutor(J) as ex: o=list(ex.map(go,todo))
print('done',len(o),'verified',sum(o),'PASS' if all(o) else 'NOT ALL')
