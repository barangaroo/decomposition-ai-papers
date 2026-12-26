#!/usr/bin/env python3
"""leafrerun.py THEORYDIR CELLFILE LEAVES.json JOBS LIMIT OUT.csv : second run of leaves of the split root (positions in its list 'leaves').  The CNF is written by recheck.leaf (own code) from the root's spec, its hash must equal the
recorded one; then cadical + cake_lpr (../drive.py).  OUT: position, status, verdict, CNF hash, proof hash, proof equal to the record, seconds.  Restart skips finished positions."""
import sys,os,json
from concurrent.futures import ThreadPoolExecutor
A=sys.argv; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'..')); import drive; sys.argv=['recheck.py',A[1],A[2],'1']; exec(open(HERE+'/recheck.py').read().split("\nif __name__=='__main__':")[0])
q=[x for x in S if 'leaves' in x][0]; t=c.spec(q['config'],c.live({x['config'] for x in S[:q['after']]})); assert H(t)==q['cnf_sha']; PP=parts(t); OUT=A[6]; done={int(l.split(';')[0]) for l in open(OUT) if ';UNSAT;s VERIFIED UNSAT;' in l} if os.path.exists(OUT) else set(); todo=[i for i in json.load(open(A[3])) if i not in done]; print('leaves to do',len(todo),flush=True)
def go(i):
    x=q['leaves'][i]; r=drive.solve(local.encode(leaf(PP,x['choices'])).decode(),int(A[5])); ok=r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT' and r['cnf_sha']==x['cnf_sha']
    with drive.CL: open(OUT,'a').write(';'.join(map(str,(i,r['status'] if r['cnf_sha']==x['cnf_sha'] else 'CNF DIFFERS',r['verdict'],r['cnf_sha'],r.get('proof_sha'),int(r.get('proof_sha')==x['proof_sha']),r['solve_s'])))+'\n')
    return ok
with ThreadPoolExecutor(int(A[4])) as ex: o=list(ex.map(go,todo))
print('done',len(o),'verified',sum(o),'PASS' if all(o) else 'NOT ALL')
