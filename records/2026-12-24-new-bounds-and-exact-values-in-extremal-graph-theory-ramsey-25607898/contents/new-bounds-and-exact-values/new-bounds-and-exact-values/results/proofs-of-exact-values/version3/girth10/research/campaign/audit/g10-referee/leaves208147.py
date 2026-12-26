#!/usr/bin/env python3
"""leaves208147.py THEORYDIR SPEC LEAVES.jsonl NAME I/K JOBS LIMIT OUT.csv : second run of the leaves of root 208147 of (31,32) at 91 edges that g10-b's list gives to NAME (line number % K == I).  The text of a leaf is written by recheck.leaf (own
code) from the root's spec, whose hash is compared with the one from the own live lists; CNF hash compared; cadical + cake_lpr.  OUT: line; status; verdict; CNF hash; proof hash; proof equal; seconds.  Restart skips finished lines."""
import sys,os,json,types,hashlib
from concurrent.futures import ThreadPoolExecutor
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf'))); HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/..'); import drive; sys.path.insert(0,os.path.abspath(sys.argv[1])); import local
src=open(HERE+'/recheck.py').read(); m=31; exec(src[src.index('def parts(t)'):src.index('def group(k)')]); t=open(sys.argv[2]).read(); assert hashlib.sha256(local.encode(t)).hexdigest()=='a6798e26867bbc40cfda3a01f902aa43098e74127172bddc116cff60c7a512ad'; PP=parts(t)
R=[json.loads(x) for x in open(sys.argv[3])]; I,K=map(int,sys.argv[5].split('/')); OUT=sys.argv[8]; done={int(l.split(';')[0]) for l in open(OUT) if ';UNSAT;s VERIFIED UNSAT;' in l} if os.path.exists(OUT) else set(); mine=[i for i,x in enumerate(R) if x['second']==sys.argv[4]]; todo=[i for k,i in enumerate(mine) if k%K==I and i not in done]; print('list',len(R),'for',sys.argv[4],len(mine),'to do here',len(todo),flush=True)
def go(i):
    x=R[i]; r=drive.solve(local.encode(leaf(PP,x['choices'])).decode(),int(sys.argv[7])); same=r['cnf_sha']==x['cnf_sha']
    with drive.CL: open(OUT,'a').write(';'.join(map(str,(i,r['status'] if same else 'CNF DIFFERS',r['verdict'],r['cnf_sha'],r.get('proof_sha'),int(r.get('proof_sha')==x['proof_sha']),r['solve_s'])))+'\n')
    return same and r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
with ThreadPoolExecutor(int(sys.argv[6])) as ex: o=list(ex.map(go,todo))
print('done',len(o),'verified',sum(o),'PASS' if all(o) else 'NOT ALL')
