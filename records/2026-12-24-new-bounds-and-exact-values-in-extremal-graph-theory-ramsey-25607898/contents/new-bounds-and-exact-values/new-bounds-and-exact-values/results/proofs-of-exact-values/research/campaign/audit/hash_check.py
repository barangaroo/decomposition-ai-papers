"""Regenerate the project's own CNFs with the project's encoders and compare sha256 with the ledgers (hash check only, no solving)."""
import csv,hashlib,subprocess,sys,os
from cells import *
from concurrent.futures import ThreadPoolExecutor
T=os.environ['AUDIT_TMP']; jobs=[]
P=R+'/bipartite-girth10-rect/'
a={(r['m'],r['n']):r['encode_args'].split() for r in csv.DictReader(open(P+'certify/degree_bounds.csv'))}
for f in('certified_upper.csv','certify/aux_certified.csv'):
    for r in csv.DictReader(open(P+f)):
        o=f"{T}/h10_{r['m']}_{r['n']}.cnf"; jobs.append((('g10',int(r['m']),int(r['n'])),[P+'certify/encode.py',r['m'],r['n'],str(int(r['ex'])+1),o]+a.get((r['m'],r['n']),[]),o,r['cnf_sha']))
for r in csv.DictReader(open(R+'/sat-certification/certified_cells.csv')):
    if r['fam']=='46':
        o=f"{T}/h8_{r['m']}_{r['n']}.cnf"; jobs.append((('g8',int(r['m']),int(r['n'])),[R+'/sat-certification/encode.py',r['m'],r['n'],r['unsat_at'],'46',o,r['rowdeg'] or '0',r['coldeg'] or '0'],o,r['cnf_sha']))
def go(j):
    k,c,o,h=j; p=subprocess.run([sys.executable]+c,capture_output=True,text=True)
    s=hashlib.sha256(open(o,'rb').read()).hexdigest() if os.path.exists(o) else 'none '+p.stderr[-200:]
    if os.path.exists(o): os.remove(o)
    return k,s==h,s
with ThreadPoolExecutor(2) as ex: res=list(ex.map(go,jobs))
bad=[(k,s) for k,ok,s in res if not ok]
for fam,C in(('g8',G8),('g10',G10)): print(fam,'rows',sum(k[0]==fam for k,_,_ in res),'match',sum(ok for k,ok,_ in res if k[0]==fam),'claimed cells matching',sum(ok for k,ok,_ in res if k[0]==fam and k[1:] in C),'/',len(C))
print('mismatches',bad)
