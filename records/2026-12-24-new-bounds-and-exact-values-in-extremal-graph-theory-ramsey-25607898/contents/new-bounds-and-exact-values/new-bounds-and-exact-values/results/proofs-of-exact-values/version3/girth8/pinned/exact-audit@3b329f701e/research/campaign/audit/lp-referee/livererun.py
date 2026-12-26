#!/usr/bin/env python3
"""livererun.py LIVEGEN.py DIR m n e PAIR FOLDER JOBS LIMIT : second run, same CNFs.  Replays live_m_n_e_PAIR.json with g10-c's livegen.py as the library (states, cnfR), makes the CNF of every step R again, compares the hash with the
ledger and the proof file, and solves it with cadical + cake_lpr.  Uses the thread's encoder on purpose; the check with another encoder is liveown.py."""
import os,sys,json,hashlib
AA=sys.argv; HERE=os.path.dirname(os.path.abspath(__file__)); FO=os.path.abspath(AA[7]); sys.argv=['livegen.py',HERE,*AA[2:7],'check']; __file__=os.path.abspath(AA[1]); os.chdir(HERE); exec(open(__file__).read().split("\nif __name__ == '__main__':")[0])
J=json.load(open(f'{FO}/live_{t}_{PK}.json')); led={(r[0],r[1],int(r[2])):r for r in (l.strip().split(';') for l in open(f'{FO}/live_{t}_{PK}.csv'))}; hist=[frozenset(L)]; todo=[]
for a,b,kind,y in J['steps']:
    if kind=='R': todo.append(((a,b),y[0],hist[y[0]],y[1]))
    L.discard((a,b)); hist.append(frozenset(L))
import threading; LK=threading.Lock()
def go(q):
    v,k,K,h0=q
    with LK: x=cnfR(v,K)[0].text()
    r=drive.solve(x,int(AA[9])); g=(r['status'],'CNF equal' if r['cnf_sha']==h0==led[v[0],v[1],k][3] else 'CNF DIFFERS','proof equal' if r.get('proof_sha')==led[v[0],v[1],k][4] else 'proof differs')
    with drive.CL: print(*v,'state',k,*g,r.get('verdict'),r['solve_s'],flush=True)
    return g
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(int(AA[8])) as ex: print(t,'pair',PK,'steps R',len(todo),dict(Counter(ex.map(go,todo))),flush=True)
