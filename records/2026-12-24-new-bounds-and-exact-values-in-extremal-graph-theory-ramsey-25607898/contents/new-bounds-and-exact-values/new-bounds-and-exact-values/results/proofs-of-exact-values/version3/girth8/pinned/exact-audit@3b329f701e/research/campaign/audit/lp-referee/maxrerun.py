#!/usr/bin/env python3
"""maxrerun.py DIR m n e PAIR SIDE LEDGER.csv JOBS LIMIT : second run of the CNFs of a maxsat ledger: CNF made again from the type (maxsat.cnf2), hash compared, solved with cadical + cake_lpr."""
import os,sys
A1=sys.argv; led=[l.strip().split(';') for l in open(A1[7])]; sys.argv=['maxsat.py',*A1[1:5]]; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'maxsat.py')).read().split("\nif __name__=='__main__':")[0])
R,C=json.load(open(f'gaps_{t}.json'))[int(A1[5])]; SD=int(A1[6])
def go(r):
    T=tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in r[0].split()); F,X,deg=cnf2(R,C,SD,len(T),T,e); x=drive.solve(F,int(A1[9])); g=(x['status'],'CNF equal' if x['cnf_sha']==r[1] else 'CNF DIFFERS','proof equal' if x.get('proof_sha')==r[2] else 'proof differs')
    with drive.CL: print(t,'pair',A1[5],'side',SD,r[0],*g,x.get('verdict'),x['solve_s'],flush=True)
    return g
with ThreadPoolExecutor(int(A1[8])) as ex: print(t,'pair',A1[5],'side',SD,'rows',len(led),dict(Counter(ex.map(go,led))),flush=True)
