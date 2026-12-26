# Re-proof of implications.jsonl. U answers ONLY from the recorded assumptions (KeyError otherwise). Profile list and splits recomputed.
import sys,os,json,time
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0,os.getcwd()); import climb,prof,penc
class Strict:
    def __init__(s,a): s.d={(x,y):v for x,y,v in a}
    def __call__(s,m,n): return 0 if min(m,n)<=0 else s.d[min(m,n),max(m,n)]
tup=lambda p: tuple(tuple(t) for t in p)
def setup(r):
    U=Strict(r['assumes']); m,n,K=r['m'],r['n'],r['ub']+1; a,b=K-U(m-1,n),K-U(m,n-1); assert a>=1 and b>=1
    z=(n,m,K,b,a) if r['side']=='c' else (m,n,K,a,b); assert (z[3],z[4])==(r['amin'],r['bmin']); return U,z
def one(a):
    r,q=a; U,z=setup(r); rows=q.get('rows'); rows=None if rows is None else tuple(rows)
    c=climb.certify(*penc.build(*z,tup(q['profile']),U,r['mode'],rows),1500)
    return c.get('verdict')=='s VERIFIED UNSAT', c['cnf_sha']==q['cnf_sha'], c.get('proof_sha')==q['proof_sha']
if __name__=='__main__':
    R=[json.loads(l) for l in open('implications.jsonl')]; ex=ProcessPoolExecutor(2); T=0; V=H=P=0; t0=time.time(); badcov=[]
    for r in R:
        U,z=setup(r); assert all(x+y<r['m']+r['n'] for x,y,v in r['assumes'])
        w,L=prof.profiles(*z,U,r['mode']); L=set(map(tup,L)); full={tup(q['profile']) for q in r['profiles'] if 'rows' not in q}; sp={}
        for q in r['profiles']:
            if 'rows' in q: sp.setdefault(tup(q['profile']),set()).add(tuple(q['rows']))
        ok=L<=full|set(sp) and all(set(map(tuple,prof.row_splits(*z,U,r['mode'],p)))<=s for p,s in sp.items() if p in L and p not in full)
        if not ok: badcov.append((r['m'],r['n'],r['ub']))
        o=list(ex.map(one,[(r,q) for q in r['profiles']])); T+=len(o); V+=sum(x[0] for x in o); H+=sum(x[1] for x in o); P+=sum(x[2] for x in o)
        print(r['m'],r['n'],r['ub'],'profiles',len(L),'proofs',len(o),'cover',ok,'verified',sum(x[0] for x in o),'cnf hash',sum(x[1] for x in o),'proof hash',sum(x[2] for x in o),round(time.time()-t0),flush=True)
    print('DONE lines',len(R),'proofs',T,'verified',V,'cnf hashes equal',H,'proof hashes equal',P,'bad covers',badcov)
