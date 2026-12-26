#!/usr/bin/env python3
"""maxcube.py DIR m n e PAIR SIDE JOBS LIMIT K 'TYPE' ['TYPE' ..] | DIR m n e check PAIR SIDE : a root type that maxsat.py cannot finish, split into 2^K cubes.
A cube fixes, for K chosen columns that are not joined to the root (the first child of each inner row in turn, then the last columns), whether the column has degree >= 4 or <= 3.  Every graph gives each of
these K statements a truth value, so the 2^K cubes cover the CNF of the type whatever the choice of columns.  The rest of the CNF is unchanged (maxsat.cnf2).  Ledger maxcube_m_n_e_PAIR_SIDE.csv: type; K; cube; CNF sha256;
proof sha256; bytes; verdict; seconds.  'check' rebuilds all hashes and lists the types for which all 2^K cubes are verified."""
import os,sys,hashlib
a1=sys.argv; sys.argv=a1[:5]; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'maxsat.py')).read().split("\nif __name__=='__main__':")[0]); a0=a1
pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split())
def chosen(F,T,d,N,K):
    p=d; C=[]
    for k,q in T:
        for x in q:
            if x>1: C.append(p)
            p+=x-1
    C+=[j for j in range(N-1,d-1,-1)]; out=[]
    for j in C:
        g=F.cols[j].ge(4)
        if j not in out and g is not True and g is not False: out.append(j)
        if len(out)==K: break
    assert len(out)==K; return out
def cube(z,SD,f,K,c):
    T=pt(f); F,X,deg=cnf2(z['R'],z['C'],SD,len(T),T,e); L=[F.cols[j].ge(4) for j in chosen(F,T,len(T),len(X[0]),K)]
    for b,l in enumerate(L): F.add(l if c>>b&1 else -l)
    return F,X,deg
def ledger(PK,SD):
    p=f'maxcube_{t}_{PK}_{SD}.csv'; return [l.strip().split(';') for l in open(p)] if os.path.exists(p) else []
def closed(PK,SD,z):
    D={}
    for r in ledger(PK,SD):
        if r[6]=='s VERIFIED UNSAT': D.setdefault((r[0],int(r[1])),{})[int(r[2])]=r[3]
    out=[]
    for (f,K),h in sorted(D.items()):
        if set(h)>=set(range(2**K)) and all(hashlib.sha256(cube(z,SD,f,K,c)[0].text().encode()).hexdigest()==h[c] for c in range(2**K)): out.append((f,K))
    return out
def cover(have,K=0,c=0):
    """cubes of different depth: (K,c) is covered if it is in 'have', or if both halves (K+1,c) and (K+1,c+2^K) are.  Returns the cubes used for (0,0), or None."""
    if (K,c) in have: return [(K,c)]
    if K>=max([k for k,_ in have],default=0): return None
    a=cover(have,K+1,c); b=a and cover(have,K+1,c+2**K); return a+b if a and b else None
def cubesha(z,SD,f,K,c): return hashlib.sha256((cube(z,SD,f,K,c) if K else cnf2(z['R'],z['C'],SD,len(pt(f)),pt(f),e))[0].text().encode()).hexdigest()
def verified(PK,SD):
    D={}
    for r in ledger(PK,SD):
        if r[6]=='s VERIFIED UNSAT': D.setdefault(r[0],{})[int(r[1]),int(r[2])]=r[3]
    return D
def same_literals(z,SD,f,K):                              # the choice for k < K must be the beginning of the choice for K
    T=pt(f); F,X,deg=cnf2(z['R'],z['C'],SD,len(T),T,e); L=chosen(F,T,len(T),len(X[0]),K); return all(chosen(F,T,len(T),len(X[0]),k)==L[:k] for k in range(1,K))
if __name__=='__main__':
    if a0[5]=='check': PK,SD=int(a0[6]),int(a0[7]); print('types closed by cubes:',closed(PK,SD,json.load(open(f'max_{t}_{PK}_{SD}.json')))); sys.exit()
    UK,UC=map(int,os.environ.get('UNDER','0:0').split(':'))               # UNDER=k:c : only the cubes below cube c of the coarser split with k literals (the first k literals are the same)
    PK,SD,J,lim,KK=map(int,a0[5:10]); z=json.load(open(f'max_{t}_{PK}_{SD}.json')); done={(r[0],r[1],r[2]) for r in ledger(PK,SD) if r[6]=='s VERIFIED UNSAT'}; out=f'maxcube_{t}_{PK}_{SD}.csv'; todo=[(f,c) for f in a0[10:] for c in range(2**KK) if c%2**UK==UC and (f,str(KK),str(c)) not in done]; print(len(todo),'cubes',flush=True)
    def go(q):
        f,c=q; F,X,deg=cube(z,SD,f,KK,c); r=drive.solve(F,lim)
        if r['status']=='SAT': G=[[int(v in r['model']) for v in row] for row in X]; print('SAT!',acheck.check_matrix(G,'g8'))
        with drive.CL:
            print(f,'cube',c,'of',2**KK,r['status'],r.get('verdict',''),r['solve_s'],flush=True)
            if r['status']=='UNSAT': open(out,'a').write(';'.join(map(str,[f,KK,c,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
    with ThreadPoolExecutor(J) as ex: list(ex.map(go,todo))
    print('cubes end')
