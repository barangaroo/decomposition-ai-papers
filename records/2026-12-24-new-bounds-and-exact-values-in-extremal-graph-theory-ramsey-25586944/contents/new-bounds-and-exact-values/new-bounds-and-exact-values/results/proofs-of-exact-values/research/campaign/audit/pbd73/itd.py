#!/usr/bin/env python3
"""itd.py SEED SECONDS [LIMIT] : search for TD(4,17) - 2 TD(4,2) with a prescribed group.  Points (i,x), i = 0..3 (group), x = 0..16; hole 1 = x in {0,1}, hole 2 = x in {2,3} in every group.
A block (a,b,c,d) takes one point of each group.  Every pair of points from different groups lies on exactly one block, except pairs inside a hole, which lie on none.
Random permutation groups that keep the groups as a partition and the holes; one variable per orbit of blocks, exact cover of the pair orbits by CaDiCaL.  A solution is expanded and checked pair by pair."""
import sys,random,itertools,subprocess,os,time,json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
N=17; BIN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../f42-work/bin/cadical'); W=os.environ.get('AUDIT_TMP','/tmp')
G=np.indices((N,)*4).reshape(4,-1); H=np.array([0,0,1,1]+[-1]*13)
bad=np.zeros(G.shape[1],bool)
for i,j in itertools.combinations(range(4),2): bad|=(H[G[i]]>=0)&(H[G[i]]==H[G[j]])
PI=[(i,j) for i,j in itertools.combinations(range(4),2)]; pid={}
def pairindex(i,x,j,y):          # arrays; i<j fixed scalars
    return PI.index((i,j))*N*N+x*N+y
def act_blocks(p):               # p: list of (target group, perm array)
    out=[None]*4
    for i,(t,f) in enumerate(p): out[t]=f[G[i]]
    return ((out[0]*N+out[1])*N+out[2])*N+out[3]
def act_pairs(p):
    r=np.zeros(6*N*N,int); X,Y=np.indices((N,N)).reshape(2,-1)
    for k,(i,j) in enumerate(PI):
        (a,f),(b,g)=p[i],p[j]; u,v=f[X],g[Y]
        r[k*N*N+X*N+Y]=pairindex(a,u,b,v) if a<b else pairindex(b,v,a,u)
    return r
def orbits(n,maps):
    I=np.concatenate([np.arange(n)]*len(maps)); J=np.concatenate(maps); return connected_components(coo_matrix((np.ones(len(I)),(I,J)),shape=(n,n)),directed=False)
def comp(p,q): return [(q[t][0],q[t][1][f]) for t,f in p]            # first p, then q
def order(p):
    e=p; k=1
    while not all(t==i and (f==np.arange(N)).all() for i,(t,f) in enumerate(e)):
        e=comp(e,p); k+=1
        if k>200: return k
    return k
def cyc(L):                      # permutation of X from cycles
    f=np.arange(N)
    for c in L:
        for a,b in zip(c,c[1:]+c[:1]): f[a]=b
    return f
def attempt(gens,lim,tag):
    nb,lb=orbits(N**4,[act_blocks(p) for p in gens]); np_,lp=orbits(6*N*N,[act_pairs(p) for p in gens]); sp=np.bincount(lp,minlength=np_); hole=np.zeros(6*N*N,bool); X,Y=np.indices((N,N)).reshape(2,-1)
    for k in range(6): hole[k*N*N+X*N+Y]=(H[X]>=0)&(H[X]==H[Y])
    ob=np.zeros(nb,bool); np.logical_or.at(ob,lb,bad)
    B=np.concatenate([lb]*6); Q=np.concatenate([lp[k*N*N+G[i]*N+G[j]] for k,(i,j) in enumerate(PI)]); M=coo_matrix((np.ones(len(B),int),(B,Q)),shape=(nb,np_)).tocsr(); M.sum_duplicates(); C=M.tocoo(); np.logical_or.at(ob,C.row,C.data!=sp[C.col])
    keep=np.nonzero(~ob)[0]; hp=np.zeros(np_,bool); hp[lp[hole]]=True
    if hole.sum()!=sp[hp].sum(): return 'holes not kept'
    A=M[keep].tocsc(); need=[q for q in range(np_) if not hp[q]]; cl=[]; nv=len(keep)
    for q in need:
        L=[int(v)+1 for v in A.indices[A.indptr[q]:A.indptr[q+1]]]
        if not L: return 'infeasible'
        cl.append(L)
        if len(L)<=5: cl+=[[-a,-b] for a,b in itertools.combinations(L,2)]
        else:                      # ladder at-most-one
            s=None
            for a in L:
                nv+=1
                if s: cl+=[[-s,nv],[-s,-a]]
                cl.append([-a,nv]); s=nv
    f=f'{W}/itd_{os.getpid()}.cnf'; open(f,'w').write('p cnf %d %d\n'%(nv,len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl)); r=subprocess.run([BIN,'-q','-t',str(lim),f],capture_output=True,text=True); os.remove(f)
    info='vars %d pairs %d'%(len(keep),len(need))
    if r.returncode==20: return 'UNSAT '+info
    if r.returncode!=10: return 'timeout '+info
    mod={int(x) for l in r.stdout.split('\n') if l.startswith('v') for x in l[1:].split()}; ch={keep[i] for i in range(len(keep)) if i+1 in mod}; bl=[tuple(int(G[i][b]) for i in range(4)) for b in np.nonzero(np.isin(lb,list(ch)))[0]]
    assert verify(bl); json.dump(bl,open(f'itd17_{tag}.json','w')); return 'FOUND '+info
def verify(bl):
    seen=set()
    for b in bl:
        for i,j in PI:
            q=(i,b[i],j,b[j])
            if q in seen: return False
            seen.add(q)
    want={(i,x,j,y) for i,j in PI for x in range(N) for y in range(N) if not(x<2 and y<2 or x in(2,3) and y in(2,3))}; return seen==want and len(bl)==281
def randgens(rnd):
    I=np.arange(N); rest=list(range(5,17)); base=rnd.choice(['Z4','V4','Z2','Z2f3','none'])
    if base=='Z4': P=[cyc([[0,2,1,3]]+[rest[i:i+4] for i in (0,4,8)])]
    elif base=='V4': P=[cyc([[0,1],[2,3]]+[[a,a+1] for a in rest[::2]]),cyc([[0,2],[1,3]]+[c for i in(0,4,8) for c in ([rest[i],rest[i+2]],[rest[i+1],rest[i+3]])])]
    elif base=='Z2': P=[cyc([[0,1],[2,3]]+[[a,a+1] for a in rest[::2]])]
    elif base=='Z2f3': P=[cyc([[0,1],[2,3]]+[[a,a+1] for a in rest[:10:2]])]
    else: P=[]
    gens=[[(i,p) for i in range(4)] for p in P]
    def psi():                    # element of the normaliser made by hand: permutes orbits of 4 as blocks and shifts inside them (commutes with Z4, V4, Z2)
        f=np.arange(N); k=rnd.choice([1,1,2,3]); o=[0,1,2]; 
        if k==2: o=rnd.choice([[1,0,2],[0,2,1]])
        if k==3: o=[1,2,0]
        z4=[0,1,2,3]; sh=[rnd.randrange(4) for _ in range(3)]; add=(lambda a,s:(a+s)%4) if base!='V4' else (lambda a,s:a^s)
        for b in range(3):
            for a in z4: f[5+4*b+a]=5+4*o[b]+add(a,sh[b])
        h=rnd.randrange(4); cy=[0,2,1,3] if base!='V4' else [0,1,2,3]
        for a in range(4): f[cy[a]]=cy[add(a,h)]
        return f
    typ=rnd.choice(['c4','c3','c22','v4','c3v','c2']); 
    if typ=='c4': gens.append([(1,I),(2,I),(3,I),(0,psi())])
    if typ in('c3','c3v'): gens.append([(1,I),(2,I),(0,rnd.choice([I,I,psi()])),(3,psi())])
    if typ in('c22','v4'): gens.append([(1,I),(0,psi()),(3,I),(2,psi())])
    if typ=='v4': gens.append([(2,I),(3,psi()),(0,I),(1,psi())])
    if typ=='c3v': gens.append([(1,psi()),(0,psi()),(3,psi()),(2,psi())])
    if typ=='c2': gens.append([(1,I),(0,psi()),(2,psi()),(3,psi())])
    return base+'+'+typ,gens
if __name__=='__main__':
    seed,T=int(sys.argv[1]),float(sys.argv[2]); lim=int(sys.argv[3]) if len(sys.argv)>3 else 40; rnd=random.Random(seed); t0=time.time(); k=0; seen={}
    while time.time()-t0<T:
        nm,g=randgens(rnd); k+=1; r=attempt(g,lim,f'{seed}_{k}'); key=(nm,r.split()[0] if not r.startswith('holes') else r); seen[key]=seen.get(key,0)+1
        if r.startswith(('FOUND','timeout','UNSAT')): print(seed,k,nm,r,round(time.time()-t0),flush=True)
        if r.startswith('FOUND'): break
    print('seed',seed,'tries',k,{f'{a}:{b}':c for (a,b),c in sorted(seen.items())},flush=True)
