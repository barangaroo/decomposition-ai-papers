"""Level 4: refine a single-point leaf.  Row classes a = row types (vector over column sizes), column classes b = column types.
Refined row type tau = ones of the row in each column class; refined column type ups = ones of the column in each row class.
Linear system in counts X[a,tau], Y[b,ups] (+ flows), enumerated by the same branching tree; every solution gives a SAT instance with finer types."""
import sys,json,time,itertools
import certify as Z; from certify import farkas,Stuck,C2
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool,CNF
import sattype as Q
def parse(sat):
    X=[];Y=[]
    for k,v in sat.items(): (X if k[0]=='x' else Y).append((tuple(json.loads(k[1:])),v))
    return X,Y
def subt(req,sizes,caps,ok):
    """all tau over classes with sum over classes of size-index q equal req[q], tau_b<=caps_b, zero where not ok"""
    parts=[]
    for q,need in enumerate(req):
        B=[b for b in range(len(caps)) if sizes[b]==q]
        parts.append((B,[c for c in itertools.product(*[range(min(need,caps[b])+1 if ok[b] else 1) for b in B]) if sum(c)==need]))
    for combo in itertools.product(*[p[1] for p in parts]):
        t=[0]*len(caps)
        for (B,_),c in zip(parts,combo):
            for b,x in zip(B,c): t[b]=x
        yield tuple(t)
def system(P,L,ks,rs,X,Y,U,flows=True):
    A=range(len(X)); B=range(len(Y)); Na=[v for t,v in X]; Mb=[v for u,v in Y]
    sa=[rs.index(sum(t)) for t,v in X]; sb=[ks.index(sum(u)) for u,v in Y]
    TX=[(a,t) for a in A for t in subt(X[a][0],sb,Mb,[Y[b][0][sa[a]]>0 and X[a][0][sb[b]]>0 for b in B])]
    TY=[(b,u) for b in B for u in subt(Y[b][0],sa,Na,[Y[b][0][sa[a]]>0 and X[a][0][sb[b]]>0 for a in A])]
    # a row meets every other row at most once: per row class a', sum over its columns is bounded only through flows
    v={('x',t):i for i,t in enumerate(TX)}; v.update({('y',u):len(TX)+i for i,u in enumerate(TY)}); F=[]
    if flows and len(TX)*len(TY)<6000:
        for t in TX:
            for u in TY:
                if t[1][u[0]] and u[1][t[0]]: v['f',t,u]=len(v); F.append((t,u))
    eq=[({v['x',t]:1 for t in TX if t[0]==a},Na[a]) for a in A]+[({v['y',u]:1 for u in TY if u[0]==b},Mb[b]) for b in B]; le=[]
    for a in A:
        for b in B:
            q={v['x',t]:t[1][b] for t in TX if t[0]==a and t[1][b]}; q.update({v['y',u]:-u[1][a] for u in TY if u[0]==b and u[1][a]})
            if q: eq.append((q,0)); le.append(({k:c for k,c in q.items() if c>0},U(Na[a],Mb[b])))
    for T,nn,z in ((TX,Mb,'x'),(TY,Na,'y')):
        for i in range(len(nn)):
            le.append(({v[z,t]:C2(t[1][i]) for t in T if t[1][i]>1},C2(nn[i])))
            for j in range(i): le.append(({v[z,t]:t[1][i]*t[1][j] for t in T if t[1][i]*t[1][j]},nn[i]*nn[j]))
    if F:
        ft={t:[] for t in TX}; fu={u:[] for u in TY}
        for t,u in F: ft[t].append(u); fu[u].append(t)
        for t in TX:
            for b in B:
                if t[1][b]: q={v['f',t,u]:1 for u in ft[t] if u[0]==b}; q[v['x',t]]=-t[1][b]; eq.append((q,0))
            for a in A: q={v['f',t,u]:u[1][a]-(a==t[0]) for u in ft[t] if u[1][a]-(a==t[0])}; q[v['x',t]]=-(Na[a]-(a==t[0])); le.append((q,0))
        for u in TY:
            for a in A:
                if u[1][a]: q={v['f',t,u]:1 for t in fu[u] if t[0]==a}; q[v['y',u]]=-u[1][a]; eq.append((q,0))
            for b in B: q={v['f',t,u]:t[1][b]-(b==u[0]) for t in fu[u] if t[1][b]-(b==u[0])}; q[v['y',u]]=-(Mb[b]-(b==u[0])); le.append((q,0))
    names=list(v); hi=[Na[k[1][0]] if k[0]=='x' else Mb[k[1][0]] if k[0]=='y' else P*L for k in names]
    return names,eq,le,hi
def tree(names,eq,le,hi,limit=3000,tmax=60):
    N=len(names); XY=[i for i in range(N) if names[i][0]!='f']; out=[]; cnt=[0]; t0=time.time()
    def rec(lo,hi):
        cnt[0]+=1
        if cnt[0]>limit*3 or len(out)>limit or time.time()-t0>tmax: raise Stuck('refine')
        w,z=farkas(N,eq,le,lo,hi)
        if w is not None: return {'w':w}
        f,i=max((abs(z[i]-round(z[i])),i) for i in XY)
        if f<1e-5:
            fr=[i for i in XY if lo[i]<hi[i]]
            if not fr: s={names[i]:lo[i] for i in XY if lo[i]}; out.append(s); return {'sat':[[k[0],k[1][0],list(k[1][1]),n] for k,n in s.items()]}
            i=max(fr,key=lambda i:(round(z[i]),hi[i]-lo[i])); q=round(z[i]); a=q if q<hi[i] and q==lo[i] else q-1
        else: a=int(z[i]//1)
        h2=list(hi); h2[i]=a; l2=list(lo); l2[i]=a+1
        return {'v':i,'a':a,'lo':rec(lo,h2),'hi':rec(l2,hi)}
    return rec([0]*N,hi),out
def encode(P,L,X,Y,sol,order='few'):
    key=(lambda x:(x[2],x[0],x[1])) if order=='few' else (lambda x:(-sum(x[1]),x[0],x[2],x[1]))
    R=sorted([(k[1][0],k[1][1],n) for k,n in sol.items() if k[0]=='x'],key=key); C=sorted([(k[1][0],k[1][1],n) for k,n in sol.items() if k[0]=='y'],key=key)
    rows=[(a,t) for a,t,n in R for _ in range(n)]; cols=[(b,u) for b,u,n in C for _ in range(n)]; assert len(rows)==P and len(cols)==L
    pool=IDPool(); a=[[pool.id(('a',i,j)) for j in range(L)] for i in range(P)]; cl=[]
    def exact(l,k):
        if k==0: cl.extend([-x] for x in l)
        elif k==len(l): cl.extend([x] for x in l)
        else: cl.extend(CardEnc.equals(l,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in range(P):
        for b in range(len(Y)): exact([a[i][j] for j in range(L) if cols[j][0]==b],rows[i][1][b])
    for j in range(L):
        for x in range(len(X)): exact([a[i][j] for i in range(P) if rows[i][0]==x],cols[j][1][x])
    slack=P*(P-1)//2-sum(sum(u)*(sum(u)-1)//2 for b,u in cols); nz=lambda i,j:rows[i][1][cols[j][0]] and cols[j][1][rows[i][0]]
    for i in range(P):
        for h in range(i):
            bo=[]
            for j in range(L):
                if nz(i,j) and nz(h,j): b=pool.id(('b',h,i,j)); bo.append(b); cl+=[[-a[h][j],-a[i][j],b],[-b,a[h][j]],[-b,a[i][j]]]
            if bo: cl+=CardEnc.atmost(bo,1,vpool=pool,encoding=EncType.seqcounter).clauses if len(bo)>4 else [[-x,-y] for z,x in enumerate(bo) for y in bo[:z]]
            if slack==0: cl.append(bo)
    def lexge(u,v,tag):
        prev=None
        for k in range(len(u)):
            p=[-prev] if prev else []; cl.append(p+[u[k],-v[k]])
            if k<len(u)-1: e=pool.id((tag,k)); cl.append(p+[-u[k],-v[k],e]); cl.append(p+[u[k],v[k],e]); prev=e
    for i in range(P-1):
        if rows[i]==rows[i+1]: lexge(a[i],a[i+1],('lr',i))
    for j in range(L-1):
        if cols[j]==cols[j+1]: lexge([a[i][j] for i in range(P)],[a[i][j+1] for i in range(P)],('lc',j))
    return CNF(from_clauses=cl),a
def solve(P,L,X,Y,sol,tl):
    for T in (2,tl/4,tl):
        for o in ('few','deg'):
            f,a=encode(P,L,X,Y,sol,o); rc,M=Q.cad(f,max(2,T))
            if rc==20: return 'UNSAT',o
            if rc==10:
                R=[sum(1<<j for j in range(L) if a[i][j] in M) for i in range(P)]; assert all((R[i]&R[h]).bit_count()<=1 for i in range(P) for h in range(i)); return 'SAT',R
    return 'TO',None
