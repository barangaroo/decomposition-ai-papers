#!/usr/bin/env python3
"""Exact checker for the z(m,n;2,2) upper-bound ledger (standard library, integers only; see README.md for the proof).
Reads certs/<m>_<n>.json.gz for every 2<=m<=n<=N, rebuilds every bound by induction on m+n, and prints the ledger.
SAT leaves are only accepted if listed in satproofs.csv (written by satproofs.py after cake_lpr verified the proof); they are
listed in the output.   usage: check.py N [--list]"""
import sys,json,gzip,os,itertools,ast
HERE=os.path.dirname(os.path.abspath(__file__))
def need(c,msg):
    if not c: raise SystemExit('FAIL: '+msg)
def c2(x): return x*(x-1)//2
UB={}
def U(a,b):
    """certified upper bound for an a x b matrix (0 if a side is empty)"""
    if a<=0 or b<=0: return 0
    if a>b: a,b=b,a
    if a==1: return b
    return UB[a,b]
def convex(P,L):
    """largest sum of L integers d_j in 0..P with sum c2(d_j)<=c2(P): greedy, marginal costs 0,1,2,.. are increasing"""
    budget=c2(P); tot=0
    for k in range(1,P+1):              # raising a column from k-1 to k costs k-1 pairs
        can=L if k==1 else min(L,budget//(k-1))
        tot+=can; budget-=can*(k-1)
        if can<L: break
    return tot
def sequences(P,L,e):
    pre=[U(P,j) for j in range(L+1)]; out=[]
    def go(j,last,s,budget,cur):
        if j==L:
            if s==0: out.append(tuple(cur))
            return
        r=L-j-1
        for d in range(min(last,s),-1,-1):
            if d*(r+1)<s: break                                   # later columns are at most d
            if e-s+d>pre[j+1]: continue                           # the j+1 largest columns form a P x (j+1) matrix
            b=budget-c2(d)
            if b<0: continue
            if r:                                                 # cheapest completion is the balanced one
                q,m=divmod(s-d,r)
                if (r-m)*c2(q)+m*c2(q+1)>b: continue
            cur.append(d); go(j+1,d,s-d,b,cur); cur.pop()
    go(0,P,e,c2(P),[]); return out
def classes(s):
    k=sorted(set(s),reverse=True); return k,[s.count(x) for x in k]
def types(P,L,e,ks,ns):
    """vectors t (t_i ones of the row in columns of size ks[i]) passing: t_i<=n_i; reach; and deletion of the row with j of its columns"""
    out=[]
    for t in itertools.product(*[range(min(n,(P-1)//(k-1) if k>1 else n)+1) for k,n in zip(ks,ns)]):
        if sum(x*(k-1) for x,k in zip(t,ks))>P-1: continue
        gone=sum(t); good=gone>=e-U(P-1,L); j=0
        for k,x in sorted(zip(ks,t)):                             # smallest columns first: weakest valid test for each j
            for _ in range(x):
                j+=1; gone+=k-1
                if gone<e-U(P-1,L-j): good=False
        if good: out.append(t)
    return out
def leaf(w,rows,neq,lo,hi,msg):
    """rows: list of (dict var->coef, rhs), the first neq are equalities, the rest <=.  w: [[row,multiplier]].
    Every solution satisfies sum w*(A z) <= sum w*b ; refuted iff the minimum of the left side over the box exceeds the right side."""
    c={}; b=0
    for i,x in w:
        need(type(i) is int and type(x) is int and 0<=i<len(rows) and (i<neq or x>=0),'multiplier '+msg)
        b+=x*rows[i][1]
        for v,a in rows[i][0].items(): c[v]=c.get(v,0)+x*a
    need(sum(x*(lo[v] if x>0 else hi[v]) for v,x in c.items())>b,'certificate '+msg)
def level1(P,L,e,s,w,msg):
    ks,ns=classes(s); T=types(P,L,e,ks,ns); K=range(len(ks)); I=range(len(T))
    eq=[({i:1 for i in I},P)]+[({i:T[i][k] for i in I},ks[k]*ns[k]) for k in K]
    le=[({i:c2(T[i][k]) for i in I},c2(ns[k])) for k in K]+[({i:T[i][a]*T[i][b] for i in I},ns[a]*ns[b]) for b in K for a in range(b)]
    leaf(w,eq+le,len(eq),[0]*len(T),[P]*len(T),msg)
def joint(P,L,e,c,r,flows):
    ks,ns=classes(c); rs,Ns=classes(r); K=range(len(ks)); R=range(len(rs))
    X=[('x',t) for t in types(P,L,e,ks,ns) if sum(t) in rs]; Y=[('y',u) for u in types(L,P,e,rs,Ns) if sum(u) in ks]
    kc={u:ks.index(sum(u[1])) for u in Y}; rc={t:rs.index(sum(t[1])) for t in X}
    F=[(t,u) for t in X for u in Y if t[1][kc[u]] and u[1][rc[t]]] if flows else []
    eq=[({t:1 for t in X if rc[t]==j},Ns[j]) for j in R]+[({u:1 for u in Y if kc[u]==i},ns[i]) for i in K]
    eq+=[({t:t[1][i] for t in X},ks[i]*ns[i]) for i in K]+[({u:u[1][j] for u in Y},rs[j]*Ns[j]) for j in R]
    for i in K:
        for j in R:
            q={t:t[1][i] for t in X if rc[t]==j}; q.update({u:-u[1][j] for u in Y if kc[u]==i}); eq.append((q,0))
    le=[]
    for V,nn in ((X,ns),(Y,Ns)):
        for i in range(len(nn)):
            le.append(({v:c2(v[1][i]) for v in V},c2(nn[i])))
            for j in range(i): le.append(({v:v[1][i]*v[1][j] for v in V},nn[i]*nn[j]))
    for ma in range(1,1<<len(ks)):
        A=[i for i in K if ma>>i&1]
        for mb in range(1,1<<len(rs)):
            B=[j for j in R if mb>>j&1]; b=U(sum(Ns[j] for j in B),sum(ns[i] for i in A))
            if b<min(sum(ks[i]*ns[i] for i in A),sum(rs[j]*Ns[j] for j in B)): le.append(({t:sum(t[1][i] for i in A) for t in X if rc[t] in B},b))
    if flows:
        Ft={t:[] for t in X}; Fu={u:[] for u in Y}
        for f in F: Ft[f[0]].append(f); Fu[f[1]].append(f)
        for t in X:
            for i in K:
                if t[1][i]: q={f:1 for f in Ft[t] if kc[f[1]]==i}; q[t]=-t[1][i]; eq.append((q,0))
            for j in R: q={f:f[1][1][j]-(j==rc[t]) for f in Ft[t]}; q[t]=-(Ns[j]-(j==rc[t])); le.append((q,0))
        for u in Y:
            for j in R:
                if u[1][j]: q={f:1 for f in Fu[u] if rc[f[0]]==j}; q[u]=-u[1][j]; eq.append((q,0))
            for i in K: q={f:f[0][1][i]-(i==kc[u]) for f in Fu[u]}; q[u]=-(ns[i]-(i==kc[u])); le.append((q,0))
    V=X+Y+F; lo={v:0 for v in V}; hi={**{t:P for t in X},**{u:L for u in Y},**{f:e for f in F}}
    return X+Y,eq+le,len(eq),lo,hi
SAT=[]; NOCERT=[]
def tree(node,sysm,lo,hi,ctx,msg):
    XY,rows,neq=sysm
    if 'w' in node: return leaf(node['w'],rows,neq,lo,hi,msg)
    if 'sat' in node:
        need(all(lo[v]==hi[v] for v in XY),'sat leaf not a single point '+msg)
        SAT.append(ctx+([(v[1],lo[v]) for v in XY if v[0]=='x' and lo[v]],[(v[1],lo[v]) for v in XY if v[0]=='y' and lo[v]])); return
    v=(node['v'][0],tuple(node['v'][1])); a=node['a']; need(v in lo and v[0] in 'xy' and type(a) is int,'branch '+msg)
    tree(node['lo'],sysm,lo,{**hi,v:min(hi[v],a)},ctx,msg); tree(node['hi'],sysm,{**lo,v:max(lo[v],a+1)},hi,ctx,msg)
def cell(m,n):
    fn=f'{HERE}/certs/{m}_{n}.json.gz'; d=None                      # without a certificate file the start value is used
    if os.path.exists(fn): d=json.load(gzip.open(fn,'rt')); need((d['m'],d['n'])==(m,n),'file')
    u=min(convex(m,n),convex(n,m))
    if m>2: u=min(u,U(m-1,n)*m//(m-1))         # average row deletion: (m-1) z(m,n) <= m z(m-1,n)
    if n>m: u=min(u,U(m,n-1)*n//(n-1))
    st=[0,0,0,0]
    if d is None: UB[m,n]=u; NOCERT.append((m,n)); return st
    for ref in d['ref']:
        need(ref['e']==u,f'order {m},{n}'); UB[m,n]=u; rest={}; full=False; msg=f'({m},{n}) e={u}'
        for tag,P,L in (('C',m,n),('R',n,m)):
            if tag not in ref: continue
            S=sequences(P,L,u); need(len(set(S))==len(S),'dup'); rest[tag]=[]; used=0
            for s in S:
                k=','.join(map(str,s)); st[0]+=1
                if k in ref[tag]: level1(P,L,u,s,ref[tag][k],msg+' '+k); used+=1; st[1]+=1
                else: rest[tag].append(s)
            if not rest[tag]: full=True
        if not full:
            need(set(rest)=={'C','R'},'both sides needed '+msg); got={}
            for p in ref['pairs']: got[tuple(p['c']),tuple(p['r'])]=p
            for c in rest['C']:
                for r in rest['R']:
                    need((c,r) in got,'missing pair '+msg); p=got[c,r]; st[2]+=1; XY,rows,neq,lo,hi=joint(m,n,u,c,r,p['flows'])
                    k=len(SAT); tree(p['tree'],(XY,rows,neq),lo,hi,(m,n,c,r),msg); st[3]+=len(SAT)-k
        u-=1
    need(u==d['ub'],f'final {m},{n}'); UB[m,n]=u; return st
if __name__=='__main__':
    N=int(sys.argv[1]); tot=[0]*4
    for n in range(2,N+1):
        for m in range(2,n+1): tot=[a+b for a,b in zip(tot,cell(m,n))]
    if NOCERT: print('no certificate file, start value used:',NOCERT)
    print(f'N={N}: {len(UB)} upper bounds rebuilt; {tot[0]} degree sequences, {tot[1]} refuted by level-1 certificates, {tot[2]} sequence pairs, {tot[3]} SAT leaves')
    if SAT:
        import sattype,hashlib,csv
        ok={r['cnf_sha']:r for r in csv.DictReader(open(HERE+'/satproofs.csv')) if r['verdict']=='s VERIFIED UNSAT'}
        for m,n,c,r,X,Y in SAT:
            hs=[sattype.sha(m,n,classes(c)[0],classes(r)[0],dict([(('x',t),k) for t,k in X]+[(('y',t),k) for t,k in Y]),o) for o in ('few','deg')]
            need(any(h in ok for h in hs),f'no verified proof for ({m},{n}) {c} {r}')
        print('all',len(SAT),'SAT leaves have a cake_lpr-verified proof')
    json.dump({f'{a},{b}':v for (a,b),v in sorted(UB.items())},open(HERE+f'/ledger_{N}.json','w'))
    print('PASS')
