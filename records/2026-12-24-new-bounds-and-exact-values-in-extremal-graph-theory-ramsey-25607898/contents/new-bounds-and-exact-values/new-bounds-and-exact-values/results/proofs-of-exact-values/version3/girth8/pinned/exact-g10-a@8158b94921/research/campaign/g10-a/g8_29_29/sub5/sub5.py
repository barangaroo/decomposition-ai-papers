#!/usr/bin/env python3
"""sub5.py AUDIT DIR m n e PAIR list | run V JOBS LIMIT [SUBS] | check V | checkall : a degree pair with exactly ONE row r of degree 5, split by the type of r and the types of its five neighbours.  Proof in SUB5.md.
Starts from the first K0 steps of live_m_n_e_PAIR.json (livegen.py; K0 = env K0, default all).  V = index of the type of r among the degree-5 row types live in that state.
Files: sub5_t_PAIR_V.json (parent steps and, per sub-case, LP steps and the hash of the final CNF), sub5_t_PAIR_V.csv (verified CNFs)."""
import sys,os
if not __debug__: sys.exit('run without -O')
P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
assert R.count(5)==1 and max(R)==5
base=json.load(open(FJ))['steps']; k0=int(os.environ.get('K0',len(base))); BASE=base[:k0]
for q in BASE: L.discard((q[0],q[1]))
L0=frozenset(L); ROOTS=sorted(v for v in L0 if v[0]=='row' and size[v]==5); h_=[int(x) for x in h]
minus=lambda g,v:[a-dict(col[me[v]]).get(i,0) for i,a in enumerate(g)]
def cert3(M,g):
    y=far(row,A,g,[me[u] for u in sorted(M)]); return None if y is None else [[list(k),int(x)] for k,x in zip(ks,y) if x]
def exact3(M,g,y0):
    """integers only: y >= 0 on the inequality rows, y.A_u >= 0 for all u in M, y.g < 0"""
    y={tp(k):x for k,x in y0}; assert len(y)==len(y0) and set(y)<=set(ks) and all(type(x) is int for x in y.values()) and not any(x<0 and k[0] in('two','three') for k,x in y.items())
    z=[y.get(k,0) for k in ks]; return all(sum(z[i]*x for i,x in col[me[u]])>=0 for u in M) and sum(a*b for a,b in zip(z,g))<0
def prune(M,g):
    """LP steps: [None,y] = impossible, [u,y] = no other vertex has type u"""
    M=set(M); st=[]
    while True:
        y=cert3(M,g)
        if y: assert exact3(M,g,y); st.append([None,y]); return M,st,True
        n0=len(M)
        for u in sorted(M,key=lambda u:(-w(u),u)):
            y=cert3(M,minus(g,u))
            if y: assert exact3(M,minus(g,u),y); st.append([list(u),y]); M.discard(u)
        if len(M)==n0: return M,st,False
def replay(M,g,st):
    M=set(M); end=False
    for u,y in st:
        assert not end
        if u is None: assert exact3(M,g,y); end=True
        else: u=tuple(u); assert u in M and exact3(M,minus(g,u),y); M.discard(u)
    return M,end
has5=lambda u:u[0]=='col' and any(k==5 for k,_ in pt(u[1]))
def parent(v): return {u for u in L0 if not(u[0]=='row' and size[u]==5)},minus(h_,v)
def groups(v):
    """positions of the root's columns with equal elements"""
    T=pt(v[1]); return [[j for j in range(5) if T[j]==q] for q in sorted(set(T))]
def subs(v,M0):
    """all choices of a multiset of column types from M0 for every group"""
    return list(itertools.product(*[list(itertools.combinations_with_replacement(sorted(near(v,M0,g[0])),len(g))) for g in groups(v)]))
def start(v,g,M0,c):
    for q in c:
        for f in q: g=minus(g,('col',fm(f)))
    return {u for u in M0 if not has5(u)},g
def cnfS(v,M,c):
    global W0
    Kt=set(M)|{v}|{('col',fm(f)) for q in c for f in q}; T=pt(v[1]); W0=topw(Kt,'row'); F,X,deg=cnf2w(R,C,0,5,T,e); assert F.cl and () not in F.cl; dc=sorted(set(C))
    def eq(j,k):
        a,b=F.cols[j].ge(k),F.cols[j].ge(k+1)
        if a is False or b is True: return False
        if b is False: return a
        z=F.new(); F.add(-z,-b); F.add(z,b) if a is True else (F.add(-z,a),F.add(z,-a,b)); return z
    sel=live(F,X,list(deg),[{k:eq(j,k) for k in dc} for j in range(len(X[0]))],[pt(f) for a,f in sorted(Kt) if a=='row'],[pt(f) for a,f in sorted(Kt) if a=='col'])
    for G,q in zip(groups(v),c):
        for f,z in sorted(Counter(q).items()):
            for J in itertools.combinations(G,len(G)-z+1): F.add(*[sel[j][f] for j in J])          # at least z columns of the group have type f
    return F,X
nm=lambda c:' | '.join(fm(f) for q in c for f in q)
fj=lambda i:f'{CWD}/sub5_{t}_{PK}_{i}.json'; fc=lambda i:f'{CWD}/sub5_{t}_{PK}_{i}.csv'
def led(i): return {(int(r[0]),r[1]):r for r in (l.strip().split(';') for l in (open(fc(i)) if os.path.exists(fc(i)) else [])) if r[4]=='s VERIFIED UNSAT'}
def check(i):
    J=json.load(open(fj(i))); v=ROOTS[i]; assert [J['R'],J['C'],J['root'],J['k0']]==[R,C,v[1],k0]; M,g=parent(v); M0,end=replay(M,g,J['parent'])
    if end: return True,Counter({'parent impossible by LP':1})
    cs=subs(v,M0); ld=led(i); st=Counter(); assert len(J['subs'])==len(cs)
    for a,c in enumerate(cs):
        s=J['subs'][a]
        if s is None: st['open']+=1; continue
        M,g2=start(v,g,M0,c); assert s['types']==nm(c); M,end=replay(M,g2,s['steps'])
        if end: st['LP']+=1; continue
        if not s.get('sha'): st['open']+=1; continue
        assert ld[a,s['sha']] and hashlib.sha256(cnfS(v,M,c)[0].text().encode()).hexdigest()==s['sha']; st['CNF']+=1
    return st['open']==0,st
if __name__=='__main__':
    say=lambda *a: print(time.strftime('%H:%M:%S'),*a,flush=True)
    if AR[0]=='list':
        for i,v in enumerate(ROOTS): print(i,v[1],'w',w(v))
        sys.exit()
    if AR[0] in('check','checkall'):
        ok=[]
        for i in (range(len(ROOTS)) if AR[0]=='checkall' else [int(AR[1])]): r=check(i) if os.path.exists(fj(i)) else (False,'no file'); ok.append(r[0]); print(t,'pair',PK,'root type',i,ROOTS[i][1],'PASS' if r[0] else 'OPEN',dict(r[1]) if r[1]!='no file' else r[1],flush=True)
        print('ALL ROOT TYPES','PASS' if AR[0]=='checkall' and all(ok) else 'not all'); sys.exit()
    i,JB,LIM=int(AR[1]),int(AR[2]),int(AR[3]); v=ROOTS[i]; M,g=parent(v)
    if os.path.exists(fj(i)): J=json.load(open(fj(i))); assert J['root']==v[1] and J['k0']==k0; M0,end=replay(M,g,J['parent'])
    else: M0,st,end=prune(M,g); J=dict(R=R,C=C,root=v[1],k0=k0,parent=st,subs=[] if end else [None]*len(subs(v,M0)))
    lk=threading.RLock()
    def save(): json.dump(J,open(fj(i)+'.tmp','w')); os.replace(fj(i)+'.tmp',fj(i))
    save(); cs=[] if end else subs(v,M0); say('root',v[1],'parent live',len(M0),'sub-cases',len(cs),'closed by LP alone' if end else ''); want=set(map(int,AR[4].split(','))) if AR[4:] else set(range(len(cs)))
    def one(a):
        c=cs[a]
        with lk:
            s=J['subs'][a]
            if s is None:
                M,g2=start(v,g,M0,c); M,st,e2=prune(M,g2); s=J['subs'][a]=dict(types=nm(c),steps=st,end=e2); save()
                if e2: return
            if s.get('end') or s.get('sha'): return
            M,_=replay(*start(v,g,M0,c),s['steps']); F,X=cnfS(v,M,c)
        say('start',a,nm(c),'live',len(M),'clauses',len(F.cl)); r=drive.solve(F,LIM)
        with lk:
            say('sub',a,r['status'],r.get('verdict',''),r['solve_s'],'s')
            if r['status']=='SAT': say('SAT!',acheck.check_matrix([[int(x in r['model']) for x in q] for q in X],'g8'))
            if r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT': open(fc(i),'a').write(';'.join(map(str,[a,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n'); s['sha']=r['cnf_sha']; save()
    def led(i): return {(int(r[0]),r[1]):r for r in (l.strip().split(';') for l in (open(fc(i)) if os.path.exists(fc(i)) else [])) if r[4]=='s VERIFIED UNSAT'}
    with ThreadPoolExecutor(JB) as p: list(p.map(one,[a for a in range(len(cs)) if a in want]))
    op=[a for a in range(len(cs)) if not(J['subs'][a] and (J['subs'][a].get('end') or J['subs'][a].get('sha')))]; say('END','CLOSED' if not op else 'OPEN %s'%op)
