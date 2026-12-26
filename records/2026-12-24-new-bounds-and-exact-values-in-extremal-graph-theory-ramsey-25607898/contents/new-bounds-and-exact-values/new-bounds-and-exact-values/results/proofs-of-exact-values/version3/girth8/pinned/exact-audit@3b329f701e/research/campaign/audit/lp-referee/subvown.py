#!/usr/bin/env python3
"""subvown.py DIR m n e PAIR FOLDER JOBS LIMIT : own replay of g10-a's proof of a symmetric pair (final7.py, subv.py, SUBV.md), none of their code.
Base: the first k1 steps of live_*.json (steps P in integers, steps R listed).  V: a row type v refuted from the state L after k0 steps, by the type of ONE neighbour whose element occurs once in v (all other choices of groups are refused here):
own list of its types = all column types of L with the right degree that contain r's element and have the right degrees of the other rows; per case own LP steps (r and that neighbour taken out of the right-hand side).  Then the last LP steps; the end: a
degree that occurs has no type left.  Every CNF (steps R and cases) is made with the own second encoding (caseown.cnf_own; the neighbour's type prescribed) and solved again; LIMIT 0: no solving."""
import os,sys,json
AA=sys.argv; D0,m0,n0,e0,PK,FO=AA[1:7]; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['caseown.py',D0,m0,n0,e0,PK,'none1',FO]; SRC=open(HERE+'/caseown.py').read()
exec(SRC[:SRC.index("cls=[(c[:3]")]); fm=lambda f:' '.join('%d:%s'%(k,'.'.join(map(str,q))) for k,q in f)
assert m==n and sorted(R)==sorted(C) and all(U(a,b)==U(b,a) for a in range(m+1) for b in range(n+1))
E_=json.load(open(f'{FO}/pair_{t}_{PK}_final.json')); B=json.load(open(f'{FO}/live_{t}_{PK}.json')); assert [E_['R'],E_['C']]==[B['R'],B['C']]==[R,C]; k0,k1=E_['k0'],E_['k1']; assert 0<=k0<=k1<=len(B['steps'])
def farkas(y,M,rhs):
    Y={tp(k):x for k,x in y}; assert len(Y)==len(y) and all(type(x) is int and k in h and (x>=0 or k[0] not in('two','three')) for k,x in Y.items())
    assert all(sum(Y.get(k,0)*x for k,x in col[u].items())>=0 for u in M) and sum(x*rhs[k] for k,x in Y.items())<0
def minus(g,v): g=dict(g); [g.__setitem__(k,g[k]-x) for k,x in col[v].items()]; return g
def drop(L,v): L.discard(v); L.discard(('col' if v[0]=='row' else 'row',v[1]))
L=set(ALL); H=[frozenset(L)]; todo=[]; cnt=Counter()
for s,f,kind,y in B['steps'][:k1]:
    v=(s,f); assert v in L and kind in('P','R')
    if kind=='P': farkas(y,L,minus(h,v))
    else: assert 0<=y[0]<len(H); todo.append(('base %d'%len(H),v,set(H[y[0]]),{}))
    cnt[kind]+=1; drop(L,v); H.append(frozenset(L))
print(t,'pair',PK,'types',len(ALL),'base steps',dict(cnt),'k0',k0,'left',len(L),flush=True)
for f,gr in E_['V']:
    v=('row',f); L0=H[k0]; assert v in L0; T=pt(f); dif=sorted(set(T)); z=dif[int(gr)]; assert T.count(z)==1; j=T.index(z); me=(len(T),tuple(sorted(x[0] for i,x in enumerate(T) if i!=j)))
    J=json.load(open('%s/subv_%s_%s_%s.json'%(FO,t,PK,f.replace(':','').replace('.','').replace(' ','_')))); assert [J['R'],J['C'],J['root'],J['k0'],J['GR'],J['parent']]==[R,C,f,k0,gr,[]]; n1=0
    def fits(q):
        q=list(pt(q))
        if len(q)!=z[0] or me not in q: return False
        q.remove(me); return tuple(sorted(x[0] for x in q))==tuple(sorted(z[1]))
    mine=sorted(u[1] for u in L0 if u[0]=='col' and fits(u[1])); th=[x['types'] for x in J['subs']]; assert len(set(th))==len(th) and set(mine)<=set(th)     # their list may be longer: subv.py does not ask that r's element occurs
    for i,x in enumerate(J['subs']):
        if x['types'] not in mine: continue
        c=('col',x['types']); g=minus(minus(h,v),c); M=set(L0); end=False
        for u,y in x['steps']:
            assert not end
            if u is None: farkas(y,M,g); end=True
            else: u=tuple(u); assert u in M; farkas(y,M,minus(g,u)); M.discard(u)
            n1+=1
        if not end: todo.append(('%s case %d'%(f,i),v,M|{v,c},{j:pt(c[1])}))
    print('V',f,'cases on my list',len(mine),'on theirs',len(th),'LP steps',n1,'replay PASS',flush=True); drop(L,v)
for s,f,y in E_['P']: v=(s,f); assert v in L; farkas(y,L,minus(h,v)); drop(L,v)
fin=[(s,d) for s in num for d in num[s] if not any(v[0]==s and deg(v)==d for v in L)]; print('last LP steps',len(E_['P']),'no type left for',fin,'CNFs',len(todo),'replay','PASS' if fin else 'OPEN',flush=True)
def forced(F):
    """literals forced by unit propagation"""
    oc={}; val=set(); st=[]; n=[len(set(z)) for z in F.cl]
    for i,z in enumerate(F.cl):
        for l in set(z): oc.setdefault(l,[]).append(i)
    st=[z[0] for z in F.cl if len(set(z))==1]
    while st:
        l=st.pop()
        if l in val: continue
        assert -l not in val; val.add(l)
        for i in oc.get(-l,()):
            n[i]-=1
            if n[i]==1 and not any(x in val for x in F.cl[i]): st+=[x for x in set(F.cl[i]) if -x not in val]
    return val
def cnf_own(K,v,only):
    global W
    T=pt(v[1]); cap=max(W1(pt(f)) for a,f in K if a==v[0]); W=lambda _:cap
    try: F,X,dg=cnf2(R,C,int(v[0]=='col'),len(T),T,e)
    finally: W=W1
    if only:                                            # root column j has the degree of the prescribed type: ge(d) true, ge(d+1) false, by unit propagation in the base CNF
        val=forced(F)
        for j,f in only.items(): a,b=F.cols[j].ge(len(f)),F.cols[j].ge(len(f)+1); assert v[0]=='row' and T[j][0]==len(f) and (a is True or a in val) and (b is False or -b in val)
    ds=sorted(num['col' if v[0]=='row' else 'row']); L3.both('own',None,F,X,dg,[L3.exact(F,g,ds) for g in F.cols],{pt(f) for a,f in K if a==v[0]},{pt(f) for a,f in K if a!=v[0]},only); return F
if int(AA[8]):
    import threading; LK=threading.Lock()
    def go(q):
        tag,v,K,only=q
        with LK: F=cnf_own(K,v,only)                    # cnf2 reads the global W while it builds
        r=drive.solve(F,int(AA[8]))
        with drive.CL: print(tag,*v,'types',len(K),r['status'],r.get('verdict'),r['solve_s'],r['cnf_sha'][:16],flush=True)
        return r['status']=='UNSAT' and r['verdict']=='s VERIFIED UNSAT'
    with ThreadPoolExecutor(int(AA[7])) as ex: ok=list(ex.map(go,todo[::-1]))
    print('CNFs',len(ok),'verified',sum(ok),'PASS' if all(ok) and fin else 'OPEN')
