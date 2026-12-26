#!/usr/bin/env python3
"""maxtwo.py DIR m n e PAIR [check | try] : like maxties.py for ANY degree pair, with separate sets of possible row types and column types.  Proof in MAXROOT.md, "Two sets".
State: L = types that may still occur, as (side, type).  Steps:
 (S) T of side s with the largest w of its side in L, whose CNF (maxsat.cnf2, root of side s, all vertices of side s with w <= w(T)) is verified unsatisfiable: drop (s,T);
 (P) (s,T) in L with an exact certificate that no vertex of side s has type T when all other vertices have types in L: drop (s,T).
End: one side empty.  CNFs are taken from maxsat_m_n_e_PAIR_0.csv and _1.csv, or a complete set of cubes from maxcube_m_n_e_PAIR_0.csv and _1.csv (cubes may have different depth; every hash is made again).  If R = C, m = n and the bounds are symmetric, each drop is also made on the other side (transposition).
Without option: finds the steps and writes maxtwo_m_n_e_PAIR.json.  check: replays them, no LP solver.  try: does not stop when stuck; assumes the CNF of the type with the largest w to be refuted and lists the CNFs that would be needed (proves nothing)."""
import os,sys,hashlib
A1=sys.argv; D0,m0,n0,e0,PK=A1[1],A1[2],A1[3],A1[4],int(A1[5]); OPT=A1[6:]; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['maxroot.py',D0,m0,n0,e0,str(PK),'0']
exec(open(HERE+'/maxroot.py').read().split("\nif __name__=='__main__':")[0]); far=farkas; sys.argv=['maxcube.py',D0,m0,n0,e0]
exec(open(HERE+'/maxcube.py').read().split("\nif __name__=='__main__':")[0])
pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split())
R,C=json.load(open(f'gaps_{t}.json'))[PK]; SYM=m==n and sorted(R)==sorted(C) and all(U(a,b)==U(b,a) for a in range(m+1) for b in range(n+1)); SD={'row':0,'col':1}
names,row,A,rhs=table(tuple(R),tuple(C)); A=A.tocsc(); ks=list(row); h=[rhs(k) for k in ks]; assert [row[k] for k in ks]==list(range(len(ks)))
col=[[(int(i),int(x)) for i,x in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]])] for j in range(len(names))]
ids=[(q[0],q[2]) for q in names]; me={v:j for j,v in enumerate(ids)}; assert len(me)==len(ids); L=set(ids); tot=len(L); w=lambda v:W(pt(v[1])); assert not SYM or {f for s,f in ids if s=='row'}=={f for s,f in ids if s=='col'}
sat={}
for s0 in SD:
    f0=f'maxsat_{t}_{PK}_{SD[s0]}.csv'
    for l in open(f0) if os.path.exists(f0) else []:
        r=l.strip().split(';')
        if r[4]=='s VERIFIED UNSAT': sat[s0,r[0]]=r[1]
cub={}                                                 # types refuted by a complete set of cubes (maxcube.py)
for s0 in SD:
    for f,h0 in verified(PK,SD[s0]).items():
        c0=cover(h0)
        if c0 and (s0,f) not in sat: cub[s0,f]=[[k,c,h0[k,c]] for k,c in c0]
def drop(v):
    L.discard(v)
    if SYM: L.discard(('col' if v[0]=='row' else 'row',v[1]))
over=lambda:any(all(s!=s0 for s,_ in L) for s0 in SD)
top=lambda s0:max([w(v) for v in L if v[0]==s0],default=-1)
def cert(v):
    live=[j for j,q in enumerate(ids) if q in L]; hh=[int(a-b) for a,b in zip(h,A[:,[me[v]]].toarray().ravel())]; y=far(row,A,hh,live)
    return None if y is None else [[list(k),int(x)] for k,x in zip(ks,y) if x]
tp=lambda k:tuple(tp(x) if isinstance(x,list) else x for x in k)
def exact(v,y0):
    y={tp(k):x for k,x in y0}; assert set(y)<=set(ks) and all(type(x) is int for x in y.values()) and not any(x<0 and k[0] in('two','three') for k,x in y.items()); ev=lambda j:sum(y.get(ks[i],0)*x for i,x in col[j])
    return all(ev(j)>=0 for j,q in enumerate(ids) if q in L) and sum(x*rhs(k) for k,x in y.items())-ev(me[v])<0
def S(v,y=None):
    """step S; y = what the proof names: the hash of the whole CNF, or a list of cubes [K, number, hash]"""
    y=y or sat.get(v) or cub.get(v); side=SD[v[0]]
    if y is None or w(v)!=top(v[0]): return False
    if isinstance(y,str): return sat.get(v)==y and cubesha(dict(R=R,C=C),side,v[1],0,0)==y
    z={(k,c):h0 for k,c,h0 in y}; led=verified(PK,side).get(v[1],{}); us=cover(z); K=max(k for k,_ in z)
    return us is not None and len(us)==len(y)==len(z) and all(0<=c<2**k for k,c in z) and all(led.get(q)==h0 for q,h0 in z.items()) and same_literals(dict(R=R,C=C),side,v[1],K) and all(cubesha(dict(R=R,C=C),side,v[1],*q)==h0 for q,h0 in z.items())
out=f'maxtwo_{t}_{PK}.json'
if OPT==['check']:
    J=json.load(open(out)); assert [J['R'],J['C']]==[R,C]
    for s0,f,kind,y in J['steps']:
        v=(s0,f); assert v in L and (S(v,y) if kind=='S' else kind=='P' and exact(v,y)); drop(v)
    print(t,'pair',PK,'replay: steps',len(J['steps']),'PASS' if over() else 'OPEN'); sys.exit()
steps=[]; need=[]; assume=OPT==['try']
while not over():
    v=next((v for v in sorted(L) if w(v)==top(v[0]) and (v in sat or v in cub)),None)
    if v: assert S(v); steps.append([*v,'S',sat.get(v) or cub[v]]); drop(v); continue
    k0=len(L)
    for v in sorted(L,key=lambda v:(-w(v),v)):
        if v not in L or over(): continue
        y=cert(v)
        if y: assert exact(v,y); steps.append([*v,'P',y]); drop(v)
        if (v in sat or v in cub) and w(v)==top(v[0]): break          # a CNF can be used now
    if len(L)==k0 and not any((v in sat or v in cub) and w(v)==top(v[0]) for v in L):
        if not assume: break
        v=max((v for v in L if v[0]==(os.environ.get('SIDE') or 'row')),key=lambda v:(w(v),v)); need.append(v); drop(v)
if not assume: json.dump(dict(R=R,C=C,steps=steps),open(out,'w'))
print(t,'pair',PK,'symmetric' if SYM else '','types',tot,'by CNF',sum(x[2]=='S' for x in steps),'by LP',sum(x[2]=='P' for x in steps),'left',len(L),('would need CNFs: %s'%need) if assume else ('PASS' if over() else 'OPEN'))
