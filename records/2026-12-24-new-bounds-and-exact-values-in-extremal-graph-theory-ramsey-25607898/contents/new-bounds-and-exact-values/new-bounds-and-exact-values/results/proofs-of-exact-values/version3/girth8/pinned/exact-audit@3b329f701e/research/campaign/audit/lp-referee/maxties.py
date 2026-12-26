#!/usr/bin/env python3
"""maxties.py DIR n e PAIR [check] : degree pair with R = C and symmetric bounds; proof that no graph exists, from the verified CNFs of maxsat.py and LP steps that use them.  See MAXROOT.md, "Ties".
State: a set L of types that may still occur, the same for rows and columns.  Start: all types.  Steps, by falling w; w0 = largest w in L, so every vertex of either side has w <= w0:
 (S) a type T in L with w(T) = w0 whose CNF (maxsat.cnf2, root row T, every row with w <= w0) is verified unsatisfiable occurs neither as a row nor, by transposition, as a column: drop it from L;
 (P) a type T in L (any w) for which an exact certificate excludes a row of type T when all other vertices have types in L: drop it, on both sides again by transposition.
End: L empty.  Certificates are found with an LP solver and checked here with Python integers; CNF hashes are regenerated.  Writes maxties_n_n_e_PAIR.json (steps in order)."""
import os,sys,hashlib
A1=sys.argv; D0,n0,e0,PK=A1[1],A1[2],A1[3],int(A1[4]); HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['maxroot.py',D0,n0,n0,e0,str(PK),'0']
exec(open(HERE+'/maxroot.py').read().split("\nif __name__=='__main__':")[0]); far=farkas; sys.argv=['maxsat.py',D0,n0,n0,e0]
exec(open(HERE+'/maxsat.py').read().split("\nif __name__=='__main__':")[0])
pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split())
z=json.load(open(f'max_{t}_{PK}_0.json')); R,C=z['R'],z['C']; assert m==n and sorted(R)==sorted(C) and json.load(open(f'gaps_{t}.json'))[PK]==[R,C] and all(U(a,b)==U(b,a) for a in range(m+1) for b in range(n+1))
names,row,A,rhs=table(tuple(R),tuple(C)); A=A.tocsc(); ks=list(row); h=[rhs(k) for k in ks]; assert [row[k] for k in ks]==list(range(len(ks)))
col=[[(int(i),int(x)) for i,x in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]])] for j in range(len(names))]
L={q[2] for q in names if q[0]=='row'}; assert L=={q[2] for q in names if q[0]=='col'} and len(names)==2*len(L); me={q[2]:j for j,q in enumerate(names) if q[0]=='row'}; tot=len(L)
sat={}
for l in open(f'maxsat_{t}_{PK}_0.csv'):
    r=l.strip().split(';')
    if r[4]=='s VERIFIED UNSAT': sat[r[0]]=r[1]
steps=[]
def P(f):
    live=[j for j,q in enumerate(names) if q[2] in L]; hh=[int(a-b) for a,b in zip(h,A[:,[me[f]]].toarray().ravel())]; y=far(row,A,hh,live)
    if y is None: return None
    y=[int(v) for v in y]; assert not any(v<0 and k[0] in('two','three') for k,v in zip(ks,y)) and all(sum(y[i]*x for i,x in col[j])>=0 for j in live) and sum(a*b for a,b in zip(y,h))-sum(y[i]*x for i,x in col[me[f]])<0
    return [[list(k),v] for k,v in zip(ks,y) if v]
def exact(f,y):                                         # python integers only, against the current L
    assert set(y)<=set(ks) and all(type(v) is int for v in y.values()) and not any(v<0 and k[0] in('two','three') for k,v in y.items()); ev=lambda j:sum(y.get(ks[i],0)*x for i,x in col[j])
    return all(ev(j)>=0 for j,q in enumerate(names) if q[2] in L) and sum(v*rhs(k) for k,v in y.items())-ev(me[f])<0
if A1[5:]==['check']:                                   # replay a written proof, no LP solver
    tp=lambda k:tuple(tp(x) if isinstance(x,list) else x for x in k); J=json.load(open(f'maxties_{t}_{PK}.json')); assert [J['R'],J['C']]==[R,C]
    for f,kind,y in J['steps']:
        assert f in L
        if kind=='S': F,X,deg=cnf2(R,C,0,len(pt(f)),pt(f),e); assert W(pt(f))==max(W(pt(g)) for g in L) and hashlib.sha256(F.text().encode()).hexdigest()==y==sat[f]
        else: assert kind=='P' and exact(f,{tp(k):v for k,v in y})
        L.discard(f)
    print(t,'pair',PK,'replay: steps',len(J['steps']),'types',tot,'left',sorted(L),'PASS' if not L else 'OPEN'); sys.exit()
while L:
    w0=max(W(pt(f)) for f in L); top=sorted(f for f in L if W(pt(f))==w0); f=next((f for f in top if f in sat),None)
    if f:
        F,X,deg=cnf2(R,C,0,len(pt(f)),pt(f),e); assert hashlib.sha256(F.text().encode()).hexdigest()==sat[f]; steps.append([f,'S',sat[f]]); L.discard(f); continue
    for f in top+sorted(L-set(top),key=lambda f:-W(pt(f))):
        y=P(f)
        if y: steps.append([f,'P',y]); L.discard(f); break
    else: break
json.dump(dict(R=R,C=C,steps=steps,left=sorted(L)),open(f'maxties_{t}_{PK}.json','w'))
print(t,'pair',PK,'types',tot,'by CNF',sum(s[1]=='S' for s in steps),'by LP',sum(s[1]=='P' for s in steps),'left',sorted(L),'PASS' if not L else 'OPEN')
