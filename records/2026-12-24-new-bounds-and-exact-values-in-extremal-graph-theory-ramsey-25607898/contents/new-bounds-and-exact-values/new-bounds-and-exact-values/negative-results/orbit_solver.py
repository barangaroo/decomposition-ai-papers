"""Is there a set D of 2q-1 vertices of ER_q (q prime), invariant under a given symmetry, such that every remaining vertex
keeps degree >= q-1?  A yes gives R(C4,K_{1,q^2-2q+3}) >= q^2-q+3.  A no only rules out D with that symmetry.
Orbits of the symmetry become single 0/1 variables; involution cases can be split by |D meet fixed points| and centre.
needs: pip install ortools.  Results are solver verdicts without proof files.
usage: orbit_solver.py <q> <class> <seconds> [workers] [fixed centre]
  class: 1 = no symmetry; uK, sK, nK = element of prime order K in PGL(2,q): unipotent, split torus, nonsplit torus"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from ortools.sat.python import cp_model
q=int(sys.argv[1]); cl=sys.argv[2]; T=float(sys.argv[3])
def norm(v):
    for c in v:
        if c%q: i=pow(c,-1,q); return tuple(x*i%q for x in v)
P=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]; ix={p:i for i,p in enumerate(P)}
B=lambda u,v:(2*u[1]*v[1]-u[0]*v[2]-u[2]*v[0])%q
N=[[j for j,v in enumerate(P) if j!=i and B(u,v)==0] for i,u in enumerate(P)]; ab=[B(u,u)==0 for u in P]
assert sum(ab)==q+1 and all(len(N[i])==q+1-ab[i] for i in range(len(P)))
def mul(A,C): return ((A[0]*C[0]+A[1]*C[2])%q,(A[0]*C[1]+A[1]*C[3])%q,(A[2]*C[0]+A[3]*C[2])%q,(A[2]*C[1]+A[3]*C[3])%q)
def scal(A): return A[1]==0==A[2] and A[0]==A[3]
def order(A):
    k,X=1,A
    while not scal(X): X=mul(X,A); k+=1
    return k
def elem(cl):
    if cl=='1': return (1,0,0,1)
    k=int(cl[1:]); sq={x*x%q for x in range(1,q)}
    if cl[0]=='u': return (1,1,0,1)
    for a in range(q):
        for b in range(1,q):
            for c in range(1,q):
                for d in range(q):
                    if (a*d-b*c)%q==0: continue
                    disc=((a-d)**2+4*b*c)%q
                    if disc and (disc in sq)==(cl[0]=='s') and order((a,b,c,d))==k: return (a,b,c,d)
def act(A,v):   # (s^2,st,t^2) -> image of s,t under A
    a,b,c,d=A; x,y,z=v
    return norm(((a*a*x+2*a*b*y+b*b*z)%q,(a*c*x+(a*d+b*c)*y+b*d*z)%q,(c*c*x+2*c*d*y+d*d*z)%q))
A=elem(cl); g=[ix[act(A,v)] for v in P]; assert all(sorted(g[j] for j in N[i])==sorted(N[g[i]]) for i in range(len(P)))
orb=[-1]*len(P); O=[]
for i in range(len(P)):
    if orb[i]<0:
        c=[]; j=i
        while orb[j]<0: orb[j]=len(O); c.append(j); j=g[j]
        O.append(c)
m=cp_model.CpModel(); x=[m.new_bool_var(f'o{k}') for k in range(len(O))]
m.add(sum(len(o)*x[k] for k,o in enumerate(O))==2*q-1)
for k,o in enumerate(O):
    i=o[0]; m.add(sum(x[orb[j]] for j in N[i])<=2-ab[i]).only_enforce_if(x[k].negated())
# split: number of fixed points of the involution inside D, and whether its centre is in D
if len(sys.argv)>5:
    fx=[k for k,o in enumerate(O) if len(o)==1]; axis=[k for k in fx]; cen=[k for k in fx if sum(orb[j] in fx for j in N[O[k][0]])>=q-1]
    assert len(cen)==1 and len(fx)==q+2
    fc,cc=int(sys.argv[5]),int(sys.argv[6]); m.add(sum(x[k] for k in fx)==fc); m.add(x[cen[0]]==cc)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=T; s.parameters.num_workers=1 if len(sys.argv)<5 else int(sys.argv[4])
r=s.solve(m); print(f"q={q} sym={cl}{' fixed='+sys.argv[5]+' centre='+sys.argv[6] if len(sys.argv)>5 else ''} orbits={len(O)} -> {s.status_name(r)} {s.wall_time:.1f}s",flush=True)
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    D={i for k,o in enumerate(O) if s.value(x[k]) for i in o}; R=[i for i in range(len(P)) if i not in D]
    md=min(sum(j not in D for j in N[i]) for i in R)
    c4=all(len(set(N[u])&set(N[v])-D)<=1 for u in R for v in R if u<v)
    print("  D size",len(D),"left",len(R),"min degree",md,"C4-free",c4, "absolute in D",sum(ab[i] for i in D))
