"""Skeptic: own implementation of Psi_T (paper eq. (moments),(psi)) for finite laws, Decimal,
and a multi-start Nelder-Mead over 3-atom laws (and 4-atom), to test the referee's claim that
min over 3-point laws of Psi_128 crosses 0 at ~4.26720. NON-RIGOROUS estimates.
usage: opt3_skeptic.py alpha T natoms nstarts seed"""
import sys, math, random
from decimal import Decimal as D, getcontext
from math import comb
alpha=D(sys.argv[1]); T=int(sys.argv[2]); na=int(sys.argv[3]); ns=int(sys.argv[4]); random.seed(int(sys.argv[5]))
getcontext().prec=int(0.65*T)+50
C=[[comb(k,j)*(-1)**j for j in range(k+1)] for k in range(T+1)]
def psi(rs,ps):
    rs=[D(repr(r)) for r in rs]; ps=[D(repr(p)) for p in ps]
    m=[]; 
    for h in range(T+1): m.append(sum(p*r**h for r,p in zip(rs,ps)))
    sq=[x*x for x in m]
    nu=[sum(c*sq[j] for j,c in enumerate(C[k])) for k in range(T+1)]
    lam=D(3)*alpha/2
    M=[(lam*(v-1)).exp() for v in nu]
    mu=[sum(c*M[j] for j,c in enumerate(C[k])) for k in range(T+1)]
    s=-sum(mu[k]*mu[k]/k for k in range(1,T+1))
    cor=D(0)
    for r1,p1 in zip(rs,ps):
        for r2,p2 in zip(rs,ps):
            for r3,p3 in zip(rs,ps): cor+=p1*p2*p3*(1-r1*r2*r3).ln()
    return float(s-2*alpha*cor)
def unpack(x):
    rs=[1/(1+math.exp(-t)) for t in x[:na]]
    w=[1.0]+[math.exp(t) for t in x[na:]]; s=sum(w); ps=[u/s for u in w]
    return rs,ps
def f(x):
    rs,ps=unpack(x); return psi(rs,ps)
def nm(x0,step=0.5,it=400):
    n=len(x0); pts=[x0[:]]+[[x0[j]+(step if j==i else 0) for j in range(n)] for i in range(n)]
    vals=[f(p) for p in pts]
    for _ in range(it):
        o=sorted(range(n+1),key=lambda i:vals[i]); pts=[pts[i] for i in o]; vals=[vals[i] for i in o]
        cen=[sum(p[j] for p in pts[:-1])/n for j in range(n)]
        xr=[cen[j]+(cen[j]-pts[-1][j]) for j in range(n)]; fr=f(xr)
        if fr<vals[0]:
            xe=[cen[j]+2*(cen[j]-pts[-1][j]) for j in range(n)]; fe=f(xe)
            pts[-1],vals[-1]=(xe,fe) if fe<fr else (xr,fr)
        elif fr<vals[-2]: pts[-1],vals[-1]=xr,fr
        else:
            xc=[cen[j]+0.5*(pts[-1][j]-cen[j]) for j in range(n)]; fc=f(xc)
            if fc<vals[-1]: pts[-1],vals[-1]=xc,fc
            else:
                for i in range(1,n+1):
                    pts[i]=[pts[0][j]+0.5*(pts[i][j]-pts[0][j]) for j in range(n)]; vals[i]=f(pts[i])
        if max(vals)-min(vals)<1e-12: break
    i=min(range(n+1),key=lambda i:vals[i]); return pts[i],vals[i]
best=None
for s in range(ns):
    x0=[random.uniform(-3,3) for _ in range(na)]+[random.uniform(-1.5,1.5) for _ in range(na-1)]
    x,v=nm(x0)
    x,v=nm(x,0.1)
    rs,ps=unpack(x)
    print('start',s,'psi_%d=%.6e'%(T,v),'r=',[round(r,4) for r in rs],'p=',[round(p,4) for p in ps],flush=True)
    if best is None or v<best[0]: best=(v,rs,ps)
print('BEST',best)
