# gen2 + Lemma D (second-moment counts around vertex 0, whose blue nbhd is N={1..D}).
# For z != 0 let rho_N(z) = #red nbrs of z in N (z excluded), beta_N(z) = #blue nbrs in N, and similarly
# rho_M, beta_M with M = {D+1..n-1}.  Exact identities (0 blue to N, red to M):
#  sum_{pairs in N} r = sum_{z!=0} C(rho_N(z),2)            <= R*C(D,2)
#  sum_{pairs in N} b = C(D,2) + sum_{z!=0} C(beta_N(z),2)   <= Bm*C(D,2)
#  sum_{pairs in M} b = sum_{z!=0} C(beta_M(z),2)            <= Bm*C(|M|,2)
#  sum_{pairs in M} r = C(|M|,2) + sum_{z!=0} C(rho_M(z),2)  <= R*C(|M|,2)
import sys
from math import comb
import gen2
from pysat.card import CardEnc, EncType

def pb_convex(e, groups, bound):
    """groups: list of literal lists L_z; constraint sum_z C(|true in L_z|,2) <= bound.
    Encoded by full totalizer per group, then weighted (k-1)*[c>=k] replicated into kmtotalizer."""
    reps=[]
    for L in groups:
        t=gen2.totalizer_full(e,L)
        for k in range(2,len(L)+1):
            for _ in range(k-1):
                c=e.pool.id(); e.cls.append([-t[k],c]); reps.append(c)
    if bound<0: e.cls.append([]); return
    if bound>=len(reps): return
    e.cls+=CardEnc.atmost(reps,bound,vpool=e.pool,encoding=EncType.kmtotalizer).clauses

def build(n=22,D=11,R=7,Bm=4,degrange=(7,11),lex=True,lemE=True,lexN=True,D_is_max=True):
    e=gen2.build(n,D,lex=lex,lemB=True,lemE=lemE,degrange=degrange,R=R,Bm=Bm,lexN=lexN,D_is_max=D_is_max)
    N=list(range(1,D+1)); M=list(range(D+1,n))
    Z=list(range(1,n))
    red=lambda z,S:[e.x(z,w) for w in S if w!=z]
    blue=lambda z,S:[-e.x(z,w) for w in S if w!=z]
    pb_convex(e,[red(z,N) for z in Z], R*comb(D,2))
    pb_convex(e,[blue(z,N) for z in Z], (Bm-1)*comb(D,2))
    pb_convex(e,[blue(z,M) for z in Z], Bm*comb(len(M),2))
    pb_convex(e,[red(z,M) for z in Z], (R-1)*comb(len(M),2))
    return e
if __name__=='__main__':
    D=int(sys.argv[1]); e=build(22,D); e.write(sys.argv[2]); print(e.pool.top,len(e.cls))
