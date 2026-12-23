# gen2 + exact-cap second-moment constraints around vertex 0 (N={1..D} blue nbhd, M={D+1..21}).
# For S in {N,M}, colour c in {blue,red}: sum_{pairs in S} c-codeg = sum_{z != 0} C(c_S(z),2) + [0 is c to S]*C(|S|,2)
# and c-codeg(w1,w2) <= capc(w1,w2) where
#   blue: b <= 4 - pb, pb = max(0, 17 + 2a - d1 - d2)      (from r<=7, eq.(1))
#   red : r <= 7 - pr, pr = max(0, d1 + d2 - 17 - 2a)      (from b<=4, eq.(1))
# a = 1 iff w1w2 blue.  Hence  sum_z C(c_S(z),2) + [..]C(|S|,2) + sum_{pairs} p(w1,w2) <= capmax*C(|S|,2).
import sys
from math import comb
import gen2
from pysat.card import CardEnc, EncType

def build(n=22, D=10, degrange=(7,10), lexN=True, lemE=True, extra_units=(), R=7, Bm=4, lexM=True, D_is_max=True):
    e=gen2.build(n,D,lex=True,lemB=True,lemE=lemE,degrange=degrange,lexN=lexN,R=R,Bm=Bm,lexM=lexM,D_is_max=D_is_max)
    K=n-2-R+Bm
    lo,hi=degrange
    deg=lambda v,k: e.ge(v,k)
    N=list(range(1,D+1)); M=list(range(D+1,n)); Z=list(range(1,n))
    for S,zero_col in ((N,'blue'),(M,'red')):
        for col in ('blue','red'):
            items=[]
            for z in Z:
                L=[(-e.x(z,w) if col=='blue' else e.x(z,w)) for w in S if w!=z]
                t=gen2.totalizer_full(e,L)
                for k in range(2,len(L)+1):
                    for _ in range(k-1):
                        c=e.pool.id(); e.cls.append([-t[k],c]); items.append(c)
            # pair penalties
            for i in range(len(S)):
                for j in range(i+1,len(S)):
                    w1,w2=S[i],S[j]; xr=e.x(w1,w2)  # true=red (a=0)
                    for jj in range(1,6):
                        q=e.pool.id(); added=False
                        for a in (0,1):
                            for d1 in range(lo,hi+1):
                                if col=='blue':
                                    # pb>=jj  <=> d1+d2 <= 17+2a-jj ; with d_w1<=d1 and d_w2<=17+2a-jj-d1
                                    d2=K+2*a-jj-d1
                                    if d2<lo or d1>hi: continue
                                    if d2>hi: d2=hi
                                    adjlit = xr if a==1 else -xr   # clause needs 'not(a-condition)'
                                    # a==1 means blue: condition not red -> literal xr in clause
                                    e.cls.append([adjlit, deg(w1,d1+1), deg(w2,d2+1), q]); added=True
                                else:
                                    # pr>=jj <=> d1+d2 >= 17+2a+jj
                                    d2=K+2*a+jj-d1
                                    if d2>hi or d1<lo: continue
                                    if d2<lo: d2=lo
                                    adjlit = xr if a==1 else -xr
                                    e.cls.append([adjlit, -deg(w1,d1), -deg(w2,d2), q]); added=True
                        if added: items.append(q)
            base=comb(len(S),2) if col==zero_col else 0
            cap=(Bm if col=='blue' else R)*comb(len(S),2)-base
            e.cls+=CardEnc.atmost(items,cap,vpool=e.pool,encoding=EncType.kmtotalizer).clauses
    for u in extra_units: e.cls.append([u])
    return e
if __name__=='__main__':
    D=int(sys.argv[1]); lo,hi=int(sys.argv[2]),int(sys.argv[3])
    e=build(22,D,(lo,hi)); e.write(sys.argv[4]); print(e.pool.top,len(e.cls))
