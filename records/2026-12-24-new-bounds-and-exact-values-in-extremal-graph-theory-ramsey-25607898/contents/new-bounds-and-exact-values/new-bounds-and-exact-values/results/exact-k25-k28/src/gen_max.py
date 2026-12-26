# UNSAT-side instance: vertex 0 has MAXIMUM blue degree D, N_B(0)={1..D}; all blue degrees <= D;
# lex-leader (row comparison) for transpositions inside N={1..D} and inside M={D+1..21}.
# x(u,v)=1 means RED.  blue degree = (n-1) - red degree.
import sys, itertools
from enc import Enc
from pysat.card import EncType

def lex_ge(e, a, b, tag):
    """a >=lex b (lists of literals, same length). chain encoding with 'equal-so-far' vars."""
    pool=e.pool; cls=e.cls
    prev=None  # eq_{k-1}: all previous equal
    for k,(p,q) in enumerate(zip(a,b)):
        # if prefix equal then p>=q  i.e. not(eq_prev and not p and q)
        c=[p,-q]
        if prev is not None: c=[-prev]+c
        cls.append(c)
        if k==len(a)-1: break
        eq=pool.id(('eq',tag,k))
        # eq_k -> eq_prev and (p==q)  ; only need direction: (eq_prev and p==q) -> eq_k
        base=[] if prev is None else [-prev]
        cls.append(base+[-p,-q,eq]); cls.append(base+[p,q,eq])
        prev=eq

def build(n,D,rmax=7,bmax=4,lex=True,card=EncType.seqcounter, extra_deg=True):
    e=Enc(n,rmax,bmax,card); e.codeg()
    for w in range(1,n):
        e.cls.append([-e.x(0,w)] if w<=D else [e.x(0,w)])   # blue to 1..D, red to D+1..n-1
    if extra_deg:
        for v in range(1,n):
            # blue degree <= D  <=>  red degree >= n-1-D
            e.atleast(e.red_nbrs(v), n-1-D)
    if lex:
        blocks=[list(range(1,D+1)), list(range(D+1,n))]
        for B in blocks:
            for i,j in zip(B,B[1:]):
                ks=[k for k in range(n) if k not in (i,j)]
                lex_ge(e,[e.x(i,k) for k in ks],[e.x(j,k) for k in ks],(i,j))
    return e

if __name__=='__main__':
    n=int(sys.argv[1]); D=int(sys.argv[2]); out=sys.argv[3]
    lex = (len(sys.argv)<=4 or sys.argv[4]!='nolex')
    e=build(n,D,lex=lex); e.write(out)
    print('wrote',out,e.pool.top,len(e.cls))
