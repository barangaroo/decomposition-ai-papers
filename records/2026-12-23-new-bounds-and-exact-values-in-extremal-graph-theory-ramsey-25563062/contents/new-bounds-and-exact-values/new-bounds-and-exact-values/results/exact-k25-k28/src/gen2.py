# Strengthened UNSAT encoding for R(K_{2,5},K_{2,8}) > 22 question.
# x(u,v)=1 RED, 0 BLUE.  Constraints: red codeg<=7, blue codeg<=4 (exact problem)
# + implied constraints (proved in notes/lemmas.md):
#   Lemma C: every blue degree in [7,11]
#   Lemma B: for every v: sum_{u in N_B(v)} max(0,d_u+d_v-19) + sum_{u notin N_B[v]} max(0,17-d_u-d_v) <= d_v^2-18 d_v+84
#   Lemma E: number of blue edges in [93,106]
# + symmetry breaking (notes): vertex 0 has max blue degree D, N_B(0)={1..D}; lex-leader within {1..D} and {D+1..21}.
import sys, itertools
from enc import Enc
from gen_max import lex_ge
from pysat.card import CardEnc, EncType

def totalizer_full(e, lits):
    """returns list out[0..len] with out[k] <-> (sum lits >= k); out[0]=True literal via fresh var forced."""
    pool=e.pool; cls=e.cls
    def build(ls):
        if len(ls)==1: return [ls[0]]
        a=build(ls[:len(ls)//2]); b=build(ls[len(ls)//2:])
        m=len(a)+len(b)
        o=[pool.id() for _ in range(m)]   # o[k-1] <-> sum>=k
        for i in range(0,len(a)+1):
            for j in range(0,len(b)+1):
                k=i+j
                # (a>=i & b>=j) -> o>=i+j
                if k>=1:
                    c=[o[k-1]]
                    if i>=1: c.append(-a[i-1])
                    if j>=1: c.append(-b[j-1])
                    cls.append(c)
                # (a< i+1 & b < j+1) -> o < i+j+1
                if k+1<=m:
                    c=[-o[k]]
                    if i+1<=len(a): c.append(a[i])
                    if j+1<=len(b): c.append(b[j])
                    cls.append(c)
        return o
    o=build(lits)
    T=pool.id(('TRUE',)); cls.append([T])
    return [T]+o

def build(n=22, D=None, lex=True, lemB=True, lemE=True, degrange=(7,11), R=7, Bm=4, lexN=True, D_is_max=True, lexM=True):
    e=Enc(n,R,Bm,EncType.seqcounter); e.codeg()
    c0=n-2-R; KA=Bm+c0+2; KN=Bm+c0
    T=None
    deg={}
    for v in range(n):
        blue=[-e.x(v,w) for w in range(n) if w!=v]
        deg[v]=totalizer_full(e,blue)   # deg[v][k] <-> blue degree >= k
    F=-deg[0][0]
    def ge(v,k):  # literal for d_v>=k
        if k<=0: return deg[v][0]
        if k>n-1: return F
        return deg[v][k]
    e.ge=ge
    lo,hi=degrange
    for v in range(n):
        e.cls.append([ge(v,lo)]); e.cls.append([-ge(v,hi+1)])
    if lemB:
        smax=lambda d: d*d-(c0+1+Bm)*d+Bm*(n-1)
        for v in range(n):
            P=[]
            for u in range(n):
                if u==v: continue
                xb=e.x(u,v)  # true = red (non-adjacent in blue)
                for j in (1,2,3):
                    p=e.pool.id(('P',v,u,j)); P.append(p)
                    for a in range(lo,hi+1):
                        # blue edge, d_v>=a, d_u>=19+j-a  -> pen>=j
                        bnd=KA+j-a
                        if bnd<=hi: e.cls.append([xb,-ge(v,a),-ge(u,bnd),p])
                        # red edge, d_v<=a, d_u<=17-j-a -> pen>=j
                        bnd2=KN-j-a
                        if bnd2>=lo: e.cls.append([-xb,ge(v,a+1),ge(u,bnd2+1),p])
            # sum P <= smax(d_v): use totalizer outputs
            o=totalizer_full(e,P)
            for a in range(lo,hi+1):
                s=smax(a)
                if s+1<len(o): e.cls.append([-ge(v,a),ge(v,a+1),-o[s+1]])
    if lemE:
        allblue=[-e.X[uv] for uv in e.E]
        e.cls+=CardEnc.atleast(allblue,93,vpool=e.pool,encoding=EncType.totalizer).clauses
        e.cls+=CardEnc.atmost(allblue,106,vpool=e.pool,encoding=EncType.totalizer).clauses
    if D is not None:
        for w in range(1,n):
            e.cls.append([-e.x(0,w)] if w<=D else [e.x(0,w)])
        if D_is_max:
            for v in range(1,n): e.cls.append([-ge(v,D+1)])
        if lex:
            for B in ([list(range(1,D+1))] if lexN else [])+([list(range(D+1,n))] if lexM else []):
                for i,j in zip(B,B[1:]):
                    ks=[k for k in range(n) if k not in (i,j)]
                    lex_ge(e,[e.x(i,k) for k in ks],[e.x(j,k) for k in ks],(i,j))
    return e

if __name__=='__main__':
    n=int(sys.argv[1]); D=int(sys.argv[2]) if sys.argv[2]!='none' else None; out=sys.argv[3]
    opts=sys.argv[4:]
    kw={}
    if n!=22: kw['degrange']=(0,n-1)
    e=build(n,D,lex='nolex' not in opts,lemB='nolemB' not in opts,lemE='nolemE' not in opts and n==22,**kw)
    e.write(out); print('wrote',out,e.pool.top,len(e.cls))
