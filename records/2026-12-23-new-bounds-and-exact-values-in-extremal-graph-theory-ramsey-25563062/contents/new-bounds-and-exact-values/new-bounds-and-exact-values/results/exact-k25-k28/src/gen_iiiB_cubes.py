# case iii-B split (see notes): k = #degree-10 vertices in {2,4,6}; lambda-sequence of G_B[N] sorted nonincreasing.
import sys
import gen4
from gen_max import lex_ge
from pysat.card import CardEnc, EncType
n=22; D=10
DEFS=[(),(1,1),(2,),(1,1,1,1),(2,1,1),(2,2),(3,1),(4,)]
def seq_of(defs): return sorted([4]*(10-len(defs))+[4-d for d in defs],reverse=True)
def blocks_lex(e,B,tag):
    for i,j in zip(B,B[1:]):
        ks=[q for q in range(n) if q not in (i,j)]
        lex_ge(e,[e.x(i,q) for q in ks],[e.x(j,q) for q in ks],(tag,i,j))
def build(k,defs):
    e=gen4.build(n,D,(9,10),lexN=False,lexM=False)
    N=list(range(1,D+1)); M=list(range(D+1,n))
    K=[0]+M[:k-1]; MK=M[:k-1]; MR=M[k-1:]
    for v in range(n):
        e.cls.append([e.ge(v,10)] if v in K else [-e.ge(v,10)])
    seq=seq_of(defs)
    for idx,x in enumerate(N):
        L=[-e.x(x,w) for w in N if w!=x]; e.atleast(L,seq[idx]); e.atmost(L,seq[idx])
    # blocks of equal lambda in N
    for val in set(seq):
        B=[N[i] for i in range(D) if seq[i]==val]
        blocks_lex(e,B,('N',val))
    blocks_lex(e,MK,'MK'); blocks_lex(e,MR,'MR')
    for u in K:
        for v in K:
            if u<v: e.cls.append([e.x(u,v)])   # K is a red clique
    e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],40+sum(defs),vpool=e.pool,encoding=EncType.totalizer).clauses
    if III2:
        # restrict to (iii-2): every degree-9 vertex has a degree-10 (i.e. K) blue neighbour
        for v in range(n):
            if v in K: continue
            e.cls.append([-e.x(v,u) for u in K])   # some u in K with blue(vu): x(v,u) false
    return e
III2=True
if __name__=='__main__':
    out=sys.argv[1]; cnt=0
    for k in (2,4,6):
        for t,defs in enumerate(DEFS):
            e=build(k,defs); e.write('%s/iiiB_k%d_d%d.cnf'%(out,k,t)); cnt+=1
    print('wrote',cnt)
