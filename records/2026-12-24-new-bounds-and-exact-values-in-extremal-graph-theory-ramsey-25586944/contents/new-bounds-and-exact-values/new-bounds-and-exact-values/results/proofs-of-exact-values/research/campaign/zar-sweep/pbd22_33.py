"""PBD(22,{3,4}) with 33 quadruples and 11 triples.  Point on b triples, a quads: 3a+2b=21, b in {0,3,6,9}.  sum b = 33.
Stage 1: joint-system leaf (row/col types).  Stage 2: all linear triple systems of the leaf's type on the special points up to isomorphism.
Stage 3: one SAT instance per system (triples fixed; quads of equal type and T-points in double lex order)."""
import sys,json,time; ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import *
from satproofs import leaves
from itertools import combinations
S='/tmp/claude-0/s/905588967860/scratchpad/'
def configs(n,k):
    """linear 3-uniform k-regular on n points, up to isomorphism (level-by-level, canonical dedupe)"""
    import igraph
    def canon(T):
        col=[0]*n+[1]*len(T); g=igraph.Graph(n+len(T),[(p,n+i) for i,t in enumerate(T) for p in t]); pm=g.canonical_permutation(color=col)
        return tuple(sorted(tuple(sorted(e)) for e in g.permute_vertices(pm).get_edgelist()))
    L=[()]
    for step in range(n*k//3):
        N={}
        for T in L:
            deg=[sum(p in t for t in T) for p in range(n)]; cov={frozenset(q) for t in T for q in combinations(t,2)}
            # extend a point of largest degree <k (any complete system contains such a triple)
            p=max((x for x in range(n) if deg[x]<k),key=lambda x:(deg[x],-x))
            for a,b in combinations([x for x in range(n) if x!=p and deg[x]<k and frozenset((p,x)) not in cov],2):
                if frozenset((a,b)) not in cov: X=T+(tuple(sorted((p,a,b))),); N.setdefault(canon(X),X)
        L=list(N.values()); print('level',step+1,len(L),flush=True)
    return L
if __name__=='__main__':
    ub={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+'ubE.json')).items()}; m,n,e=22,44,165; ub[m,n]=165; Z.UB.update(ub)
    P=[]
    for A,B in ((m,n),(n,m)): P.append([s for s in seqs(A,B,e,Z.UB,60000)[0] if level1(A,B,e,s) is None])
    for c in P[0]:
        for r in P[1]:
            t=tree(m,n,e,c,r,False) or tree(m,n,e,c,r,True); print(cls(c),cls(r),list(leaves(t)))
    C=configs(11,3); print('11_3 configurations',len(C)); json.dump(C,open(S+'pbd/c113.json','w'))
