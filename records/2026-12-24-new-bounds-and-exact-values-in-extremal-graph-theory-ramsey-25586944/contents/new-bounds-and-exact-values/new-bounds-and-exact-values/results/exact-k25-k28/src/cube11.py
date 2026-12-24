# D=11 cubes: G_B[N(0)] isomorphic to a 4-regular graph H on 11 vertices (Lemma F, notes). Fix it on {1..11}.
import sys, subprocess
from pysat.card import CardEnc, EncType
import gen3
def g6_to_edges(s):
    import networkx as nx
    G=nx.from_graph6_bytes(s.encode()); return G.number_of_nodes(), list(G.edges())
def build(H_g6):
    D=11; n=22
    e=gen3.build(n,D,lexN=False)
    m,E=g6_to_edges(H_g6); assert m==D
    Es={(min(a,b),max(a,b)) for a,b in E}
    for i in range(D):
        for j in range(i+1,D):
            # vertex i of H -> label i+1 ; blue iff edge in H
            e.cls.append([-e.x(i+1,j+1)] if (i,j) in Es else [e.x(i+1,j+1)])
    # every y in M has >=3 blue nbrs in N, total >= 39
    N=range(1,D+1); M=range(D+1,n)
    for y in M: e.atleast([-e.x(y,x) for x in N],3)
    e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],39,vpool=e.pool,encoding=EncType.totalizer).clauses
    return e
if __name__=='__main__':
    gs=[l.strip() for l in open(sys.argv[1]) if l.strip()]
    outdir=sys.argv[2]
    for k,g in enumerate(gs):
        e=build(g); e.write('%s/c11_%03d.cnf'%(outdir,k))
    print('wrote',len(gs))
