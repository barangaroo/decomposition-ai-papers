"""Explore monomial signs on all share orderings. Outputs are only a search."""
if not __debug__: raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys, time, math, itertools as it
from pathlib import Path
import networkx as nx
import numpy as np
from collections import Counter,defaultdict

def graph_cases(n,m):
    for g in nx.graph_atlas_g():
        if len(g)==n and g.number_of_edges()==m and nx.is_connected(g):
            yield g

def orderings(g):
    edges=sorted(tuple(sorted(e)) for e in g.edges)
    group=[[edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
        for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    for order in it.permutations(range(len(edges))):
        if all(tuple(p[k] for k in order)>=order for p in group):
            yield order

def forests(g):
    n=len(g);edges=sorted(tuple(sorted(e)) for e in g.edges)
    for size in [n-2,n-1]:
        for which in it.combinations(range(len(edges)),size):
            h=nx.Graph();h.add_nodes_from(g);h.add_edges_from(edges[j] for j in which)
            parts=[len(c) for c in nx.connected_components(h)]
            if len(parts)==n-size:yield which,math.prod(parts) if size==n-2 else 1

def multiply(poly,linear):
    q=Counter()
    for a,v in poly.items():
        for i,u in enumerate(linear):
            if u:
                b=(*a[:i],a[i]+1,*a[i+1:])
                q[b]+=v*u
    return q

def build(n,m):
    rows={}
    for size in [n-2,n-1]:
        for which in it.combinations(range(m),size):
            p={(0,)*m:1}
            for j in which:
                a=[int(i>=j) for i in range(m)]
                p=multiply(multiply(p,a),a)
            if size==n-2:
                a=list(range(1,m+1))
                p=multiply(multiply(p,a),a)
            rows[which]=p
    degrees=sorted(set().union(*(p.keys() for p in rows.values())))
    feat=np.array([[p[a] for a in degrees] for p in rows.values()],dtype=np.int64)
    return {c:i for i,c in enumerate(rows)},degrees,feat

def check(n,m,k):
    tt=time.perf_counter()
    idx,exp,feat=build(n,m)
    bnd=max(k,n*n)*int(feat.sum())
    assert bnd<2**62
    for g in graph_cases(n,m):
        fs=list(forests(g));orders=list(orderings(g))
        cf=np.zeros((len(orders),len(idx)),dtype=np.int64)
        for i,order in enumerate(orders):
            pos={e:j for j,e in enumerate(order)}
            for sub,v in fs:
                cf[i,idx[tuple(sorted(pos[e] for e in sub))]]=v if len(sub)==n-2 else -k
        sign=cf@feat
        bad=(sign<0).any(axis=1);nneg=int(bad.sum())
        print(n,m,nx.to_graph6_bytes(g,header=False).strip().decode(), ''.join(map(str,sorted(dict(g.degree()).values()))),
              len(orders),nneg,sign.min(),sign[:,0].min(), 'first', None if not nneg else orders[np.argmax(bad)],flush=True)
    print('seconds',time.perf_counter()-tt,'bound',bnd,flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for m in range(n,2*n-3):check(n,m,{4:80,5:250,6:625}[n])
