#!/usr/bin/env python3
"""Soundness test at real size: for a certificate graph with exactly ex edges, the tree at its best row must be in the
cube list for E = ex, and that cube's CNF plus unit clauses fixing x to the graph (some labelling) must be SAT.
usage: witness.py WORKDIR m,n[,t] ...    (t: roots on the n side)"""
import subprocess, sys, os
import networkx as nx
from pysat.solvers import Solver
import bounds, treeenc as te
from cell import parse, params, getU, HERE
wd = sys.argv[1]; T = bounds.table([HERE+'/small_certified.csv'] + [f for f in [HERE+'/certified.csv'] if os.path.exists(f)])
bounds.write(T, wd+'/Uw.txt'); U = getU(T)
CE = HERE + '/../../results/bipartite-girth10-rect/certs/'
for arg in sys.argv[2:]:
    q = arg.split(','); m, n = int(q[0]), int(q[1])
    fn = [f for f in os.listdir(CE) if f.startswith('b468_m%d_n%d_e' % (m, n))][0]
    G = nx.from_graph6_bytes(open(CE+fn, 'rb').read().strip()); E = G.number_of_edges(); assert nx.girth(G) >= 10
    rows = set()
    for best in [None]:
        comps = [nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
        import itertools
        for ch in itertools.product((0, 1), repeat=len(comps)):
            r = set().union(*[c[i] for c, i in zip(comps, ch)])
            if len(r) == m: rows = r; break
    if len(q) > 2: rows = set(G) - rows; m, n = n, m
    d = dict(G.degree()); D = {v: nx.single_source_shortest_path_length(G, v) for v in G}
    C = {v: sum(1 for u in D[v] if D[v][u] in (1, 3)) for v in rows}
    v0 = max(rows, key=lambda v: (C[v], d[v]))
    ch = lambda v, k: [u for u in G[v] if D[v0][u] == k]
    # labelled tree, children sorted as in cell.parse
    rowkey = lambda a: (d[a], tuple(sorted((d[c] for c in ch(a, 3)), reverse=True)))
    colkey = lambda j: (d[j], tuple(sorted((rowkey(a) for a in ch(j, 2)), reverse=True)))
    cols = sorted(ch(v0, 1), key=colkey, reverse=True)
    R = [v0] + [a for j in cols for a in sorted(ch(j, 2), key=rowkey, reverse=True)]
    K = cols + [c for a in R[1:] for c in sorted(ch(a, 3), key=lambda c: d[c], reverse=True)]
    line = '| ' + ' '.join('%d %s ;' % (d[j], ' '.join('( %d %s )' % (rowkey(a)[0], ' '.join(map(str, rowkey(a)[1]))) for a in sorted(ch(j, 2), key=rowkey, reverse=True))) for j in cols)
    me = parse(line); rm, cm, s = params(m, n, E, U)
    L = subprocess.run([wd+'/enum', str(m), str(n), str(E), str(cm), str(rm), str(len(cols)), str(len(cols)), wd+'/Uw.txt', 'p'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    hit = sum(parse(l) == me for l in L.stdout.splitlines())
    res = []
    for opts in ('', 'nolow', 'att,d4'):
        e, x = te.encode(m, n, E, U, len(cols), me[0], me[1], rm, cm, s, tuple(opts.split(',')), me[2])
        with Solver('cd15', bootstrap_with=e.cl) as S:
            # fix only the inside: solver must be able to complete to a graph isomorphic to G -> check with G's own rows/columns up to lex order
            D4 = [w for c in K[len(cols):] for w in ch(c, 4)]; rest = [r for r in rows if r not in R and r not in D4]
            oc = [c for c in G if c not in rows and c not in K]
            # lex-largest labelling: rows permuted in classes, columns freely: brute force by local improvement
            cls = [[w for w in ch(c, 4)] for c in K[len(cols):]] + [rest]
            M = lambda rr, cc: [[int(G.has_edge(a, c)) for c in cc] for a in rr]
            def key(cc):
                rr = [w for g in cls for w in sorted(g, key=lambda a: [int(G.has_edge(a, c)) for c in cc], reverse=True)]
                return rr
            while True:
                rr = key(oc); nc = sorted(oc, key=lambda c: [int(G.has_edge(a, c)) for a in rr], reverse=True)
                if M(rr, nc) == M(rr, oc): break
                oc = nc
            rr = R + key(oc); cc = K + oc; X = M(rr, cc)
            un = []
            for a in range(m):
                for j in range(n):
                    l = x[a][j]
                    if abs(l) == te.T: assert (l == te.T) == bool(X[a][j]), (a, j)
                    else: un.append(l if X[a][j] else -l)
            res.append(S.solve(assumptions=un))
    print(m, n, 'E', E, 'cubes(d0=%d)' % len(cols), len(L.stdout.splitlines()), 'rc', L.returncode, 'tree found', hit, 'graph satisfies CNF', res, 'OK' if hit == 1 and all(res) else 'FAIL', flush=True)
