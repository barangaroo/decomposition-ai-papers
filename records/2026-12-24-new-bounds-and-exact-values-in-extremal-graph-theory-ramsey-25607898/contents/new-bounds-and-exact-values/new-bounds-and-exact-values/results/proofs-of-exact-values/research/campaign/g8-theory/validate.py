#!/usr/bin/env python3
"""Cover/CNF completeness test on real graphs.  For every witness graph (certs/*.g6; ex edges) and both rootings: take a
row of maximum w, compute its profile, demand it is in the profile list for k = e(G), and demand the profile's CNF is SAT.
Also decode SAT models back to full graphs and check girth, sizes and edge count.  U = proved bounds from the ledger,
min'd with nothing else.  usage: validate.py LEDGER PART PARTS MAXN"""
import glob, json, os, re, subprocess, sys, tempfile
import networkx as nx
import climb, prof, penc, tenc
def bip(f):
    G = nx.from_graph6_bytes(open(f).read().strip().encode()); m, n = map(int, re.search(r'_m(\d+)_n(\d+)_', f).groups())
    comps = [nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    sets = {0: []}
    for A, B in comps:
        ns = {}
        for s, l in sets.items():
            for X in (A, B): ns.setdefault(s + len(X), l + list(X))
        sets = ns
    return G, sets[m], m, n
def girth_ok(E):
    G = nx.Graph([(('r', i), ('c', j)) for i, j in E]); g = nx.girth(G); return g >= 8 and G.number_of_edges() == len(E)
def decode(M, N, a, b, p, model):
    D, groups, parents, branch, R, C = penc.layout(M, N, a, b, p); E = [(0, j) for j in range(D)]; r = 1
    for bi, t in enumerate(p):
        for i, d in enumerate(t):
            E.append((r, bi)); E += [(r, D + c) for c in groups[bi][i]]; r += 1
    S = set(model); E += [(r + i, D + j) for i in range(R) for j in range(C) if i * C + j + 1 in S]; return E
def sat(top, cl):
    f = tempfile.mktemp(dir=os.environ.get('TMP2')); tenc.write(f, top, cl)
    o = subprocess.run([climb.CAD, '-q', '-t', '20', f], capture_output=True, text=True).stdout; os.remove(f)
    return 'UNSAT' if 's UNSAT' in o else [int(x) for l in o.splitlines() if l[:1] == 'v' for x in l[1:].split() if int(x) > 0] if 's SAT' in o else 'TO'
if __name__ == '__main__':
    led, i, q, mx = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    U = climb.Bounds([tuple(json.loads(l)[x] for x in ('m', 'n', 'ub')) for l in open(led)]); ok = to = 0
    for f in sorted(glob.glob(climb.RR + '/results/bipartite-girth8-rect/certs/*.g6'))[i::q]:
        G, A, m, n = bip(f); K = G.number_of_edges()
        if m + n > mx: continue
        assert len(A) == m and K <= U(m, n), (f, 'witness beats a proved bound!'); A = set(A)
        for side, mode in ('rw', 'rd', 'cw', 'cd'):
            Rw = A if side == 'r' else set(G) - A; M, N = (m, n) if side == 'r' else (n, m)
            a, b = max(1, K - U(M - 1, N)), max(1, K - U(M, N - 1))
            if K <= U(M - 1, N) or K <= U(M, N - 1): continue
            w = {v: len({c for x in G[v] for y in G[x] for c in G[y]} | set(G[v])) for v in Rw}
            v = max(w, key=(lambda u: w[u]) if mode == 'w' else (lambda u: (G.degree(u), w[u])))
            p = tuple(sorted((tuple(sorted((G.degree(y) for y in G[x] if y != v), reverse=True)) for x in G[v]), key=lambda t: (len(t), t), reverse=True))
            w0, P = prof.profiles(M, N, K, a, b, U, mode)
            assert w0 is not None and w[v] >= w0 and p in P, ('profile missing', f, side, mode, w[v], w0, p)
            z = sat(*penc.build(M, N, K, a, b, p, U, mode)); assert z != 'UNSAT', ('residual CNF wrongly UNSAT', f, side, mode, p)
            if z == 'TO': to += 1; continue
            E = decode(M, N, a, b, p, z); assert len(set(E)) == K and girth_ok(E) and max(i for i, _ in E) < M and max(j for _, j in E) < N; ok += 1
    print('part', i, 'ok', ok, 'timeouts', to)
