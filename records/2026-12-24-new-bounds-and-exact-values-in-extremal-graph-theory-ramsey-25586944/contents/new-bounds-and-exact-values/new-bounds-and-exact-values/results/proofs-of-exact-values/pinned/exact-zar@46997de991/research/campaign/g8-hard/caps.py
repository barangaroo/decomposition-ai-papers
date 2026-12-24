"""Class caps for a degree pair.  For a class q = (side, degree, neighbour degree multiset) let M be the largest integer the neighbourhood LP allows for the number of
vertices in q.  Certificate: integers y and mu > 0 with y.A_v >= mu*[v in q] for every type column v (>= 0 for slacks) and y.h < mu*(M+1).  Then
mu*|q| <= y.A.N = y.h < mu*(M+1)."""
import json, os, sys
import numpy as np
from scipy.optimize import linprog
import nbhd_lp as L
def members(V):
    G = {}
    for i, v in enumerate(V):
        if v[0] != 'slack': G.setdefault((v[0], v[1], tuple(sorted(k for k, _ in v[2]))), []).append(i)
    return G
def certify(V, keys, h, A, ids, M, zero=()):
    c = np.zeros(len(V)); c[ids] = 1; live = [v for v in range(len(V)) if v not in zero]
    r = linprog(h, A_ub=-A[:, live].T.tocsr(), b_ub=-c[live], bounds=[(-1000, 1000)] * len(keys), method='highs')
    if r.status != 0: return None
    Ac = A.tocsc(); H = [int(x) for x in h]; S = set(ids)
    for mu in (60, 5040, 10**6, 10**9):
        y = [int(round(x * mu)) for x in r.x]
        for i, k in enumerate(keys):
            if k[0] in ('two', 'three'): y[i] = max(y[i], 0)
        low = {}
        for v in live:
            if V[v][0] == 'slack': continue
            q = sum(y[i] * int(x) for i, x in zip(Ac.indices[Ac.indptr[v]:Ac.indptr[v + 1]], Ac.data[Ac.indptr[v]:Ac.indptr[v + 1]])) - (mu if v in S else 0)
            low[V[v][:2]] = min(low.get(V[v][:2], 0), q)
        for i, k in enumerate(keys):
            if k[0] == 'cnt': y[i] -= low.get((k[1], k[2]), 0)
        if sum(a * b for a, b in zip(y, H)) < mu * (M + 1): return mu, y
    return None
def compute(R, C, m, n, e, frac=1.0):
    """[(side, degree, T, M, mu, y)] for all classes; classes whose cap is not below the size of their degree class are skipped"""
    V, keys, h, A = L.model(R, C, m, n, e); size = {k[1:]: int(b) for k, b in zip(keys, h) if k[0] == 'cnt'}; out = []
    for q, ids in sorted(members(V).items()):
        c = np.zeros(len(V)); c[ids] = -1; r = linprog(c, A_eq=A, b_eq=h, method='highs')
        if r.status != 0: return None
        M = int(np.floor(-r.fun + 1e-7))
        if M >= size[q[:2]]: continue
        z = certify(V, keys, h, A, ids, M)
        if z: out.append(q + (M,) + z)
    return out, keys
def compute_rooted(R, C, m, n, e, root, dead):
    """Caps under two extra facts: a vertex of type root = (0|1, D, fmt string) exists, and the types in dead (same form) do not occur.  With h' = h - A_root the LP
    describes the other vertices; M' = largest integer it allows for the rest of the class, and the cap is M = M' + [root in class].
    Returns (list as in compute, but certificates refer to h' and M'), or None if this LP is infeasible (then the root type is impossible anyway)."""
    from run_rooted import fmt
    V, keys, h, A = L.model(R, C, m, n, e); size = {k[1:]: int(b) for k, b in zip(keys, h) if k[0] == 'cnt'}; nm = {(v[0], v[1], fmt(v[2])): i for i, v in enumerate(V) if v[0] != 'slack'}
    r0 = nm[root]; zero = {nm[d] for d in dead} - {r0}; h1 = h - A[:, [r0]].toarray().ravel(); out = []; bd = [(0, 0 if i in zero else None) for i in range(len(V))]
    for q, ids in sorted(members(V).items()):
        c = np.zeros(len(V)); c[ids] = -1; r = linprog(c, A_eq=A, b_eq=h1, bounds=bd, method='highs')
        if r.status != 0: return None
        M = max(0, int(np.floor(-r.fun + 1e-7))); b = int(r0 in ids)
        if M + b >= size[q[:2]]: continue
        z = certify(V, keys, h1, A, ids, M, zero)
        if z: out.append(q + (M + b,) + z)
    return out, keys
_f = {}
def load(m, n, e):
    """pair index -> [(side, degree, T, M)] from caps_m_n_e.jsonl, in file order"""
    p = '%s/caps_%d_%d_%d.jsonl' % (L.bounds.HERE, m, n, e)
    if p not in _f: _f[p] = {d['pair']: [(s, g, tuple(T), M) for s, g, T, M, mu, y in d['caps']] for d in map(json.loads, open(p))} if os.path.exists(p) else {}
    return _f[p]
def pack(lst, keys): return json.loads(json.dumps([[s, g, list(T), M, mu, [[list(k), v] for k, v in zip(keys, y) if v]] for s, g, T, M, mu, y in lst]))
def oriented(cp, side): return [((s if side == 'row' else 1 - s), g, T, M) for s, g, T, M in cp]
def check(R, C, m, n, e, lst, root=None, dead=()):
    """exact check of stored certificates (integers only); root and dead as in compute_rooted.  Returns None if some certificate is wrong, else the list of those dead
    types (side, D, string) that the certificates really need, i.e. whose column violates one of the inequalities."""
    from run_rooted import fmt
    V, keys, h, A = L.model(R, C, m, n, e); A = A.tocsc(); H = [int(x) for x in h]; r0 = None; zero = set(); need = set()
    if root is not None:
        nm = {(v[0], v[1], fmt(v[2])): i for i, v in enumerate(V) if v[0] != 'slack'}; r0 = nm[root]; zero = {nm[d] for d in dead} - {r0}
        for i, x in zip(A.indices[A.indptr[r0]:A.indptr[r0 + 1]], A.data[A.indptr[r0]:A.indptr[r0 + 1]]): H[i] -= int(x)
    G = members(V); tup = lambda x: tuple(tup(i) for i in x) if isinstance(x, list) else x
    for s, g, T, M, mu, y in lst:
        y = {tup(k): v for k, v in y}; assert type(mu) is int and mu > 0 and type(M) is int and all(type(v) is int for v in y.values()) and set(y) <= set(keys)
        Y = [y.get(k, 0) for k in keys]; I = set(G[s, g, tuple(T)]); M1 = M - (r0 in I if r0 is not None else 0)
        if M1 < 0 or sum(a * b for a, b in zip(Y, H)) >= mu * (M1 + 1): return None
        for v in range(len(V)):
            if sum(Y[i] * int(x) for i, x in zip(A.indices[A.indptr[v]:A.indptr[v + 1]], A.data[A.indptr[v]:A.indptr[v + 1]])) < (mu if v in I else 0):
                if v not in zero: return None
                need.add(v)
    return sorted((V[v][0], V[v][1], fmt(V[v][2])) for v in need)
if __name__ == '__main__':      # caps.py m n e : write caps_m_n_e.jsonl for all pairs that are not finished yet
    from run_rooted import pairs
    m, n, e = map(int, sys.argv[1:4]); f = '%s/farkas_%d_%d_%d.jsonl' % (L.bounds.HERE, m, n, e); done = {json.loads(l)['pair'] for l in open(f)} if os.path.exists(f) else set()
    p = '%s/caps_%d_%d_%d.jsonl' % (L.bounds.HERE, m, n, e); assert not os.path.exists(p), 'exists; ledger rows may refer to it'
    with open(p, 'w') as o:
        for i, (R, C) in enumerate(pairs(m, n, e)):
            if i in done: continue
            lst, keys = compute(R, C, m, n, e); lst = [[s, g, list(T), M, mu, [[list(k), v] for k, v in zip(keys, y) if v]] for s, g, T, M, mu, y in lst]
            lst = json.loads(json.dumps(lst)); assert check(R, C, m, n, e, lst) == []; o.write(json.dumps(dict(pair=i, R=R, C=C, caps=lst), separators=(',', ':')) + '\n'); print(i, len(lst), flush=True)
