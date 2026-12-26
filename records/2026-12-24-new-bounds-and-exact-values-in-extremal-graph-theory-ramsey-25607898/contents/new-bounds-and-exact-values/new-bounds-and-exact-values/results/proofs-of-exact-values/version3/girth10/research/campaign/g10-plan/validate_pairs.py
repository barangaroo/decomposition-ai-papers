#!/usr/bin/env python3
"""Completeness test of pairs.py / hybrid.py on the certificate graphs: E = own edge count, U = table values (true for these graphs).
For every row of the graph (and of its transpose) the configuration must be enumerated, live and accepted by the CNF (SAT); the graph's
own counts must satisfy the LP.  Usage: validate_pairs.py SEED SECONDS [plain]"""
import random, sys, time, collections
from pysat.solvers import Cadical153
import plan as PL, hybrid as H, pairs as PR, th_local as L
from validate_g10c import cert_cols
rng = random.Random(int(sys.argv[1])); T = time.time() + float(sys.argv[2]); U = H.bounds(); n_g = n_r = n_s = skip = 0
cells = [k for k in PL.TABLE if 28 <= sum(k) <= 56]; rng.shuffle(cells)
for m0, n0 in cells:
    if time.time() > T: break
    try: C = cert_cols(m0, n0)[1]
    except IndexError: continue
    R = [[j for j in range(n0) if i in C[j]] for i in range(m0)]
    for m, n, rows, cols in ((m0, n0, R, C), (n0, m0, C, R)):
        rows = [sorted(r) for r in rows]; cols = [sorted(c) for c in cols]
        e = sum(map(len, rows)); pr = collections.Counter(map(len, cols)); rp = collections.Counter(map(len, rows))
        try: c = PR.RCell(m, n, e, U, pr, rp, lim_cfg=4e4)
        except L.TooBig: skip += 1; continue
        tid = {t[1]: i for i, t in enumerate(c.ty)}; ty = [tid[tuple(sorted(len(cols[j]) for j in r))] for r in rows]     # KeyError = lost type
        qi = {(k, tuple(sorted(map(int, g)))): (k, j) for k, G in c.g.items() for j, g in enumerate(G)}
        q = [qi[len(x), tuple(sorted(ty[i] for i in x))] for x in cols]; cf = {(f[0], f[1]): i for i, f in enumerate(c.cf)}
        ids = [cf[ty[i], tuple(sorted(q[j] for j in rows[i]))] for i in range(m)]; lv = c.live(set()); assert set(ids) <= set(lv)
        assert c.lp(lv, lambda i: 1)[0] == 'feas'; n_g += 1; n_r += m
        for i in rng.sample(sorted(set(ids)), min(3, len(set(ids)))):
            x = PR.encode(c.spec(i, lv)).decode().split('\n')[1:]
            with Cadical153(bootstrap_with=[list(map(int, l.split()))[:-1] for l in x if l]) as S:
                S.conf_budget(10**6) if False else None
                assert S.solve(), (m, n, i)
            n_s += 1
            if time.time() > T: break
print('graphs (with orientation)', n_g, 'rows', n_r, 'CNFs SAT', n_s, 'skipped as too big', skip, 'no failure')
