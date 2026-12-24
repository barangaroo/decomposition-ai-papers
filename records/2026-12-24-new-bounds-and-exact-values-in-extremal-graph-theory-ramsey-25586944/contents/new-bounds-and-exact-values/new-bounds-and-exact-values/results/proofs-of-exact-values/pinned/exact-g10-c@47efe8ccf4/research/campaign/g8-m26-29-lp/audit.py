#!/usr/bin/env python3
"""Exact re-check of one cell (no floats, no LP solver, no SAT solver).  Usage: audit.py m n e [jobs]
1. re-enumerate all degree pairs (own code) and require each to be in pairfar_*.jsonl or in farkas_*.jsonl;
2. rebuild the LP of the pair, require y.A >= 0 on every live column and y.h < 0 in integers, where a column may be dead only if it was killed by an earlier LP step (same test with
   h reduced by one vertex of that type) or its
   (pair, root type) is in ad_*.csv with verdict 's VERIFIED UNSAT';
3. regenerate the CNF of each such type and compare its sha256.   (Proofs were checked by cake_lpr when they were produced.)"""
import csv, gzip, hashlib, json, os, sys
from collections import defaultdict
from multiprocessing import Pool
import bounds, nbhd_lp as L, star_lp as S1
from rooted import build
from run_rooted import fmt, dimacs
H = bounds.HERE
tup = lambda x: tuple(tup(i) for i in x) if isinstance(x, list) else x
def all_pairs(m, n, e):
    q = bounds.table(m, n, e)
    def side(N, top, need):          # non-decreasing sequences, by multiplicities of 0,1,2,..; prefix sums >= need[j]
        out = []
        def go(d, seq, s):
            if len(seq) == N:
                if s == e: out.append(tuple(seq))
                return
            if d > top or s + d * (N - len(seq)) > e: return
            t = list(seq); go(d + 1, t, s)
            while len(t) < N:
                t = t + [d]; s += d
                if s > e or (len(t) < N and s < need[len(t)]): return
                go(d + 1, t, s)
        go(0, [], 0); return out
    Rs = side(m, n, [q[a][0] for a in range(m)]); Cs = side(n, m, q[0]); P = []
    for r in Rs:
        pr = [sum(r[:a]) for a in range(m)]
        for c in Cs:
            pc = [sum(c[:b]) for b in range(n)]
            if all(pr[a] + pc[b] >= q[a][b] for a in range(m) for b in range(n) if a + b): P.append((r, c))
    return P
def chk(a):
    m, n, e, r, c, y, dead, steps, kind = a; V, K, h, A = {'star': S1, 'nbhd': L}[kind].model(list(r), list(c), m, n, e); A = A.tocsc(); H = [int(x) for x in h]
    names = {i: (('row', 'col')[v[0]], v[1], fmt(v[2])) for i, v in enumerate(V) if v[0] != 'slack' and kind == 'nbhd'}; used = set()
    col = lambda v: list(zip(A.indices[A.indptr[v]:A.indptr[v + 1]], [int(x) for x in A.data[A.indptr[v]:A.indptr[v + 1]]]))
    idx = {q: i for i, q in names.items()}; killed = set()
    for s in list(steps) + [None]:             # LP steps in order, then the final certificate
        yy = {tup(k): v for k, v in (s[3] if s else y)}
        assert all(type(v) is int for v in yy.values()) and set(yy) <= set(K); Y = [yy.get(k, 0) for k in K]
        tot = sum(p * q for p, q in zip(Y, H)); t = None
        if s: t = idx[s[0], s[1], s[2]]; tot -= sum(Y[i] * x for i, x in col(t))
        if tot >= 0: return r, c, 'total >= 0', 0
        for v in range(len(V)):
            if v not in killed and sum(Y[i] * x for i, x in col(v)) < 0:
                if v not in names or names[v] not in dead: return r, c, 'negative live column', 0
                used.add(v)
        if s: killed.add(t)
    rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]
    for v in used:
        s, D, ty = V[v]; sha, opt = dead[names[v]]; o = dict(cyc='c' in opt, blk='b' in opt)
        cn = build(list(r), list(c), D, ty, rq, **o) if s == 0 else build(list(c), list(r), D, ty, rt, **o)
        if hashlib.sha256(dimacs(*cn).encode()).hexdigest() != sha: return r, c, 'CNF hash', 0
    return r, c, 'ok', len(used)
if __name__ == '__main__':
    m, n, e = map(int, sys.argv[1:4]); j = int(sys.argv[4]) if len(sys.argv) > 4 else 4; t = '%d_%d_%d' % (m, n, e); dead = defaultdict(dict)
    for r in csv.DictReader(open('%s/ad_%s.csv' % (H, t))) if os.path.exists('%s/ad_%s.csv' % (H, t)) else []:
        if r['verdict'] == 's VERIFIED UNSAT': dead[int(r['pair'])][r['side'], int(r['D']), r['type']] = (r['cnf_sha'], r.get('opt') or '')
    J = [(m, n, e, tuple(z[0]), tuple(z[1]), z[2], {}, [], z[3] if len(z) > 3 else 'nbhd') for z in map(json.loads, gzip.open('%s/pairfar_%s.jsonl.gz' % (H, t), 'rt'))]
    J += [(m, n, e, tuple(d['R']), tuple(d['C']), d['y'], dead[d['pair']], d.get('steps', []), 'nbhd') for d in map(json.loads, open('%s/farkas_%s.jsonl' % (H, t)) if os.path.exists('%s/farkas_%s.jsonl' % (H, t)) else [])]
    asm = {(int(r['m']), int(r['n'])): int(r['ex_at_most']) for r in csv.DictReader(open('%s/assumes_%d_%d.csv' % (H, m, n)))}
    if not bounds.os.environ.get('G8BOUNDS'): assert asm == bounds.core(m, n), 'assumes file differs from the bounds used'
    print('hypotheses:', bounds.core(m, n) if len(bounds.core(m, n)) < 12 else len(bounds.core(m, n)))
    import rootpair as RP       # pairs refuted by the root-column split (no input bounds): full case list and CNF hashes are recomputed
    from run_rooted import pairs as _pairs
    rp = {(tuple(R), tuple(C)) for i, (R, C) in enumerate(_pairs(m, n, e)) if any(int(r['pair']) == i for r in RP.rows(m, n, e)) and RP.audit(m, n, e, i, R, C, j)}
    if rp: print('pairs refuted by the root-column split:', len(rp))
    P = all_pairs(m, n, e); have = {(x[3], x[4]) for x in J} | rp; miss = [p for p in P if p not in have]
    with Pool(j) as p: Z = p.map(chk, J, chunksize=8)
    bad = [z for z in Z if z[2] != 'ok']
    print('(%d,%d) e=%d: %d degree pairs, %d missing, %d certificates checked, %d bad, %d SAT-refuted types used' % (m, n, e, len(P), len(miss), len(Z), len(bad), sum(z[3] for z in Z)))
    for z in bad[:5] + miss[:5]: print('  PROBLEM', z)
    print('AUDIT PASS' if not bad and not miss else 'AUDIT FAIL')
