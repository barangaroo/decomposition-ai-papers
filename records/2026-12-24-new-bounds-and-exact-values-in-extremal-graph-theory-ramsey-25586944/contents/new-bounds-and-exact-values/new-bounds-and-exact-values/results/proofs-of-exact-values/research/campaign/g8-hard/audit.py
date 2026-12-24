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
import bounds, caps, nbhd_lp as L, star_lp as S1
from rooted import build
from run_rooted import fmt, dimacs, pairs
H = bounds.HERE
if not __debug__: raise SystemExit('do not run the audit with python -O: it would skip the assert checks')
def open_pairfar(p):      # plain file or .gz, never both
    if os.path.exists(p) and os.path.exists(p + '.gz'): raise SystemExit('both %s and its .gz exist' % p)
    return gzip.open(p + '.gz', 'rt') if os.path.exists(p + '.gz') else open(p)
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
capok = set(); _caps = {}
def CAPS(m, n, e):
    if not _caps: _caps.update({(tuple(d['R']), tuple(d['C'])): d['caps'] for d in map(json.loads, open('%s/caps_%d_%d_%d.jsonl' % (H, m, n, e)))})
    return _caps
_rc = {}
def RCAPS(m, n, e):
    if not _rc:
        P = pairs(m, n, e)
        for d in map(json.loads, open('%s/rcaps_%d_%d_%d.jsonl' % (H, m, n, e))): _rc[tuple(P[d['pair']][0]), tuple(P[d['pair']][1]), (d['side'], d['D'], d['type']), d.get('cnf_sha')] = d      # records are matched by CNF hash; old ones have none
    return _rc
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
    err, allused = verify_rows(m, n, e, r, c, {names[v]: V[v] for v in names}, dead, {names[v] for v in used})
    return r, c, err or 'ok', len(allused)
def verify_rows(m, n, e, r, c, types, dead, start):
    """Re-check every ledger row in start AND, recursively, every earlier row that one of their root caps needs: CNF hash, cap certificates, order.
    types: name -> (side, D, type); dead: name -> (cnf_sha, opt, position in the ledger).  Positions strictly decrease along 'needs', so there is no circle."""
    rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]; todo = sorted(start); seen = set(todo)
    while todo:
        q = todo.pop()
        if q not in dead or q not in types: return 'missing ledger row', seen
        s, D, ty = types[q]; sha, opt, pos = dead[q]; o = dict(blk='b' in opt)
        if opt not in ('', 'b', 'bk', 'br'): return 'option not reviewed', seen
        if 'r' in opt:
            d = RCAPS(m, n, e).get((r, c, q, sha)) or RCAPS(m, n, e).get((r, c, q, None))
            if d is None or d['upto'] > pos: return 'root cap record missing or out of order', seen
            before = [(int(p[0] == 'col'), p[1], p[2]) for p, z in dead.items() if z[2] < d['upto']]
            need = caps.check(list(r), list(c), m, n, e, d['caps'], (s, D, q[2]), before)
            if need is None: return 'root cap certificate', seen
            need = [(('row', 'col')[p[0]], p[1], p[2]) for p in need]
            if 'needs' in d and sorted(map(tuple, d['needs'])) != sorted(need): return 'needs field differs from the certificate', seen
            for p in need:
                if p not in seen: seen.add(p); todo.append(p)
            o['caps'] = caps.oriented([(p[0], p[1], tuple(p[2]), p[3]) for p in d['caps']], q[0])
        elif 'k' in opt:
            d = CAPS(m, n, e)[r, c]
            if (r, c) not in capok:
                if caps.check(list(r), list(c), m, n, e, d) != []: return 'cap certificate', seen
                capok.add((r, c))
            o['caps'] = caps.oriented([(p[0], p[1], tuple(p[2]), p[3]) for p in d], q[0])
        cn = build(list(r), list(c), D, ty, rq, **o) if s == 0 else build(list(c), list(r), D, ty, rt, **o)
        if hashlib.sha256(dimacs(*cn).encode()).hexdigest() != sha: return 'CNF hash', seen
    return None, seen
if __name__ == '__main__':
    m, n, e = map(int, sys.argv[1:4]); j = int(sys.argv[4]) if len(sys.argv) > 4 else 4; t = '%d_%d_%d' % (m, n, e); dead = defaultdict(dict)
    for i, r in enumerate(csv.DictReader(open('%s/ad_%s.csv' % (H, t)))):       # first verified row of each type; i = position in the ledger
        q = (r['side'], int(r['D']), r['type'])
        if r['verdict'] == 's VERIFIED UNSAT' and q not in dead[int(r['pair'])]: dead[int(r['pair'])][q] = (r['cnf_sha'], r.get('opt') or '', i)
    J = [(m, n, e, tuple(z[0]), tuple(z[1]), z[2], {}, [], z[3] if len(z) > 3 else 'nbhd') for z in map(json.loads, open_pairfar('%s/pairfar_%s.jsonl' % (H, t)))]
    J += [(m, n, e, tuple(d['R']), tuple(d['C']), d['y'], dead[d['pair']], d.get('steps', []), 'nbhd') for d in map(json.loads, open('%s/farkas_%s.jsonl' % (H, t)))]
    asm = {(int(r['m']), int(r['n'])): int(r['ex_at_most']) for r in csv.DictReader(open('%s/assumes_%d_%d.csv' % (H, m, n)))}
    src = bounds.os.environ.get('G8BOUNDS')
    if not src and asm != bounds.core(m, n): raise SystemExit('assumes file differs from the bounds used')
    print('HYPOTHESES from', src or 'exact_table.csv (equal to assumes_%d_%d.csv)' % (m, n)); print('  ' + ' '.join('(%d,%d)<=%d' % (a, b, v) for (a, b), v in sorted(bounds.core(m, n).items())))
    P = all_pairs(m, n, e); have = {(x[3], x[4]) for x in J}; miss = [p for p in P if p not in have]
    with Pool(j) as p: Z = p.map(chk, J, chunksize=8)
    bad = [z for z in Z if z[2] != 'ok']
    print('(%d,%d) e=%d: %d degree pairs, %d missing, %d certificates checked, %d bad, %d SAT-refuted types used (rows needed by root caps included)' % (m, n, e, len(P), len(miss), len(Z), len(bad), sum(z[3] for z in Z)))
    for z in bad[:5] + miss[:5]: print('  PROBLEM', z)
    print('AUDIT PASS' if not bad and not miss else 'AUDIT FAIL')
