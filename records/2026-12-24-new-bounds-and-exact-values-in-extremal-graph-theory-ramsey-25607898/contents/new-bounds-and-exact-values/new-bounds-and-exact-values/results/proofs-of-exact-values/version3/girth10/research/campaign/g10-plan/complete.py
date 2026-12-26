#!/usr/bin/env python3
"""The completion rule of README.md, enforced.  A cell is REFUTED (as an implication) only if, in ONE orientation, every profile of
plan.surviving is (a) in hybrid.jsonl, or (b) has every case of run.todo verified in cases.jsonl; or the profiles left over after (a),(b)
on the two sides, A and B, have every pair in pairs.jsonl.  A record counts only with a certificate, verified steps, and assumptions not stronger than plan.py's inputs.
Writes implications.csv: cell, value, route, all assumed bounds (union over plan and records)."""
import csv, json, os, plan as PL, run
HERE = os.path.dirname(os.path.abspath(__file__)); rd = lambda f: [json.loads(l) for l in open(os.path.join(HERE, f))] if os.path.exists(os.path.join(HERE, f)) else []
norm = lambda p: tuple(sorted((int(a), int(b)) for a, b in dict(p).items()))


def good(r):
    """assumptions stored, and not stronger than the inputs of plan.py (a proof from larger bounds also covers smaller ones)"""
    m, n = r['m'], r['n']; A = {(a, b): v for a, b, v in r.get('assumes', [])}
    st = [q for s in r.get('steps', []) for q in s['refuted']] + r.get('refuted', [])
    return PL.key(m - 1, n) in A and PL.key(m, n - 1) in A and bool(r.get('farkas')) and all(q['verdict'] == 's VERIFIED UNSAT' for q in st) \
        and all(PL.U[c] <= v for c, v in A.items())


Hy = {(r['m'], r['n'], r['e'], norm(r['profile'])): r for r in rd('hybrid.jsonl') if good(r)}
Pa = {(r['m'], r['n'], r['e'], norm(r['profile']), norm(r['rprofile'])): r for r in rd('pairs.jsonl') if good(r)}
Ca = {r['args'] for r in rd('cases.jsonl') if r['verdict'] == 's VERIFIED UNSAT'}


def side(p, m, n):
    """(profiles not refuted, assumptions, how)"""
    M, N, E = p['rows'], p['cols'], p['E']; left, ass, how = [], {(*c, PL.U[c]) for c in p['assumes']}, {'hybrid': 0, 'cases': 0}
    td = {}
    q = min(PL.plan(m, n), key=PL.cost)
    if p['colmin'] >= 2 and (q['rows'], q['cols']) == (M, N):
        for s, a in run.todo(m, n): td.setdefault(a.split()[3], []).append(a)
    for a, _, _ in p['profiles']:
        pr = {k: a.count(k) for k in set(a)}; big = ','.join(str(x) for x in sorted((x for x in a if x > 3), reverse=True)) or '0'
        k = (M, N, E, norm(pr))
        if k + ((),) in Pa: ass |= {tuple(x) for x in Pa[k + ((),)]['assumes']}; how['one-sided2'] = how.get('one-sided2', 0) + 1
        elif k in Hy: ass |= {tuple(x) for x in Hy[k]['assumes']}; how['hybrid'] += 1
        elif td.get(big) and all(x in Ca for x in td[big]): how['cases'] += 1
        else: left.append(norm(pr))
    return left, ass, how


def status(m, n):
    ps = PL.plan(m, n); S = [side(p, m, n) for p in ps]
    for p, (l, a, h) in zip(ps, S):
        if not l: return True, '%dx%d %s' % (p['rows'], p['cols'], h), a, 0
    M, N, E = ps[0]['rows'], ps[0]['cols'], ps[0]['E']; A = S[0]; B = S[-1]; miss = 0; ass = A[1] | B[1]
    for x in A[0]:
        for y in B[0]:
            r = Pa.get((M, N, E, x, y)) or (Pa.get((M, N, E, y, x)) if M == N else None)
            if r: ass |= {tuple(z) for z in r['assumes']}
            else: miss += 1
    return not miss, '%dx%d pairs %dx%d; %s %s' % (M, N, len(A[0]), len(B[0]), A[2], B[2]), ass, miss


if __name__ == '__main__':
    with open(os.path.join(HERE, 'implications.csv'), 'w') as f:
        w = csv.writer(f, lineterminator='\n'); w.writerow(['m', 'n', 'ex', 'refuted_given_assumptions', 'route', 'assumes'])
        for (m, n), (e, _) in sorted(PL.TABLE.items(), key=lambda c: (sum(c[0]), c[0])):
            if (m, n) in PL.PROVED or not PL.surviving(m, n, e + 1)[2] or not PL.plan(m, n)[-1]['profiles']: continue
            ok, how, ass, miss = status(m, n); assert all(a + b < m + n for a, b, _ in ass)
            if ok: w.writerow([m, n, e, 'yes', how, ' '.join('(%d;%d)<=%d' % x for x in sorted(ass))]); print((m, n), e, 'REFUTED GIVEN', len(ass), 'BOUNDS |', how)
            elif how.count("'hybrid': 0, 'cases': 0") < 1 or Ca and miss < 50: print((m, n), e, 'open, missing', miss, '|', how)
