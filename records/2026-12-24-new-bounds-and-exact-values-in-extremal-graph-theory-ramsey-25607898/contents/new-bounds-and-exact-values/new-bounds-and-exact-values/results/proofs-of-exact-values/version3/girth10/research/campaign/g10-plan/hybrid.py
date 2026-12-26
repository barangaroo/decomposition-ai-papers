#!/usr/bin/env python3
"""Configuration LP + SAT of g10-theory (th_local.py, th_enc.cpp; copies of claude/exact-g10-theory 8ae0498), restricted to
ONE column profile {size: count} that plan.surviving leaves.  Extra facts used: only these column sizes occur, and
exactly count_k columns have size k.  See README.md, "Hybrid".  Rows are the roots (one-sided version).
Usage: hybrid.py WORK JOBS TL m n E profile [maxsec]     profile like 2:18,3:14"""
import contextlib, json, os, sys, time
from multiprocessing import Pool
import numpy as np, highspy, scipy.sparse as sp
import th_local as L
import plan as PL
HERE = os.path.dirname(os.path.abspath(__file__)); LEDGER = os.environ.get('G10_LEDGER', HERE)     # directory of the result files


class PCell(L.Cell):
    def __init__(s, m, n, e, U, prof, **k):
        s.prof = dict(prof); s._ks = sorted(s.prof); assert sum(prof.values()) == n and sum(a * b for a, b in prof.items()) == e
        super().__init__(m, n, e, U, **k)
        s.cf = [f for f in s.cf if s.fits(f)]

    def fits(s, f):
        """the columns at distance 1 and 3 from a row are distinct (Lemma 2), so they cannot use a size more often than the profile has it"""
        use = {}
        for q in f[1]:
            use[q[0]] = use.get(q[0], 0) + 1
            g = s.members(q); g.remove(f[0])
            for u in g:
                o = list(s.ty[u][1]); o.remove(q[0])
                for k in o: use[k] = use.get(k, 0) + 1
        return all(v <= s.prof[k] for k, v in use.items())

    # Cell.__init__ assigns s.ks (sizes allowed by its Lemma 2); intersect it with the profile
    @property
    def ks(s): return s._k
    @ks.setter
    def ks(s, v): s._k = [k for k in v if k in s.prof]

    def lp(s, Lv, cost):
        """rows: m; one per column size (exact count); incidence equations.  Farkas certificate is integral and rechecked."""
        if not Lv: return 'inf', 'no live configuration'
        K = s._ks; qs = sorted({q for i in Lv for q in s.cf[i][1]}); rid = {}; r = 1 + len(K)
        for q in qs:
            for t in sorted(set(s.members(q))): rid[t, q] = r; r += 1
        R, C, V, c = [], [], [], 0
        for i in Lv:
            t, ch, _ = s.cf[i]; R.append(0); C.append(c); V.append(1)
            for q in ch: R.append(rid[t, q]); C.append(c); V.append(1)
            c += 1
        for q in qs:
            R.append(1 + K.index(q[0])); C.append(c); V.append(1); g = s.members(q)
            for t in set(g): R.append(rid[t, q]); C.append(c); V.append(-g.count(t))
            c += 1
        b = np.zeros(r); b[0] = s.m; b[1:1 + len(K)] = [s.prof[k] for k in K]
        M = sp.csc_matrix((np.array(V, float), (R, C)), shape=(r, c))

        def solve(M, cost):
            k = M.shape[1]; P = highspy.HighsLp(); P.num_col_ = k; P.num_row_ = r; P.col_cost_ = np.array(cost, float)
            P.col_lower_ = np.zeros(k); P.col_upper_ = np.full(k, L.INF); P.row_lower_ = b; P.row_upper_ = b
            P.a_matrix_.format_ = highspy.MatrixFormat.kColwise; P.a_matrix_.start_ = M.indptr; P.a_matrix_.index_ = M.indices; P.a_matrix_.value_ = M.data
            h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); h.passModel(P); h.run(); return h
        h = solve(M, [cost(i) for i in Lv] + [0] * len(qs))
        if h.getModelStatus() == highspy.HighsModelStatus.kOptimal:
            x = h.getSolution().col_value; return 'feas', [i for k, i in enumerate(Lv) if x[k] > 1e-7]
        E = sp.identity(r, format='csc'); h = solve(sp.csc_matrix(sp.hstack([M, E, -E])), [0] * c + [1] * (2 * r)); y = np.array(h.getSolution().row_dual)
        Mi = sp.csc_matrix((np.array(V, dtype=np.int64), (R, C)), shape=(r, c)); bi = b.astype(np.int64)
        for sc in (1, 2, 3, 4, 6, 12, 60, 10**3, 10**5, 10**7):
            z = np.rint(y * sc).astype(np.int64); v = Mi.T @ z; z[0] -= max(0, int(v[:len(Lv)].max()))
            for a, k in enumerate(K):
                w = [int(v[len(Lv) + j]) for j, q in enumerate(qs) if q[0] == k]
                if w: z[1 + a] -= max(0, max(w))
            v = Mi.T @ z
            if v.max() <= 0 and int(z @ bi) > 0:
                return 'inf', {'base': [int(a) for a in z[:1 + len(K)]], 'delta': [[t, q[0], q[1], int(z[k])] for (t, q), k in rid.items() if z[k]]}
        return 'numeric', None


def bounds():
    U = {}
    for (a, b), v in PL.U.items(): U[a, b] = U[b, a] = v
    return U


def sat(a):
    i, spec, tl, work = a
    return i, L.certify(spec, tl, work, '%d_%d' % (os.getpid(), i), 1500)


def prove(work, jobs, tl, m, n, e, prof, maxsec=600, lponly=False):
    os.makedirs(work, exist_ok=True); t0 = time.time()
    log = lambda *a: print('%5.0fs' % (time.time() - t0), *a, flush=True)
    U = bounds()
    try: c = PCell(m, n, e, U, prof)
    except L.TooBig as x: log('too big', x); return None
    dead, done, steps = set(), {}, []; cost = {}; f = lambda i: cost.get(i, 1 + c.cf[i][2])
    lv = c.live(dead); r = c.lp(lv, f); log(m, n, e, prof, 'types', len(c.ty), 'configs', len(c.cf), 'live', len(lv), r[0])
    if lponly and r[0] == 'feas': return len(lv)
    with (Pool(jobs) if r[0] == 'feas' else contextlib.nullcontext()) as P:
        while r[0] == 'feas':
            if time.time() - t0 > maxsec: log('time'); return None
            S = [i for i in r[1] if done.get(i, 0) < tl]
            if not S: log('stuck'); return None
            if len(S) < 2 * jobs: S += sorted((i for i in lv if i not in S and not done.get(i)), key=f)[:2 * jobs - len(S)]
            J = []
            for i in S: done[i] = min(tl, 4 * done[i] if done.get(i) else 10); J.append((i, c.spec(i, lv), done[i], work))
            st = dict(live=len(lv), refuted=[])
            for i, q in P.imap_unordered(sat, J, 1):
                if q['verdict'] == 's VERIFIED UNSAT' and q['rc'] == 20: dead.add(i); st['refuted'].append(dict(config=i, **q))
                elif q['rc'] == 10: log('SAT config', i, c.cf[i]); return None
                else: cost[i] = 1000 * done[i]
            if st['refuted']: steps.append(st)
            lv = c.live(dead); r = c.lp(lv, f); log('dead', len(dead), 'live', len(lv), r[0])
    if r[0] != 'inf': return None
    used = sorted({(min(m - a, n - b), max(m - a, n - b)) for a, b in c._nd if m > a and n > b})
    rec = dict(m=m, n=n, e=e, profile={str(k): v for k, v in prof.items()}, configs=len(c.cf), steps=steps, final_live=len(lv), farkas=r[1], assumes=[[a, b, U[a, b]] for a, b in used], seconds=round(time.time() - t0, 1))
    with open(os.path.join(LEDGER, 'hybrid.jsonl'), 'a') as g: g.write(json.dumps(rec) + '\n')
    log('PROVED'); return rec


def stored():
    p = os.path.join(LEDGER, 'hybrid.jsonl')
    return {(r['m'], r['n'], r['e'], tuple(sorted((int(a), b) for a, b in r['profile'].items()))) for r in map(json.loads, open(p))
            if 'assumes' in r and all(PL.U[a, b] <= v for a, b, v in r['assumes'])} if os.path.exists(p) else set()


def lpjob(a): return prove(*a, lponly=True)


def cell(work, jobs, tl, m, n, maxsec):
    """all profiles of the plan (both orientations are tried by LP; the one with fewer survivors goes to SAT)"""
    best = None
    for p in PL.plan(m, n):
        M, N, E = p['rows'], p['cols'], p['E']; D = stored(); T = []
        for a, _, s in p['profiles']:
            pr = {k: a.count(k) for k in sorted(set(a))}
            if (M, N, E, tuple(sorted(pr.items()))) not in D: T.append(pr)
        with Pool(jobs) as P: R = P.map(lpjob, [(work, 1, tl, M, N, E, pr) for pr in T], 1)
        left = [(r if r else 10**9, pr) for r, pr in zip(R, T) if not isinstance(r, dict)]
        print('CELL', m, n, 'as %dx%d' % (M, N), 'profiles', len(p['profiles']), 'left after LP', len(left), flush=True)
        if best is None or sum(min(r, 10**5) for r, _ in left) < sum(min(r, 10**5) for r, _ in best[3]): best = (M, N, E, left)
        if not left: break
        if max(len(q['profiles']) for q in PL.plan(m, n)) > 80: break      # the other side has far more profiles
    M, N, E, left = best; bad = 0
    for _, pr in sorted(left, key=lambda x: x[0]):
        if prove(work, jobs, tl, M, N, E, pr, maxsec) is None: bad += 1
    print('CELL', m, n, 'ALL PROFILES REFUTED' if not bad else 'OPEN, %d profiles left' % bad, flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'cells':
        for x in sys.argv[6:]: cell(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), *map(int, x.split(',')), int(sys.argv[5]))
    else:
        w, j, tl, m, n, e = sys.argv[1], *map(int, sys.argv[2:7]); prof = {int(a): int(b) for a, b in (x.split(':') for x in sys.argv[7].split(','))}
        prove(w, j, tl, m, n, e, prof, *(map(int, sys.argv[8:9])))
