#!/usr/bin/env python3
"""Profile pairs: the column profile AND the row profile of G are fixed (README.md, 'Profile pairs').
Usage: pairs.py WORK JOBS TL MAXSEC m,n ...      results: pairs.jsonl"""
import itertools, json, os, subprocess, sys, time
from multiprocessing import Pool
import numpy as np, highspy, scipy.sparse as sp
import th_local as L, plan as PL, hybrid as H
HERE = H.HERE; OUT = os.path.join(H.LEDGER, 'pairs.jsonl')
norm = lambda p: tuple(sorted((int(a), int(b)) for a, b in dict(p).items()))


class RCell(H.PCell):
    """PCell with the row degrees fixed as well: rprof {degree: number of rows}"""
    """rprof = {} : row degrees not fixed (one-sided, but with the stronger CNF)"""
    def __init__(s, m, n, e, U, prof, rprof, **k):
        if not rprof: s.rprof = {}; s._rs = []; super().__init__(m, n, e, U, prof, **k); return
        s.rprof = dict(rprof); s._rs = sorted(s.rprof); assert sum(s.rprof.values()) == m and sum(a * b for a, b in s.rprof.items()) == e
        super().__init__(m, n, e, U, prof, **k)

    @property
    def ds(s): return s._d
    @ds.setter
    def ds(s, v): s._d = [d for d in v if d in s.rprof] if s.rprof else list(v)

    def fits(s, f):
        if not s.rprof: return super().fits(f)
        use = {s.ty[f[0]][0]: 1}                            # rows at distance 0 and 2 are distinct
        for q in f[1]:
            g = s.members(q); g.remove(f[0])
            for u in g: d = s.ty[u][0]; use[d] = use.get(d, 0) + 1
        return all(v <= s.rprof[d] for d, v in use.items()) and super().fits(f)

    def spec(s, i, lv):
        t = super().spec(i, lv).split('\n'); ids = sorted({s.cf[x][0] for x in lv}); pos = 1 + s.m + 6
        ks = list(map(int, t[pos].split()))[1:]; p = pos + 2 + len(ids) + 2; nb = int(t[p])
        g = [[a for a, u in enumerate(ids) if s.ty[u][0] == d] for d in s._rs]
        ins = [' '.join(str(s.prof[k]) for k in ks), str(len(g))] + ['%d %d %s' % (s.rprof[d], len(x), ' '.join(map(str, x))) for d, x in zip(s._rs, g)]
        fb = s.under_parent(i, lv, {u: x for x, u in enumerate(ids)})
        ins += [str(len(fb))] + ['%d %d %s' % (j, len(b), ' '.join(map(str, b))) for j, b in fb]
        return '\n'.join(t[:p + 1 + nb] + ins + t[p + 1 + nb:])

    def under_parent(s, i, lv, pos):
        """columns at distance 3 (numbered as in th_local.spec): a row of type u on the root column q0 has a live configuration (u, q0, q, ..),
        so its further column of size k has a type q from such a configuration.  Returns forbidden multisets (size <= 3) per column."""
        t, ch, _ = s.cf[i]; j = len(ch); out = []; memo = {}
        if getattr(s, '_byt', (None,))[0] is not lv:
            by = {}
            for x in lv: by.setdefault(s.cf[x][0], []).append(s.cf[x][1])
            s._byt = (lv, by)
        for q0 in ch:
            g = s.members(q0); g.remove(t)
            for u in g:
                o = list(s.ty[u][1]); o.remove(q0[0])
                for k in o:
                    if (u, q0, k) not in memo:
                        al = set()
                        for c in s._byt[1].get(u, ()):
                            if q0 in c:
                                r = list(c); r.remove(q0); al |= {q for q in r if q[0] == k}
                        sub = {z: set() for z in (1, 2, 3)}
                        for q in al:
                            m = sorted(pos[x] for x in s.members(q))
                            for z in (1, 2, 3): sub[z] |= set(itertools.combinations(m, z))
                        bad = []
                        for z in range(1, min(3, k) + 1):
                            for b in itertools.combinations_with_replacement(range(len(pos)), z):
                                if b not in sub[z] and (z == 1 or all(x in sub[z - 1] for x in itertools.combinations(b, z - 1))): bad.append(b)
                        memo[u, q0, k] = bad
                    out += [(j, b) for b in memo[u, q0, k]]; j += 1
        return out

    def lp(s, lv, cost):
        if not s.rprof: return super().lp(lv, cost)
        if not lv: return 'inf', 'no live configuration'
        D, K = s._rs, s._ks; qs = sorted({q for i in lv for q in s.cf[i][1]}); rid = {}; b0 = len(D) + len(K); r = b0
        for q in qs:
            for t in sorted(set(s.members(q))): rid[t, q] = r; r += 1
        R, C, V, c = [], [], [], 0
        for i in lv:
            t, ch, _ = s.cf[i]; R.append(D.index(s.ty[t][0])); C.append(c); V.append(1)
            for q in ch: R.append(rid[t, q]); C.append(c); V.append(1)
            c += 1
        for q in qs:
            R.append(len(D) + K.index(q[0])); C.append(c); V.append(1); g = s.members(q)
            for t in set(g): R.append(rid[t, q]); C.append(c); V.append(-g.count(t))
            c += 1
        b = np.zeros(r); b[:b0] = [s.rprof[d] for d in D] + [s.prof[k] for k in K]
        grp = [D.index(s.ty[s.cf[i][0]][0]) for i in lv] + [len(D) + K.index(q[0]) for q in qs]
        M = sp.csc_matrix((np.array(V, float), (R, C)), shape=(r, c))

        def solve(M, cost):
            k = M.shape[1]; P = highspy.HighsLp(); P.num_col_ = k; P.num_row_ = r; P.col_cost_ = np.array(cost, float)
            P.col_lower_ = np.zeros(k); P.col_upper_ = np.full(k, L.INF); P.row_lower_ = b; P.row_upper_ = b
            P.a_matrix_.format_ = highspy.MatrixFormat.kColwise; P.a_matrix_.start_ = M.indptr; P.a_matrix_.index_ = M.indices; P.a_matrix_.value_ = M.data
            h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1); h.passModel(P); h.run(); return h
        h = solve(M, [cost(i) for i in lv] + [0] * len(qs))
        if h.getModelStatus() == highspy.HighsModelStatus.kOptimal:
            x = h.getSolution().col_value; return 'feas', [i for k, i in enumerate(lv) if x[k] > 1e-7]
        E = sp.identity(r, format='csc'); h = solve(sp.csc_matrix(sp.hstack([M, E, -E])), [0] * c + [1] * (2 * r)); y = np.array(h.getSolution().row_dual)
        Mi = sp.csc_matrix((np.array(V, dtype=np.int64), (R, C)), shape=(r, c)); bi = b.astype(np.int64)
        for sc in (1, 2, 3, 4, 6, 12, 60, 10**3, 10**5, 10**7):
            z = np.rint(y * sc).astype(np.int64); v = Mi.T @ z; mx = {}
            for g, x in zip(grp, v): mx[g] = max(mx.get(g, 0), int(x))
            for g, x in mx.items(): z[g] -= x
            if (Mi.T @ z).max() <= 0 and int(z @ bi) > 0:
                return 'inf', {'rows': [int(a) for a in z[:len(D)]], 'cols': [int(a) for a in z[len(D):b0]], 'delta': [[t, q[0], q[1], int(z[k])] for (t, q), k in rid.items() if z[k]]}
        return 'numeric', None


def encode(spec): return subprocess.run([os.path.join(HERE, 'pair_enc')], input=spec.encode(), capture_output=True, check=True).stdout
L.encode = encode                                            # used by th_local.certify in this process only
sat = H.sat


def stored(): return {(r['m'], r['n'], r['e'], norm(r['profile']), norm(r['rprofile'])) for r in map(json.loads, open(OUT)) if all(PL.U[a, b] <= v for a, b, v in r['assumes'])} if os.path.exists(OUT) else set()


def prove(a, P=None, jobs=0, tl=0, maxsec=0, work=''):
    """P None: LP only; returns the record, or the number of live configurations if feasible, or None if too big"""
    m, n, e, prof, rprof = a; t0 = time.time(); U = H.bounds()
    try: c = RCell(m, n, e, U, prof, rprof, **({} if P else dict(lim_cfg=1e5)))
    except L.TooBig: return None
    dead, done, order, cost = set(), {}, [], {}; f = lambda i: cost.get(i, 1 + c.cf[i][2]); lv = c.live(dead); r = c.lp(lv, f)
    log = lambda *x: print('%5.0fs' % (time.time() - t0), *x, flush=True)
    if P: log(m, n, e, prof, rprof, 'configs', len(c.cf), 'live', len(lv), r[0])
    if r[0] == 'feas' and not P: return len(lv)
    run = {}
    # checkpoint: refutations of an unfinished attempt with the same inputs (each is a checked CNF under the live set after refuted[:after])
    ck = os.path.join(H.LEDGER, 'partial', '%d_%d_%d_%s_%s.json' % (m, n, e, '-'.join('%d.%d' % x for x in norm(prof)), '-'.join('%d.%d' % x for x in norm(rprof))))
    ident = dict(configs=len(c.cf), live0=len(lv), assumes=[[x, y, U[x, y]] for x, y in sorted({(min(m - x, n - y), max(m - x, n - y)) for x, y in c._nd if m > x and n > y})])
    if P and os.path.exists(ck):
        old = json.load(open(ck))
        if old['ident'] == ident:
            order = old['refuted']; dead = {q['config'] for q in order}; lv = c.live(dead); r = c.lp(lv, f); log('resumed with', len(dead), 'refutations, live', len(lv), r[0])

    inball = {}                                              # row types met within distance 2 of the root, per configuration

    def greedy():
        """order only (no effect on soundness): the row type whose complete refutation kills most other configurations per one still to refute"""
        own, hit = {}, {}
        for i in lv:
            own.setdefault(c.cf[i][0], []).append(i)
            if i not in inball: inball[i] = {u for q in c.cf[i][1] for u in s_members(q)}
            for t in inball[i]: hit[t] = hit.get(t, 0) + 1
        best = None
        for t, L_ in own.items():
            if any(done.get(i, 0) >= tl for i in L_): continue
            y = (hit.get(t, 0) - len(L_)) / len(L_)
            if best is None or y > best[0]: best = (y, L_)
        return sorted((i for i in best[1] if i not in run), key=f) if best else []
    s_members = c.members

    def save():
        os.makedirs(os.path.dirname(ck), exist_ok=True); json.dump(dict(ident=ident, refuted=order), open(ck + '.tmp', 'w')); os.replace(ck + '.tmp', ck)
    while r[0] == 'feas':                                    # continuous: every CNF uses the live set at its submission
        if time.time() - t0 > maxsec: log('time'); save(); break
        S = greedy() + [i for i in r[1] if done.get(i, 0) < tl and i not in run]; S = list(dict.fromkeys(S))
        if len(run) + len(S) < jobs: S += sorted((i for i in lv if i not in S and i not in run and not done.get(i)), key=f)[:jobs - len(run) - len(S)]
        for i in S[:max(0, jobs - len(run))]:
            done[i] = min(tl, 4 * done[i] if done.get(i) else 10); run[i] = (len(order), P.apply_async(sat, ((i, c.spec(i, lv), done[i], work),)))
        if not run: log('stuck'); save(); break
        fin = [i for i in run if run[i][1].ready()]
        if not fin: time.sleep(.05); continue
        ch = False
        for i in fin:
            k, x = run.pop(i); q = x.get()[1]
            if q['verdict'] == 's VERIFIED UNSAT' and q['rc'] == 20: dead.add(i); order.append(dict(config=i, after=k, **q)); ch = True   # used order[:after]
            elif q['rc'] == 10: log('SAT config', i, c.cf[i]); return None
            else: cost[i] = 1000 * done[i]; ch = True
        if ch: lv = c.live(dead); r = c.lp(lv, f)
        if ch and len(order) % 5 == 0: save()
        if ch and len(order) % 10 == 0: log('dead', len(dead), 'live', len(lv), r[0])
    for _, x in run.values(): x.wait()                        # let the last solvers finish (results unused)
    if r[0] != 'inf': return None
    used = sorted({(min(m - x, n - y), max(m - x, n - y)) for x, y in c._nd if m > x and n > y})
    rec = dict(m=m, n=n, e=e, profile=norm(prof), rprofile=norm(rprof), configs=len(c.cf), refuted=order, final_live=len(lv), farkas=r[1], assumes=[[x, y, U[x, y]] for x, y in used], seconds=round(time.time() - t0, 1))
    if P: log('PROVED')
    return rec


def one_side(p):
    """profiles of p not refuted by the one-sided hybrid (recorded or by LP now)"""
    D = H.stored(); S = stored(); M, N, E = p['rows'], p['cols'], p['E']; out = []
    for a, _, _ in p['profiles']:
        pr = {k: a.count(k) for k in sorted(set(a))}
        if (M, N, E, norm(pr)) not in D and (M, N, E, norm(pr), ()) not in S: out.append(pr)
    return M, N, E, out


def lpone(a):
    M, N, E, pr = a
    try: r = H.prove('/tmp', 1, 1, M, N, E, pr, lponly=True)
    except Exception as x: return repr(x)
    return 'dead' if isinstance(r, dict) else 'left'


def cell(work, jobs, tl, maxsec, m, n):
    os.makedirs(work, exist_ok=True); sides = []
    with Pool(jobs) as P:
        for p in PL.plan(m, n):
            M, N, E, pr = one_side(p)
            if len(p['profiles']) > 60: sides.append((M, N, E, pr)); print('CELL', m, n, '%dx%d' % (M, N), 'one-sided LP skipped,', len(pr), 'profiles', flush=True); continue
            R = P.map(lpone, [(M, N, E, x) for x in pr], 1)
            sides.append((M, N, E, [x for x, r in zip(pr, R) if r != 'dead']))
            print('CELL', m, n, '%dx%d' % (M, N), 'profiles', len(p['profiles']), 'left', len(sides[-1][3]), flush=True)
            if len(sides) == 1:                               # one-sided elimination with the stronger CNF
                for x in list(sides[0][3]):
                    r = prove((M, N, E, x, {}), P, jobs, tl, maxsec, work)
                    if r: open(OUT, 'a').write(json.dumps(r) + '\n'); sides[0][3].remove(x)
                if not sides[0][3]: print('CELL', m, n, 'ALL COLUMN PROFILES REFUTED', flush=True); return
        if len(sides) == 1: sides.append(sides[0])
        (M, N, E, A), (_, _, _, B) = sides; D = stored(); J = [(M, N, E, a, b) for a in A for b in B if (M, N, E, norm(a), norm(b)) not in D]
        if M == N: J = [j for j in J if norm(j[3]) <= norm(j[4])]     # transpose symmetry
        R = P.map(prove, J, 1); left = []
        with open(OUT, 'a') as g:
            for j, r in zip(J, R):
                if isinstance(r, dict): g.write(json.dumps(r) + '\n')
                else: left.append((r or 10**9, j))
        print('CELL', m, n, 'pairs', len(J), 'left after LP', len(left), flush=True); bad = 0
        for _, j in sorted(left, key=lambda x: x[0]):
            r = prove(j, P, jobs, tl, maxsec, work)
            if r is None: bad += 1
            else: open(OUT, 'a').write(json.dumps(r) + '\n')
    print('CELL', m, n, 'ALL PAIRS REFUTED' if not bad else 'OPEN, %d pairs left' % bad, flush=True)


if __name__ == '__main__':
    for x in sys.argv[5:]: cell(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), *map(int, x.split(',')))
