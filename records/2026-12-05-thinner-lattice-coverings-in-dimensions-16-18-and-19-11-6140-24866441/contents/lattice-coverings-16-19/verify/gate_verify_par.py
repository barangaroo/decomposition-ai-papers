#!/usr/bin/env python3
"""Parallel driver for the clean-room verifier gate_verify.py (same folder), 2026-12-05.

The per-orbit body (steps 1-3: inscribed sphere, triangulation covers P_j,
every supporting facet has a lattice-isometric neighbour on the far side) is
copied unchanged from gate_verify.main and run over orbits with fork-based
multiprocessing.  Helpers (det_adj, check_adj, qform, solve_fr, ldl,
enum_close, theta_bounds) are imported from gate_verify.py itself.
Step 0 (lattice identity) is generalised to two families:
  icj  n m c   : Gram of Z^{n-1} + Z(1/m)1 in basis e_1..e_{n-1},(1/m)1 under I + cJ
  beta17 beta  : Gram of Z^17 + Z(1/6)1 under F = I + (1+beta)J + beta(E_15,15 + E_16,16)
Exit code 0 only if no error was recorded (assert at the end).

Usage: gate_verify_par.py CERT.json[.gz] WORKERS icj n m c
       gate_verify_par.py CERT.json[.gz] WORKERS beta17 beta
"""
import sys, os, time
from fractions import Fraction as Fr
from multiprocessing import get_context

GATE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, GATE)
import gate_verify as GV  # noqa: E402

W = {}


def lattice_gram(mode, args, n):
    if mode == 'icj':
        n_cl, m_cl, c_cl = int(args[0]), int(args[1]), Fr(args[2])
        assert n == n_cl
        B = [[Fr(1) if (i == j and j < n - 1) else Fr(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            B[i][n - 1] = Fr(1, m_cl)
        F = [[Fr(int(i == j)) + c_cl for j in range(n)] for i in range(n)]
        m = m_cl
    elif mode == 'beta17':
        beta = Fr(args[0]); m = 6
        assert n == 17
        B = [[Fr(1) if (i == j and j < n - 1) else Fr(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            B[i][n - 1] = Fr(1, m)
        F = [[Fr(int(i == j)) + (1 + beta) + (beta if (i == j and i in (15, 16)) else 0) for j in range(n)] for i in range(n)]
    else:
        raise SystemExit('unknown mode')
    # Gram = B^T F B
    FB = [[sum(F[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    Gram = [[sum(B[k][i] * FB[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    qF = GV.ldl(F)
    detF = Fr(1)
    for i in range(n):
        detF *= qF[i][i]
    return Gram, detF / m ** 2


def iso_ok(U, t):
    cache = W['iso_cache']
    key = (tuple(map(tuple, U)), tuple(t))
    if key in cache:
        return cache[key]
    Gi = W['Gi']
    ok = all(isinstance(x, int) for row in U for x in row) and all(isinstance(x, int) for x in t)
    if ok:
        Ut = [list(r) for r in zip(*U)]
        ok = GV.matmul_int(GV.matmul_int(Ut, Gi), U) == Gi
        if ok:
            D, _ = GV.det_adj(U)
            ok = abs(D) == 1
    cache[key] = ok
    return ok


def neighbour_set(k, U, t):
    n = W['n']; Vsets = W['Vsets']
    return [tuple(sum(U[i][j] * v[j] for j in range(n)) + t[i] for i in range(n)) for v in Vsets[k]]


def do_orbit(j):
    n = W['n']; G = W['G']; o = W['orbits'][j]; Vsets = W['Vsets']
    W.setdefault('iso_cache', {})
    errors = []
    stats = dict(simplices=0, simplex_facets=0, interior_ok=0, boundary=0, witness_maps_checked=0, listed_facets=0)
    V = Vsets[j]
    idx = {v: i for i, v in enumerate(V)}
    if len(idx) != len(V):
        errors.append('dup vertex orbit %d' % j)
    simp = []
    for s in o['triangulation_z']:
        try:
            simp.append(tuple(idx[tuple(v)] for v in s))
        except KeyError:
            errors.append('simplex vertex not in V orbit %d' % j)
    if not simp:
        return j, None, None, ['empty triangulation %d' % j], stats
    s0 = [V[i] for i in simp[0]]
    w0 = s0[0]
    A = []; b = []
    for w in s0[1:]:
        dv = [w[i] - w0[i] for i in range(n)]
        A.append([2 * sum(dv[a] * G[a][bb] for a in range(n)) for bb in range(n)])
        b.append(GV.qform(G, w) - GV.qform(G, w0))
    cen = GV.solve_fr(A, b)
    r2 = GV.qform(G, [w0[i] - cen[i] for i in range(n)])
    for v in V:
        if GV.qform(G, [v[i] - cen[i] for i in range(n)]) != r2:
            errors.append('vertex off sphere orbit %d' % j)
            break
    fmap = {}
    for si, s in enumerate(simp):
        if len(set(s)) != n + 1:
            errors.append('repeated vertex in simplex orbit %d' % j)
        for a in range(n + 1):
            key = frozenset(s[:a] + s[a + 1:])
            fmap.setdefault(key, []).append((si, s[a]))
    recs = []
    for Fc in o['facets']:
        recs.append((frozenset(Fc['facet_vertex_indices']), Fc['neighbor_orbit'], Fc['witness_U'], Fc['witness_t']))
    stats['listed_facets'] += len(recs)
    rec_by_vertex = {}
    for ri, r in enumerate(recs):
        for v in r[0]:
            rec_by_vertex.setdefault(v, []).append(ri)
    rec_exact = {r[0]: ri for ri, r in enumerate(recs)}
    for si, s in enumerate(simp):
        stats['simplices'] += 1
        Wv = [V[i] for i in s]
        w0 = Wv[0]
        M = [[Wv[col + 1][row] - w0[row] for col in range(n)] for row in range(n)]
        D, Ad = GV.det_adj(M)
        if D == 0 or Ad is None or not GV.check_adj(M, D, Ad):
            errors.append('degenerate/adj fail orbit %d simplex %d' % (j, si))
            continue
        sg = 1 if D > 0 else -1
        colsum = [sum(Ad[r][cc] for r in range(n)) for cc in range(n)]
        rows = [[-x for x in colsum]] + Ad

        def lam1(p, a, rows=rows, w0=w0, D=D, sg=sg):
            dp = [p[i] - w0[i] for i in range(n)]
            v = sum(x * y for x, y in zip(rows[a], dp))
            if a == 0:
                v += D
            return sg * v
        LV = [[lam1(v, a) for a in range(n + 1)] for v in V]
        for a in range(n + 1):
            stats['simplex_facets'] += 1
            key = frozenset(s[:a] + s[a + 1:])
            partners = [ap for (sj, ap) in fmap[key] if sj != si]
            if any(LV[ap][a] < 0 for ap in partners):
                stats['interior_ok'] += 1
                continue
            if any(LV[iv][a] < 0 for iv in range(len(V))):
                errors.append('facet neither interior-paired nor supporting: orbit %d simplex %d facet %d' % (j, si, a))
                continue
            stats['boundary'] += 1
            ri = rec_exact.get(key)
            cands = [ri] if ri is not None else []
            if not cands:
                first = next(iter(key))
                cands = [r for r in rec_by_vertex.get(first, []) if key <= recs[r][0]]
            good = False
            for ri in cands:
                fs, kk, U, t = recs[ri]
                if not iso_ok(U, t):
                    errors.append('witness not a lattice isometry orbit %d rec %d' % (j, ri))
                    continue
                N = neighbour_set(kk, U, t)
                Nset = set(N)
                if not all(V[v] in Nset for v in key):
                    continue
                vals = [lam1(u, a) for u in N]
                if all(x <= 0 for x in vals) and any(x < 0 for x in vals):
                    good = True
                    stats['witness_maps_checked'] += 1
                    break
            if not good:
                errors.append('no valid neighbour for boundary facet orbit %d simplex %d facet %d (cands %d)' % (j, si, a, len(cands)))
        if len(errors) > 50:
            break
    return j, r2, cen, errors, stats


def main():
    path, workers, mode, args = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4:]
    t0 = time.time()
    d = GV.load(path)
    n = d['dim']
    G = [[Fr(x, d['G_den']) for x in row] for row in d['G_num']]
    errors = []
    Gram, det_expected = lattice_gram(mode, args, n)
    lattice_ok = (Gram == G)
    if not lattice_ok:
        errors.append('Gram mismatch with family %s %s' % (mode, args))
    q = GV.ldl(G)
    detG = Fr(1)
    for i in range(n):
        detG *= q[i][i]
    print('load %.0fs; lattice identity (%s %s): %s  det G = %s  expected %s' % (time.time() - t0, mode, args, lattice_ok, detG, det_expected), flush=True)
    if detG != det_expected:
        errors.append('det mismatch')
    orbits = d['polytope_orbits']
    for k, o in enumerate(orbits):
        if o.get('orbit_id', k) != k:
            errors.append('orbit id order %d' % k)
    W.update(n=n, G=G, Gi=d['G_num'], orbits=orbits, Vsets=[[tuple(v) for v in o['vertices_z']] for o in orbits])
    # largest orbits first for load balance
    order = sorted(range(len(orbits)), key=lambda j: -len(orbits[j]['triangulation_z']))
    R2 = [None] * len(orbits); centres = [None] * len(orbits)
    tot = dict(simplices=0, simplex_facets=0, interior_ok=0, boundary=0, witness_maps_checked=0, listed_facets=0)
    done = 0
    import gc; gc.freeze()
    with get_context('fork').Pool(workers) as pool:
        for j, r2, cen, errs, st in pool.imap_unordered(do_orbit, order, chunksize=1):
            R2[j] = r2; centres[j] = cen; errors.extend(errs)
            for k in tot:
                tot[k] += st[k]
            done += 1
            if done % 50 == 0 or done == len(orbits):
                print('orbits %d/%d simplices %d t=%.0fs errors %d' % (done, len(orbits), tot['simplices'], time.time() - t0, len(errors)), flush=True)
    if any(r is None for r in R2):
        errors.append('orbit without radius')
    R2max = max(r for r in R2 if r is not None)
    deep = [j for j, r in enumerate(R2) if r == R2max]
    print('stats', tot, flush=True)
    print('R2max =', R2max, float(R2max), 'deep orbits', deep, flush=True)
    jd = deep[0]
    pts, nodes = GV.enum_close(q, centres[jd], R2max)
    inside = [p for p in pts if p[0] < R2max]
    on = [p for p in pts if p[0] == R2max]
    Vd = set(W['Vsets'][jd])
    print('deep centre orbit %d: Q < R2: %d, on sphere: %d (orbit vertices %d, equal %s), nodes %d'
          % (jd, len(inside), len(on), len(Vd), set(p[1] for p in on) == Vd, nodes), flush=True)
    if inside:
        errors.append('deep sphere not empty')
    pts0, _ = GV.enum_close(q, [Fr(0)] * n, Fr(2))
    norms = sorted(p[0] for p in pts0 if p[0] > 0)
    l1 = norms[0]; kiss = sum(1 for x in norms if x == l1)
    print('lambda1^2 =', l1, 'kissing =', kiss, flush=True)
    lo, hi = GV.theta_bounds(n, R2max, detG)
    print('Theta in [%s, %s]' % (format(float(lo), '.15f'), format(float(hi), '.15f')))
    print('ERRORS', len(errors))
    for e in errors[:20]:
        print('  ', e)
    print('VERDICT', 'PASS' if not errors else 'FAIL', 'time %.1fs' % (time.time() - t0), flush=True)
    assert not errors, 'verification failed'


if __name__ == '__main__':
    main()
