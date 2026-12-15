#!/usr/bin/env python3
"""Clean-room exact verifier (gate referee, 2026-12-02).

Written from the certificate's data layout only; the lab verifiers and the
earlier referee scripts were not read.

Usage: python3 -I gate_verify.py CERT.json n m c   (c as a fraction, e.g. 4/5)

Mathematical route (all arithmetic in Python integers / Fractions):

 0. Lattice: coordinates z are taken in the basis b_i = e_i (i < n),
    b_n = (1/m)(1,...,1) of L = Z^n + Z(1/m)1, which generates L because
    e_n = m b_n - sum_{i<n} b_i.  We rebuild Gram = B^T (I + cJ) B ourselves
    and require it to equal the certificate's G exactly.
 1. For every orbit representative P_j (vertex list V_j): compute the exact
    circumcentre c_j and R_j^2 from one simplex and require every vertex of
    V_j to lie on that sphere.  Every simplex of the triangulation must use
    vertices of V_j and be non-degenerate.
 2. Inside P_j: every facet of every simplex either has a partner simplex of
    the same triangulation on the strictly opposite side, or its hyperplane
    supports P_j (all of V_j weakly on the simplex side).  Then the simplices
    cover P_j (generic-segment argument inside the convex P_j).
 3. Across P_j: for every supporting simplex facet f, some listed facet record
    of P_j contains f's vertices; its witness (M, t) must be a lattice
    isometry (M integer, |det M| = 1, M^T G M = G, t integer) and the image
    N = M V_k + t of the neighbour orbit must contain f's vertices and lie
    weakly on the opposite side of aff(f).  With 2 this gives a locally finite
    family of polytopes (all images of the P_j under lattice isometries) in
    which every generic segment can be continued, so the family covers R^n.
 4. For x in a polytope inscribed in a sphere (c, R): sum_v lam_v Q(x-v)
    = R^2 - Q(x-c) <= R^2, so mu(L) <= max_j R_j.
 5. Lower bound: exact Fincke-Pohst enumeration around the deepest centre
    shows no lattice point at Q-distance < R^2, so mu(L)^2 = max R_j^2.
 6. Theta = kappa_n mu^n / sqrt(det G), enclosed with rational bounds on pi.
"""
import json, sys, time, gzip
from fractions import Fraction as Fr
from math import isqrt


def load(path):
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as fh:
        return json.load(fh)


def matmul_int(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def det_adj(M):
    """Integer matrix M (n x n, list of lists).  Returns (D, A) with
    M A = D I, computed by fraction-free Gauss-Jordan; the identity is then
    checked exactly by the caller, so correctness does not rest on this code."""
    n = len(M)
    W = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    prev = 1
    sign = 1
    for k in range(n):
        if W[k][k] == 0:
            for r in range(k + 1, n):
                if W[r][k] != 0:
                    W[k], W[r] = W[r], W[k]
                    sign = -sign
                    break
            else:
                return 0, None
        pk = W[k][k]
        rowk = W[k]
        for i in range(n):
            if i == k:
                continue
            ri = W[i]
            a = ri[k]
            W[i] = [(pk * x - a * y) // prev for x, y in zip(ri, rowk)]
        # row k itself must be scaled consistently: rows i != k now carry the
        # factor pk/prev; keep row k as is (standard Bareiss-Jordan form).
        prev = pk
    D = W[n - 1][n - 1]
    # After fraction-free Gauss-Jordan every diagonal entry equals D (up to the
    # row scaling of earlier pivot rows); recover A row by row exactly.
    A = []
    for i in range(n):
        d = W[i][i]
        row = [Fr(x * D, d) for x in W[i][n:]]
        if any(r.denominator != 1 for r in row):
            raise ValueError('non-integral adjugate row')
        A.append([int(r) for r in row])
    return D, A


def check_adj(M, D, A):
    n = len(M)
    P = matmul_int(M, A)
    for i in range(n):
        for j in range(n):
            if P[i][j] != (D if i == j else 0):
                return False
    return True


def qform(G, x):
    return sum(G[i][j] * x[i] * x[j] for i in range(len(x)) for j in range(len(x)))


def solve_fr(A, b):
    n = len(A)
    W = [list(map(Fr, A[i])) + [Fr(b[i])] for i in range(n)]
    for k in range(n):
        p = next(r for r in range(k, n) if W[r][k] != 0)
        W[k], W[p] = W[p], W[k]
        inv = 1 / W[k][k]
        W[k] = [x * inv for x in W[k]]
        for i in range(n):
            if i != k and W[i][k] != 0:
                f = W[i][k]
                W[i] = [x - f * y for x, y in zip(W[i], W[k])]
    return [W[i][n] for i in range(n)]


def ldl(G):
    n = len(G)
    q = [[Fr(0)] * n for _ in range(n)]
    A = [[Fr(G[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        q[i][i] = A[i][i]
        if q[i][i] <= 0:
            raise ValueError('G not positive definite')
        for j in range(i + 1, n):
            q[i][j] = A[i][j] / q[i][i]
        for j in range(i + 1, n):
            for k in range(j, n):
                A[j][k] -= q[i][j] * A[i][k]
                A[k][j] = A[j][k]
    return q  # Q(y) = sum_i q_ii (y_i + sum_{j>i} q_ij y_j)^2


def enum_close(q, c, bound, strict_only=False):
    """All integer z with Q(z - c) <= bound (exact).  Returns list of (Q, z)."""
    n = len(q)
    out = []
    nodes = [0]
    z = [0] * n

    def rec(i, rem):
        nodes[0] += 1
        # centre for coordinate i
        s = Fr(0)
        for j in range(i + 1, n):
            s += q[i][j] * (z[j] - c[j])
        cen = c[i] - s
        qi = q[i][i]
        # integer range: qi (zi - cen)^2 <= rem
        lo = cen.__floor__()
        cand = []
        k = lo
        while qi * (k - cen) ** 2 <= rem:
            cand.append(k)
            k -= 1
        k = lo + 1
        while qi * (k - cen) ** 2 <= rem:
            cand.append(k)
            k += 1
        for k in cand:
            z[i] = k
            r2 = rem - qi * (k - cen) ** 2
            if i == 0:
                out.append((bound - r2, tuple(z)))
            else:
                rec(i - 1, r2)
        z[i] = 0

    rec(n - 1, Fr(bound))
    return out, nodes[0]


# rational enclosure of pi (first 60 digits; Machin cross-check below)
PI_DIGITS = '3141592653589793238462643383279502884197169399375105820974944'


def pi_bounds():
    D = len(PI_DIGITS) - 1
    lo = Fr(int(PI_DIGITS), 10 ** D)
    hi = lo + Fr(1, 10 ** D)
    # independent check by Machin's formula with integer arithmetic
    P = 10 ** (D + 10)

    def arctan_inv(x):
        s, t, k, sg = 0, P // x, 1, 1
        while t:
            s += sg * (t // k)
            t //= x * x
            k += 2
            sg = -sg
        return s
    pim = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    assert abs(Fr(pim, P) - lo) < Fr(1, 10 ** (D - 2)), 'pi digits mismatch'
    return lo, hi


def theta_bounds(n, R2, det):
    """Theta = kappa_n R^n / sqrt(det); returns rational lo, hi."""
    from math import factorial
    plo, phi = pi_bounds()
    # Theta^2 = kappa_n^2 R2^n / det
    if n % 2 == 0:
        h = n // 2
        k2lo, k2hi = plo ** n / factorial(h) ** 2, phi ** n / factorial(h) ** 2
    else:
        h = (n - 1) // 2   # kappa_n = 2^{h+1} pi^h / n!!
        dfact = 1
        for i in range(1, n + 1, 2):
            dfact *= i
        k2lo = Fr(4 ** (h + 1)) * plo ** (2 * h) / dfact ** 2
        k2hi = Fr(4 ** (h + 1)) * phi ** (2 * h) / dfact ** 2
    t2lo, t2hi = k2lo * R2 ** n / det, k2hi * R2 ** n / det
    S = 10 ** 40
    lo = Fr(isqrt((t2lo * S * S).__floor__()), S)
    hi = Fr(isqrt((t2hi * S * S).__ceil__()) + 1, S)
    return lo, hi


def main():
    path, n_cl, m_cl, c_cl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), Fr(sys.argv[4])
    t0 = time.time()
    d = load(path)
    n = d['dim']
    assert n == n_cl
    G = [[Fr(x, d['G_den']) for x in row] for row in d['G_num']]
    errors = []
    # --- 0. lattice identity
    B = [[Fr(1) if (i == j and j < n - 1) else Fr(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        B[i][n - 1] = Fr(1, m_cl)
    Gram = [[sum(B[a][i] * B[a][j] for a in range(n)) + c_cl * sum(B[a][i] for a in range(n)) * sum(B[a][j] for a in range(n))
             for j in range(n)] for i in range(n)]
    lattice_ok = (Gram == G)
    if not lattice_ok:
        errors.append('Gram mismatch with L_{%d,%d}(%s)' % (n, m_cl, c_cl))
    q = ldl(G)
    detG = Fr(1)
    for i in range(n):
        detG *= q[i][i]
    det_expected = (1 + n * c_cl) / m_cl ** 2
    print('lattice identity (basis e_1..e_{n-1},(1/m)1):', lattice_ok, ' det G =', detG, ' (1+nc)/m^2 =', det_expected, flush=True)
    if detG != det_expected:
        errors.append('det mismatch')
    # integer Gram for isometry checks
    Gi = d['G_num']
    orbits = d['polytope_orbits']
    for k, o in enumerate(orbits):
        if o.get('orbit_id', k) != k:
            errors.append('orbit id order %d' % k)
    Vsets = [[tuple(v) for v in o['vertices_z']] for o in orbits]
    R2 = []
    centres = []
    stats = dict(simplices=0, simplex_facets=0, interior_ok=0, boundary=0, witness_maps_checked=0, listed_facets=0)
    iso_cache = {}

    def iso_ok(U, t):
        key = (tuple(map(tuple, U)), tuple(t))
        if key in iso_cache:
            return iso_cache[key]
        ok = all(isinstance(x, int) for row in U for x in row) and all(isinstance(x, int) for x in t)
        if ok:
            # map: z -> U z + t (column convention). U^T G U = G
            Ut = [list(r) for r in zip(*U)]
            ok = matmul_int(matmul_int(Ut, Gi), U) == Gi
            if ok:
                D, _ = det_adj(U)
                ok = abs(D) == 1
        iso_cache[key] = ok
        return ok

    neigh_cache = {}

    def neighbour_set(k, U, t):
        key = (k, tuple(map(tuple, U)), tuple(t))
        r = neigh_cache.get(key)
        if r is None:
            r = [tuple(sum(U[i][j] * v[j] for j in range(n)) + t[i] for i in range(n)) for v in Vsets[k]]
            neigh_cache[key] = r
        return r

    for j, o in enumerate(orbits):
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
            errors.append('empty triangulation %d' % j)
            continue
        # circumcentre from first simplex
        s0 = [V[i] for i in simp[0]]
        w0 = s0[0]
        A = []
        b = []
        for w in s0[1:]:
            dv = [w[i] - w0[i] for i in range(n)]
            A.append([2 * sum(dv[a] * G[a][bb] for a in range(n)) for bb in range(n)])
            b.append(qform(G, w) - qform(G, w0))
        cen = solve_fr(A, b)
        r2 = qform(G, [w0[i] - cen[i] for i in range(n)])
        for v in V:
            if qform(G, [v[i] - cen[i] for i in range(n)]) != r2:
                errors.append('vertex off sphere orbit %d' % j)
                break
        R2.append(r2)
        centres.append(cen)
        # facet -> list of (simplex id, apex vertex id)
        fmap = {}
        for si, s in enumerate(simp):
            if len(set(s)) != n + 1:
                errors.append('repeated vertex in simplex orbit %d' % j)
            for a in range(n + 1):
                key = frozenset(s[:a] + s[a + 1:])
                fmap.setdefault(key, []).append((si, s[a]))
        # listed facet records
        recs = []
        for F in o['facets']:
            fs = frozenset(F['facet_vertex_indices'])
            kk = F['neighbor_orbit']
            U, t = F['witness_U'], F['witness_t']
            recs.append((fs, kk, U, t))
        stats['listed_facets'] += len(recs)
        rec_by_vertex = {}
        for ri, r in enumerate(recs):
            for v in r[0]:
                rec_by_vertex.setdefault(v, []).append(ri)
        rec_exact = {r[0]: ri for ri, r in enumerate(recs)}
        rec_done = {}
        Vm = V
        for si, s in enumerate(simp):
            stats['simplices'] += 1
            W = [V[i] for i in s]
            w0 = W[0]
            M = [[W[col + 1][row] - w0[row] for col in range(n)] for row in range(n)]
            D, Ad = det_adj(M)
            if D == 0 or Ad is None or not check_adj(M, D, Ad):
                errors.append('degenerate/adj fail orbit %d simplex %d' % (j, si))
                continue
            sg = 1 if D > 0 else -1

            colsum = [sum(Ad[r][cc] for r in range(n)) for cc in range(n)]
            rows = [[-x for x in colsum]] + Ad   # affine part: D for row 0, 0 otherwise

            def lam1(p, a):
                """sg*D*lambda_a(p); the simplex lies on the side >= 0."""
                dp = [p[i] - w0[i] for i in range(n)]
                v = sum(x * y for x, y in zip(rows[a], dp))
                if a == 0:
                    v += D
                return sg * v

            def lam(p):
                return [lam1(p, a) for a in range(n + 1)]
            LV = [lam(v) for v in V]

            for a in range(n + 1):
                stats['simplex_facets'] += 1
                key = frozenset(s[:a] + s[a + 1:])
                partners = [ap for (sj, ap) in fmap[key] if sj != si]
                ok = False
                for ap in partners:
                    if LV[ap][a] < 0:
                        ok = True
                        break
                if ok:
                    stats['interior_ok'] += 1
                    continue
                # must be a supporting hyperplane of P_j
                if any(LV[iv][a] < 0 for iv in range(len(V))):
                    errors.append('facet neither interior-paired nor supporting: orbit %d simplex %d facet %d' % (j, si, a))
                    continue
                stats['boundary'] += 1
                # find listed facet record containing key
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
        if j % 25 == 0 or len(simp) > 5000:
            print('orbit %d/%d verts %d simplices %d R2 %s  t=%.0fs errors %d' % (j, len(orbits), len(V), len(simp), r2, time.time() - t0, len(errors)), flush=True)
        if len(errors) > 50:
            break
    R2max = max(R2)
    deep = [j for j, r in enumerate(R2) if r == R2max]
    print('stats', stats, flush=True)
    print('R2max =', R2max, float(R2max), 'deep orbits', deep, flush=True)
    # --- 5. lower bound at the deepest centre
    jd = deep[0]
    pts, nodes = enum_close(q, centres[jd], R2max)
    inside = [p for p in pts if p[0] < R2max]
    on = [p for p in pts if p[0] == R2max]
    Vd = set(Vsets[jd])
    print('deep centre orbit %d: lattice points with Q < R2: %d, on sphere: %d (orbit vertices %d, equal sets %s), nodes %d'
          % (jd, len(inside), len(on), len(Vd), set(p[1] for p in on) == Vd, nodes), flush=True)
    if inside:
        errors.append('deep sphere not empty')
    # minimum norm (context only)
    pts0, nodes0 = enum_close(q, [Fr(0)] * n, Fr(2))
    norms = sorted(p[0] for p in pts0 if p[0] > 0)
    l1 = norms[0]
    kiss = sum(1 for x in norms if x == l1)
    print('lambda1^2 =', l1, 'kissing =', kiss, flush=True)
    lo, hi = theta_bounds(n, R2max, detG)
    print('Theta in [%s, %s]' % (format(float(lo), '.15f'), format(float(hi), '.15f')))
    S = 10 ** 30
    print('Theta*1e30 in [%d, %d]' % ((lo * S).__floor__(), (hi * S).__ceil__()))
    print('gamma^2 = 4R^2/lambda1^2 =', 4 * R2max / l1)
    print('ERRORS', len(errors))
    for e in errors[:20]:
        print('  ', e)
    print('VERDICT', 'PASS' if not errors else 'FAIL', 'time %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
