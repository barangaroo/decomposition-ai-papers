#!/usr/bin/python3 -I
"""Independent exact (stdlib-only, Fraction/int) checker for symmetry-orbit Delaunay covering certificates.

Written from scratch by the auditor; shares no code with the certificate producer.

What is proven if every check passes (see VERDICT.md for the argument):
  (U) Upper bound  R_cov^2 <= max_P R_P^2:
      for each orbit polytope P: all vertices co-spherical (centre c_P, radius R_P);
      the claimed triangulation is a valid cover of conv(P): every simplex nondegenerate, every
      simplex-facet either shared by exactly two simplices lying on opposite sides, or used once and
      lying on a supporting hyperplane of P;  the polytope facets are derived from those boundary
      simplex-facets (NOT taken from the certificate);
      for every derived polytope facet F there is a certificate witness (q, U, t) with U integral,
      |det U| = 1, U^T G U = G, F subset of U.V_q + t and U.V_q + t lying strictly on the other side.
      => the union of all images of the orbit polytopes is closed and has no boundary outside a
         codim-2 set, hence equals R^n; each point of a simplex is within R_P of one of its vertices.
  (L) Lower bound  R_cov^2 >= R_P^2 for the deepest P: no lattice point strictly inside its sphere
      (exact Fincke-Pohst enumeration).  We run the emptiness test for EVERY orbit (Delaunay property).
  Also: exact det G, exact lambda_1^2 and kissing number by enumeration, Theta and gamma to 30 digits.
"""
import json, sys, math, time, os
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from multiprocessing import Pool

getcontext().prec = 50

G = None; GD = None; N = None; ORB = None


def det_int(M):
    """Bareiss determinant of integer matrix."""
    A = [row[:] for row in M]; n = len(A); sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def normal_int(pts):
    """pts: n integer points in Z^n. Returns integer normal a (a.(p_i-p_0)=0) or None if affinely dependent."""
    n = len(pts[0]); p0 = pts[0]
    rows = [[Fr(pts[i][j] - p0[j]) for j in range(n)] for i in range(1, len(pts))]
    m = len(rows); piv = []; r = 0
    for col in range(n):
        if r == m: break
        pr = None
        for i in range(r, m):
            if rows[i][col] != 0: pr = i; break
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][col]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(col); r += 1
    if r != n - 1:
        return None
    free = [c for c in range(n) if c not in piv][0]
    a = [Fr(0)] * n; a[free] = Fr(1)
    for i, pc in enumerate(piv):
        a[pc] = -rows[i][free]
    L = 1
    for x in a: L = L * x.denominator // math.gcd(L, x.denominator)
    return [int(x * L) for x in a]


def qf(v):  # integer v^T G_num v
    n = len(v); s = 0
    for i in range(n):
        if v[i] == 0: continue
        Gi = G[i]; t = 0
        for j in range(n):
            if v[j]: t += Gi[j] * v[j]
        s += v[i] * t
    return s


def qf_fr(v):
    n = len(v); s = Fr(0)
    for i in range(n):
        if v[i] == 0: continue
        t = Fr(0)
        for j in range(n):
            if v[j]: t += G[i][j] * v[j]
        s += v[i] * t
    return s


def solve_fr(A, b):
    n = len(A); M = [[Fr(x) for x in A[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None: raise ValueError('singular')
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * bb for a, bb in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def ldl():
    """Exact Q(x)=sum_i d_i (x_i + sum_{j>i} mu[i][j] x_j)^2 (Fincke-Pohst form, eliminate from last)."""
    n = N; A = [[Fr(G[i][j]) for j in range(n)] for i in range(n)]
    d = [None] * n; mu = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        d[i] = A[i][i]
        for j in range(i + 1, n): mu[i][j] = A[i][j] / d[i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                A[j][k] -= d[i] * mu[i][j] * mu[i][k]
    return d, mu


def enum_ball(c, R2, d, mu, strict_only=False):
    """All integer x with Q(x-c) <= R2 (Q = G_num form). Exact; float only to bound ranges (+-2 slack)."""
    n = N; out = []
    x = [0] * n
    df = [float(t) for t in d]

    def rec(i, rem):
        # centre for coordinate i given x[i+1..]
        ci = c[i] - sum((mu[i][j] * (x[j] - c[j]) for j in range(i + 1, n)), Fr(0))
        w = math.sqrt(max(float(rem), 0.0) / df[i])
        cf = float(ci)
        lo = math.floor(cf - w) - 2; hi = math.ceil(cf + w) + 2
        for xi in range(lo, hi + 1):
            t = d[i] * (xi - ci) ** 2
            if t <= rem:
                x[i] = xi
                if i == 0:
                    out.append((tuple(x), rem - t))
                else:
                    rec(i - 1, rem - t)
        x[i] = 0
    rec(n - 1, Fr(R2))
    return out


def check_orbit(k):
    t0 = time.time()
    o = ORB[k]; n = N; errs = []
    V = [tuple(v) for v in o['vertices_z']]
    idx = {v: i for i, v in enumerate(V)}
    if len(idx) != len(V): errs.append('duplicate vertices')
    tri = []
    for S in o['triangulation_z']:
        try: tri.append(tuple(sorted(idx[tuple(v)] for v in S)))
        except KeyError: errs.append('simplex vertex not in polytope');
        if len(S) != n + 1: errs.append('simplex size')
    # circumcentre from first simplex
    S0 = [V[i] for i in tri[0]]
    v0 = S0[0]; A = []; b = []
    for v in S0[1:]:
        dv = [v[j] - v0[j] for j in range(n)]
        A.append([2 * sum(dv[i] * G[i][j] for i in range(n)) for j in range(n)])
        b.append(qf(list(v)) - qf(list(v0)))
    c = solve_fr(A, b)
    r2s = set(qf_fr([v[j] - c[j] for j in range(n)]) for v in V)
    if len(r2s) != 1: errs.append('not cospherical')
    R2num = max(r2s)  # in G_num units
    # triangulation facets
    fac = {}
    for S in tri:
        for i in S:
            f = tuple(x for x in S if x != i)
            fac.setdefault(f, []).append(i)
    polyfacets = {}
    for f, opp in fac.items():
        a = normal_int([V[i] for i in f])
        if a is None: errs.append('degenerate simplex facet'); continue
        p0 = V[f[0]]
        s = [sum(a[j] * (v[j] - p0[j]) for j in range(n)) for v in V]
        if len(opp) == 2:
            if not (s[opp[0]] * s[opp[1]] < 0): errs.append('interior facet not separating')
        elif len(opp) == 1:
            so = s[opp[0]]
            if so == 0: errs.append('degenerate simplex'); continue
            if any(x * so < 0 for x in s): errs.append('boundary simplex facet not supporting'); continue
            Fset = frozenset(i for i in range(len(V)) if s[i] == 0)
            sg = 1 if so > 0 else -1
            polyfacets[Fset] = (a, p0, sg)
        else:
            errs.append('facet in %d simplices' % len(opp))
    certf = {}
    for e in o['facets']:
        certf[frozenset(e['facet_vertex_indices'])] = e
    nwit = 0
    for Fset, (a, p0, sg) in polyfacets.items():
        e = certf.get(Fset)
        if e is None: errs.append('derived facet missing in cert'); continue
        U = e['witness_U']; t = e['witness_t']; q = e['neighbor_orbit']
        # U^T G U = G, det = +-1
        GU = [[sum(G[i][l] * U[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        UtGU = [[sum(U[l][i] * GU[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        if UtGU != G: errs.append('witness not isometry'); continue
        if abs(det_int(U)) != 1: errs.append('witness det != +-1'); continue
        Q = set()
        for v in ORB[q]['vertices_z']:
            Q.add(tuple(sum(U[i][j] * v[j] for j in range(n)) + t[i] for i in range(n)))
        if not all(V[i] in Q for i in Fset): errs.append('facet not contained in neighbour'); continue
        ss = [sg * sum(a[j] * (w[j] - p0[j]) for j in range(n)) for w in Q]
        if any(x > 0 for x in ss) or not any(x < 0 for x in ss): errs.append('neighbour not on opposite side'); continue
        nwit += 1
    # emptiness of circumsphere
    d, mu = LDLc
    pts = enum_ball(c, R2num, d, mu)
    inside = [p for p, rem in pts if rem > 0]
    onsph = set(p for p, rem in pts if rem == 0)
    if inside: errs.append('sphere NOT empty: %d interior lattice pts' % len(inside))
    if onsph != set(V): errs.append('lattice pts on sphere (%d) != vertex set (%d)' % (len(onsph), len(V)))
    return dict(k=k, nV=len(V), nS=len(tri), nF=len(polyfacets), nwit=nwit, R2=Fr(R2num, GD),
                errs=errs[:5], nerr=len(errs), sec=round(time.time() - t0, 2))


def init(path):
    global G, GD, N, ORB, LDLc
    D = json.load(open(path))
    G = D['G_num']; GD = D['G_den']; N = D['dim']; ORB = D['polytope_orbits']
    LDLc = ldl()
    return D


def main():
    path = sys.argv[1]; nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    T0 = time.time()
    D = init(path)
    n = N
    print('cert', os.path.basename(path), 'dim', n, 'orbits', len(ORB))
    assert all(G[i][j] == G[j][i] for i in range(n) for j in range(n))
    detnum = det_int(G); detG = Fr(detnum, GD ** n)
    print('det G =', detG)
    assert all(x > 0 for x in LDLc[0]), 'G not positive definite'
    print('G positive definite (exact LDL pivots > 0)')
    with Pool(nproc, initializer=init, initargs=(path,)) as pool:
        res = pool.map(check_orbit, range(len(ORB)), chunksize=1)
    tot_err = 0
    for r in res:
        tot_err += r['nerr']
        if r['nerr']: print('  ORBIT', r['k'], 'ERR', r['errs'])
    R2 = max(r['R2'] for r in res)
    deep = [r['k'] for r in res if r['R2'] == R2]
    print('orbits', len(res), 'simplices', sum(r['nS'] for r in res), 'derived polytope facets', sum(r['nF'] for r in res),
          'witnesses verified', sum(r['nwit'] for r in res), 'errors', tot_err)
    print('R_cov^2 =', R2, '(deepest orbits', deep, ')')
    # lambda_1
    d, mu = LDLc
    lam = Fr(min(G[i][i] for i in range(n)), 1)
    pts = enum_ball([Fr(0)] * n, lam, d, mu)
    norms = [lam - rem for p, rem in pts if any(p)]
    l1 = min(norms); kiss = sum(1 for x in norms if x == l1)
    lam1 = Fr(l1, GD)
    print('lambda_1^2 =', lam1, 'kissing =', kiss)
    pi = Decimal('3.14159265358979323846264338327950288419716939937510')
    # V_n = pi^{n/2}/Gamma(n/2+1)
    if n % 2 == 0:
        g = Decimal(math.factorial(n // 2)); Vn = pi ** (n // 2) / g
    else:
        dfact = 1
        for i in range(n, 0, -2): dfact *= i
        Vn = pi ** ((n - 1) // 2) * Decimal(2) ** ((n + 1) // 2) / Decimal(dfact)
    R = (Decimal(R2.numerator) / Decimal(R2.denominator)).sqrt()
    theta = Vn * R ** n / (Decimal(detG.numerator) / Decimal(detG.denominator)).sqrt()
    gamma = 2 * R / (Decimal(lam1.numerator) / Decimal(lam1.denominator)).sqrt()
    print('V_n =', Vn)
    print('Theta =', +theta)
    print('gamma = 2R/lambda1 =', +gamma, ' gamma^2 =', 4 * R2 / lam1)
    print('claimed:', D['claimed_metrics'])
    print('VERDICT:', 'PASS' if tot_err == 0 else 'FAIL', 'time %.1fs' % (time.time() - T0))


if __name__ == '__main__':
    main()
