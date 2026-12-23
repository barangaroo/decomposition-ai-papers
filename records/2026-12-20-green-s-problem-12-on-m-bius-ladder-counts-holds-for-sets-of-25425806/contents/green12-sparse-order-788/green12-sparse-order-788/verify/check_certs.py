"""Exact checker for the sparse-range certificates (sympy rationals; shares no code with generator/certify.py).

For each N in the range and each m with m^10 > N^6 and 19 m < 2 N it requires a certificate in certs/N{N}.json
and checks, in exact rational arithmetic:
  1. the y-intervals tile [ymin(N,m), C] exactly (ymin by the stated mode: 'gen' or 'int');
  2. b >= 0, r >= 0 and al + sl*y > 108 at both ends of each interval;
  3. psi_{a,b,r}(h) >= al + sl*h on [hmin, C], where psi is replaced by the valid lower bound
        R(h) >= 0 :  max over K-branches (old; new if F(h) >= 0; new0)
        R(h) <= 0 :  K <= C^2 h^2 branch,
     shown by its own bisection with Bernstein coefficients (computed with sympy Poly).
Exit code 0 only if every check passes (assertions; refuses to run under python -O).
"""
import sys, json, os
from fractions import Fraction
import sympy as sp

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
h, t = sp.symbols('h t')
Q = sp.Rational

def ymin(N, m, mode):
    # 'gen': regular-host bound (global-degree lemma of the paper, part (i); any m-regular bipartite host); 'int': Cayley integer-energy bound.
    # Any other mode is rejected, so a certificate counts for general hosts only if its mode is 'gen'
    # (author_check.py asserts that every pair with N <= 779 has mode 'gen').
    assert mode in ('gen', 'int'), f'unknown mode {mode!r}'
    if mode == 'gen':
        C = Q(N, m); return C**2/N + (1 - C/N)**2/(1 - Q(1, N))
    s, k = m*m - m, N - 1
    q_, R = divmod(s, k)
    return Q(N*(m*m + (k - R)*q_*q_ + R*(q_ + 1)**2), m**4)

def polys(N, m, a, b, r):
    C, q = Q(N, m), Q(1, m)
    R = h**2/12 - Q(7, 3)*r*h - r**2
    base = (108*((Q(64, 9)*a*b + Q(8, 3)*b*r)*h**2 - Q(4, 3)*b*h**3 - (Q(32, 9)*a**2*b + Q(4, 3)*b**2)*h)
            - C**2*h**2*(h - 6*r)**2)
    kold = h**4 + (4*q - 2*q**2)*h**2*(C - h)**2 + q**2*(C - h)**4
    out = {'R': R, 'up': base + 108*R*C**2*h**2, 'low': [base + 108*R*kold]}
    F = None
    if m >= 3:
        P2 = q*C**2 + (h - q*C)**2/(1 - q)
        F = m**2*P2 - 3*C*m*h + 2*C**2
        knew0 = q**2*(3*m*C**2*P2 - 2*C**4)
        knew = knew0 + q**2*F**2/((m - 1)*(m - 2))
        out['low'] += [base + 108*R*knew0]
        out['lowF'] = base + 108*R*knew
    out['F'] = F
    return {k: (sp.Poly(sp.expand(v), h) if isinstance(v, sp.Basic) else ([sp.Poly(sp.expand(x), h) for x in v] if isinstance(v, list) else v))
            for k, v in out.items()}

def bern_ok(P, l, u):
    """all Bernstein coefficients of P on [l,u] are >= 0"""
    Pt = sp.Poly(P.as_expr().subs(h, l + (u - l)*t), t)
    n = Pt.degree()
    if n <= 0: return Pt.as_expr() >= 0 if n == 0 else True
    c = [Pt.coeff_monomial(t**j) for j in range(n + 1)]
    for k in range(n + 1):
        s = sum(c[j]*sp.binomial(k, j)/sp.binomial(n, j) for j in range(k + 1))
        if s < 0: return False
    return True

def cover(P, line, l, u, depth=0):
    L = sp.Poly(line[0] + line[1]*h, h)
    if bern_ok(P['R'], l, u):
        for X in P['low']:
            if bern_ok(X - L, l, u): return 1
        if P['F'] is not None and bern_ok(P['F'], l, u) and bern_ok(P['lowF'] - L, l, u): return 1
    elif bern_ok(-P['R'], l, u):
        if bern_ok(P['up'] - L, l, u): return 1
    assert depth < 24, f'bisection too deep at [{l},{u}]'
    mid = (l + u)/2
    return cover(P, line, l, mid, depth + 1) + cover(P, line, mid, u, depth + 1)

def check_pair(N, m, rec):
    C = Q(N, m); hmin = C*(2*m - 1)/m**2
    assert rec['certs'], f'no certificate for N={N} m={m}'
    y = ymin(N, m, rec['mode'])
    npieces = 0
    for c in rec['certs']:
        y0, y1 = Q(c['y0']), Q(c['y1'])
        assert y0 == y, f'gap at N={N} m={m}: {y} vs {y0}'
        assert y1 > y0
        a, b, r, al, sl = (Q(c[k]) for k in ('a', 'b', 'r', 'al', 'sl'))
        assert b >= 0 and r >= 0
        assert al + sl*y0 > 108 and al + sl*y1 > 108
        npieces += cover(polys(N, m, a, b, r), (al, sl), hmin, C)
        y = y1
    assert y >= C, f'y-range not covered to C at N={N} m={m}'
    return npieces

if __name__ == '__main__':
    lo, hi, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    tot = 0
    for N in range(lo, hi + 1):
        data = json.load(open(os.path.join(d, f'N{N}.json')))
        need = [m for m in range(1, N + 1) if 19*m < 2*N and m**10 > N**6]
        assert sorted(int(k) for k in data) == need, f'pair list mismatch at N={N}'
        for m in need:
            tot += check_pair(N, m, data[str(m)])
        print(N, 'ok', len(need), flush=True)
    print('ALL OK', lo, hi, 'pieces', tot)
