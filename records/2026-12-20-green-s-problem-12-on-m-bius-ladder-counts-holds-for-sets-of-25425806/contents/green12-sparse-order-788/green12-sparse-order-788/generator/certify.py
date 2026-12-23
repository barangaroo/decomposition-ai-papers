"""Exact certificate generator + checker for the sparse regime (rational arithmetic only in the check).

For a pair (N, m) with C = N/m, q = 1/m, it proves: for every y in [ymin, C] and every
probability law of h on [hmin, C] with mean y,  E psi_y(h) > 108,  where psi is the
lower bound (the assembly proposition, Section 2 of the paper) and parameters (a, b, r) are fixed per y-interval.

Proof object per y-interval [y0, y1]: rationals a, b>=0, r>=0, slope s, intercept al with
  al + s*y0 > 108,  al + s*y1 > 108,  and  psi(h) >= al + s*h  for h in [hmin, C],
the last shown by exact Bernstein-coefficient nonnegativity on a bisection of [hmin, C], using on each
piece one valid branch:
  R_r(h) >= 0 on piece  ->  psi >= Plow_k (k = 'old' or 'new'; 'new' requires F(h) >= 0 on piece)
  R_r(h) <= 0 on piece  ->  psi >= Pup.
Search (floats) only proposes numbers; acceptance is by the exact check.
"""
from fractions import Fraction as Fr
from math import comb
import sys, json, numpy as np

# ---------- exact polynomial helpers (coefficient lists, low degree first) ----------
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscale(p, c): return [c*x for x in p]
def pmul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x == 0: continue
        for j, y in enumerate(q): r[i+j] += x*y
    return r
H = [Fr(0), Fr(1)]
def const(c): return [Fr(c)]

def shift_scale(p, l, w):
    # coefficients of p(l + w t) in t
    n = len(p); out = [Fr(0)]*n
    # Horner with polynomial in t
    acc = [Fr(0)]
    for c in reversed(p):
        acc = padd(pmul(acc, [l, w]), [c])
    return acc + [Fr(0)]*(n-len(acc))

def bern_nonneg(p, l, u):
    """True if all Bernstein coefficients of p on [l,u] are >= 0 (sufficient for p>=0 on [l,u])."""
    a = shift_scale(p, l, u - l)
    n = len(a) - 1
    if n < 0: return True
    for k in range(n+1):
        s = Fr(0)
        for j in range(k+1):
            if a[j]: s += a[j] * Fr(comb(k, j), comb(n, j))
        if s < 0: return False
    return True

# ---------- the bound ----------
class Exact:
    def __init__(s, N, m):
        s.N, s.m = N, m
        s.C = Fr(N, m); s.q = Fr(1, m)
        C, q = s.C, s.q
        s.hmin = C*(2*m-1)/m**2
        Ch = [C, Fr(-1)]  # C - h
        s.kold = padd(padd(pmul(pmul(H, H), pmul(H, H)),
                           pscale(pmul(pmul(H, H), pmul(Ch, Ch)), 4*q-2*q*q)),
                      pscale(pmul(pmul(Ch, Ch), pmul(Ch, Ch)), q*q))
        if m >= 3:
            hq = [-q*C, Fr(1)]
            s.P2 = padd(const(q*C*C), pscale(pmul(hq, hq), 1/(1-q)))
            s.F = padd(pscale(s.P2, m*m), [2*C*C, -3*C*m])
            base = padd(pscale(s.P2, 3*m*C*C), const(-2*C**4))
            s.knew = pscale(padd(base, pscale(pmul(s.F, s.F), Fr(1, (m-1)*(m-2)))), q*q)
            s.knew0 = pscale(base, q*q)   # rest dropped (always valid)
        else:
            s.F = None
    def parts(s, a, b, r):
        C = s.C
        R = [-r*r, -Fr(7, 3)*r, Fr(1, 12)]
        lin = padd(padd(pscale(pmul(H, H), 108*(Fr(64, 9)*a*b + Fr(8, 3)*b*r)),
                        pscale(pmul(H, pmul(H, H)), -108*Fr(4, 3)*b)),
                   pscale(H, -108*(Fr(32, 9)*a*a*b + Fr(4, 3)*b*b)))
        hm6 = [-6*r, Fr(1)]
        pen = pscale(pmul(pmul(H, H), pmul(hm6, hm6)), -C*C)
        base = padd(lin, pen)
        out = {'R': R}
        out['up'] = padd(base, pscale(pmul(R, pscale(pmul(H, H), C*C)), 108))
        out['old'] = padd(base, pscale(pmul(R, s.kold), 108))
        if s.F is not None:
            out['new'] = padd(base, pscale(pmul(R, s.knew), 108))
            out['new0'] = padd(base, pscale(pmul(R, s.knew0), 108))
        return out

    def check_piece(s, P, l, u, line, depth=0, maxdepth=22):
        al, sl = line
        def ok(poly): return bern_nonneg(padd(poly, [-al, -sl]), l, u)
        R = P['R']
        if bern_nonneg(R, l, u):
            if ok(P['old']): return ['old']
            if 'new' in P and bern_nonneg(s.F, l, u) and ok(P['new']): return ['new']
            if 'new0' in P and ok(P['new0']): return ['new0']
        elif bern_nonneg(pscale(R, -1), l, u):
            if ok(P['up']): return ['up']
        if depth >= maxdepth: return None
        mid = (l + u)/2
        A = s.check_piece(P, l, mid, line, depth+1, maxdepth)
        if A is None: return None
        B = s.check_piece(P, mid, u, line, depth+1, maxdepth)
        if B is None: return None
        return A + B

def rat(x, den=4096):
    return Fr(round(x*den), den)

def psi_float(fc, m, a, b, r):
    import scan3
    Hh = fc.H
    Rv = Hh**2/12 - 7*r*Hh/3 - r*r
    Kf = fc.K
    return (108*((64*a*b/9 + 8*b*r/3)*Hh**2 - (4*b/3)*Hh**3 - (32*a*a*b/9 + 4*b*b/3)*Hh)
            + 108*Rv*np.where(Rv >= 0, Kf, fc.C**2*Hh**2) - fc.C**2*Hh**2*(Hh-6*r)**2)

def certify(N, m, ymin_exact, verbose=False):
    """Returns (list of interval certificates, None) or (None, failure info)."""
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    import scan3
    from scipy.optimize import minimize
    E = Exact(N, m)
    fc = scan3.Case(N, m, nh=1200)
    C = E.C
    y0 = ymin_exact
    certs = []
    step = Fr(1, 32)
    prm = None
    while y0 < C:
        y1 = min(C, y0 + step)
        fy0, fy1 = float(y0), float(y1)
        from scipy.optimize import minimize_scalar
        def inner(a, b, r):
            ps = psi_float(fc, m, a, b, r)
            g = lambda sl: -((ps - sl*fc.H).min() + min(sl*fy0, sl*fy1))
            rs = minimize_scalar(g, bounds=(-5000, 5000), method='bounded', options={'xatol': 1e-6})
            return -rs.fun, rs.x
        def obj(p):
            a, b, r = p
            if b < 0 or r < 0: return 1e18
            return -inner(a, b, r)[0]
        starts = [prm] if prm is not None else []
        ym = (fy0 + fy1)/2
        starts.append(np.array([ym, 5*ym*ym/6, 0.0]))
        starts.append(np.array([ym, 5*ym*ym/6, ym/6]))
        best = None
        for p0 in starts:
            res = minimize(obj, p0, method='Nelder-Mead', options={'xatol': 1e-7, 'fatol': 1e-7, 'maxiter': 1500})
            if best is None or res.fun < best.fun: best = res
        best.x = np.append(best.x, inner(*best.x)[1])
        val = -best.fun
        if val <= 108 + 1e-3:
            if step > Fr(1, 8192):
                step /= 2; continue
            return None, (fy0, val)
        a, b, r = rat(best.x[0]), max(rat(best.x[1]), Fr(0)), max(rat(best.x[2]), Fr(0))
        sl_r = rat(best.x[3], 256)
        mn = (psi_float(fc, m, float(a), float(b), float(r)) - float(sl_r)*fc.H).min()
        al_r = rat(mn - 0.5*(min(float(sl_r)*fy0, float(sl_r)*fy1) + mn - 108), 4096)
        if not (al_r + sl_r*y0 > 108 and al_r + sl_r*y1 > 108):
            step /= 2
            if step < Fr(1, 8192): return None, (fy0, 'line')
            continue
        pieces = E.check_piece(E.parts(a, b, r), E.hmin, C, (al_r, sl_r))
        if pieces is None:
            if step > Fr(1, 8192):
                step /= 2; continue
            return None, (fy0, 'poly')
        certs.append({'y0': str(y0), 'y1': str(y1), 'a': str(a), 'b': str(b), 'r': str(r),
                      'al': str(al_r), 'sl': str(sl_r), 'npieces': len(pieces)})
        prm = best.x[:3]
        y0 = y1
        step = min(step*2, Fr(2))
    return certs, None

if __name__ == '__main__':
    N, m = int(sys.argv[1]), int(sys.argv[2])
    C = Fr(N, m)
    ymin = C*C/N + (1 - C/N)**2/(1 - Fr(1, N))
    certs, err = certify(N, m, ymin)
    print(N, m, 'OK' if certs else 'FAIL', len(certs) if certs else err)
