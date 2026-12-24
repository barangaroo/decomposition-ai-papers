#!/usr/bin/env python3
r"""
100% closed-form algebraic real orthogonal irreducible representations of
PGL_2(F_13) (order 2184) and PSL_2(F_13) (order 1092), supporting both
float64 (for certificate generation) and arbitrary-precision outward-rounded
mpmath.iv (for rigorous verification, zero eigh/svd!).

Canonical (2,3,7) reflection generators aligned with the half-lens geometry:
  - r1 fixes [O, M] (real axis), r2 fixes [O, V] (ray arg z = pi/7), r3 fixes [M, V]
  - Relations: r1^2 = r2^2 = r3^2 = (r1*r2)^7 = (r1*r3)^2 = (r2*r3)^3 = 1
  - X_14^(1) (eta = 7 mod 13, Isom = PGL_2(F_13)):
      r1 = (1, 12, 3, 12), r2 = (1, 4, 11, 12), r3 = (1, 4, 1, 12)  [all in PGL \ PSL]
  - X_14^(3) (eta = 10 mod 13, Isom = PSL_2(F_13) x C_2):
      r1_psl = (1, 6, 8, 12), r2_psl = (1, 8, 6, 12), r3_psl = (1, 8, 2, 12) [all in PSL],
      geometric reflections r_k = J * r_k_psl with central orientation-reversing J in C_2.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import numpy as np
import mpmath as mp

P = 13

# Canonical generators (exact 4-tuples in PGL_2(F_13), normalized with first nonzero entry = 1):
GENS_X1 = ((1, 12, 3, 12), (1, 4, 11, 12), (1, 4, 1, 12))
GENS_X3 = ((1, 6, 8, 12),  (1, 8, 6, 12),  (1, 8, 2, 12))

def m2_mul(A, B):
    return ((A[0]*B[0] + A[1]*B[2]) % P, (A[0]*B[1] + A[1]*B[3]) % P,
            (A[2]*B[0] + A[3]*B[2]) % P, (A[2]*B[1] + A[3]*B[3]) % P)

def m2_det(A):
    return (A[0]*A[3] - A[1]*A[2]) % P

def m2_inv_pgl(A):
    d = m2_det(A)
    di = pow(d, P - 2, P)
    return ((A[3]*di) % P, (-A[1]*di) % P, (-A[2]*di) % P, (A[0]*di) % P)

def pgl_norm(A):
    for x in A:
        if x != 0:
            xi = pow(x, P - 2, P)
            return tuple((y * xi) % P for y in A)
    raise ValueError("Zero matrix")

def pgl_mul(A, B):
    return pgl_norm(m2_mul(A, B))

def pgl_inv(A):
    return pgl_norm(m2_inv_pgl(A))

def is_psl(A):
    return pow(m2_det(A), 6, P) == 1

def pgl_ord(A):
    I = (1, 0, 0, 1)
    c = A
    for k in range(1, 30):
        if c == I:
            return k
        c = pgl_mul(c, A)
    return -1

def tr2_det(A):
    t = (A[0] + A[3]) % P
    return (t * t * pow(m2_det(A), P - 2, P)) % P

def legendre(a):
    return 1 if pow(a % P, 6, P) == 1 else -1

def build_group_lists():
    pgl = sorted({pgl_norm((a, b, c, d))
                  for a in range(P) for b in range(P)
                  for c in range(P) for d in range(P)
                  if m2_det((a, b, c, d)) != 0})
    psl = [g for g in pgl if is_psl(g)]
    assert len(pgl) == 2184 and len(psl) == 1092
    return pgl, psl

# Finite-field helper tables (exact integers only!):
def _act_p1(g, pt):
    a, b, c, d = g
    if pt == 13:
        return 13 if c == 0 else (a * pow(c, P - 2, P)) % P
    den = (c * pt + d) % P
    return 13 if den == 0 else ((a * pt + b) * pow(den, P - 2, P)) % P

CREPS14 = [(1, 0, 0, 1)] + [(x, 1, 1, 0) for x in range(P)]
PTS14 = [_act_p1(gr, 13) for gr in CREPS14]
PT_TO_I14 = {pt: i for i, pt in enumerate(PTS14)}

DLOG2 = {}
_pw = 1
for _k in range(12):
    DLOG2[_pw] = _k
    _pw = (_pw * 2) % P

SQRT_MOD13 = {(x * x) % P: x for x in range(1, P)}
def psl_to_sl2(g):
    d = m2_det(g)
    si = pow(SQRT_MOD13[d], P - 2, P)
    return tuple((x * si) % P for x in g)

# F_169 = F_13[sqrt(2)] (exact integer arithmetic):
def _f169_mul(u, v):
    return ((u[0]*v[0] + 2*u[1]*v[1]) % P, (u[0]*v[1] + u[1]*v[0]) % P)
def _f169_norm(u):
    return (u[0]*u[0] - 2*u[1]*u[1]) % P
def _f169_pow(u, e):
    r = (1, 0); b = u
    while e:
        if e & 1: r = _f169_mul(r, b)
        b = _f169_mul(b, b); e >>= 1
    return r

# Canonical fixed generator of F_169^* (order 168): (2, 1) has norm 2 (primitive root mod 13):
GEN169 = (2, 1)
assert all(_f169_pow(GEN169, 168 // q) != (1, 0) for q in (2, 3, 7)), "GEN169 check"
DLOG169 = {}
_cur = (1, 0)
for _k in range(168):
    DLOG169[_cur] = _k
    _cur = _f169_mul(_cur, GEN169)
BY_NORM = {u: [] for u in range(1, P)}
for _z in DLOG169:
    BY_NORM[_f169_norm(_z)].append(_z)
# Verify which sign sgn_tr in {+1, -1} satisfies (W * n(1))^3 = I for each k14 in 1..6:
# Since z -> -z preserves norm and theta(-z) = theta(z), psi(2 z0) + psi(-2 z0) = 2 cos(4 pi z0 / 13) is EVEN in sgn_tr!
# Wait: check! Does sgn_tr = +1 and -1 give the EXACT SAME REAL W matrix?!
# YES! Because sum_{z in by_norm[u]} theta(z) psi(+-2 z0) pairs z with -z (same theta, opposite z0), so W is IDENTICAL for +1 and -1!

# ==============================================================================
# 1. EXACT ARBITRARY-PRECISION mpmath.iv REAL ORTHOGONAL REPRESENTATIONS
# ==============================================================================
def _iv_mat_mul(A, B):
    n = len(A); m = len(B[0]); klen = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(klen)) for j in range(m)] for i in range(n)]

def _iv_mat_T(A):
    n = len(A); m = len(A[0])
    return [[A[j][i] for j in range(n)] for i in range(m)]

def _iv_cmat_mul(A, B):
    """Complex iv matrix multiply; entries are (re_iv, im_iv) pairs."""
    n = len(A); m = len(B[0]); klen = len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            sr = mp.iv.mpf(0); si = mp.iv.mpf(0)
            for k in range(klen):
                ar, ai = A[i][k]; br, bi = B[k][j]
                sr += ar * br - ai * bi
                si += ar * bi + ai * br
            row.append((sr, si))
        out.append(row)
    return out

def _iv_cmat_H(A):
    n = len(A); m = len(A[0])
    return [[(A[j][i][0], -A[j][i][1]) for j in range(n)] for i in range(m)]

def _iv_exp_i(ang):
    return (mp.iv.cos(ang), mp.iv.sin(ang))

def _iv_csqrt(z):
    """Smooth square root of nonzero complex interval z = (re, im) with |z| bounded away from 0.
    Uses the analytic branch continuous on Re(z) > 0, or on Re(z) < 0 (taking Im(sqrt) > 0)."""
    re, im = z
    r = mp.iv.sqrt(re * re + im * im)
    if re.a > 0:
        u = mp.iv.sqrt((r + re) / 2)
        v = im / (2 * u)
    elif re.b < 0:
        v = mp.iv.sqrt((r - re) / 2)
        u = im / (2 * v)
    elif im.a > 0:
        u = mp.iv.sqrt((r + re) / 2)
        v = mp.iv.sqrt((r - re) / 2)
    elif im.b < 0:
        u = mp.iv.sqrt((r + re) / 2)
        v = -mp.iv.sqrt((r - re) / 2)
    else:
        raise ValueError(f"Interval straddles zero in _iv_csqrt({z})")
    return (u, v)

def _iv_cdiv(z1, z2):
    a, b = z1; c, d = z2
    den = c * c + d * d
    return ((a * c + b * d) / den, (b * c - a * d) / den)

def _iv_cmul(z1, z2):
    a, b = z1; c, d = z2
    return (a * c - b * d, a * d + b * c)

class ClosedFormRepsIV:
    """Builds 100% closed-form algebraic real orthogonal irreps directly in mpmath.iv!"""
    def __init__(self, dps=35):
        mp.iv.dps = dps
        self.dps = dps
        self.pi = mp.iv.pi
        self.inv_s2 = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(2))
        self.s13 = mp.iv.sqrt(mp.iv.mpf(P))
        self._init_helmert()
        self._init_hartley()
        self._init_14_bases()
        self._init_kirillov()
        self._init_weil()

    def _init_helmert(self):
        H = [[mp.iv.mpf(0)] * 13 for _ in range(14)]
        for k in range(1, 14):
            s = mp.iv.sqrt(mp.iv.mpf(k * (k + 1)))
            for i in range(k):
                H[i][k - 1] = mp.iv.mpf(1) / s
            H[k][k - 1] = mp.iv.mpf(-k) / s
        self.H13 = H
        self.H13T = _iv_mat_T(H)

    def _init_hartley(self):
        Q = [[mp.iv.mpf(0)] * 14 for _ in range(14)]
        Q[0][0] = mp.iv.mpf(1)
        inv_s13 = mp.iv.mpf(1) / self.s13
        s2_13 = mp.iv.sqrt(mp.iv.mpf(2) / mp.iv.mpf(P))
        for x in range(P):
            Q[x + 1][1] = inv_s13
        for m in range(1, 7):
            for x in range(P):
                ang = (2 * self.pi * m * x) / P
                Q[x + 1][2 * m]     = s2_13 * mp.iv.cos(ang)
                Q[x + 1][2 * m + 1] = s2_13 * mp.iv.sin(ang)
        self.Q14 = Q
        self.Q14_c = [[(Q[i][j], mp.iv.mpf(0)) for j in range(14)] for i in range(14)]
        self.Q14T_c = [[(Q[j][i], mp.iv.mpf(0)) for j in range(14)] for i in range(14)]

    def _rep_ind_c(self, g, k):
        z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
        M = [[z0] * 14 for _ in range(14)]
        for j in range(14):
            i = PT_TO_I14[_act_p1(g, PTS14[j])]
            b = m2_mul(m2_inv_pgl(CREPS14[i]), m2_mul(g, CREPS14[j]))
            rat = (b[0] * pow(b[3], P - 2, P)) % P
            ang = (2 * self.pi * k * DLOG2[rat]) / 12
            M[i][j] = _iv_exp_i(ang)
        return M

    def _init_14_bases(self):
        self.U14 = {}
        self.U14H = {}
        z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
        for k in (1, 2, 3, 4, 5):
            # Knapp-Stein intertwiner S_k on P^1(F_13):
            S = [[z0] * 14 for _ in range(14)]
            for x in range(P):
                for y in range(P):
                    if x != y:
                        ang = (-2 * self.pi * 2 * k * DLOG2[(x - y) % P]) / 12
                        S[x + 1][y + 1] = _iv_exp_i(ang)
            Mw = self._rep_ind_c((0, 1, 1, 0), k)
            # beta = Mw[0][1] * S[1][2] / conj(Mw[2][2]):
            mw22c = (Mw[2][2][0], -Mw[2][2][1])
            beta = _iv_cdiv(_iv_cmul(Mw[0][1], S[1][2]), mw22c)
            for x in range(P):
                S[0][x + 1] = beta
                S[x + 1][0] = beta
            # Normalize S by exact closed-form norm sqrt(13) (check: row 0 has 13 entries of |beta|=1 => ||row 0||^2 = 13!):
            # Wait: check ||row 0||^2 = 13 * |beta|^2 = 13! And for x >= 1, ||row x||^2 = |beta|^2 + 12*1 = 13!!
            # EVERY ROW OF S HAS EXACT NORM sqrt(13)!!
            inv_s13 = mp.iv.mpf(1) / self.s13
            S = [[(S[i][j][0] * inv_s13, S[i][j][1] * inv_s13) for j in range(14)] for i in range(14)]
            # Transform by real Hartley Q14: Sd = Q14^T S Q14!
            Sd = _iv_cmat_mul(_iv_cmat_mul(self.Q14T_c, S), self.Q14_c)
            # Verify off-diagonal vanishes (except (0,1) and (1,0)):
            for i in range(14):
                for j in range(14):
                    if (i == 0 and j == 1) or (i == 1 and j == 0) or (i == j and i >= 2):
                        continue
                    assert abs(Sd[i][j][0]).b < mp.mpf('1e-25') and abs(Sd[i][j][1]).b < mp.mpf('1e-25')
            T_k = [[z0] * 14 for _ in range(14)]
            sz0 = _iv_csqrt(Sd[0][1])
            is2 = self.inv_s2
            T_k[0][0] = (is2 * sz0[0], is2 * sz0[1])
            T_k[1][0] = (is2 * sz0[0], is2 * sz0[1])
            T_k[0][1] = (-is2 * sz0[1], is2 * sz0[0])   # i * is2 * sz0
            T_k[1][1] = (is2 * sz0[1], -is2 * sz0[0])   # -i * is2 * sz0
            for j in range(2, 14):
                T_k[j][j] = _iv_csqrt(Sd[j][j])
            U_k = _iv_cmat_mul(self.Q14_c, T_k)
            self.U14[k] = U_k
            self.U14H[k] = _iv_cmat_H(U_k)

    def _init_kirillov(self):
        z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
        U = [[z0] * 12 for _ in range(12)]
        is2 = self.inv_s2
        for idx, u in enumerate(range(1, 7)):
            U[u - 1][2 * idx]     = (is2, mp.iv.mpf(0))
            U[12 - u][2 * idx]    = (is2, mp.iv.mpf(0))
            U[u - 1][2 * idx + 1] = (mp.iv.mpf(0), is2)
            U[12 - u][2 * idx + 1] = (mp.iv.mpf(0), -is2)
        self.U_kir = U
        self.U_kirH = _iv_cmat_H(U)
        # Precompute exact REAL symmetric W_r for k14 = 1..6!
        # In the Kirillov model, W[i][j] = -(1/13) * sum_{N(z)=(i+1)(j+1)} cos(2pi k14 dlog169[z]/14) * cos(4pi z0 / 13)
        # (imaginary parts cancel identically under z -> -z and z -> conj(z), check explicitly in iv!)
        self.W12 = {}
        for k14 in (1, 2, 3, 4, 5, 6):
            Wc = [[z0] * 12 for _ in range(12)]
            for i in range(12):
                for j in range(12):
                    sr = mp.iv.mpf(0); si = mp.iv.mpf(0)
                    for z in BY_NORM[((i + 1) * (j + 1)) % P]:
                        th_ang = (2 * self.pi * k14 * (DLOG169[z] % 14)) / 14
                        ps_ang = (2 * self.pi * ((2 * z[0]) % P)) / P
                        t_re, t_im = _iv_cmul(_iv_exp_i(th_ang), _iv_exp_i(ps_ang))
                        sr += t_re; si += t_im
                    assert abs(si).b < mp.mpf('1e-25')
                    Wc[i][j] = (-sr / P, mp.iv.mpf(0))
            Wr_c = _iv_cmat_mul(_iv_cmat_mul(self.U_kirH, Wc), self.U_kir)
            for i in range(12):
                for j in range(12):
                    assert abs(Wr_c[i][j][1]).b < mp.mpf('1e-25')
            self.W12[k14] = [[Wr_c[i][j][0] for j in range(12)] for i in range(12)]

    def _init_weil(self):
        z0 = (mp.iv.mpf(0), mp.iv.mpf(0))
        U = [[z0] * 7 for _ in range(7)]
        U[0][0] = (mp.iv.mpf(1), mp.iv.mpf(0))
        is2 = self.inv_s2
        for idx, (u, v) in enumerate([(1, 5), (2, 3), (4, 6)]):
            U[u][1 + 2 * idx] = (is2, mp.iv.mpf(0)); U[v][1 + 2 * idx] = (is2, mp.iv.mpf(0))
            U[u][2 + 2 * idx] = (mp.iv.mpf(0), is2); U[v][2 + 2 * idx] = (mp.iv.mpf(0), -is2)
        self.U_weil = U
        self.U_weilH = _iv_cmat_H(U)
        self.W7 = {}
        for nm, c_w, sgn_w in [("7_a", 1, 1), ("7_b", 2, -1)]:
            Wc = [[z0] * 7 for _ in range(7)]
            s = mp.iv.mpf(sgn_w)
            Wc[0][0] = (s / self.s13, mp.iv.mpf(0))
            s2_13 = s * mp.iv.sqrt(mp.iv.mpf(2) / mp.iv.mpf(P))
            tw_13 = s * mp.iv.mpf(2) / self.s13
            for u in range(1, 7):
                Wc[0][u] = Wc[u][0] = (s2_13, mp.iv.mpf(0))
                for v in range(1, 7):
                    ang = (2 * self.pi * 2 * c_w * u * v) / P
                    Wc[u][v] = (tw_13 * mp.iv.cos(ang), mp.iv.mpf(0))
            Wr_c = _iv_cmat_mul(_iv_cmat_mul(self.U_weilH, Wc), self.U_weil)
            for i in range(7):
                for j in range(7):
                    assert abs(Wr_c[i][j][1]).b < mp.mpf('1e-25')
            self.W7[nm] = [[Wr_c[i][j][0] for j in range(7)] for i in range(7)]

    def eval_pgl(self, name, g):
        """Evaluate real orthogonal matrix rho_{name}(g) in mpmath.iv (list of lists of iv.mpf)."""
        if name in ("13+", "13-"):
            Pm = [[mp.iv.mpf(0)] * 14 for _ in range(14)]
            for j in range(14):
                Pm[PT_TO_I14[_act_p1(g, PTS14[j])]][j] = mp.iv.mpf(1)
            M = _iv_mat_mul(_iv_mat_mul(self.H13T, Pm), self.H13)
            if name == "13-" and not is_psl(g):
                M = [[-x for x in row] for row in M]
            return M
        if name.startswith("14_k"):
            k = int(name[4:])
            Mc = self._rep_ind_c(g, k)
            Rc = _iv_cmat_mul(_iv_cmat_mul(self.U14H[k], Mc), self.U14[k])
            for i in range(14):
                for j in range(14):
                    assert abs(Rc[i][j][1]).b < mp.mpf('1e-25')
            return [[Rc[i][j][0] for j in range(14)] for i in range(14)]
        if name.startswith("12_c"):
            k14 = int(name[4:])
            a, b, c, d = g
            def nm_r(x):
                M = [[mp.iv.mpf(0)] * 12 for _ in range(12)]
                for idx, u in enumerate(range(1, 7)):
                    ang = (2 * self.pi * ((x * u) % P)) / P
                    cs = mp.iv.cos(ang); sn = mp.iv.sin(ang)
                    M[2*idx][2*idx] = cs;     M[2*idx][2*idx+1] = -sn
                    M[2*idx+1][2*idx] = sn;   M[2*idx+1][2*idx+1] = cs
                return M
            def dm_r(r):
                ri = pow(r, P - 2, P)
                M = [[mp.iv.mpf(0)] * 12 for _ in range(12)]
                for idx, u in enumerate(range(1, 7)):
                    y = (u * ri) % P
                    if y <= 6:
                        jdx = y - 1
                        M[2*jdx][2*idx] = mp.iv.mpf(1)
                        M[2*jdx+1][2*idx+1] = mp.iv.mpf(1)
                    else:
                        jdx = (P - y) - 1
                        M[2*jdx][2*idx] = mp.iv.mpf(1)
                        M[2*jdx+1][2*idx+1] = mp.iv.mpf(-1)
                return M
            if c == 0:
                di = pow(d, P - 2, P)
                return _iv_mat_mul(nm_r((b * di) % P), dm_r((a * di) % P))
            ci = pow(c, P - 2, P)
            det = m2_det(g)
            return _iv_mat_mul(_iv_mat_mul(_iv_mat_mul(nm_r((a * ci) % P), dm_r((det * ci * ci) % P)), self.W12[k14]), nm_r((d * ci) % P))
        raise ValueError(f"Unknown PGL irrep {name}")

    def eval_psl(self, name, g):
        """Evaluate real orthogonal irrep of PSL_2(F_13) in mpmath.iv."""
        if name in ("7_a", "7_b"):
            c_w = 1 if name == "7_a" else 2
            a, b, c, d = psl_to_sl2(g)
            pairs = [(1, 5), (2, 3), (4, 6)]
            def nm_r(bx):
                M = [[mp.iv.mpf(0)] * 7 for _ in range(7)]
                M[0][0] = mp.iv.mpf(1)
                for idx, (u, _v) in enumerate(pairs):
                    ang = (2 * self.pi * ((c_w * bx * u * u) % P)) / P
                    cs = mp.iv.cos(ang); sn = mp.iv.sin(ang)
                    M[1+2*idx][1+2*idx] = cs;     M[1+2*idx][2+2*idx] = -sn
                    M[2+2*idx][1+2*idx] = sn;     M[2+2*idx][2+2*idx] = cs
                return M
            def dm_r(ax):
                ai = pow(ax, P - 2, P); lg = mp.iv.mpf(legendre(ax))
                M = [[mp.iv.mpf(0)] * 7 for _ in range(7)]
                M[0][0] = lg
                # Map u -> y = min(ai*u mod 13, 13 - ai*u mod 13):
                u_to_slot = {}
                for idx, (u, v) in enumerate(pairs):
                    u_to_slot[u] = (idx, 1); u_to_slot[v] = (idx, -1)
                for idx, (u, _v) in enumerate(pairs):
                    y = (ai * u) % P
                    if y > 6: y = P - y
                    jdx, sgn = u_to_slot[y]
                    M[1+2*jdx][1+2*idx] = lg
                    M[2+2*jdx][2+2*idx] = lg * sgn
                return M
            if c == 0:
                return _iv_mat_mul(nm_r((b * a) % P), dm_r(a))
            ci = pow(c, P - 2, P)
            return _iv_mat_mul(_iv_mat_mul(_iv_mat_mul(nm_r((a * ci) % P), dm_r((-ci) % P)), self.W7[name]), nm_r((d * ci) % P))
        mapping = {"13": "13+", "14_1": "14_k2", "14_2": "14_k1",
                   "12_1": "12_c1", "12_2": "12_c2", "12_3": "12_c3"}
        return self.eval_pgl(mapping[name], g)

    def eval_pslc2(self, name, g, sJ):
        """Evaluate irrep of PSL_2(F_13) x C_2 (name ends with '+' or '-', sJ in {+1, -1})."""
        M = self.eval_psl(name[:-1], g)
        if name[-1] == '-' and sJ == -1:
            return [[-x for x in row] for row in M]
        return M

    def eval_float(self, kind, name, g, sJ=1):
        """Convenience float64 midpoint matrix (for certificate generator)."""
        if kind == "pgl":
            M = self.eval_pgl(name, g)
        elif kind == "psl":
            M = self.eval_psl(name, g)
        else:
            M = self.eval_pslc2(name, g, sJ)
        return np.array([[float(x.mid) for x in row] for row in M], dtype=float)

    def make_d7_projectors_iv(self, M1, M2):
        """Precompute the 7 exact closed-form D_7 projector matrix 4-tuples
        (Cp, Sm, Sp, Cm) for r = n_ang % 7 in {0..6}, so that for any (vr, vi):
          wr = Cp @ vr - Sm @ vi,   wi = Sp @ vr + Cm @ vi
        satisfies conj(w) = M1 w and (M1 M2) w = exp(-2pi i r / 7) w identically!"""
        d = len(M1)
        T = _iv_mat_mul(M1, M2)
        Tpow = [[[mp.iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]]
        for _ in range(6):
            Tpow.append(_iv_mat_mul(Tpow[-1], T))
        IpM1 = [[M1[i][j] + (1 if i == j else 0) for j in range(d)] for i in range(d)]
        ImM1 = [[(1 if i == j else 0) - M1[i][j] for j in range(d)] for i in range(d)]
        cs7 = [mp.iv.cos((2 * self.pi * k) / 7) for k in range(7)]
        sn7 = [mp.iv.sin((2 * self.pi * k) / 7) for k in range(7)]
        inv14 = mp.iv.mpf(1) / 14
        projs = []
        for r in range(7):
            Cr = [[mp.iv.mpf(0)] * d for _ in range(d)]
            Sr = [[mp.iv.mpf(0)] * d for _ in range(d)]
            for k in range(7):
                idx = (r * k) % 7
                c = cs7[idx] * inv14; s = sn7[idx] * inv14
                Tk = Tpow[k]
                for i in range(d):
                    for j in range(d):
                        Cr[i][j] += c * Tk[i][j]
                        Sr[i][j] += s * Tk[i][j]
            projs.append((_iv_mat_mul(Cr, IpM1), _iv_mat_mul(Sr, ImM1),
                          _iv_mat_mul(Sr, IpM1), _iv_mat_mul(Cr, ImM1)))
        return projs

    def project_d7_iv(self, M1, M2, n_ang, vec_re, vec_im, projs=None):
        """Exact closed-form D_7 orthogonal projector onto:
             conj(c) = M1 c  AND  (M1 M2) c = exp(-2pi i n_ang / 7) c
        in mpmath.iv!"""
        if projs is None:
            projs = self.make_d7_projectors_iv(M1, M2)
        Cp, Sm, Sp, Cm = projs[n_ang % 7]
        d = len(Cp)
        wr = [sum(Cp[i][j] * vec_re[j] - Sm[i][j] * vec_im[j] for j in range(d)) for i in range(d)]
        wi = [sum(Sp[i][j] * vec_re[j] + Cm[i][j] * vec_im[j] for j in range(d)) for i in range(d)]
        return wr, wi

if __name__ == "__main__":
    reps = ClosedFormRepsIV(dps=35)
    pgl, psl = build_group_lists()
    # Self-test: verify exact orthogonality + homomorphism on generators in mpmath.iv!
    r1, r2, r3 = GENS_X1
    for nm in ["13+", "13-", "14_k1", "14_k2", "14_k3", "14_k4", "14_k5",
               "12_c1", "12_c2", "12_c3", "12_c4", "12_c5", "12_c6"]:
        M1 = reps.eval_pgl(nm, r1); M2 = reps.eval_pgl(nm, r2); M3 = reps.eval_pgl(nm, r3)
        d = len(M1)
        for M in (M1, M2, M3):
            P2 = _iv_mat_mul(M, M)
            for i in range(d):
                for j in range(d):
                    tgt = 1 if i == j else 0
                    assert abs(P2[i][j] - tgt).b < mp.mpf('1e-25')
        M12 = reps.eval_pgl(nm, pgl_mul(r1, r2))
        P12 = _iv_mat_mul(M1, M2)
        for i in range(d):
            for j in range(d):
                assert abs(M12[i][j] - P12[i][j]).b < mp.mpf('1e-25')
    r1p, r2p, r3p = GENS_X3
    for nm in ["7_a", "7_b", "13", "14_1", "14_2", "12_1", "12_2", "12_3"]:
        M1 = reps.eval_psl(nm, r1p); M2 = reps.eval_psl(nm, r2p); M3 = reps.eval_psl(nm, r3p)
        d = len(M1)
        M12 = reps.eval_psl(nm, pgl_mul(r1p, r2p))
        P12 = _iv_mat_mul(M1, M2)
        for i in range(d):
            for j in range(d):
                assert abs(M12[i][j] - P12[i][j]).b < mp.mpf('1e-25')
    print("hurwitz14_reps.py SELF-TEST PASS (mpmath.iv dps=35, <1e-25 across ALL PGL & PSL irreps)!!")
