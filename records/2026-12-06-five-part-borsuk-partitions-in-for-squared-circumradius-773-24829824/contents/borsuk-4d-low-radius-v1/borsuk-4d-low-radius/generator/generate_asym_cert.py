"""generate_asym_cert.py — Generate exact-integer unified binary tree certificate for 4D Borsuk
asymmetric 3-phase exclusion (|d1| >= |d3| >= 0) matching verify_3phase_exact.c bit-for-bit!
"""
import sys
import os
import time
import math
import ctypes
from concurrent.futures import ProcessPoolExecutor
import numpy as np
import cvxpy as cp

_LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libexact3d.dylib")
_EXACT3D = ctypes.CDLL(_LIB_PATH)
_EXACT3D.exact3d_init.argtypes = [ctypes.c_int64]*8
_EXACT3D.exact3d_init.restype = None
_EXACT3D.exact3d_max.argtypes = [
    ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64,
    ctypes.c_int, ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int64),
    ctypes.c_int, ctypes.POINTER(ctypes.c_int64)
]
_EXACT3D.exact3d_max.restype = ctypes.c_int64

U       = 10_000_000          # 10^7
U2      = U * U               # 10^14
TS_TRIG = 10**12              # 10^12
D_CERT  = 10**8               # 10^8
S_L     = 10**10              # 10^10
S_L2    = S_L * S_L           # 10^20 = D_CERT * TS_TRIG

SQRT5   = math.sqrt(5.0)
SQRT15  = math.sqrt(15.0)

def div_floor(a, b): return a // b
def div_ceil(a, b):  return -((-a) // b)
def isqrt_floor(n):  return math.isqrt(n) if n > 0 else 0
def isqrt_ceil(n):
    if n <= 0: return 0
    s = math.isqrt(n)
    return s + 1 if s * s < n else s

def exact_cos_sin_bounds(p, q):
    SB = 10**22
    SCALE_DOWN = SB // TS_TRIG
    t_lo = SB; t_hi = SB; c_lo = SB; c_hi = SB
    for k in range(1, 17):
        denom = q * q * (2*k - 1) * (2*k)
        t_lo = (t_lo * p * p) // denom
        t_hi = div_ceil(t_hi * p * p, denom)
        if k % 2 == 1: c_lo -= t_hi; c_hi -= t_lo
        else:          c_lo += t_lo; c_hi += t_hi
    k = 17; denom = q * q * (2*k - 1) * (2*k)
    c_lo -= div_ceil(t_hi * p * p, denom)
    cos_lo, cos_hi = div_floor(c_lo, SCALE_DOWN), div_ceil(c_hi, SCALE_DOWN)

    t_lo = (SB * p) // q; t_hi = div_ceil(SB * p, q)
    s_lo = t_lo; s_hi = t_hi
    for k in range(1, 17):
        denom = q * q * (2*k) * (2*k + 1)
        t_lo = (t_lo * p * p) // denom
        t_hi = div_ceil(t_hi * p * p, denom)
        if k % 2 == 1: s_lo -= t_hi; s_hi -= t_lo
        else:          s_lo += t_lo; s_hi += t_hi
    k = 17; denom = q * q * (2*k) * (2*k + 1)
    s_lo -= div_ceil(t_hi * p * p, denom)
    sin_lo, sin_hi = div_floor(s_lo, SCALE_DOWN), div_ceil(s_hi, SCALE_DOWN)
    assert cos_hi - cos_lo <= 2 and sin_hi - sin_lo <= 2
    return cos_lo, cos_hi, sin_lo, sin_hi, (cos_lo + cos_hi) // 2, (sin_lo + sin_hi) // 2

def abs_min_iv(lo, hi): return 0 if (lo <= 0 <= hi) else (lo if lo > 0 else -hi)
def abs_max_iv(lo, hi): return max(abs(lo), abs(hi))

class ExactCtx:
    def __init__(self, r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num, q_ang=100000):
        self.r_num, self.r_den = r_num, r_den
        self.h0_num, self.beta_num, self.delta_num = h0_num, beta_num, delta_num
        self.a2_num, self.b_num, self.q_ang = a2_num, b_num, q_ang
        self.r = r_num / r_den
        self.sr = math.sqrt(self.r)
        self.M_num = r_den - 2 * r_num
        self.M_den = 2 * r_num
        self.M2_num = self.M_num ** 2
        self.M2_den = self.M_den ** 2
        self.M = self.M_num / self.M_den
        self.R_SQRT_UP = isqrt_ceil(div_ceil(r_num * U2, r_den))
        self.OMR_DN = div_floor((r_den - r_num) * U2, r_den)
        self.OMR_UP = div_ceil((r_den - r_num) * U2, r_den)
        self.S5_LO = isqrt_floor(5 * TS_TRIG * TS_TRIG)
        self.S5_HI = isqrt_ceil(5 * TS_TRIG * TS_TRIG)

        cl, ch, sl, sh, self.ch0, self.sh0 = exact_cos_sin_bounds(h0_num, q_ang)
        self.K_H0_LO = (2 * cl + (self.S5_LO * sl) // TS_TRIG) // 3
        self.L_H0_HI = div_ceil(div_ceil(self.S5_HI * ch, TS_TRIG) - 2 * sl, 3)
        _, _, _, _, self.cb, self.sb = exact_cos_sin_bounds(beta_num, q_ang)
        _, _, _, _, self.cd, self.sd = exact_cos_sin_bounds(delta_num, q_ang)

        # Float matrices for Clarabel (matching exact rational midpoints!)
        def rot_mid(cm, sm):
            c, s = cm / TS_TRIG, sm / TS_TRIG
            return np.array([[c, -s, 0.0, 0.0], [s, c, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 1.0]])
        def qmat(ia, ib, Rab, sg):
            M = np.zeros((17, 17))
            sa, sb = slice(4*ia, 4*ia+4), slice(4*ib, 4*ib+4)
            M[sa, sa] += sg * np.eye(4); M[sb, sb] += sg * (Rab.T @ Rab)
            M[sa, sb] += -sg * Rab; M[sb, sa] += -sg * Rab.T; M[16, 16] += -sg
            return M
        self.G1 = qmat(0, 1, rot_mid(self.ch0, self.sh0), -1.0)
        self.G2 = qmat(2, 1, rot_mid(self.cd,  self.sd),  -1.0)
        self.G3 = qmat(0, 3, rot_mid(self.cb,  self.sb),  -1.0)
        self.G4 = qmat(2, 3, np.eye(4),                   +1.0)
        _EXACT3D.exact3d_init(r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num, q_ang)

    def L_res(self, s):
        num = 4 * U2 - 20 * U * s + 40 * s * s
        base = 9 * U2 - 30 * U * s + 45 * s * s
        return self.M2_den * num - self.M2_num * base

    def T6(self, s, da, fa):
        return 9 * U2 - 30 * U * s + 30 * s * s + 15 * da * da + 15 * fa * fa

    def eval_box3(self, b):
        s0, s1, d0, d1, f0, f1 = b
        if s0 > s1 or d0 > d1 or f0 > f1: return None
        dmin_a = abs_min_iv(d0, d1)
        rhs_d = 15 * self.M2_num * dmin_a * dmin_a
        L0 = self.L_res(s0)
        if L0 < rhs_d: return None
        if self.L_res(s1) < rhs_d:
            lo, hi = s0, s1
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if self.L_res(mid) >= rhs_d: lo = mid
                else: hi = mid
            s1 = hi
        d_cap = isqrt_ceil(div_ceil(L0, 15 * self.M2_num))
        if d0 < -d_cap: d0 = -d_cap
        if d1 >  d_cap: d1 =  d_cap
        if d0 > d1: return None
        if f0 < -s1: f0 = -s1
        if f1 >  s1: f1 =  s1
        if f0 > f1: return None
        fmin_a = abs_min_iv(f0, f1)
        if s0 < fmin_a: s0 = fmin_a
        if s0 > s1: return None

        dmin_a = abs_min_iv(d0, d1); dmax_a = abs_max_iv(d0, d1); fmax_a = abs_max_iv(f0, f1)
        num_hi = 4 * U2 - 20 * U * s0 + 25 * s0 * s0 + 15 * fmax_a * fmax_a
        den_lo_mu = self.T6(s0, dmin_a, fmax_a)
        if num_hi * self.M2_den < den_lo_mu * self.M2_num: return None

        n_lo = 3 * U - 5 * s1; n_hi = 3 * U - 5 * s0
        C0 = isqrt_floor(div_floor(n_lo * n_lo * U2, self.T6(s1, dmax_a, fmax_a)))
        C1 = min(isqrt_ceil(div_ceil(n_hi * n_hi * U2, self.T6(s0, dmin_a, fmin_a))), U)
        Z0 = isqrt_floor(div_floor(5 * s0 * s0 * U2, self.T6(s0, dmax_a, fmax_a)))
        Z1 = isqrt_ceil(div_ceil(5 * s1 * s1 * U2, self.T6(s1, dmin_a, fmin_a)))
        D0 =  isqrt_floor(div_floor(15*d0*d0*U2, self.T6(s0, d0, fmax_a))) if d0 >= 0 else -isqrt_ceil(div_ceil(15*d0*d0*U2, self.T6(s1, -d0, fmin_a)))
        D1 =  isqrt_ceil(div_ceil(15*d1*d1*U2, self.T6(s1, d1, fmin_a)))   if d1 >= 0 else -isqrt_floor(div_floor(15*d1*d1*U2, self.T6(s0, -d1, fmax_a)))
        F0 =  isqrt_floor(div_floor(15*f0*f0*U2, self.T6(s0, dmax_a, f0))) if f0 >= 0 else -isqrt_ceil(div_ceil(15*f0*f0*U2, self.T6(s1, dmin_a, -f0)))
        F1 =  isqrt_ceil(div_ceil(15*f1*f1*U2, self.T6(s1, dmin_a, f1)))   if f1 >= 0 else -isqrt_floor(div_floor(15*f1*f1*U2, self.T6(s0, dmax_a, -f1)))

        z_up = div_ceil(self.r_num * num_hi * U2, self.r_den * den_lo_mu)
        t_den = isqrt_ceil(self.OMR_UP + z_up) + isqrt_ceil(z_up)
        t_lo = div_floor(self.OMR_DN, t_den)
        return ((s0, s1, d0, d1, f0, f1), C0, C1, Z0, Z1, D0, D1, F0, F1, t_lo)

    def d13_killed(self, b1, b3):
        e1 = self.eval_box3(b1)
        if e1 is None: return True
        e3 = self.eval_box3(b3)
        if e3 is None: return True
        _, C0a, C1a, Z0a, Z1a, D0a, D1a, F0a, F1a, t1 = e1
        _, C0b, C1b, Z0b, Z1b, D0b, D1b, F0b, F1b, t3 = e3
        cc_zz = C0a * C0b - Z1a * Z1b
        if cc_zz < 0: return False
        cz_zc = C1a * Z1b + Z1a * C1b
        df_lo = min(D0a*F0b, D0a*F1b, D1a*F0b, D1a*F1b)
        fd_lo = min(F0a*D0b, F0a*D1b, F1a*D0b, F1a*D1b)
        num = self.K_H0_LO * cc_zz - self.L_H0_HI * cz_zc + TS_TRIG * (df_lo + fd_lo)
        if num <= 0: return False
        g13 = div_floor(num, TS_TRIG * U)
        return ((t1*t1 + t3*t3 - U2) * U + 2 * t1 * t3 * g13 > 0)

    def build_exact_S_int(self, l1, l2, l3, ctot, Q, b):
        """Exact 17x17 integer matrix S_int matching verify_3phase_exact.c bit-for-bit!"""
        S = [[0]*17 for _ in range(17)]
        for k in range(4):
            for i in range(4):
                for j in range(4): S[4*k+i][4*k+j] = int(Q[k][i][j]) * TS_TRIG
                S[4*k+i][16] = int(b[k][i]) * TS_TRIG
                S[16][4*k+i] = int(b[k][i]) * TS_TRIG
        S[16][16] = int(ctot) * TS_TRIG
        def add_blk(ia, ib, lam, cm, sm, sg):
            da = -lam * sg * TS_TRIG; os = lam * sg
            ra, rb = 4*ia, 4*ib
            for i in range(4): S[ra+i][ra+i] += da; S[rb+i][rb+i] += da
            R00, R01, R10, R11, R22 = os*cm, -os*sm, os*sm, os*cm, os*TS_TRIG
            S[ra+0][rb+0] += R00; S[rb+0][ra+0] += R00
            S[ra+0][rb+1] += R01; S[rb+1][ra+0] += R01
            S[ra+1][rb+0] += R10; S[rb+0][ra+1] += R10
            S[ra+1][rb+1] += R11; S[rb+1][ra+1] += R11
            S[ra+2][rb+2] += R22; S[rb+2][ra+2] += R22
            S[ra+3][rb+3] += R22; S[rb+3][ra+3] += R22
            S[16][16] += lam * sg * TS_TRIG
        add_blk(2, 3, D_CERT, TS_TRIG, 0, +1)
        add_blk(0, 1, l1, self.ch0, self.sh0, -1)
        add_blk(2, 1, l2, self.cd,  self.sd,  -1)
        add_blk(0, 3, l3, self.cb,  self.sb,  -1)
        for i in range(4):
            S[0+i][0+i]  -= 2 * (l1 + l3)
            S[4+i][4+i]  -= 2 * (l1 + l2)
            S[8+i][8+i]  -= 2 * l2
            S[12+i][12+i] -= 2 * l3
        return S

    def round_and_certify_L(self, l1_f, l2_f, l3_f, ctot_f, Q_f, b_f):
        l1 = max(0, int(round(l1_f * D_CERT)))
        l2 = max(0, int(round(l2_f * D_CERT)))
        l3 = max(0, int(round(l3_f * D_CERT)))
        ctot = int(round(ctot_f * D_CERT))
        Q = np.zeros((4, 4, 4), dtype=np.int64)
        b = np.zeros((4, 4), dtype=np.int64)
        for k in range(4):
            Qk = 0.5 * (Q_f[k] + Q_f[k].T)
            for i in range(4):
                b[k, i] = int(round(b_f[k][i] * D_CERT))
                for j in range(i, 4):
                    v = int(round(Qk[i, j] * D_CERT))
                    Q[k, i, j] = v; Q[k, j, i] = v
        S_int = self.build_exact_S_int(l1, l2, l3, ctot, Q, b)
        S_flt = np.array([[x / S_L2 for x in row] for row in S_int], dtype=np.float64)
        eigs = np.linalg.eigvalsh(S_flt)
        if eigs[0] < 1.5e-6:
            # Bump diagonal of Phi slightly by +3e-6 if needed
            bump = int(round((3.0e-6 - eigs[0]) * D_CERT)) + 10
            for k in range(4):
                for i in range(4): Q[k, i, i] += bump
            ctot += bump
            S_int = self.build_exact_S_int(l1, l2, l3, ctot, Q, b)
            S_flt = np.array([[x / S_L2 for x in row] for row in S_int], dtype=np.float64)
            eigs = np.linalg.eigvalsh(S_flt)
            if eigs[0] < 1.5e-6: return None
        shift = 0.5 * eigs[0]
        try:
            L_flt = np.linalg.cholesky(S_flt - shift * np.eye(17))
        except np.linalg.LinAlgError:
            return None
        L_int = np.rint(L_flt * S_L).astype(np.int64)
        # Verify EXACT Python big-int Gershgorin (identical to C99!)
        L_py = [[int(L_int[i, j]) for j in range(17)] for i in range(17)]
        for i in range(17):
            diag_r = 0; off_sum = 0
            for j in range(17):
                kmax = i if i < j else j
                llt = sum(L_py[i][k] * L_py[j][k] for k in range(kmax + 1))
                rij = S_int[i][j] - llt
                if i == j: diag_r = rij
                else:      off_sum += abs(rij)
            if diag_r < off_sum:
                return None
        return l1, l2, l3, ctot, Q, b, L_int

def uI_np(s, d, f):
    sqT = np.sqrt(9.0 - 30.0*s + 30.0*s*s + 15.0*d*d + 15.0*f*f)
    return np.stack([(3.0-5.0*s)/sqT, SQRT5*s/sqT, SQRT15*d/sqT, SQRT15*f/sqT], axis=-1)

def vL_np(s, d, f):
    sqT = np.sqrt(9.0 - 30.0*s + 30.0*s*s + 15.0*d*d + 15.0*f*f)
    C, Z, D, F = (3.0-5.0*s)/sqT, SQRT5*s/sqT, SQRT15*d/sqT, SQRT15*f/sqT
    return np.stack([(-2.0*C+SQRT5*Z)/3.0, (SQRT5*C+2.0*Z)/3.0, -F, -D], axis=-1)

def sample_int_box(ctx, box, is_I, ns=5, nd=6, nf=5):
    """Sample feasible (s, d, f) points INCLUDING the exact curved boundary mu^2(s, d, f) = M^2 and exact s_tip!"""
    ev = ctx.eval_box3(box)
    if ev is None: return None, None
    tb = ev[0]
    s0, s1, d0, d1, f0, f1 = [x / U for x in tb]
    M = ctx.M; M2 = M * M; r = ctx.r; sr = ctx.sr
    dmin_a = 0.0 if (d0 <= 0.0 <= d1) else min(abs(d0), abs(d1))
    # Exact feasible s_tip solving (40 - 45 M^2) s^2 - (20 - 30 M^2) s + (4 - 9 M^2 - 15 M^2 dmin_a^2) = 0
    qa = 40.0 - 45.0 * M2
    qb = -(20.0 - 30.0 * M2)
    qc = 4.0 - 9.0 * M2 - 15.0 * M2 * dmin_a * dmin_a
    disc = qb * qb - 4.0 * qa * qc
    if disc >= 0.0:
        s_tip = (-qb - math.sqrt(disc)) / (2.0 * qa)
        s1_eff = min(s1, max(s0, s_tip - 1e-11))
    else:
        s1_eff = s1
    s_grid = list(np.linspace(s0, s1_eff, ns)) if s1_eff > s0 + 1e-12 else [0.5 * (s0 + s1_eff)]
    pts = []
    for s in s_grid:
        fa, fb = max(f0, -s), min(f1, s)
        if fa > fb + 1e-12: continue
        for f in (np.linspace(fa, fb, nf) if fb > fa + 1e-12 else [0.5*(fa+fb)]):
            rem = (4.0 - 20.0*s + 25.0*s*s + 15.0*f*f) - M2 * (9.0 - 30.0*s + 30.0*s*s + 15.0*f*f)
            if rem < -1e-9: continue
            dcap = math.sqrt(max(0.0, rem) / (15.0 * M2))
            da, db = max(d0, -dcap), min(d1, dcap)
            if da > db + 1e-12: continue
            for d in (np.linspace(da, db, nd) if db > da + 1e-12 else [0.5*(da+db)]):
                T6 = 9.0 - 30.0*s + 30.0*s*s + 15.0*d*d + 15.0*f*f
                mu2 = (4.0 - 20.0*s + 25.0*s*s + 15.0*f*f) / T6
                z = r * mu2
                tmin = (1.0 - r) / (math.sqrt(1.0 - r + z) + math.sqrt(z))
                pts.append((s, d, f, tmin))
    if not pts: return None, None
    arr = np.array(pts)
    vecs = uI_np(arr[:,0], arr[:,1], arr[:,2]) if is_I else vL_np(arr[:,0], arr[:,1], arr[:,2])
    out = []
    for i in range(len(arr)):
        tl = arr[i, 3]
        out.append(tl*vecs[i]); out.append(0.5*(tl+sr)*vecs[i]); out.append(sr*vecs[i])
    return arr, np.array(out)

def fine_3d_max_and_argmax(ctx, box, is_I, Qk_int, bk_int):
    arr, _ = sample_int_box(ctx, box, is_I, ns=9, nd=11, nf=9)
    if arr is None: return -1e9, None
    vecs = uI_np(arr[:,0], arr[:,1], arr[:,2]) if is_I else vL_np(arr[:,0], arr[:,1], arr[:,2])
    Qk = Qk_int.astype(np.float64) / D_CERT
    bk = bk_int.astype(np.float64) / D_CERT
    a_q = np.einsum('ni,ij,nj->n', vecs, Qk, vecs)
    b_q = 2.0 * (vecs @ bk)
    tlo = arr[:, 3]; sr = ctx.sr
    v_lo = a_q*tlo*tlo + b_q*tlo
    v_hi = a_q*sr*sr + b_q*sr
    t_best = np.where(v_hi >= v_lo, sr, tlo)
    v = np.maximum(v_lo, v_hi)
    neg = a_q < -1e-12
    if np.any(neg):
        ts = np.clip(-b_q[neg]/(2.0*a_q[neg]), tlo[neg], sr)
        vm = a_q[neg]*ts*ts + b_q[neg]*ts
        better = vm > v[neg]
        v_neg = v[neg]; t_neg = t_best[neg]
        v_neg[better] = vm[better]; t_neg[better] = ts[better]
        v[neg] = v_neg; t_best[neg] = t_neg
    idx = int(np.argmax(v))
    return float(v[idx]), t_best[idx] * vecs[idx]

def exact_3d_oracle(box, is_I, Qk_int, bk_int, max_iters=600):
    Q_flat = np.ascontiguousarray(Qk_int.reshape(16), dtype=np.int64)
    b_flat = np.ascontiguousarray(bk_int.reshape(4),  dtype=np.int64)
    w_sdf  = np.zeros(3, dtype=np.int64)
    m_val = _EXACT3D.exact3d_max(
        int(box[0]), int(box[1]), int(box[2]), int(box[3]), int(box[4]), int(box[5]),
        1 if is_I else 0,
        Q_flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b_flat.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        int(max_iters),
        w_sdf.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
    )
    return int(m_val), (int(w_sdf[0]), int(w_sdf[1]), int(w_sdf[2]))

def sdf_to_3_rad_pts(ctx, sdf_int, is_I):
    s, d, f = sdf_int[0]/U, sdf_int[1]/U, sdf_int[2]/U
    f = max(-s, min(s, f))
    T6 = 9.0 - 30.0*s + 30.0*s*s + 15.0*d*d + 15.0*f*f
    mu2 = max(ctx.M*ctx.M, (4.0 - 20.0*s + 25.0*s*s + 15.0*f*f) / T6)
    z = ctx.r * mu2
    tl = (1.0 - ctx.r) / (math.sqrt(1.0 - ctx.r + z) + math.sqrt(z))
    vec = uI_np(s, d, f) if is_I else vL_np(s, d, f)
    sr = ctx.sr
    return np.array([tl*vec, 0.5*(tl+sr)*vec, sr*vec])

def solve_node_sdp(ctx, boxes):
    """Attempt 17x17 separable PSD certification on `boxes`.
    Returns:
      ('CERT', cert_tuple) if certified exact floating-point-free, OR
      ('SPLIT', (k, dim, mid)) using exact dual-moment variance-reduction branching (Law of Total Variance)!
    """
    A = []; P = []
    for k in range(4):
        arr, pts = sample_int_box(ctx, boxes[k], k in (0, 2), ns=5, nd=6, nf=5)
        if pts is None: return ('SPLIT', None)
        A.append(arr); P.append(pts)
    Z4 = np.zeros((4, 4))
    best_split_hint = None
    for cp_round in range(4):
        l1, l2, l3 = cp.Variable(nonneg=True), cp.Variable(nonneg=True), cp.Variable(nonneg=True)
        Q = [cp.Variable((4, 4), symmetric=True) for _ in range(4)]
        b = [cp.Variable(4) for _ in range(4)]
        ct = cp.Variable(); m = [cp.Variable() for _ in range(4)]
        rows = [[Q[i] if j==i else Z4 for j in range(4)] + [cp.reshape(b[i],(4,1),order='C')] for i in range(4)]
        rows.append([cp.reshape(b[j],(1,4),order='C') for j in range(4)] + [cp.reshape(ct,(1,1),order='C')])
        L_mat = ctx.G4 + l1*ctx.G1 + l2*ctx.G2 + l3*ctx.G3
        cons = [cp.bmat(rows) - L_mat - 4.0e-6 * np.eye(17) >> 0, l1 <= 15.0, l2 <= 10.0, l3 <= 10.0]
        pt_cons = []
        for k, pts in enumerate(P):
            c_pt = (cp.sum(cp.multiply(pts @ Q[k], pts), axis=1) + 2.0*(pts @ b[k]) <= m[k])
            pt_cons.append(c_pt); cons.append(c_pt)
            cons.append(Q[k] <= 40.0); cons.append(Q[k] >= -40.0)
            cons.append(b[k] <= 40.0); cons.append(b[k] >= -40.0)
        prob = cp.Problem(cp.Minimize(sum(m) + ct), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            return ('SPLIT', best_split_hint)

        # Compute exact dual-moment variance-reduction split hint from Clarabel duals (zero extra cost!)
        if prob.value is not None and all(c.dual_value is not None for c in pt_cons):
            best_gain = -1.0
            for k in range(4):
                w = np.maximum(0.0, np.asarray(pt_cons[k].dual_value, dtype=float))
                w_tot = float(w.sum())
                if w_tot < 1e-12: continue
                w /= w_tot
                # Each row in A[k] corresponds to 3 consecutive rows in P[k]
                n_orig = len(A[k])
                w_orig = w[:3*n_orig].reshape(n_orig, 3).sum(axis=1)
                p_orig = P[k][:3*n_orig]
                w_o_sum = float(w_orig.sum())
                if w_o_sum < 1e-9: continue
                ev_k = ctx.eval_box3(boxes[k])
                if ev_k is None: continue
                tb = ev_k[0]
                raw = boxes[k]
                sdf = A[k][:, :3]
                # Repeat each sdf coord 3x to align with p_orig (4D embedded vectors)
                sdf3 = np.repeat(sdf, 3, axis=0)
                w3 = w[:3*n_orig]
                w3 = w3 / max(float(w3.sum()), 1e-12)
                for dim in range(3):
                    lo_t, hi_t = tb[2*dim], tb[2*dim+1]
                    if hi_t - lo_t <= 2: continue
                    mean_c = float((w3 * sdf3[:, dim]).sum())
                    mid_i = int(round(mean_c * U))
                    # Clamp mid strictly inside [lo_t + 15% span, hi_t - 15% span] so both children shrink!
                    pad = max(1, (hi_t - lo_t) * 15 // 100)
                    mid_i = max(lo_t + pad, min(hi_t - pad, mid_i))
                    if not (raw[2*dim] < mid_i < raw[2*dim+1]):
                        mid_i = (lo_t + hi_t) // 2
                    if not (raw[2*dim] < mid_i < raw[2*dim+1]): continue
                    thr = mid_i / U
                    mL = sdf3[:, dim] <= thr
                    pL = float(w3[mL].sum()); pR = 1.0 - pL
                    if pL < 1e-6 or pR < 1e-6: continue
                    muL = (w3[mL, None] * p_orig[mL]).sum(axis=0) / pL
                    muR = (w3[~mL, None] * p_orig[~mL]).sum(axis=0) / pR
                    gain = pL * pR * float(np.sum((muL - muR)**2))
                    if gain > best_gain:
                        best_gain = gain
                        best_split_hint = (k, dim, mid_i)

        if prob.value is None or prob.value >= -4.0e-5:
            return ('SPLIT', best_split_hint)

        rounded = ctx.round_and_certify_L(l1.value, l2.value, l3.value, ct.value,
                                          [Qk.value for Qk in Q], [bk.value for bk in b])
        if rounded is None:
            return ('SPLIT', best_split_hint)
        l1_i, l2_i, l3_i, ctot_i, Q_i, b_i, L_i = rounded

        # EXACT FLOATING-POINT-FREE C99 CENTERED-FORM 3D ORACLE (2000 iters = ~0.6ms!)
        m_ex = [0]*4; wsdf = [None]*4
        for k in range(4):
            m_ex[k], wsdf[k] = exact_3d_oracle(boxes[k], k in (0, 2), Q_i[k], b_i[k], max_iters=2000)
        tot_ex = sum(m_ex) + ctot_i
        if tot_ex >= 0 and tot_ex < 800000: # within +0.008: refine oracle to 6000 iters (~1.8ms)!
            for k in range(4):
                m_ex[k], wsdf[k] = exact_3d_oracle(boxes[k], k in (0, 2), Q_i[k], b_i[k], max_iters=6000)
            tot_ex = sum(m_ex) + ctot_i
        if tot_ex < 0:
            # Give each of the 4 boxes 1/5 of the negative slack (4 * floor((-tot_ex-1)/5) < -tot_ex ALWAYS!)
            slack = (-tot_ex - 1) // 5
            m_int = [m_ex[k] + slack for k in range(4)]
            assert sum(m_int) + ctot_i < 0
            return ('CERT', (l1_i, l2_i, l3_i, ctot_i, m_int, Q_i, b_i, L_i, tot_ex / D_CERT))

        # Cutting-plane polish: add exact worst continuous 3D points from oracle AND track largest wrapping gap!
        m_sdp = [float(v.value) for v in m]
        worst_gap_k = max(range(4), key=lambda k: m_ex[k]/D_CERT - m_sdp[k])
        added_any = False
        for k in range(4):
            cand_pts = sdf_to_3_rad_pts(ctx, wsdf[k], k in (0, 2))
            Qk_f = Q_i[k] / D_CERT; bk_f = b_i[k] / D_CERT
            actual_v = max(float(p @ Qk_f @ p + 2.0 * bk_f @ p) for p in cand_pts)
            if actual_v > m_sdp[k] + 2e-5:
                P[k] = np.vstack([P[k], cand_pts])
                added_any = True
        if not added_any:
            # Pure 3D interval wrapping -> split the worst-gap box k!
            ev_w = ctx.eval_box3(boxes[worst_gap_k])
            if ev_w is not None:
                tb = ev_w[0]; raw = boxes[worst_gap_k]
                spans = [(16*(tb[1]-tb[0]), 0), (13*(tb[3]-tb[2]), 1), (13*(tb[5]-tb[4]), 2)]
                spans.sort(reverse=True)
                for _, dim in spans:
                    mid = (tb[2*dim] + tb[2*dim+1]) // 2
                    if raw[2*dim] < mid < raw[2*dim+1]:
                        return ('SPLIT', (worst_gap_k, dim, mid))
            return ('SPLIT', best_split_hint)
    return ('SPLIT', best_split_hint)

def choose_split(ctx, boxes, outer_only=False):
    """Choose best (k, dim, mid) using tightened box spans while keeping mid strictly inside raw box!"""
    cand = [0, 1] if outer_only else [0, 1, 2, 3]
    best = (-1, 0, 0, 0)
    for k in cand:
        raw = boxes[k]
        ev = ctx.eval_box3(raw)
        tb = ev[0]
        k_mult = 3 if (not outer_only and k < 2) else 1
        # Peel off huge infeasible margins in 1 step if tightened box is much smaller than raw!
        for dim, (r0, r1, t0, t1, wt) in enumerate([
            (raw[0], raw[1], tb[0], tb[1], 16 * k_mult),
            (raw[2], raw[3], tb[2], tb[3], 13 * k_mult),
            (raw[4], raw[5], tb[4], tb[5], 13 * k_mult),
        ]):
            # Check if we can peel infeasible tail cleanly (only when peel removes >= 35% of raw span)
            if r1 - t1 > max(1000, (r1 - r0) * 35 // 100) and r0 < t1 + 1 < r1:
                sc = wt * (r1 - t1) * 2
                if sc > best[0]: best = (sc, k, dim, t1 + 1)
            if t0 - r0 > max(1000, (r1 - r0) * 35 // 100) and r0 < t0 - 1 < r1:
                sc = wt * (t0 - r0) * 2
                if sc > best[0]: best = (sc, k, dim, t0 - 1)
            if t1 - t0 > 1:
                mid = (t0 + t1) // 2
                if r0 < mid < r1:
                    sc = wt * (t1 - t0)
                    if sc > best[0]: best = (sc, k, dim, mid)
    assert best[0] > 0, f"Cannot split boxes={boxes}"
    return best[1], best[2], best[3]

def apply_split(boxes, k, dim, mid):
    left = [list(b) for b in boxes]; right = [list(b) for b in boxes]
    left[k][2*dim + 1] = mid
    right[k][2*dim]    = mid
    return [tuple(b) for b in left], [tuple(b) for b in right]

def build_d13_only_tree(ctx, boxes, stats, depth=0):
    """Certify a region completely OUTSIDE the d13 hull using ONLY INFEAS / ORDER_KILL / D13_KILL!"""
    evs = [ctx.eval_box3(b) for b in boxes[:2]]
    if evs[0] is None or evs[1] is None:
        stats['infeas'] += 1
        return ('I',)
    if boxes[0][3] < abs_min_iv(boxes[1][2], boxes[1][3]):
        stats['order'] += 1
        return ('O',)
    if ctx.d13_killed(boxes[0], boxes[1]):
        stats['d13'] += 1
        return ('D',)
    if depth > 45:
        raise RuntimeError(f"d13_only_tree failed to kill box outside hull! b1={boxes[0]}, b3={boxes[1]}")
    k, dim, mid = choose_split(ctx, boxes, outer_only=True)
    left, right = apply_split(boxes, k, dim, mid)
    stats['split'] += 1
    return ('S', k, dim, mid,
            build_d13_only_tree(ctx, left, stats, depth + 1),
            build_d13_only_tree(ctx, right, stats, depth + 1))

def compute_exact_hull(ctx, root1, root3, sz_lim=250000):
    """Find exact integer bounding hull (H1, H3) of all (b1, b3) not killed by INFEAS/ORDER/D13."""
    h1 = [U, -U, U, -U, U, -U]
    h3 = [U, -U, U, -U, U, -U]
    def bsz(b): return max(4*(b[1]-b[0]), b[3]-b[2], 2*(b[5]-b[4]))
    def rec(b1, b3):
        e1 = ctx.eval_box3(b1)
        if e1 is None: return
        e3 = ctx.eval_box3(b3)
        if e3 is None: return
        b1t, b3t = e1[0], e3[0]
        if b1t[3] < abs_min_iv(b3t[2], b3t[3]): return
        if ctx.d13_killed(b1t, b3t): return
        s1, s3 = bsz(b1t), bsz(b3t)
        if s1 <= sz_lim and s3 <= sz_lim:
            for i in (0, 2, 4):
                if b1t[i] < h1[i]: h1[i] = b1t[i]
                if b3t[i] < h3[i]: h3[i] = b3t[i]
            for i in (1, 3, 5):
                if b1t[i] > h1[i]: h1[i] = b1t[i]
                if b3t[i] > h3[i]: h3[i] = b3t[i]
            return
        if s1 >= s3:
            b = b1t; ws, wd, wf = 4*(b[1]-b[0]), b[3]-b[2], 2*(b[5]-b[4])
            if ws >= wd and ws >= wf: m=(b[0]+b[1])//2; rec((b[0],m,b[2],b[3],b[4],b[5]),b3t); rec((m,b[1],b[2],b[3],b[4],b[5]),b3t)
            elif wd >= wf:            m=(b[2]+b[3])//2; rec((b[0],b[1],b[2],m,b[4],b[5]),b3t); rec((b[0],b[1],m,b[3],b[4],b[5]),b3t)
            else:                     m=(b[4]+b[5])//2; rec((b[0],b[1],b[2],b[3],b[4],m),b3t); rec((b[0],b[1],b[2],b[3],m,b[5]),b3t)
        else:
            b = b3t; ws, wd, wf = 4*(b[1]-b[0]), b[3]-b[2], 2*(b[5]-b[4])
            if ws >= wd and ws >= wf: m=(b[0]+b[1])//2; rec(b1t,(b[0],m,b[2],b[3],b[4],b[5])); rec(b1t,(m,b[1],b[2],b[3],b[4],b[5]))
            elif wd >= wf:            m=(b[2]+b[3])//2; rec(b1t,(b[0],b[1],b[2],m,b[4],b[5])); rec(b1t,(b[0],b[1],m,b[3],b[4],b[5]))
            else:                     m=(b[4]+b[5])//2; rec(b1t,(b[0],b[1],b[2],b[3],b[4],m)); rec(b1t,(b[0],b[1],b[2],b[3],m,b[5]))
    rec(root1, root3)
    # Pad hull outward by +20000 (~0.002) so outside regions close rapidly in d13_only_tree!
    pad = 10000
    H1 = (max(root1[0], h1[0]-pad), min(root1[1], h1[1]+pad),
          max(root1[2], h1[2]-pad), min(root1[3], h1[3]+pad),
          max(root1[4], h1[4]-pad), min(root1[5], h1[5]+pad))
    H3 = (max(root3[0], h3[0]-pad), min(root3[1], h3[1]+pad),
          max(root3[2], h3[2]-pad), min(root3[3], h3[3]+pad),
          max(root3[4], h3[4]-pad), min(root3[5], h3[5]+pad))
    return H1, H3

def sample_min_d13_sq(ctx, b1, b3):
    """Fast heuristic check: min exact d13_sq on a 4x4x3 sample of (b1, b3) (with d1 >= |d3|).
    If > 1.001, (b1, b3) is almost certainly a dead d13 halo box -> split ONLY (b1, b3), zero SDP calls!
    """
    a1, p1 = sample_int_box(ctx, b1, True,  4, 4, 3)
    a3, p3 = sample_int_box(ctx, b3, False, 4, 4, 3)
    if p1 is None or p3 is None:
        return 9.9
    x1 = p1[0::3] # t_min * u1
    c, s = ctx.ch0 / TS_TRIG, ctx.sh0 / TS_TRIG
    Rh = np.array([[c, -s, 0.0, 0.0], [s, c, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 1.0]])
    y3 = p3[0::3] @ Rh.T # t_min * R(h0) v3
    # Mask to pairs satisfying d1 >= |d3| - 0.002!
    d1_v = a1[:, 1]; d3_v = np.abs(a3[:, 1])
    ok = (d1_v[:, None] >= d3_v[None, :] - 0.002)
    if not np.any(ok):
        return 9.9
    d13 = np.sum((x1[:, None, :] - y3[None, :, :])**2, axis=-1)
    return float(d13[ok].min())

def build_sdp_subtree(ctx, boxes, stats, depth=0):
    evs = [ctx.eval_box3(b) for b in boxes]
    if any(e is None for e in evs):
        stats['infeas'] += 1
        return ('I',)
    if boxes[0][3] < abs_min_iv(boxes[1][2], boxes[1][3]):
        stats['order'] += 1
        return ('O',)
    if ctx.d13_killed(boxes[0], boxes[1]):
        stats['d13'] += 1
        return ('D',)

    # ALWAYS TRY SDP FIRST! Never pre-split a box that a single 17x17 SDP already certifies!
    stats['sdp_calls'] += 1
    status, payload = solve_node_sdp(ctx, boxes)
    if status == 'CERT':
        stats['sdp'] += 1
        if stats['sdp'] % 25 == 0:
            print(f"  [gen] sdp_certs={stats['sdp']} (calls={stats['sdp_calls']}, d13={stats['d13']}, order={stats['order']}, depth={depth})", flush=True)
        return ('C', payload)

    if stats['sdp_calls'] > stats['max_sdps']:
        raise RuntimeError(f"Exceeded max_sdps={stats['max_sdps']} (certs={stats['sdp']})")

    # ONLY AFTER SDP FAILS: use dual-moment variance-reduction split hint (or ORDER/D13 fallback)!
    b1t, b3t = evs[0][0], evs[1][0]
    d3_max = abs_max_iv(b3t[2], b3t[3])
    if b1t[2] < d3_max - 30000 and depth >= 8:
        w1 = b1t[3] - b1t[2]; w3 = b3t[3] - b3t[2]
        if w1 >= w3 and w1 > 1:
            k, dim, mid = 0, 1, (b1t[2] + b1t[3]) // 2
            if not (boxes[0][2] < mid < boxes[0][3]): mid = (boxes[0][2] + boxes[0][3]) // 2
        elif w3 > 1:
            k, dim, mid = 1, 1, (b3t[2] + b3t[3]) // 2
            if not (boxes[1][2] < mid < boxes[1][3]): mid = (boxes[1][2] + boxes[1][3]) // 2
        else:
            k, dim, mid = choose_split(ctx, boxes, outer_only=True)
    elif sample_min_d13_sq(ctx, boxes[0], boxes[1]) > 1.0008:
        k, dim, mid = choose_split(ctx, boxes, outer_only=True)
    elif payload is not None:
        k, dim, mid = payload
    else:
        k, dim, mid = choose_split(ctx, boxes, outer_only=False)

    if depth >= 45:
        print(f"  [DEEP d={depth}] d13_min={sample_min_d13_sq(ctx, boxes[0], boxes[1]):.6f} b1={b1t} b3={b3t}", flush=True)

    left, right = apply_split(boxes, k, dim, mid)
    stats['split'] += 1
    return ('S', k, dim, mid,
            build_sdp_subtree(ctx, left,  stats, depth + 1),
            build_sdp_subtree(ctx, right, stats, depth + 1))

def _solve_worker_task(args):
    params, boxes, max_sdps_sub, tid = args
    r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num = params
    ctx = ExactCtx(r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num, 100000)
    st = {'infeas': 0, 'order': 0, 'd13': 0, 'sdp': 0, 'split': 0, 'sdp_calls': 0, 'max_sdps': max_sdps_sub}
    tree = build_sdp_subtree(ctx, boxes, st, depth=3)
    print(f"  [worker {tid}] DONE: sdp={st['sdp']} (calls={st['sdp_calls']}, d13={st['d13']}, order={st['order']})", flush=True)
    return tree, st

def build_parallel_sdp_root(ctx, boxes, params, stats, split_depth=4, n_workers=4):
    """Split ONLY (b1, b3) down to split_depth so d13/order work is NEVER duplicated across (bx,by)!"""
    leaves = []
    def collect_top(cur, d):
        if any(ctx.eval_box3(b) is None for b in cur[:2]):
            stats['infeas'] += 1; return ('I',)
        if cur[0][3] < abs_min_iv(cur[1][2], cur[1][3]):
            stats['order'] += 1; return ('O',)
        if ctx.d13_killed(cur[0], cur[1]):
            stats['d13'] += 1; return ('D',)
        if d == split_depth:
            idx = len(leaves)
            leaves.append(cur)
            return ('LEAF_SLOT', idx)
        k, dim, mid = choose_split(ctx, cur, outer_only=True)
        left, right = apply_split(cur, k, dim, mid)
        stats['split'] += 1
        return ('S', k, dim, mid, collect_top(left, d + 1), collect_top(right, d + 1))

    skeleton = collect_top(boxes, 0)
    print(f"  [parallel] Dispatching {len(leaves)} surviving outer (b1,b3) subtrees across {n_workers} workers...", flush=True)
    per_sub = max(1000, stats['max_sdps'] // 2)
    tasks = [(params, b, per_sub, i) for i, b in enumerate(leaves)]
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(_solve_worker_task, tasks))

    subtrees = []
    for tr, st in results:
        subtrees.append(tr)
        for k_s in ('infeas', 'order', 'd13', 'sdp', 'split', 'sdp_calls'):
            stats[k_s] += st[k_s]

    def stitch(node):
        if node[0] in ('I', 'O', 'D'): return node
        if node[0] == 'LEAF_SLOT': return subtrees[node[1]]
        return ('S', node[1], node[2], node[3], stitch(node[4]), stitch(node[5]))
    return stitch(skeleton)

def build_peeled_tree(ctx, boxes, H1, H3, params, stats, n_workers=4):
    """Peel all 12 faces of (H1, H3) off boxes[0], boxes[1]; outside -> d13_only_tree, inside -> parallel SDP!"""
    cuts = [
        (0, 0, H1[0], True),  (0, 0, H1[1], False),
        (0, 1, H1[2], True),  (0, 1, H1[3], False),
        (0, 2, H1[4], True),  (0, 2, H1[5], False),
        (1, 0, H3[0], True),  (1, 0, H3[1], False),
        (1, 1, H3[2], True),  (1, 1, H3[3], False),
        (1, 2, H3[4], True),  (1, 2, H3[5], False),
    ]
    def peel(cur_boxes, idx):
        while idx < len(cuts):
            k, dim, val, is_lo = cuts[idx]
            lo, hi = cur_boxes[k][2*dim], cur_boxes[k][2*dim + 1]
            if lo < val < hi:
                left, right = apply_split(cur_boxes, k, dim, val)
                stats['split'] += 1
                if is_lo:
                    return ('S', k, dim, val, build_d13_only_tree(ctx, left, stats), peel(right, idx + 1))
                else:
                    return ('S', k, dim, val, peel(left, idx + 1), build_d13_only_tree(ctx, right, stats))
            idx += 1
        print(f"  [peel] Outside certified! (d13={stats['d13']}, order={stats['order']}, infeas={stats['infeas']}). Running {n_workers}-worker parallel SDP...", flush=True)
        return build_parallel_sdp_root(ctx, cur_boxes, params, stats, split_depth=4, n_workers=n_workers)
    return peel(boxes, 0)

def count_nodes(node):
    if node[0] == 'S': return 1 + count_nodes(node[4]) + count_nodes(node[5])
    return 1

def write_node(f, node):
    tag = node[0]
    if tag in ('I', 'O', 'D'):
        f.write(f"{tag}\n")
    elif tag == 'S':
        _, k, dim, mid, L, R = node
        f.write(f"S {k} {dim} {mid}\n")
        write_node(f, L)
        write_node(f, R)
    elif tag == 'C':
        l1, l2, l3, ctot, m_int, Q_i, b_i, L_i, _ = node[1]
        parts = [f"C {l1} {l2} {l3} {ctot} {m_int[0]} {m_int[1]} {m_int[2]} {m_int[3]}"]
        for k in range(4):
            q_vals = [str(int(Q_i[k, i, j])) for i in range(4) for j in range(i, 4)]
            b_vals = [str(int(b_i[k, i])) for i in range(4)]
            parts.append(" ".join(q_vals + b_vals))
        l_vals = [str(int(L_i[i, j])) for i in range(17) for j in range(i + 1)]
        parts.append(" ".join(l_vals))
        f.write(" ".join(parts) + "\n")

def main():
    r_num     = int(sys.argv[1])
    r_den     = int(sys.argv[2])
    h0_num    = int(sys.argv[3])
    beta_num  = int(sys.argv[4])
    delta_num = int(sys.argv[5])
    a2_num    = int(sys.argv[6])
    b_num     = int(sys.argv[7])
    outer_sz  = int(sys.argv[8])
    out_path  = sys.argv[9]
    max_sdps  = int(sys.argv[10]) if len(sys.argv) > 10 else 1500
    n_workers = int(sys.argv[11]) if len(sys.argv) > 11 else 4

    t0 = time.time()
    ctx = ExactCtx(r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num, 100000)
    S_MAX = U // 10
    D_MAX = div_ceil(U, 3)
    root4 = [
        (0, S_MAX, 0,      D_MAX, -S_MAX, S_MAX),
        (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
        (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
        (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
    ]
    stats = {'infeas': 0, 'order': 0, 'd13': 0, 'sdp': 0, 'split': 0, 'sdp_calls': 0, 'max_sdps': max_sdps}
    print(f"Generating exact peeled-hull certificate for r={r_num}/{r_den} ({r_num/r_den:.5f}), h0={h0_num}, beta={beta_num}, delta={delta_num}, hull_sz={outer_sz}, workers={n_workers}...", flush=True)
    H1, H3 = compute_exact_hull(ctx, root4[0], root4[1], sz_lim=outer_sz)
    print(f"  Exact padded hull: H1={H1}, H3={H3} (found in {time.time()-t0:.2f}s)", flush=True)
    params = (r_num, r_den, h0_num, beta_num, delta_num, a2_num, b_num)
    tree = build_peeled_tree(ctx, root4, H1, H3, params, stats, n_workers=n_workers)
    n_nodes = count_nodes(tree)
    with open(out_path, "w") as f:
        f.write(f"HEADER {r_num} {r_den} {h0_num} {beta_num} {delta_num} {a2_num} {b_num} 100000 {U} {D_CERT} {S_L} {n_nodes}\n")
        write_node(f, tree)
    print(f"DONE in {time.time()-t0:.2f}s! Wrote {out_path} ({n_nodes} nodes: INFEAS={stats['infeas']}, ORDER={stats['order']}, D13={stats['d13']}, SDP={stats['sdp']}, SPLIT={stats['split']}, sdp_calls={stats['sdp_calls']})")

if __name__ == '__main__':
    main()
