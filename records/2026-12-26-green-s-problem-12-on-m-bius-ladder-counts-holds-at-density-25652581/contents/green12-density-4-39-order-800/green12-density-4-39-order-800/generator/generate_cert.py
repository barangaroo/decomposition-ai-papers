#!/usr/bin/env python3
"""
Exact Rational Certificate Generator for Ben Green's Problem 12 at Density 4/39 (C* = 39/4).

Produces `cert_green12_4of39.json` containing ONLY exact integer pairs [num, den]
(zero floating-point numbers anywhere in the certificate) proving:
  For every finite abelian group G and every f: G -> [0, 39/4] with E[f] = 1,
  t = tr(T^5) >= 1.
  In particular, for every A subseteq G with 39|A| >= 4|G|, m^15 <= N^5 L.

Note: This script uses numpy/scipy ONLY as an untrusted oracle to search for candidate
rational parameters; every single emitted certificate piece is immediately checked in
exact arbitrary-precision integer/Fraction Bernstein arithmetic before being written.
"""
import json
import math
import os
import sys
import time

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(OUT_DIR, "cert_green12_4of39.json")

C_STAR = Fraction(39, 4)
K_F = C_STAR - 1  # 35/4
POLY_K = 10 + 10*K_F + 5*K_F**2 + K_F**3  # 73615/64


def frac_to_pair(f: Fraction):
    return [int(f.numerator), int(f.denominator)]


def quantize(val: float, den: int, mode: str = "nearest") -> Fraction:
    if mode == "floor":
        return Fraction(math.floor(val * den), den)
    elif mode == "ceil":
        return Fraction(math.ceil(val * den), den)
    return Fraction(round(val * den), den)


# =============================================================================
# EXACT 1D AND 3D INTEGER-SCALED BERNSTEIN KERNELS (ZERO FLOATS!)
# =============================================================================

def poly1d_to_bern(coeffs, a: Fraction, b: Fraction):
    """Exact Bernstein coefficients of sum coeffs[k] x^k on [a, b]."""
    d = len(coeffs) - 1
    w = b - a
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            q[j] += ck * math.comb(k, j) * (a ** (k - j)) * (w ** j)
    bern = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        s = Fraction(0)
        for j in range(i + 1):
            s += q[j] * math.comb(i, j) / Fraction(math.comb(d, j))
        bern[i] = s
    return bern


def poly1d_shift(coeffs, h0: Fraction):
    """Exact coefficients of P(h0 + u) in powers of u."""
    d = len(coeffs) - 1
    out = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            out[j] += ck * math.comb(k, j) * (h0 ** (k - j))
    return out


def certify_univariate_nonneg_on_ray(coeffs, h_split: Fraction = Fraction(3), max_depth: int = 12):
    """Certify P(h) >= 0 for all h >= 0 via exact rational Bernstein bisection on [0, h_split]
    and shifted monomials P(h_split + u) >= 0 on [h_split, inf). Returns list of subintervals."""
    tail = poly1d_shift(coeffs, h_split)
    if min(tail) < 0:
        return None
    intervals = []
    stack = [(Fraction(0), h_split, 0)]
    while stack:
        lo, hi, dep = stack.pop()
        b = poly1d_to_bern(coeffs, lo, hi)
        if min(b) >= 0:
            intervals.append([frac_to_pair(lo), frac_to_pair(hi)])
        else:
            if dep >= max_depth:
                return None
            mid = (lo + hi) / 2
            stack.append((mid, hi, dep + 1))
            stack.append((lo, mid, dep + 1))
    intervals.sort(key=lambda iv: Fraction(iv[0][0], iv[0][1]))
    return {"h_split": frac_to_pair(h_split), "intervals": intervals}


def sec2_poly_pair(a: Fraction, b: Fraction, r: Fraction, thV: Fraction, thM3: Fraction,
                   m: Fraction, n: Fraction, x_anchor: Fraction):
    """Return exact coefficient lists (deg 6) for:
      P_lo(h) = B(h; x_anchor) + R_r(h) * h^4
      P_hi(h) = B(h; x_anchor) + R_r(h) * C*^2 * h^2
    where B(h; x) = (64ab/9 + 8br/3 + thV) h^2 - (4b/3) h^3 - C*^2 h^2 (h - 6r)^2 / 108
                    - (32 b a^2 / 9 + 4 b^2 / 3 + n + 2 thV) h + (n + thV - m)
                    - thM3 * h * (h - (1 + x))^2
          R_r(h)  = h^2/12 - 7 r h / 3 - r^2.
    """
    C2 = C_STAR * C_STAR
    m1 = 1 + x_anchor
    # B(h) up to deg 4:
    B = [Fraction(0)] * 7
    B[0] = n + thV - m
    B[1] = -(Fraction(32, 9) * b * a * a + Fraction(4, 3) * b * b + n + 2 * thV) - thM3 * m1 * m1
    B[2] = Fraction(64, 9) * a * b + Fraction(8, 3) * b * r + thV - C2 * 36 * r * r / 108 + 2 * thM3 * m1
    B[3] = -Fraction(4, 3) * b + C2 * 12 * r / 108 - thM3
    B[4] = -C2 / 108
    # R_r(h) = -r^2 - (7r/3) h + (1/12) h^2
    R0, R1, R2 = -r * r, -Fraction(7, 3) * r, Fraction(1, 12)
    P_lo = list(B)
    P_lo[4] += R0
    P_lo[5] += R1
    P_lo[6] += R2
    P_hi = list(B)
    P_hi[2] += C2 * R0
    P_hi[3] += C2 * R1
    P_hi[4] += C2 * R2
    return P_lo, P_hi


def certify_sec2_row(a, b, r, thV, thM3, m, n, xL: Fraction, xR: Fraction, h_split=Fraction(3)):
    """Certify Section 2 row across [xL, xR] (checking endpoints xL, xR if thM3 > 0)."""
    anchors = [xL, xR] if thM3 > 0 and xL != xR else [xL]
    certs = []
    for xa in anchors:
        P_lo, P_hi = sec2_poly_pair(a, b, r, thV, thM3, m, n, xa)
        c_lo = certify_univariate_nonneg_on_ray(P_lo, h_split)
        if c_lo is None:
            return None
        c_hi = certify_univariate_nonneg_on_ray(P_hi, h_split)
        if c_hi is None:
            return None
        certs.append({"x_anchor": frac_to_pair(xa), "lo": c_lo, "hi": c_hi})
    return certs


# =============================================================================
# EXACT INTEGER-SCALED 3D TENSOR-PRODUCT POLYNOMIAL & BERNSTEIN CHECKER
# =============================================================================

def poly_mul(p, q):
    res = {}
    for (ax, az, av), va in p.items():
        if va == 0:
            continue
        for (bx, bz, bv), vb in q.items():
            if vb == 0:
                continue
            k = (ax + bx, az + bz, av + bv)
            res[k] = res.get(k, Fraction(0)) + va * vb
    return {k: v for k, v in res.items() if v != 0}


def poly_add(p, q, scale=Fraction(1)):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, Fraction(0)) + v * scale
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_scale(p, s: Fraction):
    if s == 0:
        return {}
    return {k: v * s for k, v in p.items()}


_BERN_MAT_CACHE = {}

def bern_mat_int(deg: int, a: Fraction, b: Fraction):
    """Return (int_matrix, common_denom_int) for 1D Bernstein conversion on [a, b]."""
    key = (deg, a, b)
    if key in _BERN_MAT_CACHE:
        return _BERN_MAT_CACHE[key]
    w = b - a
    M = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
    for k in range(deg + 1):
        for j in range(k + 1):
            qjk = Fraction(math.comb(k, j)) * (a ** (k - j)) * (w ** j)
            inv_cdj = Fraction(1, math.comb(deg, j))
            for i in range(j, deg + 1):
                M[i][k] += qjk * math.comb(i, j) * inv_cdj
    den = 1
    for row in M:
        for val in row:
            den = math.lcm(den, val.denominator)
    Mi = [[int(val * den) for val in row] for row in M]
    _BERN_MAT_CACHE[key] = (Mi, den)
    return Mi, den


def check_3d_bern_nonneg(poly_dict, xL: Fraction, xR: Fraction,
                         za: Fraction, zb: Fraction, va: Fraction, vb: Fraction):
    """Exact arbitrary-precision INTEGER 3D Bernstein check!
    Returns (is_nonneg: bool, min_float_approx: float)."""
    if not poly_dict:
        return True, 0.0
    dx = max(k[0] for k in poly_dict)
    dz = max(k[1] for k in poly_dict)
    dv = max(k[2] for k in poly_dict)
    # Clear common denominator of poly_dict into exact ints:
    den_p = 1
    for val in poly_dict.values():
        den_p = math.lcm(den_p, val.denominator)
    T = [[[0] * (dv + 1) for _ in range(dz + 1)] for _ in range(dx + 1)]
    for (ix, iz, iv), val in poly_dict.items():
        T[ix][iz][iv] = int(val * den_p)
    Mx, den_x = bern_mat_int(dx, xL, xR)
    Mz, den_z = bern_mat_int(dz, za, zb)
    Mv, den_v = bern_mat_int(dv, va, vb)
    # Contract v:
    T1 = [[[sum(Mv[iv2][iv] * T[ix][iz][iv] for iv in range(dv + 1))
            for iv2 in range(dv + 1)] for iz in range(dz + 1)] for ix in range(dx + 1)]
    # Contract z:
    T2 = [[[sum(Mz[iz2][iz] * T1[ix][iz][iv2] for iz in range(dz + 1))
            for iv2 in range(dv + 1)] for iz2 in range(dz + 1)] for ix in range(dx + 1)]
    # Contract x and track min:
    min_int = None
    for ix2 in range(dx + 1):
        Mx_row = Mx[ix2]
        for iz2 in range(dz + 1):
            for iv2 in range(dv + 1):
                val = sum(Mx_row[ix] * T2[ix][iz2][iv2] for ix in range(dx + 1))
                if min_int is None or val < min_int:
                    min_int = val
    tot_den = den_p * den_x * den_z * den_v
    return (min_int >= 0), float(Fraction(min_int, tot_den))


# =============================================================================
# PART 1: EXACT SMALL-x CERTIFICATE ON (0, 11/100]
# =============================================================================

def build_small_x_cert():
    """Unified Momentum-Block-Diagonal small-x proof on (0, 11/100] using E_h <= (3/20) x."""
    x0 = Fraction(11, 100)
    gamma = Fraction(13, 10)  # 1.3
    # Rational upper bounds certified by exact integer powers:
    # K = 35/4 = 8.75:
    K14 = Fraction(7, 4)        # (7/4)^4 = 2401/256 > 35/4 = 2240/256
    K12 = Fraction(3, 1)        # 3^2 = 9 > 35/4
    K34 = Fraction(51, 10)      # (51/10)^4 = 6765201/10000 > (35/4)^3 = 42875/64 = 669.921875 -> 51^4/10^4 = 676.5201!
    x0_14 = Fraction(3, 5)      # (3/5)^4 = 81/625 = 0.1296 > 11/100
    x0_12 = Fraction(1, 3)      # (1/3)^2 = 1/9 = 0.1111... > 11/100
    inv_sqrt3 = Fraction(58, 100)  # (58/100)^2 = 3364/10000 > 1/3 = 3333.33.../10000
    assert K14**4 >= K_F and K12**2 >= K_F and K34**4 >= K_F**3
    assert x0_14**4 >= x0 and x0_12**2 >= x0 and 3 * (inv_sqrt3**2) >= 1

    # Bilateral shift for small x: d = 3/4, eta = 1/2
    d_sm, eta_sm = Fraction(3, 4), Fraction(1, 2)
    c_sm, gam_sm = d_sm + 4*eta_sm, d_sm + 2*eta_sm
    L_sm = max(c_sm / (c_sm - 1), d_sm / (1 - d_sm), (1 + d_sm) * (1 + c_sm) / (c_sm - d_sm))
    Ab_sm, Bb_sm = 1 + eta_sm**2 / gam_sm, L_sm / gam_sm
    max_quad = (Ab_sm + Bb_sm)**2 / (4 * Bb_sm)  # 28561/23520

    # Condition 1 upper bound tc:
    # tc >= (3/20) * [ (4/27 + (3/20)*x0)/gamma^4 + 2*(2/3)*inv_sqrt3*x0_14/gamma^3 + 3*x0_12/gamma^2 ]
    tc_sm = Fraction(3, 20) * (
        (Fraction(4, 27) + Fraction(3, 20) * x0) / (gamma**4)
        + Fraction(4, 3) * inv_sqrt3 * x0_14 / (gamma**3)
        + 3 * x0_12 / (gamma**2)
    )
    kc_sm = 1 + tc_sm
    C1 = Fraction(3125, 46656)  # EXACT max_{u in [0,1]} u(1-u)^5 = (1/6)*(5/6)^5!
    C2 = (
        Fraction(3, 4)
        + Fraction(9, 320) * K_F
        + 4 * gamma * Fraction(3, 20) * K14
        + 4 * gamma * Fraction(9, 400) * K34 * x0_12
        + 3 * (gamma**2) * Fraction(3, 20) * K12
        + 2 * (gamma**3) * Fraction(3, 20) * K34
        + kc_sm * ((1 + 5 * x0_14) / 2) * (x0_14**2)
    )
    C3 = kc_sm * (POLY_K / 4) * max_quad
    p_sm = [5 - C1, 10 - C2, 10 - C3, Fraction(5), Fraction(1)]
    bern_sm = poly1d_to_bern(p_sm, Fraction(0), x0)
    assert min(bern_sm) > 0, f"small-x failed: {min(bern_sm)}"
    print(f"[PART 1] Small-x (0, {x0}]: EXACT PASS! tc={float(tc_sm):.4f}, C2={float(C2):.3f}, C3={float(C3):.2f}, min_bern={float(min(bern_sm)):+.5f}")
    return {
        "x0": frac_to_pair(x0),
        "gamma": frac_to_pair(gamma),
        "K14": frac_to_pair(K14), "K12": frac_to_pair(K12), "K34": frac_to_pair(K34),
        "x0_14": frac_to_pair(x0_14), "x0_12": frac_to_pair(x0_12), "inv_sqrt3": frac_to_pair(inv_sqrt3),
        "d_bilat": frac_to_pair(d_sm), "eta_bilat": frac_to_pair(eta_sm),
        "min_bern": frac_to_pair(min(bern_sm)),
    }


# =============================================================================
# PART 2: SECTION 2 EXACT x_max <= 27/125 = 0.216
# =============================================================================

HS_GRID = np.concatenate([np.linspace(0, 2.7, 5000), np.linspace(2.7, 10.0, 800)])


def opt_sec2_numeric(xL: float, xR: float, thV: float, thM3: float, target_x: float = None):
    if target_x is None:
        target_x = 0.5 * (xL + xR)
    def neg(p):
        a, b, r, n = p
        if b < 0 or r < 0:
            return 1e9
        B_base = ((64*a*b/9 + 8*b*r/3 + thV)*HS_GRID**2 - (4*b/3)*HS_GRID**3
                  - (9.75**2)*(HS_GRID**2)*((HS_GRID - 6*r)**2)/108
                  - (32*b*a**2/9 + 4*b**2/3 + n + 2*thV)*HS_GRID + (n + thV))
        R = HS_GRID**2/12 - 7*r*HS_GRID/3 - r**2
        m_max = 1e9
        anchors = (1 + xL, 1 + xR) if (thM3 > 0 and xL != xR) else (1 + xL,)
        for m1v in anchors:
            B0 = B_base - thM3 * HS_GRID * ((HS_GRID - m1v)**2)
            m_max = min(m_max, (B0 + R*HS_GRID**4).min(), (B0 + R*(9.75**2)*HS_GRID**2).min())
        return -(m_max + n*target_x - thV*target_x**2 - 1.0)
    best = (1e9, None)
    for p0 in ([1.38, 1.46, 0.031, 8.5], [1.25, 1.25, 0.032, 7.2], [1.15, 1.15, 0.033, 6.2]):
        res = minimize(neg, p0, method="Nelder-Mead", options={"maxiter": 3500})
        if res.fun < best[0]:
            best = (res.fun, res.x)
    a, b, r, n = best[1]
    # Recompute exact grid min m_max:
    B_base = ((64*a*b/9 + 8*b*r/3 + thV)*HS_GRID**2 - (4*b/3)*HS_GRID**3
              - (9.75**2)*(HS_GRID**2)*((HS_GRID - 6*r)**2)/108
              - (32*b*a**2/9 + 4*b**2/3 + n + 2*thV)*HS_GRID + (n + thV))
    R = HS_GRID**2/12 - 7*r*HS_GRID/3 - r**2
    m_max = 1e9
    for m1v in ((1 + xL, 1 + xR) if (thM3 > 0 and xL != xR) else (1 + xL,)):
        B0 = B_base - thM3 * HS_GRID * ((HS_GRID - m1v)**2)
        m_max = min(m_max, (B0 + R*HS_GRID**4).min(), (B0 + R*(9.75**2)*HS_GRID**2).min())
    return a, b, r, m_max, n


def quantize_and_certify_sec2(a_f, b_f, r_f, thV_f, thM3_f, m_num, n_f, xL_f, xR_f):
    """Quantize m downwards slightly until exact Bernstein certifies BOTH P_lo >= 0 and P_hi >= 0."""
    for backoff in [1, 3, 10, 30, 100, 300]:
        m_q = quantize(m_num, 100000, "floor") - Fraction(backoff, 100000)
        certs = certify_sec2_row(a_f, b_f, r_f, thV_f, thM3_f, m_q, n_f, xL_f, xR_f)
        if certs is not None:
            return m_q, certs
    raise RuntimeError(f"Could not certify Section 2 row on [{xL_f}, {xR_f}]!")


def build_sec2_xmax_cert():
    x_max = Fraction(27, 125)  # 0.216
    a, b, r, m_num, n = opt_sec2_numeric(float(x_max), float(x_max), 0.0, 0.0, float(x_max))
    a_f = quantize(a, 10000)
    b_f = quantize(b, 10000)
    r_f = quantize(r, 100000)
    n_f = quantize(n, 1000)
    # Recompute numeric m_num for exact quantized (a_f, b_f, r_f, n_f)!
    B0 = ((64*float(a_f)*float(b_f)/9 + 8*float(b_f)*float(r_f)/3)*HS_GRID**2
          - (4*float(b_f)/3)*HS_GRID**3
          - (9.75**2)*(HS_GRID**2)*((HS_GRID - 6*float(r_f))**2)/108
          - (32*float(b_f)*float(a_f)**2/9 + 4*float(b_f)**2/3 + float(n_f))*HS_GRID + float(n_f))
    R = HS_GRID**2/12 - 7*float(r_f)*HS_GRID/3 - float(r_f)**2
    m_exact_est = min((B0 + R*HS_GRID**4).min(), (B0 + R*(9.75**2)*HS_GRID**2).min())
    m_f, certs = quantize_and_certify_sec2(a_f, b_f, r_f, Fraction(0), Fraction(0), m_exact_est, n_f, x_max, x_max)
    assert m_f + n_f * x_max >= 1, f"x_max failed: {float(m_f + n_f*x_max)}"
    print(f"[PART 2] Section-2 x_max <= {x_max} ({float(x_max):.4f}): EXACT PASS! m+n*x_max = {float(m_f+n_f*x_max):.6f} >= 1")
    return {
        "x_max": frac_to_pair(x_max),
        "a": frac_to_pair(a_f), "b": frac_to_pair(b_f), "r": frac_to_pair(r_f),
        "m": frac_to_pair(m_f), "n": frac_to_pair(n_f),
        "bernstein": certs,
    }


# =============================================================================
# PART 3: EXACT 3D RATIONAL BERNSTEIN COVER FOR [11/100, 27/125]
# =============================================================================

# Shared monomial building blocks in (x, z, v):
P_1     = {(0, 0, 0): Fraction(1)}
P_x     = {(1, 0, 0): Fraction(1)}
P_z     = {(0, 1, 0): Fraction(1)}
P_z2    = {(0, 2, 0): Fraction(1)}
P_z4    = {(0, 4, 0): Fraction(1)}
P_z6    = {(0, 6, 0): Fraction(1)}
P_z8    = {(0, 8, 0): Fraction(1)}
P_1mz2  = {(0, 0, 0): Fraction(1), (0, 2, 0): Fraction(-1)}
P_1pz2  = {(0, 0, 0): Fraction(1), (0, 2, 0): Fraction(1)}
P_1mz2_2 = poly_mul(P_1mz2, P_1mz2)
P_1mz2_3 = poly_mul(P_1mz2_2, P_1mz2)
P_1mz2_5 = poly_mul(P_1mz2_3, P_1mz2_2)
P_1pz2_2 = poly_mul(P_1pz2, P_1pz2)
P_Dv    = {(0, 0, 0): Fraction(1), (0, 0, 1): Fraction(2), (0, 0, 2): Fraction(-1)}
P_Dv2   = poly_mul(P_Dv, P_Dv)
P_1mv   = {(0, 0, 0): Fraction(1), (0, 0, 1): Fraction(-1)}
P_1mv2  = poly_mul(P_1mv, P_1mv)
P_v1mv  = {(0, 0, 1): Fraction(1), (0, 0, 2): Fraction(-1)}
P_L     = {(1, 0, 0): Fraction(1), (0, 8, 0): Fraction(-1)}
P_Pnum  = poly_mul(P_1mv2, P_L)
P_Enum  = poly_mul(P_v1mv, P_L)
P_MRnum = poly_mul(P_1mv, P_L)
P_xmPnum = poly_add(poly_mul(P_1mv2, P_z8), poly_mul({(0, 0, 1): Fraction(4), (0, 0, 2): Fraction(-2)}, P_x))


def build_base_D2(cs_poly_x, xi_f, Cxw_f, Cxe_f, region_B_Lhi=None):
    """Build exact 3D polynomial Base(x, z, v) * D(v)^2.
    In Region A (region_B_Lhi is None): uses exact L = x - z^8.
    In Region B (region_B_Lhi = Fraction > 0): replaces P -> 0, E -> v(1-v)/D * Lhi, x-P -> x!
    """
    P_cs = {(k, 0, 0): c for k, c in enumerate(cs_poly_x)}
    if region_B_Lhi is None:
        Enum = P_Enum
        xmPnum = P_xmPnum
    else:
        Enum = poly_scale(P_v1mv, region_B_Lhi)
        xmPnum = poly_mul(P_x, P_Dv)  # Wait: x - P >= x - L_hi? Wait: P <= L_hi, so x - P >= x - L_hi = z_cut^8! Even better: x - P = (1-v)^2 z^8/D + (4v-2v^2)x/D >= (1-v)^2/D * z_cut^8 + (4v-2v^2)x/D! Actually in Region B x - P >= z_cut^8 = xL - 0? Let's use exact P_xmPnum_B = P_xmPnum! Wait: is P_xmPnum <= (x - P)*D(v) when z^8 >= x?
        # CHECK! P = (1-v)^2/D * (x - z^8)_+ <= (1-v)^2/D * Lhi, so x - P >= x - (1-v)^2/D * Lhi!
        # That gives xmPnum = x*D(v) - (1-v)^2 * Lhi! 100% VALID LOWER BOUND for ALL x, z, v with 0 <= x - z^8 <= Lhi!
        xmPnum = poly_add(poly_mul(P_x, P_Dv), poly_scale(P_1mv2, -region_B_Lhi))

    Base_D2 = poly_mul(poly_add(poly_add(P_cs, P_z4, -xi_f), poly_mul(P_x, P_z8), -Cxw_f), P_Dv2)
    Base_D2 = poly_add(Base_D2, poly_mul(poly_mul(P_z6, P_1mz2_5), P_Dv2), Fraction(-1))
    Base_D2 = poly_add(Base_D2, poly_mul(poly_mul(P_z4, P_1mz2_3), poly_mul(Enum, P_Dv)), Fraction(-5))
    Base_D2 = poly_add(Base_D2, poly_mul(poly_mul(P_z2, P_1mz2), poly_mul(Enum, Enum)), Fraction(-5))
    Base_D2 = poly_add(Base_D2, poly_mul(poly_mul(poly_mul(P_x, P_z4), xmPnum), P_Dv), Cxe_f)
    return Base_D2, Enum


def build_box_polys(Base_D2, Enum, dg_f, tc_f, c_lam, mode, param_f, region_B_Lhi=None):
    """Return (cond1_poly, H_poly) in exact 3D Fraction dict form."""
    # Condition 1: tc * c^4 * D^2 - Enum * [ z^2(1-z^2)^2 D + Enum + 2 c z(1-z^2) D + 3 c^2 D ] >= 0
    cond1 = poly_scale(P_Dv2, tc_f * (c_lam**4))
    inner1 = poly_add(poly_mul(poly_mul(P_z2, P_1mz2_2), P_Dv), Enum)
    inner1 = poly_add(inner1, poly_mul(poly_mul(P_z, P_1mz2), P_Dv), 2 * c_lam)
    inner1 = poly_add(inner1, P_Dv, 3 * (c_lam**2))
    cond1 = poly_add(cond1, poly_mul(Enum, inner1), Fraction(-1))

    # mix_ub * D^2 = Enum * [ 4 c z^3 (1-z^2)^2 D + 4 c z Enum + 3 c^2 z^2 (1-z^2) D + 2 c^3 z D ]
    mix_D2 = poly_scale(poly_mul(Enum, poly_mul(poly_mul(poly_mul(P_z2, P_z), P_1mz2_2), P_Dv)), 4 * c_lam)
    mix_D2 = poly_add(mix_D2, poly_mul(poly_mul(P_z, Enum), Enum), 4 * c_lam)
    mix_D2 = poly_add(mix_D2, poly_mul(poly_mul(Enum, poly_mul(P_z2, P_1mz2)), P_Dv), 3 * (c_lam**2))
    mix_D2 = poly_add(mix_D2, poly_mul(poly_mul(Enum, P_z), P_Dv), 2 * (c_lam**3))

    rem_D2 = poly_add(Base_D2, mix_D2, Fraction(-1))
    Pnum = {} if region_B_Lhi is not None else P_Pnum
    MRnum = poly_scale(P_1mv, region_B_Lhi) if region_B_Lhi is not None else P_MRnum

    if mode == "U_const":
        sig0 = param_f
        # sec3_U * D^2 = (5 dg z^4 + 10 dg z^6 - 3 sig0 dg z^2(1+z^2) - dg^2 z^8(1+z^2)^2/sig0^3) D^2 + 5 dg z^2 Pnum D
        sec3 = poly_add(poly_scale(P_z4, 5 * dg_f), P_z6, 10 * dg_f)
        sec3 = poly_add(sec3, poly_mul(P_z2, P_1pz2), -3 * sig0 * dg_f)
        sec3 = poly_add(sec3, poly_mul(P_z8, P_1pz2_2), -(dg_f**2) / (sig0**3))
        H_poly = poly_add(rem_D2, poly_mul(sec3, P_Dv2))
        if Pnum:
            H_poly = poly_add(H_poly, poly_mul(poly_mul(P_z2, Pnum), P_Dv), 5 * dg_f)
        return cond1, H_poly
    elif mode == "U_lin":
        tau0 = param_f
        # sigma = tau0 * z^2 -> sec3_U * D^2 = (5 dg z^4 + 10 dg z^6 - 3 tau0 dg z^4(1+z^2) - dg^2 z^2(1+z^2)^2/tau0^3) D^2 + 5 dg z^2 Pnum D
        sec3 = poly_add(poly_scale(P_z4, 5 * dg_f), P_z6, 10 * dg_f)
        sec3 = poly_add(sec3, poly_mul(P_z4, P_1pz2), -3 * tau0 * dg_f)
        sec3 = poly_add(sec3, poly_mul(P_z2, P_1pz2_2), -(dg_f**2) / (tau0**3))
        H_poly = poly_add(rem_D2, poly_mul(sec3, P_Dv2))
        if Pnum:
            H_poly = poly_add(H_poly, poly_mul(poly_mul(P_z2, Pnum), P_Dv), 5 * dg_f)
        return cond1, H_poly
    elif mode == "C":
        eta0 = param_f
        # Multiply rem_D2 by (1+z^2), add sec3_C * (1+z^2) * D^2:
        H_poly = poly_mul(rem_D2, P_1pz2)
        if eta0 > 0:
            term1 = poly_mul(poly_mul(P_z2, P_1pz2_2), P_Dv2)
            if Pnum:
                term1 = poly_add(term1, poly_mul(Pnum, P_Dv))
            H_poly = poly_add(H_poly, poly_mul(P_z4, term1), 5 * (eta0**4))
            H_poly = poly_add(H_poly, poly_mul(poly_mul(P_z6, P_1pz2), P_Dv2), -4 * (eta0**5))
        H_poly = poly_add(H_poly, poly_mul(poly_mul(P_z8, P_1pz2), P_Dv2), -5 * dg_f)
        coef_MR = poly_add(poly_scale(P_1pz2, dg_f), P_z2, -(eta0**4))
        H_poly = poly_add(H_poly, poly_mul(poly_mul(P_z2, coef_MR), poly_mul(MRnum, P_Dv)), Fraction(-5))
        return cond1, H_poly
    else:
        raise ValueError(mode)


def find_box_cert(Base_D2, Enum, dg_f, tc_f, xL_f, xR_f, za, zb, va, vb, region_B_Lhi=None):
    """Try to find exact clean rational (c_lam, mode, param_f) certifying box in 3D Bernstein."""
    xL, xR = float(xL_f), float(xR_f)
    zaf, zbf, vaf, vbf = float(za), float(zb), float(va), float(vb)
    dg, tc = float(dg_f), float(tc_f)
    # Estimate tight c_lam numerically on box corners/grid:
    zg, vg = np.meshgrid(np.linspace(zaf, zbf, 7), np.linspace(vaf, vbf, 7), indexing="ij")
    Dv = 1 + 2*vg - vg**2
    L_hi = region_B_Lhi if region_B_Lhi is not None else np.maximum(0.0, xR - zg**8)
    E_hi = vg*(1-vg)/Dv * float(L_hi) if region_B_Lhi is not None else vg*(1-vg)/Dv * L_hi
    c_lo, c_hi = 1e-5, 5.0
    for _ in range(25):
        cm = 0.5*(c_lo + c_hi)
        lhs = E_hi * ((zg**2)*((1-zg**2)**2) + E_hi + 2*cm*zg*(1-zg**2) + 3*cm**2)
        if np.max(lhs) <= tc * cm**4:
            c_hi = cm
        else:
            c_lo = cm
    # Find smallest quantized c_lam >= c_hi that passes EXACT 3D Bernstein on Condition 1!
    c_lam_ok = None
    for mult in [1.002, 1.006, 1.012, 1.02, 1.035, 1.06, 1.10, 1.18, 1.35, 1.7, 2.5]:
        c_try = quantize(max(0.02, c_hi * mult), 500, "ceil")
        cond1, _ = build_box_polys(Base_D2, Enum, dg_f, tc_f, c_try, "U_lin", Fraction(1), region_B_Lhi)
        ok1, _ = check_3d_bern_nonneg(cond1, xL_f, xR_f, za, zb, va, vb)
        if ok1:
            c_lam_ok = c_try
            break
    if c_lam_ok is None:
        return None

    # Now pick candidate (mode, param_f) order based on z!
    z_mid = 0.5 * (zaf + zbf)
    candidates = []
    if zbf <= 0.48:
        # Mode C candidates first for small z!
        eta_max = (dg * (1 + zbf**2) / max(zbf**2, 1e-12))**0.25
        s_m = max(1e-4, z_mid**2); v_m = 0.5*(vaf+vbf); xm = 0.5*(xL+xR)
        Dv_m = 1 + 2*v_m - v_m**2
        Lm = max(0.0, xm - s_m**4)
        Pm = (1-v_m)**2/Dv_m * Lm; MRm = (1-v_m)/Dv_m * Lm
        q_opt = min((dg*(s_m**3)*(1+s_m))**0.25, s_m*(1+s_m) + (Pm + MRm)/(1+s_m))
        eta_opt = min(eta_max * 0.998, q_opt / s_m) if s_m > 1e-4 else 0.0
        for e_try in [eta_opt, eta_max * 0.995, eta_opt * 0.94, eta_opt * 1.04, eta_opt * 0.85, 0.0]:
            if e_try < 0: continue
            ef = quantize(min(e_try, eta_max), 200, "floor")
            if dg_f * (1 + zb**2) >= (ef**4) * (zb**2):
                candidates.append(("C", ef))
    if zaf > 0:
        sig_opt = (dg * (z_mid**6) * (1 + z_mid**2))**0.25
        for mult_s in [1.00, 0.96, 1.04]:
            candidates.append(("U_const", quantize(sig_opt * mult_s, 400)))
    tau_opt = (dg * (1 + max(0.05, z_mid)**2))**0.25 / math.sqrt(max(0.05, z_mid))
    candidates.append(("U_lin", quantize(tau_opt, 200)))

    # Deduplicate candidates:
    seen = set()
    uniq = []
    for c in candidates:
        if c not in seen:
            seen.add(c); uniq.append(c)

    for mode, pf in uniq:
        if mode == "C" and dg_f * (1 + zb**2) < (pf**4) * (zb**2):
            continue
        _, H_poly = build_box_polys(Base_D2, Enum, dg_f, tc_f, c_lam_ok, mode, pf, region_B_Lhi)
        okH, minH = check_3d_bern_nonneg(H_poly, xL_f, xR_f, za, zb, va, vb)
        if okH:
            return {
                "z": [frac_to_pair(za), frac_to_pair(zb)],
                "v": [frac_to_pair(va), frac_to_pair(vb)],
                "c_lam": frac_to_pair(c_lam_ok),
                "mode": mode,
                "param": frac_to_pair(pf),
            }
    return None


def cover_region_adaptive(Base_D2, Enum, dg_f, tc_f, xL_f, xR_f,
                          z_init_edges, v_init_edges, region_B_Lhi=None, max_depth=5):
    """Adaptive quadtree cover of [z_init_edges[0], z_init_edges[-1]] x [0, 1]."""
    boxes = []
    stack = []
    for iz in range(len(z_init_edges) - 1):
        for iv in range(len(v_init_edges) - 1):
            stack.append((z_init_edges[iz], z_init_edges[iz + 1], v_init_edges[iv], v_init_edges[iv + 1], 0))
    while stack:
        za, zb, va, vb, dep = stack.pop()
        cert = find_box_cert(Base_D2, Enum, dg_f, tc_f, xL_f, xR_f, za, zb, va, vb, region_B_Lhi)
        if cert is not None:
            boxes.append(cert)
        else:
            if dep >= max_depth:
                raise RuntimeError(f"Quadtree failed on [{float(xL_f):.4f},{float(xR_f):.4f}] z=[{float(za):.4f},{float(zb):.4f}] v=[{float(va):.4f},{float(vb):.4f}]")
            # Split along wider / more sensitive axis:
            zm = (za + zb) / 2
            vm = (va + vb) / 2
            if (zb - za) * 2.0 >= (vb - va):
                stack.append((zm, zb, va, vb, dep + 1))
                stack.append((za, zm, va, vb, dep + 1))
            else:
                stack.append((za, zb, vm, vb, dep + 1))
                stack.append((za, zb, va, vm, dep + 1))
    return boxes


def optimize_interval_params(xL_f: Fraction, xR_f: Fraction):
    """Numerically search for clean rational (dg, tau, qref, tc, d5, eta5, u0, xi) on [xL, xR]."""
    xL, xR = float(xL_f), float(xR_f)
    xm = 0.5 * (xL + xR)
    m1R = 1.0 + xR
    # First check pure-V V0(xL):
    best_V0 = 0.0
    best_V0_th = 0.0
    for th in [1.5, 3.0, 5.0, 8.0, 12.0]:
        a, b, r, m_num, n = opt_sec2_numeric(xL, xR, th, 0.0, xL)
        v_lo = (m_num + n*xL - th*xL**2 - 1.0) / th
        if v_lo > best_V0:
            best_V0 = v_lo
            best_V0_th = th
    # Evaluate at BOTH endpoints xL and xR (so chosen xi, u0, tc are strictly positive across the whole interval!)
    um = xR**0.25
    ss = np.unique(np.concatenate([np.linspace(1e-3, 0.15, 22), np.linspace(0.15, um, 30)]))
    S, LAM = np.meshgrid(ss, np.linspace(0, 1, 21), indexing="ij")
    d5, eta5 = 0.65, 0.80
    c5, gam5 = d5 + 4*eta5, d5 + 2*eta5
    L5 = max(c5/(c5-1), d5/(1-d5), (1+d5)*(1+c5)/(c5-d5))
    Ab, Bb = 1 + eta5**2/gam5, L5/gam5

    pre_end = []
    for xv in (xL, xR):
        Lv = np.maximum(0.0, xv - S**4); Pg = LAM*Lv; Rg = Lv - Pg
        Eg = np.sqrt(Pg**2 + 0.5*Rg*Pg) - Pg
        MR = np.sqrt(np.maximum(0.0, (Lv + Pg)*Pg/2.0))
        ag = S*(1-S); d2g = S*Eg; invS2 = 1.0/(S**2)
        Tbase = S**3*(1-S)**5 + 5*S**2*(1-S)**3*Eg + 5*S*(1-S)*Eg**2
        pre_end.append((xv, Pg, MR, ag, d2g, invS2, Tbase))

    if xm < 0.145:
        dg_list = [1.0, 1.15, 1.3]
        tau_list = [0.0]
        dq_list = [0.0]
    elif xm < 0.165:
        dg_list = [1.25, 1.40, 1.55]
        tau_list = [0.55, 0.65] if best_V0 > 1e-4 else [0.0]
        dq_list = [0.00, 0.01]
    elif xm < 0.180:
        dg_list = [1.65, 1.85, 2.05, 2.25]
        tau_list = [0.45, 0.55, 0.65]
        dq_list = [0.01, 0.03]
    elif xm < 0.198:
        dg_list = [2.2, 2.6, 3.0]
        tau_list = [0.40, 0.50]
        dq_list = [0.02, 0.04]
    else:
        dg_list = [3.0, 3.5, 4.0]
        tau_list = [0.35, 0.45]
        dq_list = [0.04, 0.06]

    best = (-1e9, None)
    for dg in dg_list:
        sec3_end = []
        for (xv, Pg, MR, ag, d2g, invS2, Tbase) in pre_end:
            qs = (dg*(S**3)*(1+S))**0.25
            Rs = (1+S)*qs - S*(1+S)**2 - Pg
            Rcl = np.clip(Rs, -MR, MR)
            qcl = np.maximum(0.0, S*(1+S) + (Pg + Rcl)/(1+S))
            sec3_end.append((qcl**5 - 5*dg*(S**3)*Rcl - 5*dg*(S**6)) * invS2)
        for tau in tau_list:
          for dq in dq_list:
            qref = round(1.0 + xm + dq, 2)
            if tau > 0 and best_V0 > 1e-4:
                c0 = 2*tau - tau**2*m1R
                aV = (c0 + (4/3)*tau**2*best_V0/m1R)/(1 + tau**2*best_V0)
                wV = 5*dg + 5*(qref**4)*aV
                wM3 = 5*(qref**4)*(tau**2)/3
                best_b_end = (-1e9, 0.0, 0.0, 0.5)
                for thV_try in [1.5, 3.0, 6.0, 10.0]:
                    sc_try = thV_try / wV
                    _, _, _, m_n, n_n = opt_sec2_numeric(xL, xR, thV_try, sc_try * wM3, xm)
                    bL = (m_n + n_n*xL - thV_try*xL**2 - 1.0)/sc_try + qref**5 + 5*(qref**4)*(1+xL-qref) - (1+xL)**5
                    bR = (m_n + n_n*xR - thV_try*xR**2 - 1.0)/sc_try + qref**5 + 5*(qref**4)*(1+xR-qref) - (1+xR)**5
                    if min(bL, bR) > best_b_end[0]:
                        best_b_end = (min(bL, bR), bL, bR, sc_try)
                bonus_pair = (best_b_end[1], best_b_end[2]); best_sc = best_b_end[3]
            else:
                bonus_pair = (0.0, 0.0); best_sc = 0.0
            def ev(p):
                ltc, u0, xi = p
                if u0 < 0.05 or u0 > 0.75: return -1e9
                tc = np.exp(ltc)
                if tc > 0.35: return -1e9
                kc = 1 + tc
                Cx3 = kc*(float(POLY_K)/4)*(Ab + Bb*u0**2)
                Cxe = kc*(float(POLY_K)/4)*(Ab - Bb + 2*Bb*u0)
                Cxw = kc*(1 + 5*um)/2
                worst_v = 1e9
                for idx_e, ((xv, Pg, MR, ag, d2g, invS2, Tbase), sec3, bon) in enumerate(zip(pre_end, sec3_end, bonus_pair)):
                    cs = (5*xv + (10+5*dg)*xv**2 + (10-Cx3)*xv**3 + 5*xv**4 + xv**5 + xi*xv + bon)/float(K_F)
                    c0m = d2g*(ag**2+d2g); c1m = 2*ag*d2g; c2m = 3*d2g
                    lam = np.maximum((c2m/tc)**0.5, (c0m/tc)**0.25) + 1e-12
                    for _ in range(9):
                        lam = np.maximum(1e-15, lam - (tc*lam**4 - c2m*lam**2 - c1m*lam - c0m)/np.maximum(4*tc*lam**3 - 2*c2m*lam - c1m, 1e-30))
                    mix = np.maximum(0.0, 5*d2g*((ag**2+d2g)*lam + ag*lam**2 + lam**3) - tc*lam**5)*invS2
                    H = cs - xi*S**2 + sec3 - Tbase - mix - Cxw*xv*S**4 + Cxe*xv*S**2*(xv - Pg)
                    worst_v = min(worst_v, float(min(cs, H.min())))
                return worst_v
            xi_init = 1.6 + 1.5 * dg
            res = minimize(lambda p: -ev(p), [np.log(0.105), 0.33, xi_init], method="Nelder-Mead", options={"maxiter": 1500})
            if -res.fun > best[0]:
                best = (-res.fun, (dg, tau, qref, np.exp(res.x[0]), res.x[1], res.x[2], best_V0_th, best_sc))
    return best


def build_interval_cert(xL_f: Fraction, xR_f: Fraction):
    t0 = time.time()
    margin_est, params = optimize_interval_params(xL_f, xR_f)
    dg_num, tau_num, qref_num, tc_num, u0_num, xi_num, thV0_num, sc_num = params
    dg_f = quantize(dg_num, 20)
    tau_f = quantize(tau_num, 20)
    qref_f = quantize(qref_num, 100)
    tc_f = quantize(tc_num, 500)
    u0_f = quantize(u0_num, 200)
    xi_f = quantize(xi_num, 200)
    d5_f, eta5_f = Fraction(13, 20), Fraction(4, 5)  # 0.65, 0.80
    c5_f, gam5_f = d5_f + 4*eta5_f, d5_f + 2*eta5_f
    L5_f = max(c5_f/(c5_f-1), d5_f/(1-d5_f), (1+d5_f)*(1+c5_f)/(c5_f-d5_f))
    Ab_f, Bb_f = 1 + eta5_f**2/gam5_f, L5_f/gam5_f
    kc_f = 1 + tc_f
    um_f = quantize(float(xR_f)**0.25, 100, "ceil")
    assert um_f**4 >= xR_f
    Cx3_f = kc_f * (POLY_K / 4) * (Ab_f + Bb_f * u0_f**2)
    Cxe_f = kc_f * (POLY_K / 4) * (Ab_f - Bb_f + 2*Bb_f * u0_f)
    Cxw_f = kc_f * (1 + 5*um_f) / 2
    assert Cxe_f > 0

    # Certify Section-2 rows!
    sec2_V0_cert = None
    sec2_coupled_cert = None
    V0_f = Fraction(0)
    if tau_f > 0:
        # 1. Pure-V row certifying V >= V0_f across [xL_f, xR_f]!
        thV0_f = quantize(max(1.0, thV0_num), 2)
        a0, b0, r0, _, n0 = opt_sec2_numeric(float(xL_f), float(xR_f), float(thV0_f), 0.0, float(xL_f))
        a0_f, b0_f, r0_f, n0_f = quantize(a0, 10000), quantize(b0, 10000), quantize(r0, 100000), quantize(n0, 1000)
        B0 = ((64*float(a0_f)*float(b0_f)/9 + 8*float(b0_f)*float(r0_f)/3 + float(thV0_f))*HS_GRID**2
              - (4*float(b0_f)/3)*HS_GRID**3
              - (9.75**2)*(HS_GRID**2)*((HS_GRID - 6*float(r0_f))**2)/108
              - (32*float(b0_f)*float(a0_f)**2/9 + 4*float(b0_f)**2/3 + float(n0_f) + 2*float(thV0_f))*HS_GRID
              + (float(n0_f) + float(thV0_f)))
        R = HS_GRID**2/12 - 7*float(r0_f)*HS_GRID/3 - float(r0_f)**2
        m0_est = min((B0 + R*HS_GRID**4).min(), (B0 + R*(9.75**2)*HS_GRID**2).min())
        m0_f, c0_bern = quantize_and_certify_sec2(a0_f, b0_f, r0_f, thV0_f, Fraction(0), m0_est, n0_f, xL_f, xR_f)
        # Concave quadratic m0 + n0 x - thV0 x^2 - 1 on [xL, xR] -> min at endpoints!
        V0_exact = min(m0_f + n0_f*xL_f - thV0_f*xL_f**2 - 1, m0_f + n0_f*xR_f - thV0_f*xR_f**2 - 1) / thV0_f
        assert V0_exact >= 0, f"V0_exact < 0 on [{xL_f}, {xR_f}]"
        V0_f = quantize(float(V0_exact), 10000, "floor")
        assert V0_f <= V0_exact
        sec2_V0_cert = {
            "a": frac_to_pair(a0_f), "b": frac_to_pair(b0_f), "r": frac_to_pair(r0_f),
            "thV": frac_to_pair(thV0_f), "m": frac_to_pair(m0_f), "n": frac_to_pair(n0_f),
            "V0": frac_to_pair(V0_f), "bernstein": c0_bern,
        }
        # 2. Coupled (V, M3) row!
        m1R_f = 1 + xR_f
        c0_t = 2*tau_f - (tau_f**2)*m1R_f
        alpha_V_f = (c0_t + Fraction(4, 3)*(tau_f**2)*V0_f/m1R_f) / (1 + (tau_f**2)*V0_f)
        wV_f = 5*dg_f + 5*(qref_f**4)*alpha_V_f
        wM3_f = 5*(qref_f**4)*(tau_f**2)/3
        sc_f = quantize(max(0.05, sc_num), 100)
        thVc_f = sc_f * wV_f
        thM3c_f = sc_f * wM3_f
        ac, bc, rc, _, nc = opt_sec2_numeric(float(xL_f), float(xR_f), float(thVc_f), float(thM3c_f))
        ac_f, bc_f, rc_f, nc_f = quantize(ac, 10000), quantize(bc, 10000), quantize(rc, 100000), quantize(nc, 1000)
        B_base = ((64*float(ac_f)*float(bc_f)/9 + 8*float(bc_f)*float(rc_f)/3 + float(thVc_f))*HS_GRID**2
                  - (4*float(bc_f)/3)*HS_GRID**3
                  - (9.75**2)*(HS_GRID**2)*((HS_GRID - 6*float(rc_f))**2)/108
                  - (32*float(bc_f)*float(ac_f)**2/9 + 4*float(bc_f)**2/3 + float(nc_f) + 2*float(thVc_f))*HS_GRID
                  + (float(nc_f) + float(thVc_f)))
        R = HS_GRID**2/12 - 7*float(rc_f)*HS_GRID/3 - float(rc_f)**2
        mc_est = min(
            min((B_base - float(thM3c_f)*HS_GRID*(HS_GRID - (1+float(xa)))**2 + R*HS_GRID**4).min(),
                (B_base - float(thM3c_f)*HS_GRID*(HS_GRID - (1+float(xa)))**2 + R*(9.75**2)*HS_GRID**2).min())
            for xa in (xL_f, xR_f)
        )
        mc_f, cc_bern = quantize_and_certify_sec2(ac_f, bc_f, rc_f, thVc_f, thM3c_f, mc_est, nc_f, xL_f, xR_f)
        sec2_coupled_cert = {
            "a": frac_to_pair(ac_f), "b": frac_to_pair(bc_f), "r": frac_to_pair(rc_f),
            "sc": frac_to_pair(sc_f), "m": frac_to_pair(mc_f), "n": frac_to_pair(nc_f),
            "bernstein": cc_bern,
        }
        # cs(x) is DEGREE 3 in x!!
        cs_poly_x = [
            (qref_f**5 + 5*(qref_f**4)*(1 - qref_f) - 1 + (mc_f - 1)/sc_f) / K_F,
            (5*(qref_f**4) + nc_f/sc_f + xi_f) / K_F,
            (5*dg_f - thVc_f/sc_f) / K_F,
            (-Cx3_f) / K_F,
        ]
    else:
        # Untiled zero mode (tau = 0): cs(x) = (5x + (10+5dg)x^2 + (10-Cx3)x^3 + 5x^4 + x^5 + xi*x) / K
        # (plus optional pure-V bonus if thV0_num > 0 and xL > 0.145)
        cs_poly_x = [
            Fraction(0),
            (5 + xi_f) / K_F,
            (10 + 5*dg_f) / K_F,
            (10 - Cx3_f) / K_F,
            Fraction(5) / K_F,
            Fraction(1) / K_F,
        ]

    # Verify cs(x) >= 0 on [xL_f, xR_f] via exact 1D Bernstein!
    cs_bern = poly1d_to_bern(cs_poly_x, xL_f, xR_f)
    assert min(cs_bern) >= 0, f"cs(x) < 0 on [{xL_f}, {xR_f}]: {float(min(cs_bern))}"

    # Determine z_cut (with z_cut^8 <= xL_f) and z_max (with z_max^8 >= xR_f):
    z_cut = quantize(float(xL_f)**(1/8), 200, "floor")
    z_max = quantize(float(xR_f)**(1/8), 200, "ceil")
    assert z_cut**8 <= xL_f and z_max**8 >= xR_f

    # Region A: [0, z_cut] x [0, 1] with exact L = x - z^8!
    Base_A, Enum_A = build_base_D2(cs_poly_x, xi_f, Cxw_f, Cxe_f, region_B_Lhi=None)
    # Smart initial grid: finer in z near [0.20, 0.55] and v near [0.3, 0.8]
    z_pts_A = sorted(set([Fraction(0), Fraction(1, 5), Fraction(3, 10), Fraction(2, 5), Fraction(1, 2), Fraction(3, 5), z_cut]))
    z_pts_A = [z for z in z_pts_A if z <= z_cut]
    if z_pts_A[-1] != z_cut: z_pts_A.append(z_cut)
    v_pts = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    boxes_A = cover_region_adaptive(Base_A, Enum_A, dg_f, tc_f, xL_f, xR_f, z_pts_A, v_pts, region_B_Lhi=None, max_depth=8)

    # Region B: [z_cut, z_max] x [0, 1] with L_hi = xR_f - z_cut^8!
    Lhi_B = xR_f - z_cut**8
    Base_B, Enum_B = build_base_D2(cs_poly_x, xi_f, Cxw_f, Cxe_f, region_B_Lhi=Lhi_B)
    boxes_B = cover_region_adaptive(Base_B, Enum_B, dg_f, tc_f, xL_f, xR_f, [z_cut, z_max], [Fraction(0), Fraction(1)], region_B_Lhi=Lhi_B, max_depth=4)

    dt = time.time() - t0
    print(f"  [{float(xL_f):.4f}, {float(xR_f):.4f}]: EXACT PASS! (est={margin_est:+.5f}, dg={float(dg_f):.2f}, tau={float(tau_f):.2f}, tc={float(tc_f):.3f}, xi={float(xi_f):.2f}, boxes A={len(boxes_A)}, B={len(boxes_B)}, {dt:.1f}s)")
    return {
        "x": [frac_to_pair(xL_f), frac_to_pair(xR_f)],
        "dg": frac_to_pair(dg_f),
        "tau": frac_to_pair(tau_f),
        "qref": frac_to_pair(qref_f),
        "tc": frac_to_pair(tc_f),
        "u0": frac_to_pair(u0_f),
        "xi": frac_to_pair(xi_f),
        "d_bilat": frac_to_pair(d5_f),
        "eta_bilat": frac_to_pair(eta5_f),
        "um": frac_to_pair(um_f),
        "z_cut": frac_to_pair(z_cut),
        "z_max": frac_to_pair(z_max),
        "sec2_V0": sec2_V0_cert,
        "sec2_coupled": sec2_coupled_cert,
        "boxes_A": boxes_A,
        "boxes_B": boxes_B,
    }


def main():
    t_start = time.time()
    small_x = build_small_x_cert()
    sec2_xmax = build_sec2_xmax_cert()

    # Clean rational partition of [11/100, 27/125] = [0.110, 0.216]:
    # Finer around the bottleneck [0.150, 0.175], wider where margin is huge!
    knots = [
        Fraction(110, 1000),
        Fraction(130, 1000),
        Fraction(144, 1000),
        Fraction(151, 1000),
        Fraction(155, 1000),
        Fraction(158, 1000),
        Fraction(161, 1000),
        Fraction(164, 1000),
        Fraction(168, 1000),
        Fraction(172, 1000),
        Fraction(177, 1000),
        Fraction(186, 1000),
        Fraction(199, 1000),
        Fraction(216, 1000),
    ]
    print(f"\n[PART 3] Building exact 3D rational Bernstein cover across {len(knots)-1} x-intervals [{knots[0]}, {knots[-1]}]...")
    intervals = []
    tot_A = tot_B = 0
    pending = [(knots[i], knots[i + 1]) for i in range(len(knots) - 1)]
    idx_p = 0
    while idx_p < len(pending):
        xL_f, xR_f = pending[idx_p]
        try:
            ic = build_interval_cert(xL_f, xR_f)
            intervals.append(ic)
            tot_A += len(ic["boxes_A"])
            tot_B += len(ic["boxes_B"])
            idx_p += 1
        except RuntimeError as e:
            if xR_f - xL_f <= Fraction(1, 2000):
                raise
            xM_f = (xL_f + xR_f) / 2
            print(f"  [SPLIT] [{float(xL_f):.4f}, {float(xR_f):.4f}] -> bisecting at {float(xM_f):.4f} ({e})")
            pending[idx_p:idx_p + 1] = [(xL_f, xM_f), (xM_f, xR_f)]

    cert = {
        "schema": "green12_4of39_exact_v1",
        "C_star": frac_to_pair(C_STAR),
        "small_x": small_x,
        "sec2_xmax": sec2_xmax,
        "intervals": intervals,
    }
    with open(CERT_PATH, "w") as f:
        json.dump(cert, f, separators=(",", ":"))
    size_kb = os.path.getsize(CERT_PATH) / 1024.0
    print(f"\n=== ALL PARTS EXACTLY CERTIFIED! ===")
    print(f"  Written: {CERT_PATH} ({size_kb:.1f} KB)")
    print(f"  Intervals: {len(intervals)}, Region-A boxes: {tot_A}, Region-B boxes: {tot_B}")
    print(f"  Total generation time: {time.time() - t_start:.1f}s")


if __name__ == "__main__":
    main()
