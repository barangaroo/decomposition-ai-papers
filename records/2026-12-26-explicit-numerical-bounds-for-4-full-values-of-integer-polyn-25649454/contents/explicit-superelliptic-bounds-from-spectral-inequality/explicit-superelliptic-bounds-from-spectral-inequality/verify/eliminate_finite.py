#!/usr/bin/env python3
"""
Finite elimination for the calibration example x^2 - 2 = y^p (odd prime p, x, y in Z),
using the Q4 ceilings Y_max(p) read from q4_optimization_data.json (p <= 31 for y >= 7):
  Method 1 (exact integer check, p in {7, 11, 13, 17, 19, 23, 29, 31}):
    every y = 7 (mod 8) with 7 <= y <= Y_max(p) is tested with exact integer isqrt.
  Method 2 (Legendre continued fractions in Z[sqrt(2)], all 5 <= p <= 31):
    80-digit mpmath.iv certifies the continued-fraction convergents of
    theta_r = sqrt(2) * (lambda_0 + 1)/(lambda_0 - 1) up to B_max(p, r).
  Method 3 (cross-check with PARI/GP thueinit(..., 1), p = 3, 5, 7; needs `gp` on PATH).

The result is due to Lombardo (arXiv:2609.23899v2, unconditional) and Pham
(hexagon:2612.02660v1, conditional); here it only calibrates the method.
"""

import json
import math
import os
import subprocess
import time
from fractions import Fraction
import mpmath as mp
from mpmath import iv

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

iv.dps = 80
mp.mp.dps = 85

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def _load_certified_y_max():
    """Load exact certified ceil(Y_max_hi) directly from q4_optimization_data.json."""
    opt_path = os.path.join(OUT_DIR, "q4_optimization_data.json")
    with open(opt_path, "r", encoding="utf-8") as f:
        opt = json.load(f)
    q4_map = {}
    h6_map = {}
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        y_q4 = mp.mpf(opt["prop4_x2m2_benchmark"]["Q4"][str(p)]["Y_max_hi"])
        c_q4 = int(mp.ceil(y_q4))
        assert c_q4 >= y_q4
        q4_map[p] = c_q4
        if p >= 7:
            y_h6 = mp.mpf(opt["prop4_x2m2_benchmark"]["H6"][str(p)]["Y_max_hi"])
            c_h6 = int(mp.ceil(y_h6))
            assert c_h6 >= y_h6
            h6_map[p] = c_h6
    return q4_map, h6_map


Q4_Y_MAX, H6_Y_MAX = _load_certified_y_max()


def mul_zsqrt2(u, v):
    """Exact multiplication in Z[sqrt(2)]: (a + b sqrt(2)) * (c + d sqrt(2))."""
    a, b = u
    c, d = v
    return (a * c + 2 * b * d, a * d + b * c)


def pow_zsqrt2(u, n):
    """Exact integer power in Z[sqrt(2)] for n >= 0."""
    res = (1, 0)
    base = u
    while n > 0:
        if n & 1:
            res = mul_zsqrt2(res, base)
        base = mul_zsqrt2(base, base)
        n >>= 1
    return res


def eval_F_pr(p, r, a, b):
    """Exact integer value of coeff_{sqrt(2)}((1 + sqrt(2))^r * (a + b sqrt(2))^p) for r >= 0."""
    eps_r = pow_zsqrt2((1, 1), r)
    ab_p = pow_zsqrt2((a, b), p)
    return mul_zsqrt2(eps_r, ab_p)[1]


def method1_direct_exhaustive():
    """Direct exact arbitrary-precision integer check for ALL p in {7, 11, 13, 17, 19, 23, 29, 31}."""
    print("=" * 78)
    print("METHOD 1: DIRECT EXACT EXHAUSTIVE INTEGER CHECK FOR 7 <= p <= 31 (Q4 bounds)")
    print("=" * 78)
    t0 = time.perf_counter()
    report = {}
    for p in [7, 11, 13, 17, 19, 23, 29, 31]:
        ymax = Q4_Y_MAX[p]
        checked = 0
        for y in range(7, ymax + 1, 8):
            val = pow(y, p) + 2
            s = math.isqrt(val)
            assert s * s != val, f"FOUND NONTRIVIAL SOLUTION: p={p}, y={y}, x={s}!"
            checked += 1
        report[p] = {"Y_max_Q4": ymax, "y_mod8_eq7_checked": checked, "nontrivial_solutions": 0}
        print(f"  p={p:2d}: checked ALL {checked:6d} integers y = 7 (mod 8) in [7, {ymax:6d}] -> 0 solutions [OK]")
    dt = time.perf_counter() - t0
    print(f"  Method 1 total time: {dt:.4f}s\n")
    return report


def cf_convergents_iv(theta_iv, B_max):
    """
    Rigorous continued-fraction convergents p_k / q_k of an interval theta_iv
    up to denominator q_k > B_max, verifying at EVERY step that floor(theta_iv.a) == floor(theta_iv.b)
    so every partial quotient a_k is 100% certified exact!
    """
    convs = []
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    x = theta_iv
    while q_m1 <= B_max:
        a_lo = int(mp.floor(mp.mpf(x.a)))
        a_hi = int(mp.floor(mp.mpf(x.b)))
        assert a_lo == a_hi, f"Insufficient interval precision for CF step at q={q_m1}: {x}"
        a_k = a_lo
        p_k = a_k * p_m1 + p_m2
        q_k = a_k * q_m1 + q_m2
        convs.append((p_k, q_k, a_k))
        if q_k > B_max:
            break
        rem = x - a_k
        assert rem.a > 0, f"CF hit exact rational or zero remainder at q={q_k}"
        x = 1 / rem
        p_m2, p_m1 = p_m1, p_k
        q_m2, q_m1 = q_m1, q_k
    return convs


def method2_legendre_cf_all():
    """
    100% elementary Legendre continued-fraction elimination in Z[sqrt(2)] for ALL
    primes p in {5, 7, 11, 13, 17, 19, 23, 29, 31}, using Q4's explicit Y_max(p).

    Derivation (exact, zero gap):
      Suppose x, y in Z, y >= 7, x^2 - 2 = y^p (odd prime p >= 5).
      In the UFD Z[sqrt(2)], up to x -> -x, x + sqrt(2) = eps^r * (a + b sqrt(2))^p
      with eps = 1 + sqrt(2), 0 <= r <= (p-1)/2, a, b in Z, a^2 - 2 b^2 = (-1)^r y.
      - Case r = 0: b divides 1 => b = ±1, and coeff_{sqrt(2)}((a + b sqrt(2))^p) / b
        = sum_{k=0}^{(p-1)/2} C(p, 2k+1) a^{p-1-2k} 2^k >= 2^{(p-1)/2} >= 4 > 1, impossible!
      - Case 1 <= r <= (p-1)/2:
        Notice b != 0 (if b = 0: coeff_{sqrt(2)}(eps^r a^p) = u_r a^p = 1 where u_r = coeff_{sqrt(2)}(eps^r).
        For r >= 2, u_r >= 2 so impossible; for r = 1, u_1 = 1 => a = 1 => y = -(1) = -1, trivial!).
        For any nontrivial solution (y >= 7 => |x| = sqrt(y^p + 2) >= sqrt(7^p + 2)):
          Let alpha = a + b sqrt(2) = eps^{-r/p} (x + sqrt(2))^{1/p},
              alpha_bar = a - b sqrt(2) = (-1)^r eps^{r/p} (x - sqrt(2))^{1/p}.
          (Note real p-th roots are unique since p is odd!)
          1. Upper bound on |b|:
             |b| = |alpha - alpha_bar| / (2 sqrt(2))
                 <= (eps^{-r/p} + eps^{r/p}) / (2 sqrt(2)) * (|x| + sqrt(2))^{1/p}
                 <= (eps^{1/2} + eps^{-1/2}) / (2 sqrt(2)) * (sqrt(Y_max^p + 2) + sqrt(2))^{1/p} =: B_max!
          2. Lower bound on |x| in terms of |b|:
             From |alpha - alpha_bar| = 2 sqrt(2) |b| <= (eps^{r/p} + eps^{-r/p}) * (|x| + sqrt(2))^{1/p}:
               |x| + sqrt(2) >= (2 sqrt(2) |b| / (eps^{r/p} + eps^{-r/p}))^p!
             Also |x| >= sqrt(7^p + 2).
          3. Exact Legendre bound on |a/b - theta_r|:
             Set lambda = alpha / alpha_bar = lambda_0 * ((x + sqrt(2))/(x - sqrt(2)))^{1/p},
             where lambda_0 = (-1)^r eps^{-2r/p} (note lambda_0 != 1 since r >= 1 and eps > 1!).
             Write rho = (x + sqrt(2))/(x - sqrt(2)) = 1 + 2 sqrt(2) / (x - sqrt(2)).
             Let eta = 2 sqrt(2) / (|x| - sqrt(2)) < 0.03 (since |x| >= sqrt(7^5 + 2) > 129.6).
             Then |rho^{1/p} - 1| <= (1/p) * (1 - eta)^{1/p - 1} * eta  (by MVT on t^{1/p} on [1-eta, 1+eta]!).
             Hence |lambda - lambda_0| <= |lambda_0| * |rho^{1/p} - 1|.
             And a/b - theta_r = -2 sqrt(2) * (lambda - lambda_0) / ((lambda - 1) * (lambda_0 - 1))!
             Since |lambda - 1| >= |lambda_0 - 1| - |lambda - lambda_0| > 0:
               |a/b - theta_r| <= 2 sqrt(2) * |lambda - lambda_0| / (|lambda_0 - 1| * (|lambda_0 - 1| - |lambda - lambda_0|))!
             Whenever this upper bound (evaluated using |x| >= (2 sqrt(2) |b| / (eps^{r/p} + eps^{-r/p}))^p - sqrt(2))
             is STRICTLY LESS than 1 / (2 b^2), Legendre's Theorem guarantees that a / b (in lowest terms,
             so (a, b) = ±(p_k, q_k) since gcd(a, b) = 1 whenever F_{p,r}(a, b) = 1!) MUST BE A
             CONTINUED-FRACTION CONVERGENT of theta_r with denominator q_k = |b| <= B_max!
             Note: gcd(a, b) = 1 is AUTOMATIC because F_{p,r}(a, b) = 1 is homogeneous of degree p!
    """
    print("=" * 78)
    print("METHOD 2: ELEMENTARY LEGENDRE CONTINUED FRACTIONS IN Z[sqrt(2)] (5 <= p <= 31)")
    print("=" * 78)
    t0 = time.perf_counter()
    eps = 1 + iv.sqrt(iv.mpf(2))
    sq2 = iv.sqrt(iv.mpf(2))
    report = {}

    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        ymax = Q4_Y_MAX[p]
        x_max = iv.sqrt(iv.mpf(ymax) ** p + 2)
        x_min_global = iv.sqrt(iv.mpf(7) ** p + 2)
        p_rec = {"Y_max": ymax, "r_cases": []}

        for r in range(1, (p - 1) // 2 + 1):
            c_eps = (eps ** (iv.mpf(r) / p) + eps ** (-iv.mpf(r) / p))
            B_max_iv = (c_eps / (2 * sq2)) * ((x_max + sq2) ** (iv.mpf(1) / p))
            B_max = int(mp.floor(mp.mpf(B_max_iv.b))) + 1

            sign_r = -1 if (r % 2 == 1) else 1
            lam0 = sign_r * (eps ** (-iv.mpf(2 * r) / p))
            theta_r = sq2 * (lam0 + 1) / (lam0 - 1)

            # Find smallest integer b_0 >= 1 such that EVERY |b| >= b_0 satisfies |a/b - theta_r| < 1 / (2 b^2)!
            # Check rigorously using interval arithmetic (since error ~ C / |b|^p and 1/(2 b^2) decays slower for p >= 5,
            # the ratio b^2 * err_bound(b) is strictly decreasing once x_lo(b) > sqrt(2)!).
            def err_bound_at_b(b_int):
                x_from_b = (2 * sq2 * iv.mpf(b_int) / c_eps) ** p - sq2
                x_lo_val = max(mp.mpf(x_min_global.a), mp.mpf(x_from_b.a))
                x_lo = iv.mpf(x_lo_val)
                eta = (2 * sq2) / (x_lo - sq2)
                if eta.b >= mp.mpf("0.5"):
                    return None
                drho = (iv.mpf(1) / p) * ((1 - eta) ** (iv.mpf(1) / p - 1)) * eta
                dlam = abs(lam0) * drho
                denom_min = abs(lam0 - 1) - dlam
                if denom_min.a <= 0:
                    return None
                return (2 * sq2 * dlam) / (abs(lam0 - 1) * denom_min)

            def err_bound_pure(b_int):
                """Error bound using ONLY x_from_b (provably strictly decreasing in b for p >= 5 once x_from_b > 10)."""
                x_from_b = (2 * sq2 * iv.mpf(b_int) / c_eps) ** p - sq2
                if x_from_b.a <= 10:
                    return None
                eta = (2 * sq2) / (x_from_b - sq2)
                if eta.b >= mp.mpf("0.5"):
                    return None
                drho = (iv.mpf(1) / p) * ((1 - eta) ** (iv.mpf(1) / p - 1)) * eta
                dlam = abs(lam0) * drho
                denom_min = abs(lam0 - 1) - dlam
                if denom_min.a <= 0:
                    return None
                return (2 * sq2 * dlam) / (abs(lam0 - 1) * denom_min)

            # Find smallest b_cross where x_from_b(b_cross) >= x_min_global AND x_from_b > 10
            b_cross = 1
            while True:
                x_fb = (2 * sq2 * iv.mpf(b_cross) / c_eps) ** p - sq2
                if x_fb.a >= x_min_global.b and x_fb.a > 10:
                    break
                b_cross += 1
                assert b_cross <= 100000

            # Find smallest b_0 >= 1 such that EVERY integer b in [b_0, min(B_max, b_cross)] satisfies
            # 2 * b^2 * err_bound_at_b(b) < 1 AND (if b_cross <= B_max) 2 * b_cross^2 * err_bound_pure(b_cross) < 1.
            # For all b >= b_cross, 2 * b^2 * err_bound_pure(b) is strictly decreasing in b (since p >= 5 => b^2 / (C b^p - 2 sqrt(2)) decreases)!
            b_0 = 1
            while True:
                eb = err_bound_at_b(b_0)
                if eb is not None and (2 * (iv.mpf(b_0) ** 2) * eb).b < 1:
                    # Verify ALL b from b_0 up to min(B_max, b_cross) explicitly!
                    ok = True
                    for b_chk in range(b_0, min(B_max, b_cross) + 1):
                        eb_chk = err_bound_at_b(b_chk)
                        if eb_chk is None or not ((2 * (iv.mpf(b_chk) ** 2) * eb_chk).b < 1):
                            ok = False
                            break
                    if ok and b_cross <= B_max:
                        eb_p = err_bound_pure(b_cross)
                        if eb_p is None or not ((2 * (iv.mpf(b_cross) ** 2) * eb_p).b < 1):
                            ok = False
                    if ok:
                        break
                b_0 += 1
                assert b_0 <= B_max + 2, f"b_0 exceeded B_max at p={p}, r={r}"

            # 1) Exhaustively check ALL 1 <= |b| < b_0 directly!
            #    For each b in [1, b_0 - 1], |a/b - theta_r| <= err_bound_at_b(b) gives a tiny interval for a!
            small_checked = 0
            for b_abs in range(1, b_0):
                eb = err_bound_at_b(b_abs)
                assert eb is not None
                # a / b in [theta_r - eb, theta_r + eb]
                for sgn in (1, -1):
                    b_val = sgn * b_abs
                    a_iv = b_val * theta_r
                    rad = b_abs * eb
                    a_lo = int(mp.floor(mp.mpf(a_iv.a) - mp.mpf(rad.b))) - 1
                    a_hi = int(mp.ceil(mp.mpf(a_iv.b) + mp.mpf(rad.b))) + 1
                    for a_val in range(a_lo, a_hi + 1):
                        small_checked += 1
                        val = eval_F_pr(p, r, a_val, b_val)
                        if val == 1:
                            # Must be trivial (|y| = 1)!
                            y_val = ((-1) ** r) * (a_val * a_val - 2 * b_val * b_val)
                            assert abs(y_val) == 1, f"NONTRIVIAL HIT: p={p}, r={r}, a={a_val}, b={b_val}, y={y_val}"

            # 2) Compute ALL certified CF convergents of theta_r with denominator <= B_max!
            convs = cf_convergents_iv(theta_r, B_max)
            conv_checked = 0
            for p_k, q_k, _ in convs:
                if q_k > B_max:
                    continue
                for sgn in (1, -1):
                    a_val, b_val = sgn * p_k, sgn * q_k
                    conv_checked += 1
                    val = eval_F_pr(p, r, a_val, b_val)
                    if val == 1:
                        y_val = ((-1) ** r) * (a_val * a_val - 2 * b_val * b_val)
                        assert abs(y_val) == 1, f"NONTRIVIAL CF HIT: p={p}, r={r}, a={a_val}, b={b_val}, y={y_val}"

            p_rec["r_cases"].append({
                "r": r, "B_max": B_max, "b_0": b_0,
                "small_pairs_checked": small_checked,
                "cf_convergents_checked": conv_checked,
                "theta_r_approx": mp.nstr(mp.mpf(theta_r.mid), 15),
            })

        total_convs = sum(c["cf_convergents_checked"] for c in p_rec["r_cases"])
        total_small = sum(c["small_pairs_checked"] for c in p_rec["r_cases"])
        max_B = max(c["B_max"] for c in p_rec["r_cases"])
        max_b0 = max(c["b_0"] for c in p_rec["r_cases"])
        print(
            f"  p={p:2d} ({len(p_rec['r_cases']):2d} unit classes): B_max<={max_B:6d}, b_0<={max_b0:2d}, "
            f"checked {total_small:3d} small (a,b) + {total_convs:3d} CF convergents -> 0 nontrivial solutions [OK]"
        )
        report[p] = p_rec

    dt = time.perf_counter() - t0
    print(f"  Method 2 total time (ALL 9 primes 5 <= p <= 31!): {dt:.4f}s\n")
    return report


def method3_pari_thue_crosscheck():
    """Cross-check p = 3, 5, 7 Thue equations unconditionally via PARI/GP thueinit(..., 1)."""
    print("=" * 78)
    print("METHOD 3: UNCONDITIONAL PARI/GP THUE CROSS-CHECK (p = 3, 5, 7)")
    print("=" * 78)
    gp_lines = []
    for p in [3, 5, 7]:
        for r in range(1, (p - 1) // 2 + 1):
            # Build exact univariate polynomial P(x) = F_{p,r}(x, 1)
            coeffs = []
            # Evaluate via binomial expansion of (1+sqrt(2))^r * (x + sqrt(2))^p
            u_r, v_r = pow_zsqrt2((1, 1), r)
            # (x + sqrt(2))^p = sum_{j=0}^p C(p, j) x^{p-j} 2^{j//2} * (1 if j even else sqrt(2))
            poly_terms = []
            for j in range(p + 1):
                c = math.comb(p, j)
                if j % 2 == 0:
                    coeff = v_r * c * (2 ** (j // 2))
                else:
                    coeff = u_r * c * (2 ** ((j - 1) // 2))
                poly_terms.append(f"({coeff})*x^{p - j}")
            poly_str = " + ".join(poly_terms)
            gp_lines.append(f'T = thueinit({poly_str}, 1);')
            gp_lines.append(f'print("p={p},r={r}: ", thue(T, 1));')
    gp_lines.append("quit;")
    gp_script = "\n".join(gp_lines) + "\n"
    proc = subprocess.run(["gp", "-q"], input=gp_script, text=True, capture_output=True, check=True)
    out_lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
    for ln in out_lines:
        print(f"  GP {ln}")
        # Check ONLY [1, 0] (at r=1) or [] (at r>=2) appears!
        if ",r=1:" in ln:
            assert ln.endswith("[[1, 0]]"), f"Unexpected GP solution: {ln}"
        else:
            assert ln.endswith("[]"), f"Unexpected GP solution: {ln}"
    print("  ALL PARI/GP THUE CHECKS (flag 1) VERIFIED\n")
    return out_lines


def main():
    m1 = method1_direct_exhaustive()
    m2 = method2_legendre_cf_all()
    m3 = method3_pari_thue_crosscheck()

    out_path = os.path.join(OUT_DIR, "finite_elimination_data.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "method1_direct_exhaustive": m1,
                "method2_legendre_cf": m2,
                "method3_pari_gp": m3,
            },
            f,
            indent=2,
        )
    print(f"Wrote exact finite elimination certificate data to {os.path.basename(out_path)}")


if __name__ == "__main__":
    main()
