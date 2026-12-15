#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Rational Verifier for 3D Hyperbolic Spectral Gap Theorems:
  - Theorem A: All closed oriented hyperbolic 3-manifolds (V >= V_Weeks > 942707/1000000)
               satisfy lambda_1^(0) < 5874/125 = 46.992.
  - Theorem B: All closed oriented hyperbolic 3-orbifolds (V >= V_min > 18/461)
               satisfy lambda_1^(0) < 1626/5 = 325.2.

ZERO external dependencies (Python standard library ONLY: fractions, math, json, sys).
ZERO floating-point arithmetic anywhere in any verification step!
Includes built-in mutation tests verifying that tampered certificates are REJECTED.
"""
from fractions import Fraction
import copy
import json
import math
import os
import sys

# ============================================================================
# 1. Exact Q[x] Polynomial & Sturm's Theorem Positivity Certifier
# ============================================================================
def p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def p_add(a, b):
    n = max(len(a), len(b))
    r = [Fraction(0)] * n
    for i, c in enumerate(a): r[i] += c
    for i, c in enumerate(b): r[i] += c
    return p_trim(r)

def p_mul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0: continue
        for j, cb in enumerate(b):
            if cb != 0: r[i + j] += ca * cb
    return p_trim(r)

def p_deriv(p):
    if len(p) <= 1: return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]

def p_prim_pos(p):
    """Scale polynomial by a STRICTLY POSITIVE rational to coprime integers."""
    p = p_trim(p)
    if len(p) == 1 and p[0] == 0: return [Fraction(0)]
    lcm_d = 1
    for c in p: lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [c.numerator * (lcm_d // c.denominator) for c in p]
    g = 0
    for v in ints: g = math.gcd(g, abs(v))
    return [Fraction(v // g, 1) for v in ints]

def p_divmod(a, b):
    a, b = p_trim(a), p_trim(b)
    da, db = len(a) - 1, len(b) - 1
    if da < db: return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for i in range(da - db, -1, -1):
        c = rem[i + db] / lb
        q[i] = c
        if c != 0:
            for j in range(db + 1): rem[i + j] -= c * b[j]
    return p_trim(q), p_trim(rem)

def p_gcd(a, b):
    a, b = p_prim_pos(a), p_prim_pos(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = p_divmod(a, b)
        a, b = b, p_prim_pos(r)
    inv = Fraction(1) / a[-1]
    return [c * inv for c in a]

def p_shift(p, x0):
    p = p_trim(p)
    d = len(p) - 1
    out = [Fraction(0)] * (d + 1)
    pows = [Fraction(1)]
    for _ in range(d): pows.append(pows[-1] * x0)
    for k, ck in enumerate(p):
        if ck == 0: continue
        for j in range(k + 1):
            out[j] += ck * math.comb(k, j) * pows[k - j]
    return p_trim(out)

def sign_variations(seq):
    nz = [s for s in seq if s != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))

def assert_strictly_positive_ray(p, label=""):
    """Prove strictly P(x) > 0 for all real x >= 0 via exact Sturm's Theorem."""
    p = p_trim(p)
    assert len(p) >= 1 and not (len(p) == 1 and p[0] == 0), f"{label}: zero polynomial"
    assert p[0] > 0, f"{label}: P(0) <= 0"
    assert p[-1] > 0, f"{label}: leading coefficient <= 0"
    if len(p) == 1:
        return
    # Square-free part Q = P / gcd(P, P')
    g = p_gcd(p, p_deriv(p))
    q0, rem = p_divmod(p, g)
    assert rem == [Fraction(0)], f"{label}: gcd remainder nonzero"
    q0 = p_prim_pos(q0)
    if len(q0) == 1:
        return
    q1 = p_prim_pos(p_deriv(q0))
    sturm = [q0, q1]
    while len(sturm[-1]) > 1:
        _, r = p_divmod(sturm[-2], sturm[-1])
        if r == [Fraction(0)]: break
        sturm.append(p_prim_pos([-c for c in r]))
    assert sturm[0][0] != 0, f"{label}: root at 0"
    v0 = sign_variations([q[0] for q in sturm])
    vinf = sign_variations([q[-1] for q in sturm])
    assert v0 >= vinf, f"{label}: Sturm monotonicity error"
    n_roots = v0 - vinf
    assert n_roots == 0, f"{label}: Sturm detected {n_roots} real root(s) in (0, +inf)!"

# ============================================================================
# 2. Pure-Fraction Transcendental Bounds on E_omega = exp(-om)/(8 pi sqrt(pi om^3))
# ============================================================================
def exact_exp_neg_bounds(om, n_pairs=25):
    assert Fraction(0) < om < Fraction(1)
    s = Fraction(0); term = Fraction(1); lo = hi = None
    for k in range(2 * n_pairs + 1):
        s += term
        if k == 2 * n_pairs - 1: lo = s
        if k == 2 * n_pairs: hi = s
        term = term * (-om) / Fraction(k + 1)
    assert Fraction(0) < lo < hi
    return lo, hi

def exact_pi_bounds(n_pairs=20):
    def atan_inv(q):
        s = Fraction(0); q2 = q * q; pw = Fraction(q); lo = hi = None
        for k in range(2 * n_pairs + 1):
            t = Fraction(1 if k % 2 == 0 else -1, 2 * k + 1) / pw
            s += t
            if k == 2 * n_pairs - 1: lo = s
            if k == 2 * n_pairs: hi = s
            pw *= q2
        assert Fraction(0) < lo < hi
        return lo, hi
    a5_lo, a5_hi = atan_inv(5)
    a239_lo, a239_hi = atan_inv(239)
    p_lo = 4 * (4 * a5_lo - a239_hi)
    p_hi = 4 * (4 * a5_hi - a239_lo)
    assert Fraction(3) < p_lo < p_hi < Fraction(4)
    return p_lo, p_hi

def exact_sqrt_bounds(r_lo, r_hi, prec_bits=120):
    scale = 1 << prec_bits
    scale2 = scale * scale
    n_lo = (r_lo.numerator * scale2) // r_lo.denominator
    n_hi = (r_hi.numerator * scale2 + r_hi.denominator - 1) // r_hi.denominator
    s_lo = Fraction(math.isqrt(n_lo), scale)
    ri = math.isqrt(n_hi)
    if ri * ri <= n_hi: ri += 1
    s_hi = Fraction(ri, scale)
    assert s_lo > 0 and s_lo * s_lo < r_lo and s_hi * s_hi > r_hi
    return s_lo, s_hi

def exact_E_omega_bounds(om):
    e_lo, e_hi = exact_exp_neg_bounds(om)
    p_lo, p_hi = exact_pi_bounds()
    om3 = om * om * om
    s_lo, s_hi = exact_sqrt_bounds(p_lo * om3, p_hi * om3)
    E_lo = e_lo / (8 * p_hi * s_hi)
    E_hi = e_hi / (8 * p_lo * s_lo)
    assert Fraction(0) < E_lo < E_hi
    return E_lo, E_hi

# ============================================================================
# 3. Independent Clean-Room Re-Derivation of STF Polynomials (BMP Prop. 7.1)
# ============================================================================
def compute_stf_polys_clean(om, L):
    """
    Re-derive S_j(lam), T_tilde_{j,om}(p), N_coeff_j directly from
    Bonifacio-Mazac-Pal (arXiv:2308.11174, Prop. STFpragmatic / eq:STFpragmatic):
      S_j(lam)        = (-lam)^j / j!
      N_coeff_j       = (1/om^j) * [u^j] ( exp(-om*u) * (1+u)^(-3/2) )
      T_tilde_{j,om}  = -(1/om^j) * [u^j] ( exp( (p/(4*om)) * u/(1+u) - om*u ) * (1+u)^(-1/2) )
    """
    def ser_mul(A, B):
        res = [[Fraction(0)] for _ in range(L + 1)]
        for i in range(L + 1):
            if len(A[i]) == 1 and A[i][0] == 0: continue
            for j in range(L + 1 - i):
                if len(B[j]) == 1 and B[j][0] == 0: continue
                res[i + j] = p_add(res[i + j], p_mul(A[i], B[j]))
        return res

    # (1+u)^(-1/2)
    s_m12 = []
    c = Fraction(1)
    for k in range(L + 1):
        s_m12.append([c])
        c *= Fraction(-1 - 2 * k, 2 * (k + 1))

    # (1+u)^(-3/2)
    s_m32 = []
    c = Fraction(1)
    for k in range(L + 1):
        s_m32.append([c])
        c *= Fraction(-3 - 2 * k, 2 * (k + 1))

    # exp(-om*u)
    s_eom = []
    c = Fraction(1)
    for k in range(L + 1):
        s_eom.append([c])
        c *= -om / Fraction(k + 1)

    # N_coeff_j
    s_N = ser_mul(s_eom, s_m32)
    om_pow = Fraction(1)
    N_c = []
    for j in range(L + 1):
        N_c.append(s_N[j][0] / om_pow)
        om_pow *= om
    assert N_c[0] == Fraction(1)

    # exp((p/(4*om)) * u/(1+u)) = sum_{m=0}^L (p/(4*om))^m / m! * u^m * (1+u)^(-m)
    # Use binomial: u^m * (1+u)^(-m) = sum_{k>=m} (-1)^(k-m) * comb(k-1, m-1) * u^k  (for m >= 1)
    s_p = [[Fraction(0)] for _ in range(L + 1)]
    s_p[0] = [Fraction(1)]
    inv4om = Fraction(1) / (4 * om)
    fact_m = 1
    inv4om_m = Fraction(1)
    for m in range(1, L + 1):
        fact_m *= m
        inv4om_m *= inv4om
        coeff_pm = inv4om_m / Fraction(fact_m)
        for k in range(m, L + 1):
            c_km = ((-1) ** (k - m)) * math.comb(k - 1, m - 1) * coeff_pm
            while len(s_p[k]) <= m:
                s_p[k].append(Fraction(0))
            s_p[k][m] += c_km

    s_T = ser_mul(ser_mul(s_p, s_eom), s_m12)
    T_p = []
    S_p = []
    om_pow = Fraction(1)
    fact_j = 1
    for j in range(L + 1):
        if j > 0: fact_j *= j
        T_p.append(p_trim([-c / om_pow for c in s_T[j]]))
        s_poly = [Fraction(0)] * (j + 1)
        s_poly[j] = Fraction((-1) ** j, fact_j)
        S_p.append(s_poly)
        om_pow *= om

    assert S_p[0] == [Fraction(1)]
    assert T_p[0] == [Fraction(-1)]
    return S_p, T_p, N_c

# ============================================================================
# 4. Full Certificate Verification (Zero Floats!)
# ============================================================================
def frac_from_pair(pair):
    assert isinstance(pair, list) and len(pair) == 2
    assert isinstance(pair[0], int) and isinstance(pair[1], int) and pair[1] > 0
    return Fraction(pair[0], pair[1])

# Constants stated in the paper (Theorems A and B); a certificate must match them exactly.
STATED_CONSTANTS = {
    "theorem_3manifolds_46_992.json": (Fraction(942707, 1000000), Fraction(5874, 125)),
    "theorem_3orbifolds_325_2.json": (Fraction(18, 461), Fraction(1626, 5)),
}

def check_stated_constants(cert, filename):
    """Assert that V_min and lam_star in the certificate equal the constants stated in the paper."""
    V_exp, lam_exp = STATED_CONSTANTS[filename]
    assert frac_from_pair(cert["V_min"]) == V_exp, f"{filename}: V_min differs from stated {V_exp}"
    assert frac_from_pair(cert["lam_star"]) == lam_exp, f"{filename}: lam_star differs from stated {lam_exp}"

def verify_certificate_dict(cert, verbose=True):
    V_min = frac_from_pair(cert["V_min"])
    lam_star = frac_from_pair(cert["lam_star"])
    patches = cert["patches"]
    assert len(patches) >= 1, "No patches!"

    # Check exact gap-free coverage of [V_min, +infinity)
    covered_up_to = V_min
    for idx, p in enumerate(patches):
        om = frac_from_pair(p["omega"])
        L = int(p["L"])
        ls = frac_from_pair(p["lam_star"])
        assert ls <= lam_star, f"Patch {idx}: lam_star exceeds theorem claim!"
        V_lo = frac_from_pair(p["V_lo"])
        V_hi = frac_from_pair(p["V_hi"]) if p["V_hi"] is not None else None
        assert V_lo <= covered_up_to, f"Coverage gap before patch {idx}: {V_lo} > {covered_up_to}!"
        if V_hi is not None:
            assert V_hi > V_lo, f"Patch {idx}: V_hi <= V_lo"

        alpha_rest = [frac_from_pair(a) for a in p["alpha_rest"]]
        assert len(alpha_rest) == L, f"Patch {idx}: wrong alpha_rest length"

        S_p, T_p, N_c = compute_stf_polys_clean(om, L)
        E_lo, E_hi = exact_E_omega_bounds(om)
        A = sum(alpha_rest[j - 1] * N_c[j] for j in range(1, L + 1))

        # Monotone enclosure of alpha_0(V) = (1 + A*u) / (1 - u) for u = V * E_omega
        u_lo = V_lo * E_lo
        if V_hi is None:
            assert u_lo > Fraction(1), f"Tail patch {idx}: u_lo <= 1 (pole not cleared!)"
            v1 = (Fraction(1) + A * u_lo) / (Fraction(1) - u_lo)
            v2 = -A
            a0_min, a0_max = min(v1, v2), max(v1, v2)
        else:
            u_hi = V_hi * E_hi
            assert (u_hi < Fraction(1)) or (u_lo > Fraction(1)), f"Patch {idx}: straddles pole u=1!"
            v1 = (Fraction(1) + A * u_lo) / (Fraction(1) - u_lo)
            v2 = (Fraction(1) + A * u_hi) / (Fraction(1) - u_hi)
            a0_min, a0_max = min(v1, v2), max(v1, v2)

        # Build worst-case rational polynomials P_S(lam_star + x) and P_T(x)
        poly_S = [Fraction(0)] * (L + 1); poly_S[0] = a0_min
        poly_T = [Fraction(0)] * (L + 1); poly_T[0] = -a0_max
        for j in range(1, L + 1):
            aj = alpha_rest[j - 1]
            for k, c in enumerate(S_p[j]): poly_S[k] += aj * c
            for k, c in enumerate(T_p[j]): poly_T[k] += aj * c

        poly_S_sh = p_shift(poly_S, ls)
        assert_strictly_positive_ray(poly_S_sh, label=f"Patch {idx} P_S")
        assert_strictly_positive_ray(poly_T, label=f"Patch {idx} P_T")

        if verbose:
            hi_s = str(V_hi) if V_hi is not None else "+inf"
            print(f"  [VERIFIED] Patch {idx+1:2d}: om={om}, L={L:2d}, V in [{V_lo}, {hi_s}] -> STURM PASS (zero roots)")

        covered_up_to = V_hi

    assert covered_up_to is None, "Patches do not extend to +infinity!"
    return True

def run_mutation_tests(cert):
    """Adversarial self-tests: confirm the verifier REJECTS tampered certificates!"""
    # Mutation 1: tighten lam_star below the actual bound on patch 0 (e.g. subtract 1)
    c1 = copy.deepcopy(cert)
    ls0 = frac_from_pair(c1["patches"][0]["lam_star"]) - Fraction(1)
    c1["patches"][0]["lam_star"] = [ls0.numerator, ls0.denominator]
    try:
        verify_certificate_dict(c1, verbose=False)
        raise RuntimeError("MUTATION 1 FAILED TO REJECT!")
    except AssertionError:
        pass

    # Mutation 2: flip sign of highest-degree coefficient alpha_L on patch 0
    c2 = copy.deepcopy(cert)
    c2["patches"][0]["alpha_rest"][-1][0] *= -1
    try:
        verify_certificate_dict(c2, verbose=False)
        raise RuntimeError("MUTATION 2 FAILED TO REJECT!")
    except AssertionError:
        pass

    # Mutation 3: create a tiny coverage gap between patch 0 and patch 1
    if len(cert["patches"]) >= 2:
        c3 = copy.deepcopy(cert)
        v1 = frac_from_pair(c3["patches"][1]["V_lo"]) + Fraction(1, 1000000)
        c3["patches"][1]["V_lo"] = [v1.numerator, v1.denominator]
        try:
            verify_certificate_dict(c3, verbose=False)
            raise RuntimeError("MUTATION 3 FAILED TO REJECT!")
        except AssertionError:
            pass
    print("  [MUTATION TESTS] All 3 adversarial tamper checks REJECTED as required!")

def main():
    cert_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "certs_stf3d")
    paths = sys.argv[1:] if len(sys.argv) > 1 else [
        os.path.join(cert_dir, "theorem_3manifolds_46_992.json"),
        os.path.join(cert_dir, "theorem_3orbifolds_325_2.json"),
    ]
    for path in paths:
        print(f"\n=== ZERO-FLOAT EXACT RATIONAL VERIFICATION: {os.path.basename(path)} ===")
        with open(path) as f:
            cert = json.load(f)
        print(f"  Claim: {cert['theorem']}")
        print(f"  V_min = {frac_from_pair(cert['V_min'])}, lam_star = {frac_from_pair(cert['lam_star'])}")
        check_stated_constants(cert, os.path.basename(path))
        assert verify_certificate_dict(cert, verbose=True)
        run_mutation_tests(cert)
        print(f"  >>> VERIFIED PASS: {cert['theorem']}")

if __name__ == "__main__":
    main()
