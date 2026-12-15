#!/usr/bin/env python3
"""
Clean-Room Independent Zero-Float Verifier for Theorems A & B (3D Selberg Trace Formula).

Completely independent implementation (zero code shared with the accompanying paper):
  - Transcendentals:
      * pi via Stormer's formula: pi/4 = 12*atan(1/18) + 8*atan(1/57) - 5*atan(1/239)
      * exp(-om) = 1 / exp(om) via positive Taylor series + exact Lagrange remainder
      * sqrt via certified integer isqrt bracket
  - STF polynomials N_{j,om}(V), S_j(lam), T_tilde_{j,om}(p):
      * Re-derived directly by exact symbolic differentiation of
          exp(-beta) * beta^(-3/2)  and  exp(-p/(4*beta) - beta) * beta^(-1/2)
        with respect to beta (NOT formal power series in u/(1+u)).
  - Sturm positivity certifier:
      * Independent implementation asserting termination in a nonzero constant
        and zero distinct real roots on (0, +inf) with strict P(0) > 0, lc(P) > 0.
  - Runs 6 adversarial tamper tests per certificate.
"""
from fractions import Fraction
import copy
import json
import math
import os
import time


# ============================================================================
# 1. Exact Q[x] Polynomials & Independent Sturm Certifier
# ============================================================================
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    return trim(res)


def poly_scale(a, s):
    if s == 0:
        return [Fraction(0)]
    return trim([c * s for c in a])


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return trim([p[i] * i for i in range(1, len(p))])


def poly_content_pos(p):
    p = trim(p)
    if p == [Fraction(0)]:
        return p
    lcm_d = 1
    for c in p:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [c.numerator * (lcm_d // c.denominator) for c in p]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return [Fraction(v // g, 1) for v in ints]


def poly_divmod(a, b):
    a, b = trim(a), trim(b)
    if b == [Fraction(0)]:
        raise ZeroDivisionError("division by zero polynomial")
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for i in range(da - db, -1, -1):
        c = rem[i + db] / lb
        q[i] = c
        if c != 0:
            for j in range(db + 1):
                rem[i + j] -= c * b[j]
    return trim(q), trim(rem)


def poly_gcd_monic(a, b):
    a, b = poly_content_pos(a), poly_content_pos(b)
    while b != [Fraction(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, poly_content_pos(r)
    inv = Fraction(1) / a[-1]
    return [c * inv for c in a]


def poly_shift_horner(p, s):
    """Exact Q[x] computation of P(x + s) via repeated synthetic division (Horner)."""
    p = trim(p)
    d = len(p) - 1
    # Taylor expansion at s using Horner derivatives
    cur = list(p)
    out = []
    fact = 1
    for k in range(d + 1):
        if k > 0:
            fact *= k
        # eval cur at s
        val = Fraction(0)
        for c in reversed(cur):
            val = val * s + c
        out.append(val / Fraction(fact))
        cur = poly_deriv(cur)
    return trim(out)


def count_sign_changes(vals):
    nz = [v for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))


def prove_strictly_positive_on_nonneg(p, label=""):
    """Independent Sturm theorem certifier for P(x) > 0 on all real x >= 0."""
    p = trim(p)
    assert p != [Fraction(0)], f"{label}: zero poly"
    assert p[0] > 0, f"{label}: P(0) = {p[0]} <= 0"
    assert p[-1] > 0, f"{label}: lc(P) = {p[-1]} <= 0"
    if len(p) == 1:
        return 0
    g = poly_gcd_monic(p, poly_deriv(p))
    q0, rem = poly_divmod(p, g)
    assert rem == [Fraction(0)], f"{label}: square-free division failed"
    q0 = poly_content_pos(q0)
    assert q0[0] != 0 and q0[-1] > 0, f"{label}: unexpected square-free signs"
    if len(q0) == 1:
        return 0
    q1 = poly_content_pos(poly_deriv(q0))
    seq = [q0, q1]
    while len(seq[-1]) > 1:
        _, r = poly_divmod(seq[-2], seq[-1])
        assert r != [Fraction(0)], f"{label}: Sturm chain hit zero before constant (not square-free!)"
        seq.append(poly_content_pos([-c for c in r]))
    assert len(seq[-1]) == 1 and seq[-1][0] != 0, f"{label}: Sturm chain did not end in nonzero constant"
    v0 = count_sign_changes([s[0] for s in seq])
    vinf = count_sign_changes([s[-1] for s in seq])
    assert v0 >= vinf, f"{label}: Sturm violation v0={v0} < vinf={vinf}"
    roots = v0 - vinf
    assert roots == 0, f"{label}: Sturm found {roots} real root(s) in (0, +inf)"
    return len(seq)


# ============================================================================
# 2. Independent Transcendental Enclosure for E_omega = exp(-om)/(8 pi^(3/2) om^(3/2))
# ============================================================================
def stormer_pi_bounds(n_pairs=20):
    """
    Stormer's formula: pi/4 = 12*atan(1/18) + 8*atan(1/57) - 5*atan(1/239).
    Completely independent of Machin's 4*atan(1/5) - atan(1/239)!
    """
    def atan_inv_q(q):
        s = Fraction(0)
        q2 = q * q
        pw = Fraction(q)
        lo = hi = None
        for k in range(2 * n_pairs + 1):
            term = Fraction(1 if k % 2 == 0 else -1, 2 * k + 1) / pw
            s += term
            if k == 2 * n_pairs - 1:
                lo = s
            elif k == 2 * n_pairs:
                hi = s
            pw *= q2
        assert 0 < lo < hi
        return lo, hi

    a18_lo, a18_hi = atan_inv_q(18)
    a57_lo, a57_hi = atan_inv_q(57)
    a239_lo, a239_hi = atan_inv_q(239)
    pi_lo = 4 * (12 * a18_lo + 8 * a57_lo - 5 * a239_hi)
    pi_hi = 4 * (12 * a18_hi + 8 * a57_hi - 5 * a239_lo)
    assert Fraction(314159265, 100000000) < pi_lo < pi_hi < Fraction(314159266, 100000000)
    return pi_lo, pi_hi


def exp_neg_via_reciprocal(om, M=40):
    """
    Bound exp(-om) = 1 / exp(om) via positive Taylor sum + geometric upper tail:
      sum_{k=0}^M om^k/k!  <  exp(om)  <  sum_{k=0}^M om^k/k! + (om^(M+1)/(M+1)!) * (M+2)/(M+2-om)
    Valid for all 0 < om < M + 2.
    """
    assert Fraction(0) < om < Fraction(M + 2)
    s = Fraction(0)
    term = Fraction(1)
    for k in range(M + 1):
        s += term
        term = term * om / Fraction(k + 1)
    # Now term == om^(M+1)/(M+1)!
    rem_hi = term * Fraction(M + 2) / (Fraction(M + 2) - om)
    exp_pos_lo = s
    exp_pos_hi = s + rem_hi
    assert Fraction(1) < exp_pos_lo < exp_pos_hi
    return Fraction(1) / exp_pos_hi, Fraction(1) / exp_pos_lo


def sqrt_interval(r_lo, r_hi, bits=140):
    assert 0 < r_lo < r_hi
    B = 1 << bits
    B2 = B * B
    n_lo = (r_lo.numerator * B2) // r_lo.denominator
    n_hi = (r_hi.numerator * B2 + r_hi.denominator - 1) // r_hi.denominator
    s_lo = Fraction(math.isqrt(n_lo), B)
    r_i = math.isqrt(n_hi)
    while r_i * r_i <= n_hi:
        r_i += 1
    s_hi = Fraction(r_i, B)
    assert s_lo > 0 and s_lo * s_lo < r_lo and s_hi * s_hi > r_hi
    return s_lo, s_hi


def compute_E_omega_interval(om):
    e_lo, e_hi = exp_neg_via_reciprocal(om)
    pi_lo, pi_hi = stormer_pi_bounds()
    om3 = om * om * om
    sq_lo, sq_hi = sqrt_interval(pi_lo * om3, pi_hi * om3)
    E_lo = e_lo / (8 * pi_hi * sq_hi)
    E_hi = e_hi / (8 * pi_lo * sq_lo)
    assert 0 < E_lo < E_hi
    return E_lo, E_hi


# ============================================================================
# 3. Independent Symbolic-Differentiation Derivation of STF Polynomials
# ============================================================================
def derive_stf_by_direct_differentiation(om, L):
    """
    Directly differentiate:
      (A) f(beta) = exp(-beta) * beta^(-3/2):
          Write f^(j)(beta) = exp(-beta) * beta^(-3/2) * P_j(1/beta).
          Differentiating:
            d/dbeta [exp(-beta) beta^(-3/2) * sum c_k beta^(-k)]
            = exp(-beta) beta^(-3/2) * sum c_k * [ -beta^(-k) - (k + 3/2) beta^(-k-1) ].
          Then N_c[j] = P_j(1/om) / j!.
      (B) g(beta) = exp(-p/(4*beta) - beta) * beta^(-1/2):
          Write g^(j)(beta) = exp(-p/(4*beta) - beta) * beta^(-1/2) * Q_j(p, 1/beta),
          where Q_j is a polynomial in (p, inv_b = 1/beta) represented as dict[(deg_p, deg_invb)] -> Fraction!
          Differentiating w.r.t. beta:
            d/dbeta [exp(-p/(4*beta) - beta) beta^(-1/2) * p^a * beta^(-b)]
            = exp(...) beta^(-1/2) * [
                (1/4) p^(a+1) beta^(-b-2)
                - p^a beta^(-b)
                - (b + 1/2) p^a beta^(-b-1)
              ].
          Then T_tilde_{j,om}(p) = -(1/j!) * Q_j(p, 1/om)!
      (C) S_j(lam) = (-lam)^j / j!.
    """
    inv_om = Fraction(1) / om

    # (A) N_c[j] via direct differentiation of exp(-beta) beta^(-3/2)
    P_cur = {0: Fraction(1)}  # dict[deg_invb] -> Fraction
    N_c = []
    fact = 1
    for j in range(L + 1):
        if j > 0:
            fact *= j
        # Evaluate P_cur(1/om) / j!
        val = Fraction(0)
        for deg_b, coeff in P_cur.items():
            val += coeff * (inv_om ** deg_b)
        N_c.append(val / Fraction(fact))
        if j < L:
            P_nxt = {}
            for deg_b, coeff in P_cur.items():
                P_nxt[deg_b] = P_nxt.get(deg_b, Fraction(0)) - coeff
                P_nxt[deg_b + 1] = P_nxt.get(deg_b + 1, Fraction(0)) - coeff * Fraction(2 * deg_b + 3, 2)
            P_cur = {k: v for k, v in P_nxt.items() if v != 0}
    assert N_c[0] == Fraction(1)

    # (B) T_tilde_{j,om}(p) via direct differentiation of exp(-p/(4*beta) - beta) beta^(-1/2)
    Q_cur = {(0, 0): Fraction(1)}  # dict[(deg_p, deg_invb)] -> Fraction
    T_polys = []
    S_polys = []
    fact = 1
    for j in range(L + 1):
        if j > 0:
            fact *= j
        # Evaluate Q_cur(p, 1/om) as polynomial in p, divide by (-j!)
        max_dp = max(dp for dp, _ in Q_cur.keys())
        t_poly = [Fraction(0)] * (max_dp + 1)
        for (dp, db), coeff in Q_cur.items():
            t_poly[dp] -= coeff * (inv_om ** db) / Fraction(fact)
        T_polys.append(trim(t_poly))

        s_poly = [Fraction(0)] * (j + 1)
        s_poly[j] = Fraction((-1) ** j, fact)
        S_polys.append(s_poly)

        if j < L:
            Q_nxt = {}
            for (dp, db), coeff in Q_cur.items():
                k1 = (dp + 1, db + 2)
                k2 = (dp, db)
                k3 = (dp, db + 1)
                Q_nxt[k1] = Q_nxt.get(k1, Fraction(0)) + coeff * Fraction(1, 4)
                Q_nxt[k2] = Q_nxt.get(k2, Fraction(0)) - coeff
                Q_nxt[k3] = Q_nxt.get(k3, Fraction(0)) - coeff * Fraction(2 * db + 1, 2)
            Q_cur = {k: v for k, v in Q_nxt.items() if v != 0}

    assert S_polys[0] == [Fraction(1)]
    assert T_polys[0] == [Fraction(-1)]
    return S_polys, T_polys, N_c


# ============================================================================
# 4. Certificate Replay + 6 Adversarial Tamper Tests
# ============================================================================
def parse_rat(pair):
    assert isinstance(pair, list) and len(pair) == 2
    assert type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0
    return Fraction(pair[0], pair[1])


def verify_stf_cert(cert, expected_V_min, expected_lam_star, verbose=True):
    V_min = parse_rat(cert["V_min"])
    lam_star = parse_rat(cert["lam_star"])
    assert V_min == expected_V_min, f"V_min mismatch: {V_min} != {expected_V_min}"
    assert lam_star == expected_lam_star, f"lam_star mismatch: {lam_star} != {expected_lam_star}"
    patches = cert["patches"]
    assert len(patches) >= 1

    # Verify exact gap-free tiling of [V_min, +inf)
    frontier = V_min
    for idx, p in enumerate(patches):
        om = parse_rat(p["omega"])
        L = int(p["L"])
        ls = parse_rat(p["lam_star"])
        assert ls <= lam_star, f"Patch {idx}: lam_star {ls} > {lam_star}"
        V_lo = parse_rat(p["V_lo"])
        V_hi = parse_rat(p["V_hi"]) if p["V_hi"] is not None else None
        assert V_lo <= frontier, f"Patch {idx}: gap! V_lo={V_lo} > frontier={frontier}"
        if V_hi is not None:
            assert V_hi > V_lo, f"Patch {idx}: empty/reversed interval"

        alpha_rest = [parse_rat(a) for a in p["alpha_rest"]]
        assert len(alpha_rest) == L

        S_p, T_p, N_c = derive_stf_by_direct_differentiation(om, L)
        E_lo, E_hi = compute_E_omega_interval(om)

        # A = sum_{j=1}^L alpha_j N_c[j]; alpha_0(u) = (1 + A*u) / (1 - u)
        A = sum(alpha_rest[j - 1] * N_c[j] for j in range(1, L + 1))
        u_lo = V_lo * E_lo
        if V_hi is None:
            assert u_lo > Fraction(1), f"Tail patch {idx}: u_lo={float(u_lo)} <= 1"
            v1 = (Fraction(1) + A * u_lo) / (Fraction(1) - u_lo)
            v2 = -A
            a0_min, a0_max = min(v1, v2), max(v1, v2)
        else:
            u_hi = V_hi * E_hi
            assert (u_hi < Fraction(1)) or (u_lo > Fraction(1)), (
                f"Patch {idx}: straddles pole u=1 (u_lo={float(u_lo)}, u_hi={float(u_hi)})"
            )
            v1 = (Fraction(1) + A * u_lo) / (Fraction(1) - u_lo)
            v2 = (Fraction(1) + A * u_hi) / (Fraction(1) - u_hi)
            a0_min, a0_max = min(v1, v2), max(v1, v2)

        poly_S = [Fraction(0)] * (L + 1)
        poly_T = [Fraction(0)] * (L + 1)
        poly_S[0] = a0_min
        poly_T[0] = -a0_max
        for j in range(1, L + 1):
            aj = alpha_rest[j - 1]
            for k, c in enumerate(S_p[j]):
                poly_S[k] += aj * c
            for k, c in enumerate(T_p[j]):
                poly_T[k] += aj * c

        poly_S_sh = poly_shift_horner(poly_S, ls)
        s_len = prove_strictly_positive_on_nonneg(poly_S_sh, label=f"Patch {idx} P_S")
        t_len = prove_strictly_positive_on_nonneg(poly_T, label=f"Patch {idx} P_T")

        if verbose:
            hi_s = str(V_hi) if V_hi is not None else "+inf"
            print(
                f"  [CLEANROOM PASS] Patch {idx+1}: om={om}, L={L:2d}, V in [{V_lo}, {hi_s}], "
                f"u in [{float(u_lo):.4f}, {'inf' if V_hi is None else f'{float(u_hi):.4f}'}], "
                f"P_S(lam*)={float(poly_S_sh[0]):.3e}, P_T(0)={float(poly_T[0]):.3e} "
                f"(Sturm len {s_len}/{t_len})"
            )
        frontier = V_hi

    assert frontier is None, "Coverage does not reach +infinity!"
    return True


def run_6_mutations(cert, expected_V_min, expected_lam_star):
    def expect_fail(mut_cert, name):
        try:
            verify_stf_cert(mut_cert, expected_V_min, expected_lam_star, verbose=False)
            raise RuntimeError(f"TAMPER TEST FAILED TO REJECT: {name}")
        except AssertionError:
            pass

    # M1: tighten patch 0 lam_star by 1/100
    c = copy.deepcopy(cert)
    ls = parse_rat(c["patches"][0]["lam_star"]) - Fraction(1, 100)
    c["patches"][0]["lam_star"] = [ls.numerator, ls.denominator]
    expect_fail(c, "M1 tighten lam_star by 1/100")

    # M2: tiny coverage gap of 10^-9 between patch 0 and 1
    c = copy.deepcopy(cert)
    v = parse_rat(c["patches"][1]["V_lo"]) + Fraction(1, 10**9)
    c["patches"][1]["V_lo"] = [v.numerator, v.denominator]
    expect_fail(c, "M2 micro-gap 1e-9")

    # M3: flip sign of highest-degree alpha_L on patch 0
    c = copy.deepcopy(cert)
    c["patches"][0]["alpha_rest"][-1][0] *= -1
    expect_fail(c, "M3 flip alpha_L sign")

    # M4: drop tail patch (fails coverage to +inf)
    c = copy.deepcopy(cert)
    c["patches"].pop()
    expect_fail(c, "M4 drop tail patch")

    # M5: push patch 0 V_lo slightly above V_min
    c = copy.deepcopy(cert)
    v0 = parse_rat(c["patches"][0]["V_lo"]) + Fraction(1, 10**9)
    c["patches"][0]["V_lo"] = [v0.numerator, v0.denominator]
    expect_fail(c, "M5 gap at V_min")

    # M6: push patch 0 V_hi across pole u = 1 (set V_hi = 1000)
    c = copy.deepcopy(cert)
    c["patches"][0]["V_hi"] = [1000, 1]
    expect_fail(c, "M6 straddle pole u=1")

    print("  [TAMPER TESTS] 6/6 adversarial mutations REJECTED!")


def main():
    cert_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "certs_stf3d")
    cases = [
        ("theorem_3manifolds_46_992.json", Fraction(942707, 1000000), Fraction(5874, 125)),
        ("theorem_3orbifolds_325_2.json", Fraction(18, 461), Fraction(1626, 5)),
    ]
    t_all = time.time()
    for fname, vmin, lstar in cases:
        t0 = time.time()
        print(f"\n=== CLEAN-ROOM STF AUDIT: {fname} ===")
        with open(os.path.join(cert_dir, fname)) as f:
            cert = json.load(f)
        verify_stf_cert(cert, vmin, lstar, verbose=True)
        run_6_mutations(cert, vmin, lstar)
        print(f"  Elapsed: {time.time() - t0:.2f}s")
    print(f"\nALL CLEAN-ROOM STF CHECKS PASSED ({time.time() - t_all:.2f}s total)!")


if __name__ == "__main__":
    main()
