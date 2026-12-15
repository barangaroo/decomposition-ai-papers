"""
COMPLETELY INDEPENDENT FROM-SCRATCH PURE-PYTHON EXACT REFEREE VERIFIER
======================================================================
Zero SymPy. Zero NumPy. Zero SciPy. Zero floats in any proof assertion.
Uses ONLY Python stdlib (`fractions.Fraction`, `math`, `json`, `re`, `time`).

Implements from scratch:
  1. Exact univariate polynomial arithmetic over Q (fractions.Fraction).
  2. Exact square-free factorization + Sturm remainder sequence + sign-variation root counter
     (self-tested on adversarial polynomials with known simple/multiple/close/endpoint roots).
  3. Exact Gaussian elimination over Q for polynomial RHS vectors.
  4. First-principles derivation of E_4(Q), Delta(Q), theta_2(q), theta_3(q), theta_4(q),
     Delta_8(q), T(x), C(x), plus direct verification of all Jacobi / modular / shadow identities.
  5. Explicit concrete lattice checks of Theorem 1 (D_r-gluing reduction) across ALL regimes,
     including exact Gram determinants, exact theta series (from coordinate/coset generating functions),
     exact verification of Theorem 1's line-88 identity, modular-form cross-checks for Niemeier lattices,
     and strict numerical/exact inequality checks at multiple q in (0, 1):
       - 1A: D_8^+ = E_8 (Case 1, r=n=8, even L, M'={0})
       - 1B: D_12^+ (Case 1, r=n=12, odd L, M'={0})
       - 1C: D_5 in E_8 with M=D_3, M'=Z^3 (Case 2, odd r=5, even L, M' odd WITH norm-1 vectors!)
       - 1D: glue(D_6, E_7^2) (Case 2, even r=6, odd L rank 20, M' odd norm-1-free rank 14)
       - 1E: Niemeier D_10 E_7^2 (Case 2, even r=10, even L rank 24, M' odd norm-1-free rank 14)
       - 1F: glue(D_5, <A_15,8g>) (Case 2, odd r=5, odd L rank 20, M' odd norm-1-free rank 15)
       - 1G: Niemeier D_9 A_15 (Case 2, odd r=9, even L rank 24, M' odd norm-1-free rank 15)
  6. Direct concrete odd-unimodular lattice verification of the Hecke + Elkies shadow matrix
     (`basis_L`, `basis_S`, and B_0 = 0 at 8|n) in ranks 36, 40, 48, 51!
  7. Independent exact verification of Theorem 2 (standalone even rank 48) + every printed constant.
  8. Independent exact verification of Theorem 3 (all 19 odd ranks 33..51 from odd_33_51_certificates.json)
     + exact check of EVERY cell of the summary table in UNIMODULAR_PROOF.md.
  9. Independent exact verification of Theorem 4 (even rank 56) + every printed constant.
 10. Adversarial mutation tests confirming the verifier catches broken certificates/bounds.
"""

from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import json
import re
import time

# ==============================================================================
# 1. PURE-PYTHON EXACT POLYNOMIAL ARITHMETIC OVER Q & STURM ROOT COUNTER
# ==============================================================================

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def poly_deg(p):
    return len(p) - 1

def poly_eval(p, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)

def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)

def poly_neg(a):
    return [-c for c in a]

def poly_scale(a, s):
    s = Fraction(s)
    if s == 0:
        return []
    return [c * s for c in a]

def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return poly_trim(res)

def poly_pow(a, k):
    res = [Fraction(1)]
    base = poly_trim(a)
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return res

def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    da, db = poly_deg(a), poly_deg(b)
    if da < db:
        return [], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for shift in range(da - db, -1, -1):
        coeff = rem[shift + db] / lb
        q[shift] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[shift + j] -= coeff * b[j]
    q = poly_trim(q)
    rem = poly_trim(rem)
    assert poly_add(poly_mul(q, b), rem) == a
    assert poly_deg(rem) < db
    return q, rem

def poly_primitive_pos_scale(p):
    """Scale p by a STRICTLY POSITIVE rational so all coefficients are coprime integers."""
    p = poly_trim(p)
    if not p:
        return []
    den_lcm = 1
    for c in p:
        den_lcm = den_lcm * c.denominator // gcd(den_lcm, c.denominator)
    ints = [int(c * den_lcm) for c in p]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    assert g > 0
    return [Fraction(v // g) for v in ints]

def poly_monic(p):
    p = poly_trim(p)
    if not p:
        return []
    return poly_scale(p, Fraction(1) / p[-1])

def poly_gcd(a, b):
    a = poly_primitive_pos_scale(a)
    b = poly_primitive_pos_scale(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, poly_primitive_pos_scale(r)
    return poly_monic(a)

def poly_deriv(p):
    if len(p) <= 1:
        return []
    return poly_trim([p[i] * i for i in range(1, len(p))])

def poly_squarefree(p):
    p = poly_primitive_pos_scale(p)
    if poly_deg(p) <= 0:
        return p
    g = poly_gcd(p, poly_deriv(p))
    sf, rem = poly_divmod(p, g)
    assert not rem
    sf = poly_primitive_pos_scale(sf)
    if (sf[-1] > 0) != (p[-1] > 0):
        sf = poly_neg(sf)
    return sf

def sturm_sequence(p):
    f0 = poly_squarefree(p)
    if poly_deg(f0) <= 0:
        return [f0]
    f1 = poly_primitive_pos_scale(poly_deriv(f0))
    seq = [f0, f1]
    while poly_deg(seq[-1]) > 0:
        _, r = poly_divmod(seq[-2], seq[-1])
        assert r, "Sturm remainder vanished unexpectedly on square-free polynomial!"
        seq.append(poly_primitive_pos_scale(poly_neg(r)))
    return seq

def sign_variations(seq, x):
    signs = []
    for f in seq:
        v = poly_eval(f, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    cnt = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            cnt += 1
    return cnt

def sturm_count_open_roots(p, a, b):
    a, b = Fraction(a), Fraction(b)
    assert a < b
    assert poly_eval(p, a) != 0 and poly_eval(p, b) != 0
    seq = sturm_sequence(p)
    assert poly_eval(seq[0], a) != 0 and poly_eval(seq[0], b) != 0
    va = sign_variations(seq, a)
    vb = sign_variations(seq, b)
    assert va >= vb
    return va - vb

def strip_u_factors(p):
    p = poly_trim(p)
    assert p, "Zero polynomial!"
    pw = 0
    while p[0] == 0:
        p = p[1:]
        pw += 1
    return p, pw

def assert_pos_closed(p, a, b, label=""):
    a, b = Fraction(a), Fraction(b)
    assert a <= b, f"{label}: invalid interval [{a}, {b}]"
    va = poly_eval(p, a)
    vb = poly_eval(p, b)
    assert va > 0, f"{label}: p({a}) = {va} <= 0"
    assert vb > 0, f"{label}: p({b}) = {vb} <= 0"
    if a < b:
        roots = sturm_count_open_roots(p, a, b)
        assert roots == 0, f"{label}: found {roots} real roots in ({a}, {b})"

def self_test_sturm():
    p1 = poly_mul(poly_mul([Fraction(-1, 3), Fraction(1)], [Fraction(-1, 2), Fraction(1)]),
                  [Fraction(-2, 3), Fraction(1)])
    assert sturm_count_open_roots(p1, 0, 1) == 3
    assert sturm_count_open_roots(p1, Fraction(2, 5), Fraction(3, 5)) == 1
    assert sturm_count_open_roots(p1, Fraction(7, 10), 1) == 0
    p2 = poly_mul(poly_pow([Fraction(-1, 2), Fraction(1)], 2),
                  poly_mul(poly_pow([Fraction(-1, 4), Fraction(1)], 3), [Fraction(1), Fraction(0), Fraction(1)]))
    assert sturm_count_open_roots(p2, 0, 1) == 2
    assert sturm_count_open_roots(p2, Fraction(1, 3), 1) == 1
    r1 = Fraction(1, 10000)
    r2 = r1 + Fraction(1, 10**9)
    p3 = poly_mul([-r1, Fraction(1)], [-r2, Fraction(1)])
    assert poly_eval(p3, 0) > 0 and poly_eval(p3, 1) > 0
    assert sturm_count_open_roots(p3, 0, 1) == 2
    p4 = [Fraction(-2), Fraction(0), Fraction(1)]
    assert sturm_count_open_roots(p4, 1, 2) == 1
    assert sturm_count_open_roots(p4, 2, 3) == 0
    print("[SELF-TEST PASS] From-scratch Sturm root counter verified on simple/multiple/close/irrational roots.")

# ==============================================================================
# 2. EXACT GAUSSIAN ELIMINATION OVER Q FOR POLYNOMIAL RHS
# ==============================================================================

def solve_linear_system_poly_rhs(A_rows, rhs_polys):
    d = len(A_rows)
    assert len(rhs_polys) == d
    M = [[Fraction(x) for x in row] for row in A_rows]
    B = [poly_trim(p) for p in rhs_polys]

    for col in range(d):
        piv = None
        for r in range(col, d):
            if M[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix!"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            B[col], B[piv] = B[piv], B[col]
        inv = Fraction(1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        B[col] = poly_scale(B[col], inv)
        for r in range(d):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[col][c] for c in range(d)]
                B[r] = poly_sub(B[r], poly_scale(B[col], factor))

    for i in range(d):
        lhs = []
        for j in range(d):
            lhs = poly_add(lhs, poly_scale(B[j], A_rows[i][j]))
        assert lhs == poly_trim(rhs_polys[i]), "Linear solve verification failed!"
    return B

# ==============================================================================
# 3. FIRST-PRINCIPLES INTEGER POWER SERIES & MODULAR IDENTITIES
# ==============================================================================

def series_mul_int(a, b, deg):
    res = [0] * (deg + 1)
    la, lb = min(len(a), deg + 1), min(len(b), deg + 1)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, deg + 1 - i)
        for j in range(lim):
            res[i + j] += ai * b[j]
    return res

def series_pow_int(a, k, deg):
    res = [0] * (deg + 1)
    res[0] = 1
    base = a[:deg + 1]
    while k > 0:
        if k & 1:
            res = series_mul_int(res, base, deg)
        base = series_mul_int(base, base, deg)
        k >>= 1
    return res

def derive_modular_and_theta_series(N_Q=10, M_q=12, M_x=8):
    E4 = [0] * (N_Q + 1)
    E4[0] = 1
    for n in range(1, N_Q + 1):
        E4[n] = 240 * sum(d**3 for d in range(1, n + 1) if n % d == 0)

    prod = [0] * (N_Q + 1)
    prod[0] = 1
    for m in range(1, N_Q + 1):
        for k in range(N_Q, m - 1, -1):
            prod[k] -= prod[k - m]
    Delta = [0] + series_pow_int(prod, 24, N_Q)[:N_Q]

    M8 = max(8 * N_Q, 4 * M_q)
    t2_z = [0] * (M8 + 1)
    t3_z = [0] * (M8 + 1)
    t4_z = [0] * (M8 + 1)
    lim = int(M8**0.5) + 3
    for m in range(-lim, lim + 1):
        if 4 * m * m <= M8:
            t3_z[4 * m * m] += 1
            t4_z[4 * m * m] += (1 if m % 2 == 0 else -1)
        if (2 * m + 1)**2 <= M8:
            t2_z[(2 * m + 1)**2] += 1

    t2_4 = series_pow_int(t2_z, 4, M8)
    t3_4 = series_pow_int(t3_z, 4, M8)
    t4_4 = series_pow_int(t4_z, 4, M8)
    for idx in range(M8 + 1):
        assert t3_4[idx] == t2_4[idx] + t4_4[idx], "Jacobi identity failed!"

    t2_8 = series_pow_int(t2_4, 2, M8)
    t3_8 = series_pow_int(t3_4, 2, M8)
    t4_8 = series_pow_int(t4_4, 2, M8)
    D_z = series_mul_int(series_mul_int(t2_8, t3_8, M8), t4_8, M8)
    for j in range(N_Q + 1):
        assert (t2_8[8 * j] + t3_8[8 * j] + t4_8[8 * j]) == 2 * E4[j]
        assert D_z[8 * j] == 256 * Delta[j]

    d8_z = series_mul_int(t2_4, t4_4, M8)
    for idx in range(4 * M_q + 1):
        if idx % 4 != 0:
            assert d8_z[idx] == 0
        else:
            assert d8_z[idx] % 16 == 0
    d8 = [d8_z[4 * k] // 16 for k in range(M_q + 1)]
    t3 = [t3_z[4 * k] for k in range(M_q + 1)]

    t3_8_q = series_pow_int(t3, 8, M_q)
    d8_2_q = series_pow_int(d8, 2, M_q)
    d8_2_t3_8_q = series_mul_int(d8_2_q, t3_8_q, M_q)
    for k in range(M_q + 1):
        if k // 2 <= N_Q:
            expected_E4 = E4[k // 2] if (k % 2 == 0) else 0
            expected_D = Delta[k // 2] if (k % 2 == 0) else 0
            assert t3_8_q[k] - 16 * d8[k] == expected_E4
            assert d8_2_t3_8_q[k] == expected_D

    T_x = [0] * (M_x + 1)
    a = 0
    while a * (a + 1) // 2 <= M_x:
        T_x[a * (a + 1) // 2] = 1
        a += 1
    for j in range(M_x + 1):
        if 8 * j + 1 <= M8:
            assert 2 * T_x[j] == t2_z[8 * j + 1]
    C_x = [0] * (M_x + 1)
    for m in range(-M_x - 2, M_x + 3):
        if m * m <= M_x:
            C_x[m * m] += (1 if m % 2 == 0 else -1)
    C8_x = series_pow_int(C_x, 8, M_x)
    for j in range(min(M_x, N_Q) + 1):
        assert C8_x[j] == E4[j] - t2_8[8 * j], "Shadow duplication identity failed!"

    print("[PASS] Modular & theta identities verified from scratch (Jacobi, E4, Delta, Delta_8, shadow duplication).")
    return E4, Delta, t3, d8, T_x, C_x

# ==============================================================================
# 4. CONCRETE EXPLICIT LATTICE TESTS OF THEOREM 1 & SHADOW FORMULA
# ==============================================================================

def theta_in_z(deg):
    """Returns (t2_z, t3_z, t4_z) in z = q^{1/4} up to z^{4*deg}."""
    M4 = 4 * deg
    t2_z = [0] * (M4 + 1)
    t3_z = [0] * (M4 + 1)
    t4_z = [0] * (M4 + 1)
    lim = int(M4**0.5) + 2
    for m in range(-lim, lim + 1):
        if 4 * m * m <= M4:
            t3_z[4 * m * m] += 1
            t4_z[4 * m * m] += (1 if m % 2 == 0 else -1)
        if (2 * m + 1)**2 <= M4:
            t2_z[(2 * m + 1)**2] += 1
    return t2_z, t3_z, t4_z

def coset_theta_Dn(r, coset_id, deg):
    M4 = 4 * deg
    t2_z, t3_z, t4_z = theta_in_z(deg)
    if coset_id == 0:
        a, b = series_pow_int(t3_z, r, M4), series_pow_int(t4_z, r, M4)
        return [(a[k] + b[k]) // 2 for k in range(M4 + 1)]
    elif coset_id == 2:
        a, b = series_pow_int(t3_z, r, M4), series_pow_int(t4_z, r, M4)
        return [(a[k] - b[k]) // 2 for k in range(M4 + 1)]
    elif coset_id in (1, 3):
        a = series_pow_int(t2_z, r, M4)
        assert all(v % 2 == 0 for v in a)
        return [v // 2 for v in a]
    raise ValueError

def exact_E7_coset_thetas(deg):
    """Exact theta series in z = q^{1/4} up to z^{4*deg} of E_7 and E_7 + g_{E_7},
    derived from E_8 = D_8^+ sliced by x_7 + x_8 = 0 and x_7 + x_8 = 1!"""
    M4 = 4 * deg
    # Need norm up to deg + 1/2 in E_8 so after subtracting 1/2 we still reach deg
    M4_hi = M4 + 2
    # For D_8 (integer coords): x_0..x_5 in Z^6, x_6, x_7 in Z with sum even
    # For x_6 + x_7 = s (s in {0, 1}), x_0+...+x_5 must have parity s mod 2!
    # Wait: sum_{i=0}^7 x_i = (sum_{i=0}^5 x_i) + s. For even total sum, sum_{i=0}^5 x_i === s (mod 2).
    # For D_8 + (1/2)^8 (half-int coords): x_i = m_i + 1/2 with sum m_i even.
    # x_6 + x_7 = m_6 + m_7 + 1 = s => m_6 + m_7 = s - 1, so sum_{i=0}^5 m_i === s - 1 (mod 2)!
    t2_z, t3_z, t4_z = theta_in_z(deg + 1)
    # 6D integer sums with even/odd parity
    D6_0 = [(a + b) // 2 for a, b in zip(series_pow_int(t3_z, 6, M4_hi), series_pow_int(t4_z, 6, M4_hi))]
    D6_2 = [(a - b) // 2 for a, b in zip(series_pow_int(t3_z, 6, M4_hi), series_pow_int(t4_z, 6, M4_hi))]
    # 6D half-int sums: D_6+[1] and D_6+[3] BOTH have theta = t2^6 / 2!
    D6_h = [v // 2 for v in series_pow_int(t2_z, 6, M4_hi)]

    # 2D sums for (x_6, x_7) with x_6 + x_7 = s:
    # Integer coords: x_7 = s - x_6, norm = x_6^2 + (s - x_6)^2
    two_int_s0 = [0] * (M4_hi + 1)
    two_int_s1 = [0] * (M4_hi + 1)
    lim = int((M4_hi // 4)**0.5) + 3
    for x6 in range(-lim, lim + 1):
        n0 = 4 * (x6 * x6 + x6 * x6)
        if n0 <= M4_hi:
            two_int_s0[n0] += 1
        n1 = 4 * (x6 * x6 + (1 - x6) * (1 - x6))
        if n1 <= M4_hi:
            two_int_s1[n1] += 1
    # Half-int coords: x_6 = m + 1/2, x_7 = s - m - 1/2
    two_h_s0 = [0] * (M4_hi + 1)
    two_h_s1 = [0] * (M4_hi + 1)
    for m in range(-lim, lim + 1):
        # 4 * ((m+1/2)^2 + (s - m - 1/2)^2) = (2m+1)^2 + (2s - 2m - 1)^2
        n0 = (2 * m + 1)**2 + (-2 * m - 1)**2
        if n0 <= M4_hi:
            two_h_s0[n0] += 1
        n1 = (2 * m + 1)**2 + (1 - 2 * m)**2
        if n1 <= M4_hi:
            two_h_s1[n1] += 1

    # s = 0 -> E_7 (no shift)
    p0a = series_mul_int(D6_0, two_int_s0, M4_hi)
    p0b = series_mul_int(D6_h, two_h_s0, M4_hi)
    th_E7 = [p0a[k] + p0b[k] for k in range(M4 + 1)]
    # s = 1 -> E_7 + g shifted up by norm 1/2 (z^2), so shift down by 2!
    p1a = series_mul_int(D6_2, two_int_s1, M4_hi)
    p1b = series_mul_int(D6_h, two_h_s1, M4_hi)
    assert p1a[0] + p1b[0] == 0 and p1a[1] + p1b[1] == 0
    th_E7g = [p1a[k + 2] + p1b[k + 2] for k in range(M4 + 1)]

    # Cross-check against E_8 = (E_7 (+) A_1) U ((E_7+g) (+) (A_1+g))!
    # A_1 has theta sum_{m in Z} q^{2m^2} = sum z^{8m^2}, A_1+g has sum z^{2(2m+1)^2}
    th_A1 = [0] * (M4 + 1)
    th_A1g = [0] * (M4 + 1)
    for m in range(-lim, lim + 1):
        if 8 * m * m <= M4:
            th_A1[8 * m * m] += 1
        if 2 * (2 * m + 1)**2 <= M4:
            th_A1g[2 * (2 * m + 1)**2] += 1
    E8_rec = [a + b for a, b in zip(series_mul_int(th_E7, th_A1, M4), series_mul_int(th_E7g, th_A1g, M4))]
    E8_dir = [a + b for a, b in zip(coset_theta_Dn(8, 0, deg), coset_theta_Dn(8, 1, deg))]
    assert E8_rec == E8_dir, "E_7 coset theta cross-check against E_8 failed!"
    assert th_E7[0] == 1 and th_E7[8] == 126 and th_E7g[6] == 56
    return th_E7, th_E7g

def exact_A15_even_coset_thetas(deg):
    """Exact theta series in z = q^{1/4} up to z^{4*deg} of A_15 + k*g for even k in {0,2,4,6,8,10,12,14},
    using exact 2D DP over x in Z^16 tracking (sum x_i, sum x_i^2)!
    For x in Z^16 with sum x_i = k, v = x - (k/16)*1 lies in A_15 + k*g with
    4*||v||^2 = 4*sum(x_i^2) - k^2/4 (an integer whenever k is even!)."""
    # Wait: for coset k (0 <= k <= 15), we can take sum x_i = s in Z with s === k (mod 16)!
    # Better: shift by integers so sum x_i = k + 16*t, then ||x - ((k+16t)/16)*1||^2 = sum (x_i - t)^2 - k^2/16!
    # Every vector in A_15 + k*g has a UNIQUE representative x in Z^16 with sum x_i = k!
    # Proof: translating x by t*1 shifts sum x_i by 16*t and leaves x - (sum x_i / 16)*1 invariant!
    # So sum x_i = k gives a 1-to-1 bijection with A_15 + k*g!
    # For k in {-6, -4, -2, 0, 2, 4, 6, 8} (smallest |k| mod 16!):
    # 4*||v||^2 = 4*sum(x_i^2) - k^2/4 <= 4*deg => sum(x_i^2) <= deg + k^2/16 <= deg + 4!
    max_sq = deg + 4
    # DP: dp[s][sq] = count of tuples in Z^m with sum = s and sum_of_squares = sq
    dp = {0: [1] + [0] * max_sq}
    lim = int(max_sq**0.5) + 1
    for _ in range(16):
        ndp = {}
        for s, arr in dp.items():
            for x in range(-lim, lim + 1):
                x2 = x * x
                if x2 > max_sq:
                    continue
                ns = s + x
                if ns not in ndp:
                    ndp[ns] = [0] * (max_sq + 1)
                tgt = ndp[ns]
                for sq in range(max_sq + 1 - x2):
                    c = arr[sq]
                    if c:
                        tgt[sq + x2] += c
        dp = ndp
    M4 = 4 * deg
    res = {}
    for k in [0, 2, 4, 6, 8]:
        assert (k * k) % 4 == 0
        arr = dp.get(k, [0] * (max_sq + 1))
        th = [0] * (M4 + 1)
        for sq, cnt in enumerate(arr):
            if cnt == 0:
                continue
            z_exp = 4 * sq - (k * k) // 4
            if 0 <= z_exp <= M4:
                th[z_exp] += cnt
        res[k] = th
    # Sanity checks: A_15 has 15*16 = 240 roots; 2g has C(16,2)=120 vectors of norm 7/4 (z^7);
    # 4g has C(16,4)=1820 vectors of norm 3 (z^12); 6g has C(16,6)=8008 vectors of norm 15/4 (z^15);
    # 8g has C(16,8)=12870 vectors of norm 4 (z^16)!
    assert res[0][0] == 1 and res[0][8] == 240
    assert res[2][7] == comb(16, 2)
    assert res[4][12] == comb(16, 4)
    assert res[6][15] == comb(16, 6)
    assert res[8][16] == comb(16, 8)
    # By symmetry k <-> 16 - k: th(10g) = th(6g), th(12g) = th(4g), th(14g) = th(2g)
    return res

def eval_z_series(th_z, q_rat):
    """Evaluate exact finite polynomial sum th_z[k] * (q_rat^{1/4})^k at rational q_rat = r^4 (so q^{1/4} = r)."""
    # Pass z_rat = q^{1/4} directly as Fraction!
    acc = Fraction(0)
    for c in reversed(th_z):
        acc = acc * q_rat + c
    return acc

def verify_theorem1_explicit_lattices(E4, Delta):
    print("\n=== TESTING THEOREM 1 ON EXPLICIT CONCRETE GLUED LATTICES (GRAM + EXACT THETA + INEQUALITY) ===")
    def gram_det(G):
        n = len(G)
        M = [[Fraction(x) for x in row] for row in G]
        det = Fraction(1)
        for col in range(n):
            piv = next((r for r in range(col, n) if M[r][col] != 0), None)
            if piv is None:
                return Fraction(0)
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
                det = -det
            det *= M[col][col]
            inv = Fraction(1) / M[col][col]
            for r in range(col + 1, n):
                if M[r][col] != 0:
                    f = M[r][col] * inv
                    for c in range(col, n):
                        M[r][c] -= f * M[col][c]
        return det

    def check_basis_unimodular(B, expected_even=None):
        n = len(B)
        G = [[sum(B[i][k] * B[j][k] for k in range(len(B[0]))) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                assert G[i][j].denominator == 1
        assert gram_det(G) == 1
        is_even = all(int(G[i][i]) % 2 == 0 for i in range(n))
        if expected_even is not None:
            assert is_even == expected_even
        return G, is_even

    def extract_z_basis(gens):
        den = 1
        for g in gens:
            for x in g:
                den = den * x.denominator // gcd(den, x.denominator)
        int_rows = [[int(x * den) for x in g] for g in gens]
        m_rows, n_cols = len(int_rows), len(int_rows[0])
        row_idx = 0
        for col in range(n_cols):
            while True:
                nz = [i for i in range(row_idx, m_rows) if int_rows[i][col] != 0]
                if not nz:
                    break
                piv = min(nz, key=lambda i: abs(int_rows[i][col]))
                int_rows[row_idx], int_rows[piv] = int_rows[piv], int_rows[row_idx]
                if int_rows[row_idx][col] < 0:
                    int_rows[row_idx] = [-x for x in int_rows[row_idx]]
                changed = False
                for i in range(row_idx + 1, m_rows):
                    if int_rows[i][col] != 0:
                        q_div = int_rows[i][col] // int_rows[row_idx][col]
                        int_rows[i] = [int_rows[i][c] - q_div * int_rows[row_idx][c] for c in range(n_cols)]
                        changed = True
                if not changed:
                    row_idx += 1
                    break
        return [[Fraction(x, den) for x in int_rows[i]] for i in range(row_idx)]

    def std_Dr_basis(r):
        rows = []
        v = [Fraction(0)] * r; v[0] = Fraction(1); v[1] = Fraction(1); rows.append(v)
        for i in range(r - 1):
            v = [Fraction(0)] * r; v[i] = Fraction(1); v[i + 1] = Fraction(-1); rows.append(v)
        return rows

    def std_Ar_basis(r):
        rows = []
        for i in range(r):
            v = [Fraction(0)] * (r + 1); v[i] = Fraction(1); v[i + 1] = Fraction(-1); rows.append(v)
        return rows

    def std_E7_basis():
        rows = []
        for i in range(5):
            v = [Fraction(0)] * 8; v[i] = Fraction(1); v[i + 1] = Fraction(-1); rows.append(v)
        v = [Fraction(0)] * 8; v[4] = Fraction(1); v[5] = Fraction(1); rows.append(v)
        v = [Fraction(1, 2)] * 8; v[0] = Fraction(-1, 2); v[7] = Fraction(-1, 2); rows.append(v)
        G = [[sum(rows[i][k] * rows[j][k] for k in range(8)) for j in range(7)] for i in range(7)]
        assert gram_det(G) == 2 and all(G[i][i] == 2 for i in range(7))
        g = [Fraction(0)] * 8; g[5] = Fraction(1); g[6] = Fraction(1, 2); g[7] = Fraction(-1, 2)
        for r in rows:
            assert sum(g[k] * r[k] for k in range(8)).denominator == 1
        assert sum(x * x for x in g) == Fraction(3, 2)
        return rows, g

    def build_glued_lattice(r, M_rows, v1, v2):
        dim_M = len(M_rows[0])
        D_rows = std_Dr_basis(r)
        e1 = [Fraction(1)] + [Fraction(0)] * (r - 1)
        half = [Fraction(1, 2)] * r
        gens = [d + [Fraction(0)] * dim_M for d in D_rows]
        gens += [[Fraction(0)] * r + m for m in M_rows]
        gens.append(e1 + v2)
        gens.append(half + v1)
        for i in range(len(gens)):
            for j in range(len(gens)):
                assert sum(gens[i][k] * gens[j][k] for k in range(r + dim_M)).denominator == 1
        return extract_z_basis(gens)

    def check_case2_theta_and_bound(label, r, t_M0, t_M2, t_M1, t_M3, deg):
        """Verify Theorem 1 line-88 exact identity, N_1(L) = 0, and strict inequality at z = 1/2, 3/4!"""
        M4 = 4 * deg
        t_D0 = coset_theta_Dn(r, 0, deg)
        t_D2 = coset_theta_Dn(r, 2, deg)
        t_D1 = coset_theta_Dn(r, 1, deg)
        th_L = [0] * (M4 + 1)
        for a_t, b_t in [(t_D0, t_M0), (t_D2, t_M2), (t_D1, t_M1), (t_D1, t_M3)]:
            p = series_mul_int(a_t, b_t, M4)
            for k in range(M4 + 1):
                th_L[k] += p[k]
        # Must be integral (only multiples of z^4 = q^1) and norm-1-free (th_L[4] == 0)!
        assert all(th_L[k] == 0 for k in range(M4 + 1) if k % 4 != 0)
        assert th_L[0] == 1 and th_L[4] == 0, f"{label}: unexpected norm-1 vectors!"
        # Exact Theorem 1 line-88 identity:
        # 2*Theta_L == t3^r * Theta_{M'} + t4^r * (Theta_M - Theta_{M+v2}) + t2^r * Theta_{v1+M'}
        t_Mprime = [t_M0[k] + t_M2[k] for k in range(M4 + 1)]
        t_diff = [t_M0[k] - t_M2[k] for k in range(M4 + 1)]
        t_v1Mp = [t_M1[k] + t_M3[k] for k in range(M4 + 1)]
        t3_r = [t_D0[k] + t_D2[k] for k in range(M4 + 1)]
        t4_r = [t_D0[k] - t_D2[k] for k in range(M4 + 1)]
        t2_r = [2 * t_D1[k] for k in range(M4 + 1)]
        rhs_88 = [0] * (M4 + 1)
        for A_s, B_s in [(t3_r, t_Mprime), (t4_r, t_diff), (t2_r, t_v1Mp)]:
            p = series_mul_int(A_s, B_s, M4)
            for k in range(M4 + 1):
                rhs_88[k] += p[k]
        assert all(rhs_88[k] == 2 * th_L[k] for k in range(M4 + 1)), f"{label}: line-88 identity mismatch!"
        # Check exact factorwise Theorem 1 inequalities (straddling the self-dual point z = e^{-pi/4} ~ 0.4559):
        # Verify: t4_r(z) > 0, t2_r(z) > 0, Theta_{M+v2}(z) > 0, Theta_{v1+M'}(z) < Theta_{M'}(z), and vL < vMid < vHi!
        for z_val in [Fraction(1, 4), Fraction(2, 5), Fraction(1, 2)]:
            eD0, eD2, eD1 = eval_z_series(t_D0, z_val), eval_z_series(t_D2, z_val), eval_z_series(t_D1, z_val)
            eM0, eM2 = eval_z_series(t_M0, z_val), eval_z_series(t_M2, z_val)
            eM1, eM3 = eval_z_series(t_M1, z_val), eval_z_series(t_M3, z_val)
            et3, et4, et2 = eD0 + eD2, eD0 - eD2, 2 * eD1
            assert et4 > 0 and et2 > 0 and eM2 > 0
            eMp = eM0 + eM2
            ev1Mp = eM1 + eM3
            assert ev1Mp < eMp, f"{label}: translate bound Theta_{{v1+M'}} < Theta_{{M'}} failed at z={z_val}!"
            vL = eD0 * eM0 + eD2 * eM2 + eD1 * ev1Mp
            vL_88 = (et3 * eMp + et4 * (eM0 - eM2) + et2 * ev1Mp) / 2
            assert vL == vL_88
            vMid = (et3 + et4 + et2) * eMp / 2
            vHi = et3 * eMp
            assert vL < vMid < vHi, f"{label}: inequality failed at z={z_val}!"
        return th_L, t_Mprime

    deg = 6
    M4 = 4 * deg
    E4_3 = series_pow_int(E4, 3, 10)

    # 1A: D_8^+ = E_8
    D8_rows = std_Dr_basis(8)
    check_basis_unimodular(D8_rows[:-1] + [[Fraction(1, 2)] * 8], expected_even=True)
    th_D8p = [a + b for a, b in zip(coset_theta_Dn(8, 0, deg), coset_theta_Dn(8, 1, deg))]
    assert [th_D8p[4 * k] for k in range(7)] == [1, 0, 240, 0, 2160, 0, 6720]
    print("  [PASS] Test 1A: D_8^+ = E_8 (Case 1, r=n=8, even L, M'={0}) unimodular & exact theta.")

    # 1B: D_12^+
    D12_rows = std_Dr_basis(12)
    check_basis_unimodular(D12_rows[:-1] + [[Fraction(1, 2)] * 12], expected_even=False)
    th_D12p = [a + b for a, b in zip(coset_theta_Dn(12, 0, deg), coset_theta_Dn(12, 1, deg))]
    assert [th_D12p[4 * k] for k in range(5)] == [1, 0, 264, 2048, 7944]
    print("  [PASS] Test 1B: D_12^+ (Case 1, r=n=12, odd L, M'={0}) unimodular & exact theta.")

    # 1C: D_5 in E_8 (Case 2, odd r=5, even L, M'=Z^3 WITH norm-1 vectors!)
    basis_1C = build_glued_lattice(5, std_Dr_basis(3), [Fraction(1, 2)] * 3, [Fraction(1), Fraction(0), Fraction(0)])
    assert len(basis_1C) == 8
    check_basis_unimodular(basis_1C, expected_even=True)
    t_D3_0, t_D3_2, t_D3_1 = coset_theta_Dn(3, 0, deg), coset_theta_Dn(3, 2, deg), coset_theta_Dn(3, 1, deg)
    th_1C, th_Mp_1C = check_case2_theta_and_bound("1C(D5 in E8)", 5, t_D3_0, t_D3_2, t_D3_1, t_D3_1, deg)
    assert [th_1C[4 * k] for k in range(7)] == [1, 0, 240, 0, 2160, 0, 6720]
    assert th_Mp_1C[4] == 6  # M' = Z^3 HAS 6 norm-1 vectors!
    print("  [PASS] Test 1C: D_5 in E_8 (Case 2, odd r=5, even L, M'=Z^3 with N_1(M')=6) exact glue, line-88 & bound.")

    # 1D & 1E: M = E_7 (+) E_7
    E7_rows, gE7 = std_E7_basis()
    M_E7E7 = [row + [Fraction(0)] * 8 for row in E7_rows] + [[Fraction(0)] * 8 + row for row in E7_rows]
    v1_E7, v2_E7 = gE7 + [Fraction(0)] * 8, gE7 + gE7
    Mp_E7E7 = extract_z_basis(M_E7E7 + [v2_E7])
    assert len(Mp_E7E7) == 14
    check_basis_unimodular(Mp_E7E7, expected_even=False)

    th_E7, th_E7g = exact_E7_coset_thetas(deg)
    t_M0_E7 = series_mul_int(th_E7, th_E7, M4)
    t_M2_E7 = series_mul_int(th_E7g, th_E7g, M4)
    t_M1_E7 = series_mul_int(th_E7g, th_E7, M4)
    t_M3_E7 = series_mul_int(th_E7, th_E7g, M4)

    # 1D: glue(D_6, E_7^2) — odd rank 20, even r=6
    basis_1D = build_glued_lattice(6, M_E7E7, v1_E7, v2_E7)
    assert len(basis_1D) == 20
    check_basis_unimodular(basis_1D, expected_even=False)
    th_1D, th_Mp_14 = check_case2_theta_and_bound("1D(D6 E7^2)", 6, t_M0_E7, t_M2_E7, t_M1_E7, t_M3_E7, deg)
    assert th_Mp_14[4] == 0  # M' is norm-1-free odd unimodular rank 14
    print("  [PASS] Test 1D: glue(D_6, E_7^2) (Case 2, even r=6, odd L rank 20, M' norm-1-free) exact glue, line-88 & bound.")

    # 1E: Niemeier D_10 E_7^2 — even rank 24, even r=10
    basis_1E = build_glued_lattice(10, M_E7E7, v1_E7, v2_E7)
    assert len(basis_1E) == 24
    check_basis_unimodular(basis_1E, expected_even=True)
    th_1E, _ = check_case2_theta_and_bound("1E(Niemeier D10 E7^2)", 10, t_M0_E7, t_M2_E7, t_M1_E7, t_M3_E7, deg)
    # Cross-check against M_12 modular form E4^3 + (N2 - 720)*Delta where N2 = 180 + 252 = 432!
    for k in range(deg // 2 + 1):
        assert th_1E[8 * k] == E4_3[k] + (432 - 720) * Delta[k]
    print("  [PASS] Test 1E: Niemeier D_10 E_7^2 (Case 2, even r=10, even L rank 24) exact glue, line-88, M_12 & bound.")

    # 1F & 1G: M = <A_15, 8g>, M' = <A_15, 4g> (odd unimodular rank 15, norm-1-free!)
    A15_rows = std_Ar_basis(15)
    g8 = [Fraction(1, 2)] * 8 + [Fraction(-1, 2)] * 8
    v1_A15 = [Fraction(1, 8)] * 14 + [Fraction(-7, 8)] * 2
    v2_A15 = [Fraction(1, 4)] * 12 + [Fraction(-3, 4)] * 4
    M_A15 = extract_z_basis(A15_rows + [g8])
    assert len(M_A15) == 15
    G_M15 = [[sum(M_A15[i][k] * M_A15[j][k] for k in range(16)) for j in range(15)] for i in range(15)]
    assert gram_det(G_M15) == 4
    Mp_A15 = extract_z_basis(M_A15 + [v2_A15])
    assert len(Mp_A15) == 15
    check_basis_unimodular(Mp_A15, expected_even=False)

    th_A15 = exact_A15_even_coset_thetas(deg)
    # M = A_15 U (A_15+8g), M+v2 = (A_15+4g) U (A_15+12g), M+v1 = (A_15+2g) U (A_15+10g), M+v3 = (A_15+6g) U (A_15+14g)
    t_M0_A15 = [th_A15[0][k] + th_A15[8][k] for k in range(M4 + 1)]
    t_M2_A15 = [2 * th_A15[4][k] for k in range(M4 + 1)]
    t_M1_A15 = [th_A15[2][k] + th_A15[6][k] for k in range(M4 + 1)]
    t_M3_A15 = [th_A15[6][k] + th_A15[2][k] for k in range(M4 + 1)]

    # 1F: glue(D_5, <A_15,8g>) — odd rank 20, odd r=5
    basis_1F = build_glued_lattice(5, M_A15, v1_A15, v2_A15)
    assert len(basis_1F) == 20
    check_basis_unimodular(basis_1F, expected_even=False)
    th_1F, th_Mp_15 = check_case2_theta_and_bound("1F(D5 <A15,8g>)", 5, t_M0_A15, t_M2_A15, t_M1_A15, t_M3_A15, deg)
    assert th_Mp_15[4] == 0
    print("  [PASS] Test 1F: glue(D_5, <A_15,8g>) (Case 2, odd r=5, odd L rank 20, M' norm-1-free) exact glue, line-88 & bound.")

    # 1G: Niemeier D_9 A_15 — even rank 24, odd r=9
    basis_1G = build_glued_lattice(9, M_A15, v1_A15, v2_A15)
    assert len(basis_1G) == 24
    check_basis_unimodular(basis_1G, expected_even=True)
    th_1G, _ = check_case2_theta_and_bound("1G(Niemeier D9 A15)", 9, t_M0_A15, t_M2_A15, t_M1_A15, t_M3_A15, deg)
    # Cross-check against M_12 modular form E4^3 + (N2 - 720)*Delta where N2 = 144 + 240 = 384!
    for k in range(deg // 2 + 1):
        assert th_1G[8 * k] == E4_3[k] + (384 - 720) * Delta[k]
    print("  [PASS] Test 1G: Niemeier D_9 A_15 (Case 2, odd r=9, even L rank 24) exact glue, line-88, M_12 & bound.")

    return th_D12p, th_Mp_15

def verify_shadow_formula_on_concrete_lattices(E4, t3, d8, T_x, C_x, th_D12p_z, th_Mp15_z):
    """Independently validate the Hecke + Elkies shadow parametrization (basis_L, basis_S, B_0=0 when 8|n)
    on concrete norm-1-free ODD unimodular lattices in ranks 36, 40, 48, 51!"""
    print("\n=== CROSS-CHECKING HECKE & SHADOW MATRICES ON CONCRETE ODD UNIMODULAR LATTICES (n=36,40,48,51) ===")
    deg = 6
    M4 = 4 * deg
    # Exact theta & shadow of D_12^+ (rank 12, odd):
    # S(D_12^+) = (D_12 + [2]) U (D_12 + [3])
    th_D12p_q = [th_D12p_z[4 * k] for k in range(deg + 1)]
    sh_D12p_z = [a + b for a, b in zip(coset_theta_Dn(12, 2, deg), coset_theta_Dn(12, 3, deg))]
    # Note: S(D_12^+) has exponents in 1 + 2Z >= 0, i.e., z^{4 + 8m}!
    # Exact theta & shadow of M'_15 = <A_15, 4g> (rank 15, odd):
    # (M'_15)_0 = A_15 U (A_15 + 8g) = M_A15, so S(M'_15) = M_A15^* \ M'_15 = (M+v1) U (M+v3) = (A15+2g)+(A15+6g)+(A15+10g)+(A15+14g)!
    th_A15 = exact_A15_even_coset_thetas(deg)
    th_Mp15_q = [th_Mp15_z[4 * k] for k in range(deg + 1)]
    sh_Mp15_z = [2 * (th_A15[2][k] + th_A15[6][k]) for k in range(M4 + 1)]
    # Exact theta of E_8 (even unimodular rank 8):
    th_E8_q = [E4[k // 2] if k % 2 == 0 else 0 for k in range(deg + 1)]
    th_E8_z = [E4[k // 8] if k % 8 == 0 else 0 for k in range(M4 + 1)]

    # Build 4 concrete norm-1-free odd unimodular lattices:
    # 1) n=36 (r8=4): D_12^+ (+) E_8^3  -> S = S(D_12^+) (+) E_8^3
    # 2) n=40 (r8=0): D_12^+ (+) D_12^+ (+) E_8^2 -> S = S(D_12^+)^2 (+) E_8^2 (checks B_0 = 0!)
    # 3) n=48 (r8=0): (D_12^+)^4 -> S = S(D_12^+)^4 (checks B_0 = 0!)
    # 4) n=51 (r8=3): M'_15 (+) D_12^+ (+) E_8^3 -> S = S(M'_15) (+) S(D_12^+) (+) E_8^3
    cases = [
        (36, "D_12^+ (+) E_8^3",
         series_mul_int(th_D12p_q, series_pow_int(th_E8_q, 3, deg), deg),
         series_mul_int(sh_D12p_z, series_pow_int(th_E8_z, 3, M4), M4)),
        (40, "(D_12^+)^2 (+) E_8^2",
         series_mul_int(series_pow_int(th_D12p_q, 2, deg), series_pow_int(th_E8_q, 2, deg), deg),
         series_mul_int(series_pow_int(sh_D12p_z, 2, M4), series_pow_int(th_E8_z, 2, M4), M4)),
        (48, "(D_12^+)^4",
         series_pow_int(th_D12p_q, 4, deg),
         series_pow_int(sh_D12p_z, 4, M4)),
        (51, "M'_15 (+) D_12^+ (+) E_8^3",
         series_mul_int(series_mul_int(th_Mp15_q, th_D12p_q, deg), series_pow_int(th_E8_q, 3, deg), deg),
         series_mul_int(series_mul_int(sh_Mp15_z, sh_D12p_z, M4), series_pow_int(th_E8_z, 3, M4), M4)),
    ]

    M_q = len(t3) - 1
    M_x = len(T_x) - 1
    for n, name, th_q, sh_z in cases:
        K, r8 = n // 8, n % 8
        assert th_q[0] == 1 and th_q[1] == 0  # norm-1-free
        basis_L = [series_mul_int(series_pow_int(d8, j, M_q), series_pow_int(t3, n - 8 * j, M_q), M_q)
                   for j in range(K + 1)]
        # Solve lower-triangular system for a_0..a_K from th_q[0..K]
        a = [Fraction(0)] * (K + 1)
        for j in range(K + 1):
            assert basis_L[j][j] == 1
            rem = Fraction(th_q[j]) - sum(a[i] * basis_L[i][j] for i in range(j))
            a[j] = rem
        assert a[0] == 1 and a[1] == -2 * n
        # Check remaining q-coeffs up to deg
        for k in range(deg + 1):
            assert sum(a[j] * basis_L[j][k] for j in range(K + 1)) == th_q[k]
        # Compute shadow via basis_S and compare TERM-BY-TERM with sh_z!
        basis_S = []
        for j in range(K + 1):
            shift = K - j
            p = series_mul_int(series_pow_int(T_x, n - 8 * j, M_x), series_pow_int(C_x, 8 * j, M_x), M_x)
            exp2 = n - 12 * j
            coeff = Fraction((-1)**j) * (Fraction(2)**exp2 if exp2 >= 0 else Fraction(1, 2**(-exp2)))
            row = [Fraction(0)] * (M_x + 1)
            for m in range(M_x + 1 - shift):
                row[m + shift] = coeff * p[m]
            basis_S.append(row)
        # Compare B_m against sh_z[r8 + 8*m] for all r8 + 8*m <= M4!
        checked_m = []
        for m in range(M_x + 1):
            z_idx = r8 + 8 * m
            if z_idx <= M4:
                Bm_formula = sum(a[j] * basis_S[j][m] for j in range(K + 1))
                assert Bm_formula == sh_z[z_idx], f"n={n} m={m}: shadow formula {Bm_formula} != actual {sh_z[z_idx]}!"
                checked_m.append((m, int(Bm_formula)))
        if r8 == 0:
            assert checked_m[0] == (0, 0), f"n={n}: expected B_0 = 0!"
        print(f"  [PASS] n={n:2d} ({name}): exact Hecke a_j & shadow B_m match concrete lattice ({checked_m})!")

# ==============================================================================
# 5. INDEPENDENT EXACT VERIFICATION OF THEOREM 2 (EVEN RANK 48)
# ==============================================================================

def verify_theorem2_even48(E4, Delta):
    print("\n=== INDEPENDENT VERIFICATION: THEOREM 2 (EVEN UNIMODULAR RANK 48) ===")
    D2 = series_mul_int(Delta, Delta, 10)
    E4_6 = series_pow_int(E4, 6, 10)
    E4_3D = series_mul_int(series_pow_int(E4, 3, 10), Delta, 10)

    assert E4_6[:4] == [1, 1440, 876960, 292072320]
    assert E4_3D[:4] == [0, 1, 696, 162252]
    assert D2[:4] == [0, 0, 1, -48]

    c1_0, c1_N2 = Fraction(-E4_6[1]), Fraction(1)
    c2_0 = Fraction(-(E4_6[3] + E4_3D[3] * c1_0), D2[3])
    c2_N2 = Fraction(-E4_3D[3] * c1_N2, D2[3])
    c2_N6 = Fraction(1, D2[3])
    assert c2_0 == 1217280 and c2_N2 == Fraction(13521, 4) and c2_N6 == Fraction(-1, 48)

    assert -E4_6[2] + E4_3D[2] * E4_6[1] == 125280
    assert E4_6[3] - E4_3D[3] * 1440 - 48 * 125280 == 52416000
    assert E4_3D[3] + 48 * 696 == 195660

    e_p = [Fraction(1), Fraction(-16)]
    u2_p = [Fraction(0), Fraction(0), Fraction(1)]
    u4_p = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    e6 = poly_pow(e_p, 6)
    e3u2 = poly_mul(poly_pow(e_p, 3), u2_p)

    F0_gap = poly_sub([Fraction(1)], poly_add(e6, poly_add(poly_scale(e3u2, c1_0), poly_scale(u4_p, c2_0))))
    A48 = poly_add(poly_scale(e3u2, c1_N2), poly_scale(u4_p, c2_N2))
    B48 = poly_scale(u4_p, -c2_N6)

    assert F0_gap == [Fraction(0), Fraction(96), Fraction(-2400), Fraction(12800),
                      Fraction(-1094400), Fraction(393216), Fraction(-16777216)]
    assert A48 == [Fraction(0), Fraction(0), Fraction(1), Fraction(-48), Fraction(16593, 4), Fraction(-4096)]
    assert B48 == [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 48)]

    red_F0, p_F0 = strip_u_factors(F0_gap)
    assert p_F0 == 1
    assert_pos_closed(red_F0, 0, Fraction(1, 64), "Thm2 1-F0")
    assert abs(float(poly_eval(red_F0, Fraction(1, 64))) - 57.4580) < 1e-3

    red_A, p_A = strip_u_factors(A48)
    assert p_A == 2
    assert_pos_closed(red_A, 0, Fraction(1, 64), "Thm2 A48")

    caseA_num = poly_sub(F0_gap, poly_scale(A48, 48 * 61))
    caseA, pwA = strip_u_factors(caseA_num)
    assert pwA == 1
    assert caseA == [Fraction(96), Fraction(-5328), Fraction(153344),
                     Fraction(-13240476), Fraction(12386304), Fraction(-16777216)]
    assert poly_eval(caseA, 0) == 96
    assert poly_eval(caseA, Fraction(1, 64)) == Fraction(26329, 65536)
    assert_pos_closed(caseA, 0, Fraction(1, 64), "Thm2 Case A")

    min_val_B, min_r_B = None, None
    for r in range(32, 49):
        N2_r = 2 * r * (r - 1)
        N6_lb = 64 * comb(r, 6)
        term = poly_sub(poly_scale(A48, N2_r), poly_scale(B48, N6_lb))
        P_r_num = poly_sub(F0_gap, poly_scale(term, Fraction(48, r)))
        P_r, pw = strip_u_factors(P_r_num)
        assert pw == 1
        assert_pos_closed(P_r, 0, Fraction(1, 64), f"Thm2 Case B D_{r}")
        v_end = poly_eval(P_r, Fraction(1, 64))
        if min_val_B is None or v_end < min_val_B:
            min_val_B, min_r_B = v_end, r
    assert min_r_B == 35 and abs(float(min_val_B) - 5.1766) < 1e-3
    print(f"  [PASS] Theorem 2 verified! Case A(1/64)={poly_eval(caseA, Fraction(1,64))} ({float(poly_eval(caseA, Fraction(1,64))):.4f}), Case B min at D_{min_r_B} = {float(min_val_B):.4f}")

# ==============================================================================
# 6. INDEPENDENT EXACT VERIFICATION OF THEOREM 3 (ALL 19 ODD RANKS 33..51)
# ==============================================================================

def verify_theorem3_odd33_51(t3, d8, T_x, C_x):
    print("\n=== INDEPENDENT VERIFICATION: THEOREM 3 (ODD RANKS 33..51) + DOC TABLE AUDIT ===")
    base_dir = Path(__file__).resolve().parent.parent
    with open(base_dir / "odd_33_51_certificates.json") as f:
        certs = json.load(f)
    with open(base_dir / "UNIMODULAR_PROOF.md") as f:
        doc_lines = f.readlines()

    # Parse markdown table in UNIMODULAR_PROOF.md
    doc_rows = {}
    for line in doc_lines:
        m = re.match(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|\s*\$([0-9.]+)\$\s*\|$", line.strip())
        if m:
            n_val = int(m.group(1))
            doc_rows[n_val] = {
                "K": int(m.group(2)), "r8": int(m.group(3)),
                "bL_str": m.group(4).strip(), "bR_str": m.group(5).strip(),
                "piv_str": m.group(6).strip(), "br_str": m.group(7).strip(),
                "q0R": float(m.group(8)),
            }
    assert set(doc_rows.keys()) == set(range(33, 52)), f"Doc table missing ranks: {set(range(33,52)) - set(doc_rows.keys())}"

    def norm_basis_str(s):
        # Convert e.g. "$B_0{=}0, N_{2,\mathrm{gap}}, B_2, B_1$" -> list of JSON names
        s = s.replace("$", "").replace("{=}0", "").replace(r"N_{2,\mathrm{gap}}", "N2_gap")
        return [tok.strip() for tok in s.split(",")]

    M_q = len(t3) - 1
    M_x = len(T_x) - 1

    for n in range(33, 52):
        entry = certs[str(n)]
        assert entry["n"] == n
        pieces = entry["pieces"]
        brackets = entry["brackets"]
        assert len(pieces) == 2 and len(brackets) == 1
        bL, bR = pieces[0], pieces[1]
        a_br, b_br = Fraction(brackets[0][0]), Fraction(brackets[0][1])
        assert Fraction(0) < a_br <= b_br < Fraction(1, 64)

        K, r8 = n // 8, n % 8
        d = K - 1

        # Cross-check doc table metadata against JSON!
        dr = doc_rows[n]
        assert dr["K"] == K and dr["r8"] == r8
        assert norm_basis_str(dr["bL_str"]) == bL, f"n={n}: doc bL mismatch"
        assert norm_basis_str(dr["bR_str"]) == bR, f"n={n}: doc bR mismatch"
        br_nums = re.findall(r"\d+/\d+", dr["br_str"])
        if a_br == b_br:
            assert len(br_nums) == 1 and Fraction(br_nums[0]) == a_br
        else:
            assert len(br_nums) == 2 and Fraction(br_nums[0]) == a_br and Fraction(br_nums[1]) == b_br

        basis_L = [series_mul_int(series_pow_int(d8, j, M_q), series_pow_int(t3, n - 8 * j, M_q), M_q)
                   for j in range(K + 1)]
        basis_S = []
        for j in range(K + 1):
            shift = K - j
            p = series_mul_int(series_pow_int(T_x, n - 8 * j, M_x), series_pow_int(C_x, 8 * j, M_x), M_x)
            exp2 = n - 12 * j
            coeff = Fraction((-1)**j) * (Fraction(2)**exp2 if exp2 >= 0 else Fraction(1, 2**(-exp2)))
            row = [Fraction(0)] * (M_x + 1)
            for m in range(M_x + 1 - shift):
                row[m + shift] = coeff * p[m]
            basis_S.append(row)

        assert basis_L[0][0] == 1 and all(basis_L[j][0] == 0 for j in range(1, K + 1))
        assert basis_L[0][1] - 2 * n * basis_L[1][1] == 0
        assert all(basis_L[j][1] == 0 for j in range(2, K + 1))
        assert basis_L[2][2] == 1 and all(basis_L[j][2] == 0 for j in range(3, K + 1))

        N2_max = n * (n + 1)
        slacks = {}
        slacks["N2_gap"] = (Fraction(N2_max - (basis_L[0][2] - 2 * n * basis_L[1][2])),
                            [Fraction(-basis_L[j][2]) for j in range(2, K + 1)])
        for k in range(3, 8):
            slacks[f"N_{k}"] = (Fraction(basis_L[0][k] - 2 * n * basis_L[1][k]),
                                [Fraction(basis_L[j][k]) for j in range(2, K + 1)])
        for m in range(0, 4):
            slacks[f"B_{m}"] = (basis_S[0][m] - 2 * n * basis_S[1][m],
                                [basis_S[j][m] for j in range(2, K + 1)])

        def solve_piece(bnames):
            assert len(bnames) == d and len(set(bnames)) == d
            if r8 == 0:
                assert "B_0" in bnames
            MT = [[slacks[bnames[i]][1][j] for i in range(d)] for j in range(d)]
            rhs = [[Fraction(0)] * (j + 1) + [Fraction(-1)] for j in range(d)]
            Q_list = solve_linear_system_poly_rhs(MT, rhs)
            Q0 = [Fraction(2 * n)]
            for i in range(d):
                Q0 = poly_sub(Q0, poly_scale(Q_list[i], slacks[bnames[i]][0]))
            chk0 = Q0
            for i in range(d):
                chk0 = poly_add(chk0, poly_scale(Q_list[i], slacks[bnames[i]][0]))
            assert chk0 == [Fraction(2 * n)]
            for j in range(d):
                chkj = []
                for i in range(d):
                    chkj = poly_add(chkj, poly_scale(Q_list[i], slacks[bnames[i]][1][j]))
                assert chkj == [Fraction(0)] * (j + 1) + [Fraction(-1)]
            return Q0, Q_list

        QL0, QL = solve_piece(bL)
        QR0, QR = solve_piece(bR)

        outL = [x for x in bL if x not in bR]
        inR = [x for x in bR if x not in bL]
        assert len(outL) == 1 and len(inR) == 1
        nm_out, nm_in = outL[0], inR[0]
        if r8 == 0:
            assert nm_out != "B_0" and nm_in != "B_0"
        piv_clean = dr["piv_str"].replace("$", "").strip()
        assert piv_clean == f"{nm_out} \\leftrightarrow {nm_in}", f"n={n}: doc pivot mismatch {piv_clean}"

        p_out = QL[bL.index(nm_out)]
        p_in = QR[bR.index(nm_in)]
        assert p_out and p_in and poly_deg(p_out) == poly_deg(p_in)
        ratio = p_out[-1] / p_in[-1]
        assert ratio < 0 and p_out == poly_scale(p_in, ratio)

        # Pure-rational Sturm verification on left piece
        assert_pos_closed(QL0, 0, b_br, f"n={n} QL0")
        for nm, Qi in zip(bL, QL):
            if nm == "B_0" and r8 == 0:
                continue
            rp, pw = strip_u_factors(Qi)
            if nm == nm_out:
                if a_br == b_br:
                    assert poly_eval(rp, a_br) == 0
                    quot, rem = poly_divmod(rp, [a_br, Fraction(-1)])
                    assert not rem
                    assert_pos_closed(quot, 0, a_br, f"n={n} L-pivot({nm})")
                else:
                    assert_pos_closed(rp, 0, a_br, f"n={n} L-pivot({nm})")
                    # Bonus sanity check: exact simple root lies inside (a_br, b_br)
                    assert sturm_count_open_roots(rp, a_br, b_br) == 1
            else:
                assert_pos_closed(rp, 0, b_br, f"n={n} L-{nm}")

        # Pure-rational Sturm verification on right piece
        assert_pos_closed(QR0, a_br, Fraction(1, 64), f"n={n} QR0")
        for nm, Qi in zip(bR, QR):
            if nm == "B_0" and r8 == 0:
                continue
            rp, pw = strip_u_factors(Qi)
            if nm == nm_in:
                if a_br == b_br:
                    assert poly_eval(rp, a_br) == 0
                    quot, rem = poly_divmod(rp, [-a_br, Fraction(1)])
                    assert not rem
                    assert_pos_closed(quot, a_br, Fraction(1, 64), f"n={n} R-pivot({nm})")
                else:
                    assert_pos_closed(rp, b_br, Fraction(1, 64), f"n={n} R-pivot({nm})")
            else:
                assert_pos_closed(rp, a_br, Fraction(1, 64), f"n={n} R-{nm}")

        q0_val = float(poly_eval(QR0, Fraction(1, 64)))
        assert abs(q0_val - dr["q0R"]) < 1e-4, f"n={n}: doc Q0^R mismatch"
        print(f"  [PASS] n={n:2d} (K={K}, r8={r8}): {nm_out} <-> {nm_in}, [{a_br}, {b_br}], Q0^R(1/64)={q0_val:.4f}")

    print("  [PASS] ALL 19 ODD RANKS 33..51 + EVERY CELL of UNIMODULAR_PROOF.md table verified!")

# ==============================================================================
# 7. INDEPENDENT EXACT VERIFICATION OF THEOREM 4 (EVEN RANK 56)
# ==============================================================================

def verify_theorem4_even56(E4, Delta):
    print("\n=== INDEPENDENT VERIFICATION: THEOREM 4 (EVEN UNIMODULAR RANK 56) ===")
    D2 = series_mul_int(Delta, Delta, 10)
    E4_7 = series_pow_int(E4, 7, 10)
    E4_4D = series_mul_int(series_pow_int(E4, 4, 10), Delta, 10)
    E4_D2 = series_mul_int(E4, D2, 10)

    assert E4_7[:5] == [1, 1680, 1224720, 505659840, 129351117840]
    assert E4_4D[:5] == [0, 1, 936, 331452, 53282368]
    assert E4_D2[:5] == [0, 0, 1, 192, -8280]

    c1_0, c1_N2 = Fraction(-E4_7[1]), Fraction(1)
    c2_0 = Fraction(-(E4_7[4] + E4_4D[4] * c1_0), E4_D2[4])
    c2_N2 = Fraction(-E4_4D[4] * c1_N2, E4_D2[4])
    c2_N8 = Fraction(1, E4_D2[4])
    assert c2_0 == Fraction(110657610, 23)
    assert c2_N2 == Fraction(6660296, 1035)
    assert c2_N8 == Fraction(-1, 8280)

    assert -E4_7[2] + E4_4D[2] * E4_7[1] == 347760
    assert E4_7[4] - E4_4D[4] * 1680 - 8280 * 347760 == 36957286800
    assert E4_4D[4] + 8280 * 936 == 61032448

    e_p = [Fraction(1), Fraction(-16)]
    u2_p = [Fraction(0), Fraction(0), Fraction(1)]
    u4_p = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    e7 = poly_pow(e_p, 7)
    e4u2 = poly_mul(poly_pow(e_p, 4), u2_p)
    eu4 = poly_mul(e_p, u4_p)

    F0_gap = poly_sub([Fraction(1)], poly_add(e7, poly_add(poly_scale(e4u2, c1_0), poly_scale(eu4, c2_0))))
    A56 = poly_add(poly_scale(e4u2, c1_N2), poly_scale(eu4, c2_N2))
    B56 = poly_scale(eu4, -c2_N8)
    assert B56 == poly_scale(eu4, Fraction(1, 8280))

    red_F0, p_F0 = strip_u_factors(F0_gap)
    assert p_F0 == 1
    assert_pos_closed(red_F0, 0, Fraction(1, 64), "Thm4 1-F0")
    red_A, p_A = strip_u_factors(A56)
    assert p_A == 2
    assert_pos_closed(red_A, 0, Fraction(1, 64), "Thm4 A56")

    case1, pw1 = strip_u_factors(poly_sub(F0_gap, poly_scale(A56, 56 * 38)))
    assert pw1 == 1
    assert poly_eval(case1, 0) == 112
    assert poly_eval(case1, Fraction(1, 64)) == Fraction(54061631, 180879360)
    assert_pos_closed(case1, 0, Fraction(1, 64), "Thm4 Case 1")

    min_val_c2, min_r_c2 = None, None
    for r in range(38, 57):
        rem = 56 - r
        if rem == 0:
            N2_rem = 0
        else:
            rho = max(rem + 1, 18 if rem >= 7 else 0, 12 if rem >= 6 else 0, 6 if rem >= 4 else 0)
            N2_rem = rem * rho
        N2_ub = r * (r + 1) + N2_rem
        N8_lb = comb(r + 1, 4) * comb(r - 3, 4)
        expr_num = poly_add(poly_sub(F0_gap, poly_scale(A56, N2_ub)), poly_scale(B56, N8_lb))
        expr, pw = strip_u_factors(expr_num)
        assert pw == 1
        assert_pos_closed(expr, 0, Fraction(1, 64), f"Thm4 Case 2 A_{r}")
        v_end = poly_eval(expr, Fraction(1, 64))
        if min_val_c2 is None or v_end < min_val_c2:
            min_val_c2, min_r_c2 = v_end, r
    assert abs(float(min_val_c2) - 2.6123) < 1e-3
    print(f"  [PASS] Theorem 4 verified! Case 1(1/64)={poly_eval(case1, Fraction(1,64))} ({float(poly_eval(case1, Fraction(1,64))):.4f}), Case 2 min at A_{min_r_c2} = {float(min_val_c2):.4f}")

# ==============================================================================
# 8. ADVERSARIAL MUTATION TESTS
# ==============================================================================

def run_mutation_tests(E4, Delta):
    print("\n=== RUNNING ADVERSARIAL MUTATION TESTS ===")
    e_p = [Fraction(1), Fraction(-16)]
    u2_p = [Fraction(0), Fraction(0), Fraction(1)]
    u4_p = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    # Mutation 1: Thm 2 Case A pushed from 61 -> 62 MUST FAIL
    F0_gap = poly_sub([Fraction(1)], poly_add(poly_pow(e_p, 6), poly_add(poly_scale(poly_mul(poly_pow(e_p, 3), u2_p), -1440), poly_scale(u4_p, 1217280))))
    A48 = poly_add(poly_mul(poly_pow(e_p, 3), u2_p), poly_scale(u4_p, Fraction(13521, 4)))
    mut1, _ = strip_u_factors(poly_sub(F0_gap, poly_scale(A48, 48 * 62)))
    try:
        assert_pos_closed(mut1, 0, Fraction(1, 64), "Mutation1")
        raise RuntimeError("Mutation 1 should have failed!")
    except AssertionError:
        pass

    # Mutation 2: Interior dip < 0 with > 0 endpoints MUST FAIL
    mut2 = poly_sub(poly_pow([Fraction(-1, 128), Fraction(1)], 2), [Fraction(1, 10**8)])
    assert poly_eval(mut2, 0) > 0 and poly_eval(mut2, Fraction(1, 64)) > 0
    try:
        assert_pos_closed(mut2, 0, Fraction(1, 64), "Mutation2")
        raise RuntimeError("Mutation 2 should have failed!")
    except AssertionError:
        pass

    # Mutation 3: Thm 4 Case 1 pushed from 38 -> 39 MUST FAIL
    eu4 = poly_mul(e_p, u4_p)
    e4u2 = poly_mul(poly_pow(e_p, 4), u2_p)
    F0_56 = poly_sub([Fraction(1)], poly_add(poly_pow(e_p, 7), poly_add(poly_scale(e4u2, -1680), poly_scale(eu4, Fraction(110657610, 23)))))
    A56 = poly_add(e4u2, poly_scale(eu4, Fraction(6660296, 1035)))
    mut3, _ = strip_u_factors(poly_sub(F0_56, poly_scale(A56, 56 * 39)))
    try:
        assert_pos_closed(mut3, 0, Fraction(1, 64), "Mutation3")
        raise RuntimeError("Mutation 3 should have failed!")
    except AssertionError:
        pass
    print("  [PASS] All 3 adversarial mutation tests properly rejected!")

if __name__ == "__main__":
    t0 = time.time()
    self_test_sturm()
    E4, Delta, t3, d8, T_x, C_x = derive_modular_and_theta_series(10, 12, 8)
    th_D12p_z, th_Mp15_z = verify_theorem1_explicit_lattices(E4, Delta)
    verify_shadow_formula_on_concrete_lattices(E4, t3, d8, T_x, C_x, th_D12p_z, th_Mp15_z)
    verify_theorem2_even48(E4, Delta)
    verify_theorem3_odd33_51(t3, d8, T_x, C_x)
    verify_theorem4_even56(E4, Delta)
    run_mutation_tests(E4, Delta)
    dt = time.time() - t0
    print(f"\n========================================================================")
    print(f"INDEPENDENT PURE-PYTHON REFEREE VERIFICATION: ALL CHECKS PASSED in {dt:.2f}s")
    print(f"========================================================================")
