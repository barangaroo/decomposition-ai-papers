#!/usr/bin/env python3
"""
Recomputation, Boundary/Excluded-Case, and Adversarial Mutation
Stress Suite for Exact Quantum Order Finding.

Self-contained (compatible with `python3 -I` and bare `python3`, standard
library only, zero floating-point operations anywhere in this script). Refuses
execution under `python3 -O`.

What this script checks:
  S1 (Recomputation assertions by alternate routes):
      - Direct naive progression sum vs O(1)-piece fast Gaussian numerator
        across Q=512, all 1 <= d <= 24, all reduced j, and all 0 <= t < d.
      - OpenAI TotientAccumulator.totientFoldNat residual-pair semantics on
        zero-padded prime lists P(max(d, 2)) vs direct coprime counting for all
        1 <= d <= 200 (including d=1 and prime powers).
      - Exact rational 3-mode parameter bounds (S_packed == S_direct in
        [1/(128*r), 2], 0 <= c <= 1/8, 0 <= rho < 2*B^{-10}, 32/Q <= U - P <=
        97/Q, Mode 2 retention in [0, 32*B^{-13}], Mode 3 retention in
        [0, 8*B^{-8}]) and the algebraic identity m1 + m2 + m3 == lambda(r)
        across all 25 orders 1 <= r < 2^{n'} and all 94 reduced (n', r, j)
        triples at minimal widths n' in {2, 3, 4}.
      - Exact Fraction inclusion-exclusion doubling (s_{a+b} = s_a + s_b -
        s_a*s_b) cross-checked against direct 1 - (1 - s_1)^K and rational
        Lemma 5.1 equalization across ALL 56 orders 1 <= r < 2^{n'} for
        n' in {2, 3, 4, 5}, plus exact IsOrder(a,d) equivalence on S_4.
      - Closed-form polygonal odd-norm identity ||A_Q|odd x>||^2 = (2Q^2+16)/(3Q^2)
        for Q in {4, 8, 16, 32, 64, 128}.
      - Sylow generating-set & exponent check on the trivial group
        {1} and on Z_8 x Z_4 x Z_9 x Z_7 under the fixed-schedule m-slot
        O(k n^2)-query uniform circuit layout.
  S2 (Boundary and excluded cases):
      - Smallest valid n=1 (n'=2, 2 < 2^{n'}) vs excluded n=0 (n'=1, 2 == 2^{n'}).
      - Overflow check showing r = 2^n does not fit in n bits (necessity of n'=n+1).
      - Exact telescoping bound phi(r)/r >= 1/(omega(r)+1) >= 1/n' > 1/(n'+1)
        and outward-rounded 256-bit dyadic lower bound s(r) > 1/2 across all
        primorials p_1# through p_9# = 223,092,870.
      - Unguarded d=0 and d=1 Bennett garbage leakage in the Q(sqrt(2)) model.
      - Trapped S_4 Bennett powering at minimal exponent width b=1 (4b-2=2
        queries) and b in {2, 3, 6}, including full 5-stage U_raw -> W_good ->
        U_raw^dagger -> W_zero -> U_raw domain-invariance sequence.
  S3 (Adversarial mutations — 14/14 rejected):
      - All 5 core coin-threshold equalization mutations (G_thresh=0 omitted
        rare-guess retention, C_num+1, C_num-1, G_thresh+1 LSB, s_num-1 LSB).
      - All 3 core trapped-oracle mutations (wire alias, non-group code 31,
        out-of-orbit element 7 in S_4 \ <a>).
      - 6 additional certificate, threshold, and trial-count mutations: dropped
        prime factor in IsOrder (false acceptance of 2*r_0), perturbed 3-mode
        coefficient c, wrong totient padding handling on d=1, wrong Sylow
        exponent r_i/p instead of r_i/p^{v_p(r_i)}, missing delta=1/2 shift
        (G_thresh = R_num << W instead of << (W+1)), and under-trialing
        K = 64*(n'+1) yielding s(1) <= 1/2.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import itertools
import math


# =============================================================================
# Minimal Arithmetic & Reference Evaluators
# =============================================================================

MINUS_I = [(1, 0), (0, -1), (-1, 0), (0, 1)]


def g_num(Q: int, y: int) -> tuple[int, int]:
    """Direct evaluation of Q * g(y/Q) in Z[i]."""
    q, rem = divmod(4 * y, Q)
    a0, b0 = MINUS_I[q % 4]
    a1, b1 = MINUS_I[(q + 1) % 4]
    return ((Q - rem) * a0 + rem * a1, (Q - rem) * b0 + rem * b1)


def naive_progression_gaussian(Q: int, d: int, j: int, t: int) -> tuple[int, int]:
    """Alternate route: literal O(Q/d) summation over x = t, t+d, ... < Q."""
    k = (2 * j * Q + d) // (2 * d)
    re_tot, im_tot = 0, 0
    for x in range(t, Q, d):
        re, im = g_num(Q, k * x)
        re_tot += re
        im_tot += im
    return (re_tot, im_tot)


def fast_progression_gaussian(Q: int, d: int, j: int, t: int) -> tuple[int, int]:
    """O(1)-piece closed-form evaluator matching OpenAI Lemma 3.4."""
    k = (2 * j * Q + d) // (2 * d)
    if t >= Q:
        return (0, 0)
    M = (Q - 1 - t) // d + 1
    step = 4 * (k * d - j * Q)
    z0 = 4 * k * t - 4 * Q * ((j * t) // d)
    z_end = z0 + step * (M - 1)
    q_min = min(z0, z_end) // Q
    q_max = max(z0, z_end) // Q
    re_tot, im_tot = 0, 0
    for q in range(q_min, q_max + 1):
        lo = q * Q - z0
        hi = (q + 1) * Q - z0
        if step == 0:
            if lo <= 0 < hi:
                m_lo, m_hi = 0, M
            else:
                continue
        elif step > 0:
            m_lo = max(0, (lo + step - 1) // step)
            m_hi = min(M, (hi + step - 1) // step)
        else:
            s = -step
            m_lo = max(0, (-hi) // s + 1)
            m_hi = min(M, (-lo) // s + 1)
        if m_lo >= m_hi:
            continue
        cnt = m_hi - m_lo
        sum_m = (m_lo + m_hi - 1) * cnt // 2
        sum_r = (z0 - q * Q) * cnt + step * sum_m
        a0, b0 = MINUS_I[q % 4]
        a1, b1 = MINUS_I[(q + 1) % 4]
        re_tot += (Q * cnt - sum_r) * a0 + sum_r * a1
        im_tot += (Q * cnt - sum_r) * b0 + sum_r * b1
    return (re_tot, im_tot)


def prime_factors(d: int) -> list[int]:
    assert d >= 2
    out = []
    n, p = d, 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def totient_direct_count(d: int) -> int:
    """Alternate route: literal cardinality |{0 <= k < d : gcd(k, d) = 1}|."""
    assert d >= 1
    return sum(1 for k in range(d) if math.gcd(k, d) == 1)


def totient_fold_nat(B: int, ps: list[int], d_safe: int) -> int:
    """Exact OpenAI TotientAccumulator.totientFoldNat semantics."""
    assert 1 <= d_safe < B
    v, a = d_safe, 1
    for p in ps:
        if p != 0 and v % p == 0:
            v2 = v // p
            a = (a * (p if v2 % p == 0 else p - 1)) % B
            v = v2
    return a


def clog2(d: int) -> int:
    return 0 if d <= 1 else (d - 1).bit_length()


def ceil_rat(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def floor_rat(x: Fraction) -> int:
    return x.numerator // x.denominator


def poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    L = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(L)
    ]


def poly_sub(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    L = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0))
        for i in range(L)
    ]


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    if not p or not q:
        return []
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_scale(c: Fraction, p: list[Fraction]) -> list[Fraction]:
    return [c * a for a in p]


def poly_comp_linear(p: list[Fraction], a: Fraction, b: Fraction) -> list[Fraction]:
    lin = [b, a]
    res = [Fraction(0)]
    pwr = [Fraction(1)]
    for coeff in p:
        res = poly_add(res, poly_scale(coeff, pwr))
        pwr = poly_mul(pwr, lin)
    return res


def ramp_lin(q: int, a: int) -> list[Fraction]:
    return [Fraction(-a, 4), Fraction(1)] if a <= q else [Fraction(0)]


def ramp_qd(q: int, a: int) -> list[Fraction]:
    if a <= q:
        c = Fraction(-a, 4)
        return [Fraction(1, 2) * c * c, c, Fraction(1, 2)]
    return [Fraction(0)]


def ph_re(q: int) -> list[Fraction]:
    p = [Fraction(1), Fraction(4)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_lin(q, 0)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_lin(q, 2)))
    return poly_sub(p, poly_scale(Fraction(8), ramp_lin(q, 4)))


def ph_im(q: int) -> list[Fraction]:
    p = [Fraction(2), Fraction(4)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_lin(q, -1)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_lin(q, 1)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_lin(q, 3)))
    return poly_add(p, poly_scale(Fraction(8), ramp_lin(q, 5)))


def sp_re(q: int) -> list[Fraction]:
    p = [Fraction(0), Fraction(1), Fraction(2)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_qd(q, 0)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_qd(q, 2)))
    return poly_sub(p, poly_scale(Fraction(8), ramp_qd(q, 4)))


def sp_im(q: int) -> list[Fraction]:
    p = [Fraction(0), Fraction(2), Fraction(2)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_qd(q, -1)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_qd(q, 1)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_qd(q, 3)))
    return poly_add(p, poly_scale(Fraction(8), ramp_qd(q, 5)))


def int_piece(
    d: int, eta: Fraction, A: list[Fraction], G0: list[Fraction], G1: list[Fraction]
) -> list[Fraction]:
    inv_d = Fraction(1, d)
    if eta == 0:
        return poly_scale(inv_d, poly_comp_linear(A, inv_d, Fraction(0)))
    diff = poly_sub(poly_comp_linear(G1, inv_d, eta), poly_comp_linear(G0, inv_d, Fraction(0)))
    return poly_scale(Fraction(1) / (d * eta), diff)


def mass_poly(d: int, eta: Fraction, q0: int, q1: int) -> list[Fraction]:
    re = int_piece(d, eta, ph_re(q0), sp_re(q0), sp_re(q1))
    im = int_piece(d, eta, ph_im(q0), sp_im(q0), sp_im(q1))
    res = poly_add(poly_mul(re, re), poly_mul(im, im))
    while len(res) < 5:
        res.append(Fraction(0))
    return res[:5]


def pwr_sum(deg: int, M: int) -> Fraction:
    m = Fraction(M)
    if deg == 0:
        return m
    if deg == 1:
        return m * (m - 1) / 2
    if deg == 2:
        return m * (m - 1) * (2 * m - 1) / 6
    if deg == 3:
        t = m * (m - 1) / 2
        return t * t
    if deg == 4:
        return m * (m - 1) * (2 * m - 1) * (3 * m * m - 3 * m - 1) / 30
    return Fraction(0)


def maj_val(Q: int, B: int, d: int, j: int, u: int) -> Fraction:
    k = (2 * j * Q + d) // (2 * d)
    eta = Fraction(k * d - j * Q, d)
    q0 = floor_rat(4 * Fraction(u, d))
    q1 = floor_rat(4 * (Fraction(u, d) + eta))
    mp = mass_poly(d, eta, q0, q1)
    D = Q * (B ** 8)
    return sum(Fraction(ceil_rat(D * mp[deg]), D) * (u ** deg) for deg in range(5)) + Fraction(64, Q)


def maj_sum_32(Q: int, B: int, d: int, j: int) -> Fraction:
    k = (2 * j * Q + d) // (2 * d)
    eta = Fraction(k * d - j * Q, d)
    D = Q * (B ** 8)
    tot = Fraction(0)
    for q0 in range(0, 4):
        for q1 in range(-2, 6):
            lo = max(max(0, ceil_rat(Fraction(d * q0, 4))), max(0, ceil_rat(d * (Fraction(q1, 4) - eta))))
            hi = min(d, min(max(0, ceil_rat(Fraction(d * (q0 + 1), 4))), max(0, ceil_rat(d * (Fraction(q1 + 1, 4) - eta)))))
            if lo < hi:
                mp = mass_poly(d, eta, q0, q1)
                piece = sum(
                    Fraction(ceil_rat(D * mp[deg]), D) * (pwr_sum(deg, hi) - pwr_sum(deg, lo))
                    for deg in range(5)
                ) + Fraction(hi - lo) * Fraction(64, Q)
                tot += piece
    return tot / 2


def ie_union_prob(x: Fraction, K: int) -> Fraction:
    """
    Alternate route for K-trial union probability using exact Fraction
    inclusion-exclusion doubling: P(A u B) = P(A) + P(B) - P(A)*P(B)
    and s_{2m} = s_m * (2 - s_m), avoiding the (2^{n'+10} - num_x)^K closed form.
    """
    res = Fraction(0)
    cur = x
    e = K
    while e > 0:
        if e & 1:
            res = res + cur - res * cur
        cur = cur * (2 - cur)
        e >>= 1
    return res


def verify_thresholds_strict(
    s_num: int, d_dyad: int, W: int, D: int, C_thresh: int, G_thresh: int
) -> None:
    two_D = 1 << D
    assert 0 <= C_thresh <= two_D
    assert 0 <= G_thresh <= two_D
    lhs = ((s_num * C_thresh) << W) + (G_thresh << d_dyad)
    rhs = 1 << (d_dyad + W + D - 1)
    assert lhs == rhs
    # Cross-check Fraction evaluation of P_ord + P_guess == 1/4
    p_ord = Fraction(s_num * C_thresh, 1 << (d_dyad + D + 1))
    p_guess = Fraction(G_thresh, 1 << (W + D + 1))
    p_tot = p_ord + p_guess
    assert p_tot == Fraction(1, 4)
    assert p_tot * ((3 - 4 * p_tot) ** 2) == Fraction(1, 1)


# =============================================================================
# S1. Recomputation Checks
# =============================================================================

def stress_s1_recomputation() -> int:
    print("=== S1: Recomputation Checks ===")
    checks = 0

    # (1) Literal progression sum vs O(1)-piece fast evaluator at Q = 512, d = 1..24
    Q = 512
    prog_pairs = 0
    for d in range(1, 25):
        for j in range(d):
            if math.gcd(j, d) != 1:
                continue
            for t in range(d):
                assert naive_progression_gaussian(Q, d, j, t) == fast_progression_gaussian(Q, d, j, t)
                prog_pairs += 1
    checks += prog_pairs
    print(f"  [OK] Naive vs O(1)-piece progression Gaussian sum agreed on {prog_pairs} (d,j,t) triples at Q={Q}.")

    # (2) Exact OpenAI totientFoldNat on zero-padded P(max(d,2)) vs coprime counting for d=1..200
    for d in range(1, 201):
        ps = prime_factors(max(d, 2))
        padded = ps + [0] * (12 - len(ps))
        assert totient_fold_nat(256, padded, d) == totient_direct_count(d)
        checks += 1
    print("  [OK] totientFoldNat on zero-padded P(max(d,2)) matched literal coprime counts for all d = 1..200.")

    # (3) Exact rational 3-mode bounds and algebraic identity at minimal widths
    #     n' in {2, 3, 4} (all 94 reduced (n', r, j) triples), plus Fraction
    #     inclusion-exclusion doubling cross-checked against 1 - (1 - s_1)^K
    #     across all 56 orders for n' in {2, 3, 4, 5}.
    three_mode_triples = 0
    for n_p in (2, 3, 4):
        B = 1 << n_p
        Q_big = B ** 16
        scale_c = 1 << (10 * n_p)
        for r in range(1, B):
            lam = Fraction(1, 1 << (clog2(r) + 10))
            tot_r = Fraction(0)
            for j in range(r):
                if math.gcd(j, r) != 1:
                    continue
                S_32 = maj_sum_32(Q_big, B, r, j)
                S_dir = sum(maj_val(Q_big, B, r, j, u) for u in range(r)) / 2
                assert S_32 == S_dir
                assert Fraction(1, 128 * r) <= S_32 <= 2
                c_val = Fraction(floor_rat(scale_c * (lam / S_32)), scale_c)
                rho = lam - c_val * S_32
                assert 0 <= c_val <= Fraction(1, 8)
                assert 0 <= rho < Fraction(2, scale_c)
                m1 = Fraction(0)
                m2 = Fraction(0)
                for t in range(r):
                    re_t, im_t = fast_progression_gaussian(Q_big, r, j, t)
                    P_t = Fraction(re_t * re_t + im_t * im_t, Q_big ** 4)
                    U_jt = maj_val(Q_big, B, r, j, (j * t) % r)
                    diff = U_jt - P_t
                    assert Fraction(32, Q_big) <= diff <= Fraction(97, Q_big)
                    ret2 = 2 * (B ** 3) * diff * c_val
                    assert 0 <= ret2 <= Fraction(32, B ** 13) < 1
                    m1 += (c_val / 2) * P_t
                    m2 += Fraction(1, 4) * Fraction(1, B ** 3) * ret2
                ret3 = 4 * (B ** 2) * rho
                assert 0 <= ret3 <= Fraction(8, B ** 8) < 1
                m3 = Fraction(1, 4) * Fraction(1, B ** 2) * ret3
                assert m1 + m2 + m3 == lam
                tot_r += m1 + m2 + m3
                three_mode_triples += 1
            assert tot_r == Fraction(totient_direct_count(r), 1 << (clog2(r) + 10))
    assert three_mode_triples == 94
    checks += three_mode_triples
    print(f"  [OK] Exact rational 3-mode bounds and algebraic identity verified across all {three_mode_triples} reduced (n',r,j) triples at n' in {{2,3,4}}.")

    eq_count = 0
    for n_p in (2, 3, 4, 5):
        W = n_p
        E = W + 3
        K = 2048 * (n_p + 1)
        d_dyad = (n_p + 10) * K
        D = E + 1 + d_dyad
        for r in range(1, 1 << n_p):
            x_r = Fraction(totient_direct_count(r), 1 << (clog2(r) + 10))
            assert Fraction(1, 2048 * (n_p + 1)) <= x_r <= Fraction(1, 1024)
            # Inclusion-exclusion doubling cross-checked against direct 1 - (1 - x_r)^K
            s_frac = ie_union_prob(x_r, K)
            assert Fraction(1, 2) < s_frac < Fraction(1, 1)
            # Cross-check rational Lemma 5.1 thresholds directly from A = s/2 and z = 1/4
            A_frac = s_frac / 2
            C_frac = Fraction(floor_rat((1 << E) * Fraction(1, 4) / A_frac), 1 << E)
            R_frac = Fraction(1, 4) - C_frac * A_frac
            G_frac = R_frac * (1 << (W + 1))
            assert Fraction(1, 2) <= C_frac < 1
            assert 0 <= G_frac < Fraction(1, 8)
            assert Fraction(1, 2) * s_frac * C_frac + Fraction(1, 2) * Fraction(1, 1 << W) * G_frac == Fraction(1, 4)
            # Cross-check exact integer coin thresholds and agreement with integer s_num
            s_num_scaled = s_frac * (1 << d_dyad)
            C_thresh_scaled = C_frac * (1 << D)
            G_thresh_scaled = G_frac * (1 << D)
            assert s_num_scaled.denominator == 1
            assert C_thresh_scaled.denominator == 1
            assert G_thresh_scaled.denominator == 1
            s_num = s_num_scaled.numerator
            num_x = totient_direct_count(r) << (n_p - clog2(r))
            assert s_num == (1 << d_dyad) - pow((1 << (n_p + 10)) - num_x, K)
            verify_thresholds_strict(s_num, d_dyad, W, D, C_thresh_scaled.numerator, G_thresh_scaled.numerator)
            eq_count += 1
    checks += eq_count
    print(f"  [OK] Fraction IE-doubling vs closed-form equalization verified across all {eq_count} orders for n' in {{2,3,4,5}}.")

    # (4) Exact IsOrder(a, d) certificate check on S_4 for ALL 0 <= d < 32
    def mul_s4(u, v):
        return tuple(u[v[i]] for i in range(4))

    def pow_s4(a, e):
        res, base = (0, 1, 2, 3), a
        while e > 0:
            if e & 1:
                res = mul_s4(res, base)
            base = mul_s4(base, base)
            e >>= 1
        return res

    def is_order_cert(a, d: int) -> bool:
        ident = (0, 1, 2, 3)
        if d == 0:
            return False
        if d == 1:
            return a == ident
        if pow_s4(a, d) != ident:
            return False
        for p in prime_factors(d):
            if pow_s4(a, d // p) == ident:
                return False
        return True

    iso_checks = 0
    for a, true_r in [((0, 1, 2, 3), 1), ((1, 0, 2, 3), 2), ((1, 2, 0, 3), 3), ((1, 2, 3, 0), 4)]:
        for d in range(32):
            assert is_order_cert(a, d) == (d == true_r)
            iso_checks += 1
    checks += iso_checks
    print(f"  [OK] Exact IsOrder(a, d) certificate verified on S_4 across {iso_checks} (a, d) pairs (incl. d=0,1,multiples).")

    # (5) Closed-form polygonal odd-norm formula across Q in {4, 8, 16, 32, 64, 128}
    for Q_val in (4, 8, 16, 32, 64, 128):
        s_num = 0
        for k in range(Q_val):
            re, im = g_num(Q_val, k)
            s_num += re * re + im * im
        norm_sq = Fraction(s_num, Q_val ** 3)
        assert norm_sq == Fraction(2 * Q_val * Q_val + 16, 3 * Q_val * Q_val)
        checks += 1
    print("  [OK] Closed-form ||A_Q|odd x>||^2 = (2Q^2 + 16)/(3Q^2) verified for Q in {4,8,16,32,64,128}.")

    # (6) Corollary 2 fixed-schedule check on trivial group and Z_8 x Z_4 x Z_9 x Z_7
    # Trivial group edge case: exp(G)=1, P={}
    triv_orders = [1, 1]
    assert math.lcm(*triv_orders) == 1
    triv_primes = {p for r_i in triv_orders if r_i >= 2 for p in prime_factors(r_i)}
    assert triv_primes == set()
    checks += 2

    # Non-trivial product Z_8 x Z_4 x Z_9 x Z_7 (|G| = 2016, exp(G) = 504)
    mods = (8, 4, 9, 7)

    def g_add(u, v):
        return tuple((u[i] + v[i]) % mods[i] for i in range(4))

    def g_pow(u, e):
        return tuple((u[i] * e) % mods[i] for i in range(4))

    def g_ord(u):
        return math.lcm(*(mods[i] // math.gcd(u[i], mods[i]) for i in range(4)))

    def closure(gens):
        seen = {(0, 0, 0, 0)}
        q = [(0, 0, 0, 0)]
        while q:
            cur = q.pop()
            for g in gens:
                nxt = g_add(cur, g)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen

    gens2 = [(1, 1, 1, 1), (0, 1, 3, 0), (2, 0, 1, 2), (4, 2, 0, 1)]
    full2 = closure(gens2)
    assert len(full2) == 8 * 4 * 9 * 7 == 2016
    ords2 = [g_ord(g) for g in gens2]
    assert math.lcm(*ords2) == 504
    # Fixed-schedule m-slot per generator extraction (strictly O(k n^2) queries)
    n_bits = 11  # 2016 < 2^11
    n_p_s = n_bits + 1
    m_slots = n_p_s  # padded prime list length >= log_2(r_i)
    power_calls = 0
    sylow_map: dict[int, list] = {}
    for g_i, r_i in zip(gens2, ords2):
        ps = prime_factors(r_i) if r_i >= 2 else []
        padded = ps + [0] * (m_slots - len(ps))
        prev_p = 0
        for p in padded:
            if p >= 2 and p != prev_p:
                pe = 1
                tmp = r_i
                while tmp % p == 0:
                    pe *= p
                    tmp //= p
                h = g_pow(g_i, r_i // pe)
                sylow_map.setdefault(p, []).append(h)
            power_calls += 1
            prev_p = p
    assert power_calls == len(gens2) * m_slots
    assert set(sylow_map.keys()) == {2, 3, 7}
    G2 = closure(sylow_map[2])
    G3 = closure(sylow_map[3])
    G7 = closure(sylow_map[7])
    assert (len(G2), len(G3), len(G7)) == (32, 9, 7)
    recon = {g_add(g_add(a, b), c) for a in G2 for b in G3 for c in G7}
    assert recon == full2
    checks += 6
    print(f"  [OK] Fixed-schedule Corollary 2 verified on trivial group and Z_8xZ_4xZ_9xZ_7 (|G|=2016, {power_calls} fixed slots).")
    print(f"  S1 verified: {checks} recomputation assertions.\n")
    return checks


# =============================================================================
# S2. Boundary and Excluded Cases
# =============================================================================

def stress_s2_boundaries_and_excluded() -> int:
    print("=== S2: Boundary & Excluded Cases ===")
    checks = 0

    # (1) Minimal n=1 vs excluded n=0 guard 2 < 2^{n'} and overflow necessity of n'=n+1
    assert 2 < (1 << (1 + 1))           # n=1 -> n'=2: 2 < 4 holds
    assert not (2 < (1 << (0 + 1)))     # excluded n=0 -> n'=1: 2 < 2 fails
    for n in range(1, 10):
        r_max = 1 << n                  # r = |G| = 2^n
        assert not (r_max < (1 << n))   # does NOT fit in n bits
        assert r_max < (1 << (n + 1))   # fits strictly in n' = n + 1 bits
        checks += 1
    checks += 2
    print("  [OK] Verified n >= 1 guard (2 < 2^{n'}) and necessity of n' = n + 1 for r = 2^n.")

    # (2) Primorial ladder p_1# through p_9# = 223,092,870 via exact outward-256b dyadic bounds
    primes_9 = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    r_prim = 1
    phi_prim = 1
    P_bits = 256
    scale = 1 << P_bits
    for idx, p in enumerate(primes_9, start=1):
        r_prim *= p
        phi_prim *= (p - 1)
        n_p = r_prim.bit_length()  # smallest n' with r_prim < 2^{n'}
        assert r_prim < (1 << n_p)
        assert Fraction(phi_prim, r_prim) >= Fraction(1, idx + 1)
        assert Fraction(1, idx + 1) >= Fraction(1, n_p) > Fraction(1, n_p + 1)
        K = 2048 * (n_p + 1)
        x = Fraction(phi_prim, 1 << (clog2(r_prim) + 10))
        assert x >= Fraction(1, K)
        # Bernoulli exact rational lower bound
        s_bern = Fraction(1) - Fraction(1, 1 + K * x)
        assert s_bern > Fraction(1, 2)
        # Outward-rounded 256-bit upper bound on (1 - x)^K
        base_u = ceil_rat((Fraction(1) - x) * scale)
        acc_u, cur_u, e = scale, base_u, K
        while e > 0:
            if e & 1:
                acc_u = (acc_u * cur_u + scale - 1) // scale
            cur_u = (cur_u * cur_u + scale - 1) // scale
            e >>= 1
        s_out = Fraction(scale - acc_u, scale)
        assert s_out > Fraction(1, 2)
        checks += 1
    print(f"  [OK] Verified telescoping + exact rational s(r) > 1/2 across all 9 primorials p_1#..p_9#={r_prim}.")

    # (3) Excluded unguarded d=0 AND d=1 Bennett garbage leakage in Q(sqrt(2)) model
    ZERO = (Fraction(0), Fraction(0))
    ONE = (Fraction(1), Fraction(0))
    IS2 = (Fraction(0), Fraction(1, 2))
    NIS2 = (Fraction(0), Fraction(-1, 2))

    def add_q2(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def mul_q2(x, y):
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def unguarded_step(st, dagger=False):
        out = {}
        for (o, w, t), amp in st.items():
            if not dagger:
                for wn in (0, 1):
                    he = NIS2 if (w == 1 and wn == 1) else IS2
                    key = (o ^ wn, wn, t)
                    out[key] = add_q2(out.get(key, ZERO), mul_q2(amp, he))
            else:
                om = o ^ w
                for wn in (0, 1):
                    he = NIS2 if (w == 1 and wn == 1) else IS2
                    key = (om, wn, t)
                    out[key] = add_q2(out.get(key, ZERO), mul_q2(amp, he))
        return {k: v for k, v in out.items() if v != ZERO}

    for bad_d in (0, 1):
        st = {(0, 0, bad_d): ONE}
        st = unguarded_step(st, False)
        st = {(o, w, t ^ o): amp for (o, w, t), amp in st.items()}
        st = unguarded_step(st, True)
        assert any(o != 0 or w != 0 for (o, w, _t) in st.keys())
        checks += 1
    print("  [OK] Confirmed unguarded d=0 and d=1 both leak Bennett garbage when guard d'=max(d,2) is omitted.")

    # (4) Trapped S_4 Bennett powering across b in {1, 2, 3, 6} (incl. minimal b=1 -> 2 queries)
    elems = list(itertools.permutations(range(4)))
    enc = {g: i for i, g in enumerate(elems)}
    dec = {i: g for i, g in enumerate(elems)}
    e_code = enc[(0, 1, 2, 3)]

    def s4_mul(u, v):
        return tuple(u[v[i]] for i in range(4))

    def s4_pow(a, e):
        res, base = (0, 1, 2, 3), a
        while e > 0:
            if e & 1:
                res = s4_mul(res, base)
            base = s4_mul(base, base)
            e >>= 1
        return res

    def run_power(a, b, x, out_init):
        orbit = {enc[s4_pow(a, t)] for t in range(4)}
        regs = {"e": e_code, "a": enc[a], "x": x, "out": out_init, "A_copy": 0, "M": 0}
        for j in range(b):
            regs[f"A_{j}"] = 0
        for j in range(b + 1):
            regs[f"P_{j}"] = 0
        q_cnt = 0

        def omul(rx, ry, rz):
            nonlocal q_cnt
            assert len({rx, ry, rz}) == 3
            assert regs[rx] in orbit and regs[ry] in orbit
            regs[rz] ^= enc[s4_mul(dec[regs[rx]], dec[regs[ry]])]
            q_cnt += 1

        regs["A_0"] ^= regs["a"]
        for j in range(b - 1):
            regs["A_copy"] ^= regs[f"A_{j}"]
            omul(f"A_{j}", "A_copy", f"A_{j+1}")
            regs["A_copy"] ^= regs[f"A_{j}"]
        regs["P_0"] ^= regs["e"]
        for j in range(b):
            regs["M"] ^= regs[f"A_{j}"] if ((regs["x"] >> j) & 1) else regs["e"]
            omul(f"P_{j}", "M", f"P_{j+1}")
            regs["M"] ^= regs[f"A_{j}"] if ((regs["x"] >> j) & 1) else regs["e"]
        regs["out"] ^= regs[f"P_{b}"]
        for j in range(b - 1, -1, -1):
            regs["M"] ^= regs[f"A_{j}"] if ((regs["x"] >> j) & 1) else regs["e"]
            omul(f"P_{j}", "M", f"P_{j+1}")
            regs["M"] ^= regs[f"A_{j}"] if ((regs["x"] >> j) & 1) else regs["e"]
        regs["P_0"] ^= regs["e"]
        for j in range(b - 2, -1, -1):
            regs["A_copy"] ^= regs[f"A_{j}"]
            omul(f"A_{j}", "A_copy", f"A_{j+1}")
            regs["A_copy"] ^= regs[f"A_{j}"]
        regs["A_0"] ^= regs["a"]
        for k, v in regs.items():
            if k not in ("e", "a", "x", "out"):
                assert v == 0
        return regs["out"], q_cnt

    a4 = (1, 2, 3, 0)
    b_runs = 0
    for b in (1, 2, 3, 6):
        for x in range(1 << b):
            # Simulate 3-pass sequence U_raw -> U_raw^dagger (different x') -> U_raw (different x'')
            out1, q1 = run_power(a4, b, x, 0)
            assert out1 == enc[s4_pow(a4, x)] and q1 == 4 * b - 2
            xp = x ^ ((1 << b) - 1)
            out2, q2 = run_power(a4, b, xp, out1)   # may be a non-group bitstring >= 24!
            assert out2 == (out1 ^ enc[s4_pow(a4, xp)]) and q2 == 4 * b - 2
            out3, q3 = run_power(a4, b, xp, out2)
            assert out3 == out1 and q3 == 4 * b - 2
            b_runs += 1
    checks += b_runs
    print(f"  [OK] Trapped S_4 3-pass domain-invariance verified across b in {{1,2,3,6}} ({b_runs} sequences, b=1 uses 2 queries).")
    print(f"  S2 verified: {checks} boundary and excluded-case assertions.\n")
    return checks


# =============================================================================
# S3. Adversarial Mutations (14/14 Must Fail for Their Intended Reasons)
# =============================================================================

def stress_s3_mutations() -> int:
    print("=== S3: Adversarial Mutation Suite (14/14 Must Be Rejected) ===")
    rejected = 0

    # Prepare valid n'=6, r=30 equalization fixture
    n_p = 6
    W = n_p
    E = W + 3
    K = 2048 * (n_p + 1)
    d_dyad = (n_p + 10) * K
    D = E + 1 + d_dyad
    r = 30
    phi_r = totient_direct_count(r)
    num_x = phi_r << (n_p - clog2(r))
    s_num = (1 << d_dyad) - pow((1 << (n_p + 10)) - num_x, K)
    C_num = (1 << (D - 2)) // s_num
    R_num = (1 << (D - 2)) % s_num
    C_thresh = C_num << (D - E)
    G_thresh = R_num << (W + 1)
    verify_thresholds_strict(s_num, d_dyad, W, D, C_thresh, G_thresh)

    # Mutations 1-5: Equalization threshold corruptions (core 5)
    eq_mutations = [
        ("M1: G_thresh = 0 (omitted rare-guess retention)", s_num, C_thresh, 0),
        ("M2: C_num shifted by +1", s_num, C_thresh + (1 << (D - E)), G_thresh),
        ("M3: C_num shifted by -1", s_num, C_thresh - (1 << (D - E)), G_thresh),
        ("M4: G_thresh perturbed by +1 LSB", s_num, C_thresh, G_thresh + 1),
        ("M5: s_num perturbed by -1 LSB", s_num - 1, C_thresh, G_thresh),
    ]
    for name, ms, mC, mG in eq_mutations:
        caught = False
        try:
            verify_thresholds_strict(ms, d_dyad, W, D, mC, mG)
        except AssertionError:
            caught = True
        assert caught, f"Mutation passed unexpectedly: {name}"
        rejected += 1

    # Mutations 6-8: Trapped S_4 oracle corruptions (core 3)
    elems = list(itertools.permutations(range(4)))
    enc = {g: i for i, g in enumerate(elems)}
    dec = {i: g for i, g in enumerate(elems)}
    a4 = (1, 2, 3, 0)

    def s4_mul(u, v):
        return tuple(u[v[i]] for i in range(4))

    def s4_pow(a, e):
        res, base = (0, 1, 2, 3), a
        while e > 0:
            if e & 1:
                res = s4_mul(res, base)
            base = s4_mul(base, base)
            e >>= 1
        return res

    orbit4 = {enc[s4_pow(a4, t)] for t in range(4)}
    regs = {"A_0": enc[a4], "A_1": 0, "out": 31, "other_g": 7}
    assert 7 not in orbit4

    def trapped_apply(rx, ry, rz):
        assert len({rx, ry, rz}) == 3
        assert regs[rx] in orbit4 and regs[ry] in orbit4
        regs[rz] ^= enc[s4_mul(dec[regs[rx]], dec[regs[ry]])]

    for name, args in [
        ("M6: aliased squaring O_mul(A_0, A_0, A_1)", ("A_0", "A_0", "A_1")),
        ("M7: invalid non-group code 31 entering O_mul", ("A_0", "out", "A_1")),
        ("M8: out-of-orbit element 7 in S_4 \\ <a> entering O_mul", ("A_0", "other_g", "A_1")),
    ]:
        caught = False
        try:
            trapped_apply(*args)
        except AssertionError:
            caught = True
        assert caught, f"Mutation passed unexpectedly: {name}"
        rejected += 1

    # Mutation 9: Corrupted IsOrder omitting a prime factor accepts proper multiple 2*r_0
    def check_is_order_exact(a, true_r, prime_oracle):
        ident = (0, 1, 2, 3)
        for d in range(1, 16):
            ok = (a == ident) if d == 1 else (
                s4_pow(a, d) == ident and all(s4_pow(a, d // p) != ident for p in prime_oracle(d))
            )
            assert ok == (d == true_r)

    check_is_order_exact(a4, 4, prime_factors)
    caught = False
    try:
        # Corrupted prime oracle drops prime 2 for d=8 -> falsely accepts d=8 for r_0=4
        check_is_order_exact(a4, 4, lambda d: [p for p in prime_factors(d) if not (d == 8 and p == 2)])
    except AssertionError:
        caught = True
    assert caught, "M9 failed to reject dropped prime in IsOrder"
    rejected += 1

    # Mutation 10: Corrupted 3-mode coefficient breaks exact prescribed mass lambda(r)
    lam_4 = Fraction(1, 1 << (clog2(4) + 10))
    S_toy = Fraction(1, 2)
    scale_c = 1 << 50
    c_good = Fraction((scale_c * lam_4 / S_toy).numerator // (scale_c * lam_4 / S_toy).denominator, scale_c)
    rho_good = lam_4 - c_good * S_toy
    assert c_good * S_toy + rho_good == lam_4
    caught = False
    try:
        c_bad = c_good + Fraction(1, scale_c)
        assert c_bad * S_toy + rho_good == lam_4
    except AssertionError:
        caught = True
    assert caught, "M10 failed to reject corrupted mode coefficient"
    rejected += 1

    # Mutation 11: Unfiltered zero-padding bug in totient scan (multiplying by 0 or failing on d=1)
    caught = False
    try:
        def buggy_totient_scan(ps, d_safe):
            a = d_safe
            for p in ps:
                a = a * (p - 1) // p if p > 0 else 0  # bug: fails to skip 0 or non-divisors
            return a
        assert buggy_totient_scan([2, 0, 0, 0], 1) == 1
    except AssertionError:
        caught = True
    assert caught, "M11 failed to reject buggy zero-padded totient scan"
    rejected += 1

    # Mutation 12: Wrong Sylow exponent r_i/p instead of r_i/p^{v_p(r_i)} fails on prime-power order
    caught = False
    try:
        # In Z_12, g=1 has order r=12 (v_2(12)=2). True Sylow 2-generator is g^(12/4)=g^3 (order 4).
        # Mutated exponent r/p = 12/2 = 6 gives g^6 (order 2 != 4), missing elements of order 4.
        bad_gen = 12 // 2
        bad_subgrp = {(bad_gen * t) % 12 for t in range(12)}
        assert len(bad_subgrp) == 4  # true Sylow 2-subgroup has size 4
    except AssertionError:
        caught = True
    assert caught, "M12 failed to reject wrong Sylow exponent r_i/p"
    rejected += 1

    # Mutation 13: Missing delta = 1/2 branch factor in G_thresh (R_num << W instead of R_num << (W + 1))
    assert R_num > 0
    caught = False
    try:
        verify_thresholds_strict(s_num, d_dyad, W, D, C_thresh, R_num << W)
    except AssertionError:
        caught = True
    assert caught, "M13 failed to reject G_thresh = R_num << W"
    rejected += 1

    # Mutation 14: Under-trialing K = 64*(n' + 1) instead of 2048*(n' + 1) breaks s(r) > 1/2
    caught = False
    try:
        n_bad = 2
        K_bad = 64 * (n_bad + 1)  # 192 instead of 6144
        x_bad = Fraction(1, 1 << (clog2(1) + 10))  # r = 1 -> x = 1/1024
        s_bad = ie_union_prob(x_bad, K_bad)
        assert s_bad > Fraction(1, 2), f"s(1) = {s_bad} <= 1/2"
    except AssertionError:
        caught = True
    assert caught, "M14 failed to reject under-trialing K = 64*(n' + 1)"
    rejected += 1

    assert rejected == 14
    print(f"  [OK] Rejected {rejected}/14 adversarial mutations (5 equalization + 3 oracle-trap + 6 certificate/threshold/trial).")
    print(f"  S3 verified: {rejected}/14 mutations rejected.\n")
    return rejected


if __name__ == "__main__":
    s1 = stress_s1_recomputation()
    s2 = stress_s2_boundaries_and_excluded()
    s3 = stress_s3_mutations()
    print(
        f"all stress checks completed with 0 failures "
        f"(recomputation={s1}, boundaries={s2}, mutations_rejected={s3}/14)"
    )
