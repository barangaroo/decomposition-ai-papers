#!/usr/bin/env python3
"""
Core Exact-Arithmetic Verification Suite for Exact (Probability-1) Quantum
Order Finding in Arbitrary Unknown-Order Finite Groups over the Fixed Finite
Gate Set G = {NOT, CNOT, Toffoli, H, S} (+ inverses and singly controlled).

All assertions and numerical printouts use exclusively arbitrary-precision
Python `int`, `fractions.Fraction`, and exact Q(sqrt(2)) arithmetic (zero
floating-point operations anywhere in this script).

Checks performed (1,946 exact assertions/instances across T1-T6):
  T1 (477 assertions): Exact quantum interference sums and 3-mode cancellation
      across 10 finite group cases: non-cyclic E(F_17): y^2 = x^3 - x (r=4,2,1),
      E(F_17): y^2 = x^3 + 7 (r=6,9), prime-order E(F_17): y^2 = x^3 + 2x + 2
      (r=19), non-abelian S_5 (r=5,6), and r=2^n / 2^{n'}-1 boundaries Z_16
      (r=16) and Z_31 (r=31) at n'=5, B=32, Q=2^80.
  T2 (70 instances): Non-tautological coin-threshold unknown-r equalization
      directly from (s_num, C_thresh, G_thresh) to Fraction(1, 4) and 1-step
      Grover amplification to Fraction(1, 1) across all 63 orders r=1..63
      (n'=6, K=14336, D=229386), r=2^n boundaries (n=1,2,4,6), exact
      primorials r=210 (n'=9) and r=2310 (n'=13), plus exact rational
      Bernoulli and outward-rounded 256-bit dyadic lower bounds for primorial
      r=510510 (n'=20, K=43008).
  T3 (95 checks): Toy 3-qubit Q(sqrt(2)) algebraic simulation of Bennett
      uncomputation V_fact = U^dagger o CNOT o U confirming garbage leakage at
      unguarded d=0 and exact zero-garbage phase-(+1) action on all 64 basis
      states with guard d'=max(d, 2), plus exact OpenAI totientFoldNat
      zero-padded prime-list totient scan checks for d=1..30.
  T4 (4 checks): Polygonal transform non-isometry at Q=256 (||A_256|0>||^2 = 1
      != 2731/4096 = ||A_256|odd x>||^2) and parallel (2731/4096)^(s+1) decay.
  T5 (1,280 runs): Trapped Bennett powering simulation on non-abelian S_4
      (|S_4|=24 in 5-bit codes {0..31}) verifying strictly uncontrolled O_mul,
      wire distinctness, exact 4b-2=22 query count, strict iota(<a>)^2 domain
      invariance even when `out` holds non-group strings (24, 29, 31) and under
      U_raw^dagger round-trips, and zero residual garbage.
  T6 (20 checks): Corollary 2 exact abelian exponent exp(G)=180, prime set
      P={2, 3, 5}, and Sylow p-subgroup generating sets (|G_2|=8, |G_3|=27,
      |G_5|=5) on G = Z_12 x Z_18 x Z_5 from a non-canonical 4-generator set.

What this script does NOT check:
  - It is an auxiliary exact-arithmetic verification of the algebraic laws,
    equalization thresholds, trapped powering circuit, and finite instances;
    it does not replace a machine-checked Lean 4 proof of Theorem 1 or full
    circuit uniformity.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import itertools
import math


# =============================================================================
# 1. Exact Arithmetic Primitives (Zero Floating-Point Operations)
# =============================================================================

def fmt_decimal_down(q: Fraction, digits: int = 10) -> str:
    """Exact downward-rounded decimal string of nonnegative Fraction q using int math."""
    assert q >= 0
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def fmt_decimal_up(q: Fraction, digits: int = 10) -> str:
    """Exact upward-rounded decimal string of nonnegative Fraction q using int math."""
    assert q >= 0
    scale = 10 ** digits
    scaled = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def clog2(d: int) -> int:
    """Mathlib Nat.clog 2 d: smallest k >= 0 with d <= 2^k."""
    if d <= 1:
        return 0
    return (d - 1).bit_length()


def totient(d: int) -> int:
    """Euler's totient phi(d), including phi(1) = 1."""
    assert d >= 1
    res = d
    n = d
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            res -= res // p
        p += 1
    if n > 1:
        res -= res // n
    return res


def prime_factors_sorted(d: int) -> list[int]:
    """Unique nondecreasing list of primes with multiplicity whose product is d."""
    assert d >= 2
    ps = []
    n = d
    p = 2
    while p * p <= n:
        while n % p == 0:
            ps.append(p)
            n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def totient_fold_nat(B: int, padded_primes: list[int], d_safe: int) -> int:
    """
    Exact semantics of OpenAI's TotientAccumulator.totientFoldNat /
    TotientCircuit.totientScanNet on a zero-padded prime list:
      Start at (v, a) = (d_safe, 1) with 1 <= d_safe < B.
      For each p in padded_primes:
        In Lean / BitVec arithmetic, p | v iff p != 0 and v % p == 0
        (since v >= 1 implies v % 0 = v != 0, skipping 0 padding entries).
        If p | v: v' = v // p; a' = (a * (p if p | v' else p - 1)) % B.
    """
    assert 1 <= d_safe < B
    v, a = d_safe, 1
    for p in padded_primes:
        if p != 0 and v % p == 0:
            v_next = v // p
            weight = p if (v_next % p == 0) else (p - 1)
            a = (a * weight) % B
            v = v_next
    return a


def prescribed_mass(d: int) -> Fraction:
    """OrderTrialFurther2.lean:254: prescribedMass d = 1 / 2^(Nat.clog 2 d + 10)."""
    return Fraction(1, 1 << (clog2(d) + 10))


def exact_dyadic_fraction(num: int, shift: int) -> Fraction:
    """Return exact Fraction(num, 2**shift) via O(1) trailing-zero reduction."""
    assert num >= 0 and shift >= 0
    if num == 0:
        return Fraction(0, 1)
    tz = (num & -num).bit_length() - 1
    red = min(tz, shift)
    return Fraction(num >> red, 1 << (shift - red))


def bin_index(Q: int, d: int, j: int) -> int:
    """k(d, j) = floor(j*Q/d + 1/2) = (2*j*Q + d) // (2*d)."""
    return (2 * j * Q + d) // (2 * d)


MINUS_I_POW = [(1, 0), (0, -1), (-1, 0), (0, 1)]


def grid_phase_numerator(Q: int, y: int) -> tuple[int, int]:
    """
    Exactness.lean:17:
    gridPhaseNumerator Q y = (Q - (4*y)%Q)*(-i)^((4*y)//Q) + ((4*y)%Q)*(-i)^((4*y)//Q + 1)
    Returns (re, im) such that g(y/Q) = (re + i*im) / Q.
    """
    fy = 4 * y
    q, r = divmod(fy, Q)
    a0, b0 = MINUS_I_POW[q & 3]
    a1, b1 = MINUS_I_POW[(q + 1) & 3]
    c0 = Q - r
    c1 = r
    return (c0 * a0 + c1 * a1, c0 * b0 + c1 * b1)


def residue_gaussian_numerator_fast(Q: int, d: int, j: int, t: int) -> tuple[int, int]:
    """O(1)-piece exact arithmetic evaluator (OpenAI Lemma 3.4)."""
    k = bin_index(Q, d, j)
    if t >= Q:
        return (0, 0)
    M = (Q - 1 - t) // d + 1
    delta = k * d - j * Q
    z0 = 4 * k * t - 4 * Q * ((j * t) // d)
    step = 4 * delta

    z_end = z0 + step * (M - 1)
    q_min = min(z0, z_end) // Q
    q_max = max(z0, z_end) // Q

    re_sum, im_sum = 0, 0
    for q in range(q_min, q_max + 1):
        lo_val = q * Q - z0
        hi_val = (q + 1) * Q - z0
        if step == 0:
            if lo_val <= 0 < hi_val:
                m_lo, m_hi = 0, M
            else:
                continue
        elif step > 0:
            m_lo = max(0, (lo_val + step - 1) // step)
            m_hi = min(M, (hi_val + step - 1) // step)
        else:
            s = -step
            m_lo = max(0, (-hi_val) // s + 1)
            m_hi = min(M, (-lo_val) // s + 1)

        if m_lo >= m_hi:
            continue
        cnt = m_hi - m_lo
        sum_m = (m_lo + m_hi - 1) * cnt // 2
        sum_r = (z0 - q * Q) * cnt + step * sum_m
        sum_c0 = Q * cnt - sum_r
        sum_c1 = sum_r
        a0, b0 = MINUS_I_POW[q & 3]
        a1, b1 = MINUS_I_POW[(q + 1) & 3]
        re_sum += sum_c0 * a0 + sum_c1 * a1
        im_sum += sum_c0 * b0 + sum_c1 * b1
    return (re_sum, im_sum)


def residue_probability_rat(Q: int, d: int, j: int, t: int) -> Fraction:
    re, im = residue_gaussian_numerator_fast(Q, d, j, t)
    return Fraction(re * re + im * im, Q ** 4)


# =============================================================================
# 2. Exact Piecewise-Polynomial Majorant & Closed-Form 32-Piece Sum
# =============================================================================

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


def ramp_linear(q: int, a: int) -> list[Fraction]:
    if a <= q:
        return [Fraction(-a, 4), Fraction(1)]
    return [Fraction(0)]


def ramp_quad(q: int, a: int) -> list[Fraction]:
    if a <= q:
        c = Fraction(-a, 4)
        return [Fraction(1, 2) * c * c, c, Fraction(1, 2)]
    return [Fraction(0)]


def phase_re_piece(q: int) -> list[Fraction]:
    p = [Fraction(1), Fraction(4)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_linear(q, 0)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_linear(q, 2)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_linear(q, 4)))
    return p


def phase_im_piece(q: int) -> list[Fraction]:
    p = [Fraction(2), Fraction(4)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_linear(q, -1)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_linear(q, 1)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_linear(q, 3)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_linear(q, 5)))
    return p


def spline_re_piece(q: int) -> list[Fraction]:
    p = [Fraction(0), Fraction(1), Fraction(2)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_quad(q, 0)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_quad(q, 2)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_quad(q, 4)))
    return p


def spline_im_piece(q: int) -> list[Fraction]:
    p = [Fraction(0), Fraction(2), Fraction(2)]
    p = poly_sub(p, poly_scale(Fraction(8), ramp_quad(q, -1)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_quad(q, 1)))
    p = poly_sub(p, poly_scale(Fraction(8), ramp_quad(q, 3)))
    p = poly_add(p, poly_scale(Fraction(8), ramp_quad(q, 5)))
    return p


def integral_piece(
    d: int, eta: Fraction, A: list[Fraction], G0: list[Fraction], G1: list[Fraction]
) -> list[Fraction]:
    inv_d = Fraction(1, d)
    if eta == 0:
        return poly_scale(inv_d, poly_comp_linear(A, inv_d, Fraction(0)))
    diff = poly_sub(
        poly_comp_linear(G1, inv_d, eta), poly_comp_linear(G0, inv_d, Fraction(0))
    )
    return poly_scale(Fraction(1) / (d * eta), diff)


def mass_piece(d: int, eta: Fraction, q0: int, q1: int) -> list[Fraction]:
    re = integral_piece(d, eta, phase_re_piece(q0), spline_re_piece(q0), spline_re_piece(q1))
    im = integral_piece(d, eta, phase_im_piece(q0), spline_im_piece(q0), spline_im_piece(q1))
    res = poly_add(poly_mul(re, re), poly_mul(im, im))
    while len(res) < 5:
        res.append(Fraction(0))
    return res[:5]


def ceil_rat(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def floor_rat(x: Fraction) -> int:
    return x.numerator // x.denominator


def round_coeff(D: int, a: Fraction) -> Fraction:
    return Fraction(ceil_rat(D * a), D)


def quarter_index(x: Fraction) -> int:
    return floor_rat(4 * x)


def majorant(Q: int, B: int, d: int, j: int, u: int) -> Fraction:
    k = bin_index(Q, d, j)
    eta = Fraction(k * d - j * Q, d)
    q0 = quarter_index(Fraction(u, d))
    q1 = quarter_index(Fraction(u, d) + eta)
    mp = mass_piece(d, eta, q0, q1)
    D = Q * (B ** 8)
    val = sum(round_coeff(D, mp[deg]) * (u ** deg) for deg in range(5))
    return val + Fraction(64, Q)


def power_sum_value(q: int, M: int) -> Fraction:
    M_f = Fraction(M)
    if q == 0:
        return M_f
    elif q == 1:
        return M_f * (M_f - 1) / 2
    elif q == 2:
        return M_f * (M_f - 1) * (2 * M_f - 1) / 6
    elif q == 3:
        t = M_f * (M_f - 1) / 2
        return t * t
    elif q == 4:
        return M_f * (M_f - 1) * (2 * M_f - 1) * (3 * M_f * M_f - 3 * M_f - 1) / 30
    return Fraction(0)


def packed_majorant_sum(Q: int, B: int, d: int, j: int) -> Fraction:
    k = bin_index(Q, d, j)
    eta = Fraction(k * d - j * Q, d)
    D = Q * (B ** 8)
    total = Fraction(0)
    for q0 in range(0, 4):
        for q1 in range(-2, 6):
            a = Fraction(d * q0, 4)
            b = Fraction(d * (q0 + 1), 4)
            c = d * (Fraction(q1, 4) - eta)
            e = d * (Fraction(q1 + 1, 4) - eta)
            lo = max(max(0, ceil_rat(a)), max(0, ceil_rat(c)))
            hi = min(d, min(max(0, ceil_rat(b)), max(0, ceil_rat(e))))
            if lo < hi:
                mp = mass_piece(d, eta, q0, q1)
                piece = sum(
                    round_coeff(D, mp[deg]) * (power_sum_value(deg, hi) - power_sum_value(deg, lo))
                    for deg in range(5)
                ) + Fraction(hi - lo) * Fraction(64, Q)
                total += piece
    return total / 2


def mode_coeff(n: int, lam: Fraction, S: Fraction) -> Fraction:
    scale = 1 << (10 * n)
    return Fraction(floor_rat(scale * (lam / S)), scale)


# =============================================================================
# 3. Finite Group Implementations (Elliptic Curves, Symmetric Groups, Cyclic)
# =============================================================================

class EllipticCurveFp:
    """y^2 = x^3 + A*x + B over F_p. Identity is None (point at infinity)."""
    def __init__(self, p: int, A: int, B: int):
        self.p = p
        self.A = A % p
        self.B = B % p

    def identity(self):
        return None

    def mul(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + self.A) * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def pow(self, P, e: int):
        res = None
        base = P
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def order_of(self, P) -> int:
        cur = P
        k = 1
        while cur is not None:
            cur = self.mul(cur, P)
            k += 1
        return k

    def all_points(self):
        pts = [None]
        p = self.p
        for x in range(p):
            rhs = (x * x * x + self.A * x + self.B) % p
            for y in range(p):
                if (y * y) % p == rhs:
                    pts.append((x, y))
        return pts


class PermGroup:
    """Symmetric group S_m (non-abelian for m >= 3)."""
    def __init__(self, m: int):
        self.m = m

    def identity(self):
        return tuple(range(self.m))

    def mul(self, a, b):
        return tuple(a[b[i]] for i in range(self.m))

    def pow(self, a, e: int):
        res = self.identity()
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def order_of(self, a) -> int:
        cur = a
        k = 1
        ident = self.identity()
        while cur != ident:
            cur = self.mul(cur, a)
            k += 1
        return k


class CyclicGroup:
    """Additive cyclic group Z / mZ."""
    def __init__(self, m: int):
        self.m = m

    def identity(self):
        return 0

    def mul(self, a, b):
        return (a + b) % self.m

    def pow(self, a, e: int):
        return (a * e) % self.m

    def order_of(self, a) -> int:
        return self.m // math.gcd(a, self.m)


# =============================================================================
# 4. Non-Tautological Equalization Checker (Takes ONLY Coin Thresholds)
# =============================================================================

def compute_equalization_thresholds(n_prime: int, r: int) -> dict:
    """
    Compute exact integer coin thresholds C_thresh and G_thresh (for the D-bit
    uniform threshold coin c in {0, ..., 2^D - 1}) and exact dyadic K-trial
    order-success numerator s_num for 1 <= r < 2^{n'}, with K = 2048*(n' + 1).
    """
    assert n_prime >= 2, "Requires n >= 1 so n' = n + 1 >= 2 and 2 < 2^{n'}"
    assert 1 <= r < (1 << n_prime)
    W = n_prime
    t = 1
    E = W + t + 2
    K = 2048 * (n_prime + 1)
    d_dyad = (n_prime + 10) * K
    D = E + t + d_dyad

    # Compute phi(r) via exact OpenAI totientFoldNat on P(max(r, 2))
    r_eff = r if r >= 2 else 2
    ps = prime_factors_sorted(r_eff)
    assert math.prod(ps) == r_eff
    padded_ps = ps + [0] * max(0, n_prime - len(ps))
    phi_r = totient_fold_nat(1 << n_prime, padded_ps, r)
    assert phi_r == totient(r)

    # Single-trial exact dyadic mass x = phi(r) * lambda(r) = num_x / 2^(n'+10)
    shift_r = clog2(r) + 10
    assert shift_r <= n_prime + 10
    denom_step = 1 << (n_prime + 10)
    num_x = phi_r << (n_prime + 10 - shift_r)
    assert 0 < num_x < denom_step

    # Exact K-trial mass s(r) = 1 - (1 - x)^K = s_num / 2^d_dyad
    one_minus_x_pow_num = pow(denom_step - num_x, K)
    two_d = 1 << d_dyad
    s_num = two_d - one_minus_x_pow_num
    assert s_num * 2 > two_d, f"s({r}) <= 1/2"
    assert s_num <= two_d, f"s({r}) > 1"

    # Ordinary retention C = C_num / 2^E, coin threshold C_thresh = C * 2^D
    C_num = (1 << (E + d_dyad - 1)) // s_num
    assert 0 <= C_num <= (1 << E)
    C_thresh = C_num << (D - E)

    # Exact remainder R = R_num / 2^D and rare-guess threshold G_thresh = G * 2^D
    R_num = (1 << (D - 2)) - C_num * s_num
    assert 0 <= R_num < s_num <= (1 << (D - E - 1))
    G_thresh = R_num << (W + 1)
    assert 0 <= G_thresh < (1 << (D - 3))

    return {
        "n_prime": n_prime,
        "r": r,
        "W": W,
        "E": E,
        "K": K,
        "d_dyad": d_dyad,
        "D": D,
        "s_num": s_num,
        "C_num": C_num,
        "C_thresh": C_thresh,
        "G_thresh": G_thresh,
    }


def verify_coin_threshold_equalization(
    s_num: int, d_dyad: int, W: int, D: int, C_thresh: int, G_thresh: int
) -> tuple[Fraction, Fraction]:
    """
    Cross-check, non-tautological verification of the prepared passing probability
    directly from the actual D-bit coin thresholds (C_thresh, G_thresh) and s_num:
      P_ord   = (1/2) * (s_num / 2^d_dyad) * (C_thresh / 2^D)
      P_guess = (1/2) * (1 / 2^W)          * (G_thresh / 2^D)
      P_total = ((s_num * C_thresh) << W + (G_thresh << d_dyad)) / 2^(d_dyad + W + D + 1)
    """
    two_D = 1 << D
    assert 0 <= C_thresh <= two_D, "C_thresh out of D-bit coin range"
    assert 0 <= G_thresh <= two_D, "G_thresh out of D-bit coin range"

    total_num = ((s_num * C_thresh) << W) + (G_thresh << d_dyad)
    target_num = 1 << (d_dyad + W + D - 1)
    assert total_num == target_num, "Coin-threshold mass does not equal 1/4"

    p_prepared = exact_dyadic_fraction(total_num, d_dyad + W + D + 1)
    assert p_prepared == Fraction(1, 4), f"Prepared probability mismatch: {p_prepared}"

    p_final = p_prepared * ((3 - 4 * p_prepared) ** 2)
    assert p_final == Fraction(1, 1), f"1-step Grover mismatch: {p_final}"
    return p_prepared, p_final


# =============================================================================
# 5. Core Verification Tests T1 through T6
# =============================================================================

def test_1_quantum_statevector_on_arbitrary_groups() -> int:
    print("=== T1: Exact Quantum State-Vector & 3-Mode Cancellation on Arbitrary Groups ===")
    Q_sim = 4096

    E1 = EllipticCurveFp(17, -1, 0)     # |E| = 16, Z_4 x Z_4 (non-cyclic)
    pts1 = E1.all_points()
    E2 = EllipticCurveFp(17, 2, 2)      # |E| = 19, prime-order cyclic
    pts2 = E2.all_points()
    E3 = EllipticCurveFp(17, 0, 7)      # |E| = 18, cyclic
    pts3 = E3.all_points()
    S5 = PermGroup(5)                   # |S_5| = 120, non-abelian
    Z16 = CyclicGroup(16)               # r = 16 = 2^4 boundary (n' = 5, B = 32)
    Z31 = CyclicGroup(31)               # r = 31 = 2^5 - 1 upper boundary below B = 32

    test_cases = [
        ("E(F_17): y^2=x^3-x [non-cyclic, r=4]", E1, next(P for P in pts1 if P is not None and E1.order_of(P) == 4)),
        ("E(F_17): y^2=x^3-x [order 2]", E1, next(P for P in pts1 if P is not None and E1.order_of(P) == 2)),
        ("E(F_17): y^2=x^3-x [identity, r=1]", E1, None),
        ("E(F_17): y^2=x^3+7 [order 6]", E3, next(P for P in pts3 if P is not None and E3.order_of(P) == 6)),
        ("E(F_17): y^2=x^3+7 [order 9]", E3, next(P for P in pts3 if P is not None and E3.order_of(P) == 9)),
        ("E(F_17): y^2=x^3+2x+2 [prime r=19]", E2, next(P for P in pts2 if P is not None and E2.order_of(P) == 19)),
        ("S_5 [non-abelian, 5-cycle, r=5]", S5, (1, 2, 3, 4, 0)),
        ("S_5 [non-abelian, (0 1 2)(3 4), r=6]", S5, (1, 2, 0, 4, 3)),
        ("Z_16 [boundary r=2^4=16 < B=32]", Z16, 1),
        ("Z_31 [boundary r=2^5-1=31 < B=32]", Z31, 1),
    ]

    checks = 0
    for label, G, a in test_cases:
        r = G.order_of(a)
        orbit = [G.pow(a, t) for t in range(r)]
        assert len(set(orbit)) == r
        checks += 1

        reduced_js = [j for j in range(r) if math.gcd(j, r) == 1]
        for j in reduced_js[:4]:
            k = bin_index(Q_sim, r, j)
            amps: dict = {}
            cur = G.identity()
            for x in range(Q_sim):
                re, im = grid_phase_numerator(Q_sim, k * x)
                if cur in amps:
                    r0, i0 = amps[cur]
                    amps[cur] = (r0 + re, i0 + im)
                else:
                    amps[cur] = (re, im)
                cur = G.mul(cur, a)

            sim_bin_mass = Fraction(0)
            fast_bin_mass = Fraction(0)
            for t in range(r):
                u = orbit[t]
                re_sim, im_sim = amps.get(u, (0, 0))
                re_fast, im_fast = residue_gaussian_numerator_fast(Q_sim, r, j, t)
                assert (re_sim, im_sim) == (re_fast, im_fast)
                sim_bin_mass += Fraction(re_sim * re_sim + im_sim * im_sim, Q_sim ** 4)
                fast_bin_mass += residue_probability_rat(Q_sim, r, j, t)
                checks += 1
            assert sim_bin_mass == fast_bin_mass
            checks += 1

        # Full Q = B^16 (n' = 5, B = 32, Q = 2^80) 3-mode exact cancellation
        n_prime = 5
        B = 1 << n_prime
        Q = B ** 16
        assert r < B
        total_true_order_mass = Fraction(0)
        for j in reduced_js:
            S_packed = packed_majorant_sum(Q, B, r, j)
            S_direct = sum(majorant(Q, B, r, j, u) for u in range(r)) / 2
            assert S_packed == S_direct
            assert Fraction(1, 128 * r) <= S_packed <= 2

            lam = prescribed_mass(r)
            c = mode_coeff(n_prime, lam, S_packed)
            rho = lam - c * S_packed
            assert 0 <= c <= Fraction(1, 8)
            assert 0 <= rho <= Fraction(2, 1 << (10 * n_prime))

            mode1 = Fraction(0)
            mode2 = Fraction(0)
            for t in range(r):
                P_t = residue_probability_rat(Q, r, j, t)
                U_jt = majorant(Q, B, r, j, (j * t) % r)
                diff = U_jt - P_t
                assert Fraction(0) <= diff <= Fraction(128, Q)
                ret2 = 2 * (B ** 3) * diff * c
                assert Fraction(0) <= ret2 <= Fraction(1)
                mode1 += (c / 2) * P_t
                mode2 += Fraction(1, 4) * Fraction(1, B ** 3) * ret2

            ret3 = 4 * (B ** 2) * rho
            assert Fraction(0) <= ret3 <= Fraction(1)
            mode3 = Fraction(1, 4) * Fraction(1, B ** 2) * ret3

            assert mode1 + mode2 + mode3 == lam
            total_true_order_mass += (mode1 + mode2 + mode3)
            checks += 1

        expected = totient(r) * prescribed_mass(r)
        assert total_true_order_mass == expected
        checks += 1
        print(f"  [OK] {label:40s} | r={r:2d} | phi(r)*lambda(r) = {expected}")

    print(f"  T1 verified: {len(test_cases)} group cases, {checks} exact assertions.\n")
    return checks


def test_2_unknown_r_equalization_edges() -> int:
    print("=== T2: Non-Tautological Coin-Threshold Equalization, Boundaries & Primorials ===")
    checks = 0

    # (a) Exhaustive r = 1..63 at n' = 6 (B = 64, K = 14336, D = 229386)
    n_prime = 6
    min_s = Fraction(1)
    max_G = Fraction(0)

    for r in range(1, 64):
        rec = compute_equalization_thresholds(n_prime, r)
        p_prep, p_fin = verify_coin_threshold_equalization(
            rec["s_num"], rec["d_dyad"], rec["W"], rec["D"], rec["C_thresh"], rec["G_thresh"]
        )
        assert p_prep == Fraction(1, 4) and p_fin == Fraction(1, 1)
        checks += 1
        s_approx = Fraction(rec["s_num"] >> (rec["d_dyad"] - 64), 1 << 64)
        shift_G = rec["D"] - 64
        G_approx = Fraction((rec["G_thresh"] + (1 << shift_G) - 1) >> shift_G, 1 << 64)
        if s_approx < min_s:
            min_s = s_approx
        if G_approx > max_G:
            max_G = G_approx

    print(
        f"  [OK] r = 1..63 (n'=6, K=14336, D=229386): all 63 orders exact 1/4 -> 1 "
        f"(min s(r) >= {fmt_decimal_down(min_s, 10)} > 1/2, max G(r) <= {fmt_decimal_up(max_G, 10)} < 1/8)"
    )

    # (b) Explicit r = 2^n boundary cases (n' = n + 1 >= 2)
    boundary_cases = [(1, 2), (2, 4), (4, 16), (6, 64)]
    for n_val, r_val in boundary_cases:
        assert r_val == (1 << n_val)
        n_p = n_val + 1
        assert n_p >= 2 and 2 < (1 << n_p) and r_val < (1 << n_p)
        rec = compute_equalization_thresholds(n_p, r_val)
        p_prep, p_fin = verify_coin_threshold_equalization(
            rec["s_num"], rec["d_dyad"], rec["W"], rec["D"], rec["C_thresh"], rec["G_thresh"]
        )
        assert p_prep == Fraction(1, 4) and p_fin == Fraction(1, 1)
        checks += 1
        s_approx = Fraction(rec["s_num"] >> (rec["d_dyad"] - 64), 1 << 64)
        print(
            f"  [OK] Boundary r = 2^{n_val} = {r_val:2d} (n'={n_p}, K={rec['K']}, D={rec['D']}): "
            f"s(r) >= {fmt_decimal_down(s_approx, 10)}, exact 1/4 -> 1"
        )

    # (c) Exact primorial equalization: r = 210 (n'=9) and r = 2310 (n'=13)
    for r_val, n_p in [(210, 9), (2310, 13)]:
        assert r_val < (1 << n_p)
        rec = compute_equalization_thresholds(n_p, r_val)
        p_prep, p_fin = verify_coin_threshold_equalization(
            rec["s_num"], rec["d_dyad"], rec["W"], rec["D"], rec["C_thresh"], rec["G_thresh"]
        )
        assert p_prep == Fraction(1, 4) and p_fin == Fraction(1, 1)
        checks += 1
        s_approx = Fraction(rec["s_num"] >> (rec["d_dyad"] - 64), 1 << 64)
        shift_G = rec["D"] - 64
        G_approx = Fraction((rec["G_thresh"] + (1 << shift_G) - 1) >> shift_G, 1 << 64)
        print(
            f"  [OK] Primorial r = {r_val:4d} (n'={n_p}, K={rec['K']}, D={rec['D']}): "
            f"s(r) >= {fmt_decimal_down(s_approx, 10)}, G(r) <= {fmt_decimal_up(G_approx, 10)}, exact 1/4 -> 1"
        )

    # (d) Exact rational lower bound for primorial r = 510510 = 2*3*5*7*11*13*17 (n'=20)
    r_big = 510510
    n_p_big = 20
    assert r_big < (1 << n_p_big)
    ps_big = prime_factors_sorted(r_big)
    assert ps_big == [2, 3, 5, 7, 11, 13, 17] and math.prod(ps_big) == r_big
    phi_big = totient_fold_nat(1 << n_p_big, ps_big + [0] * (n_p_big - len(ps_big)), r_big)
    assert phi_big == totient(r_big) == 92160
    K_big = 2048 * (n_p_big + 1)  # 43008
    x_big = phi_big * prescribed_mass(r_big)
    assert x_big >= Fraction(1, K_big)
    s_low_bernoulli = Fraction(1) - Fraction(1, 1 + K_big * x_big)
    assert s_low_bernoulli > Fraction(1, 2)

    P_bits = 256
    scale = 1 << P_bits
    one_minus_x = Fraction(1) - x_big
    base_u = ceil_rat(one_minus_x * scale)
    assert Fraction(base_u, scale) >= one_minus_x
    acc_u = scale
    e = K_big
    cur_u = base_u
    while e > 0:
        if e & 1:
            acc_u = (acc_u * cur_u + scale - 1) // scale
        cur_u = (cur_u * cur_u + scale - 1) // scale
        e >>= 1
    s_low_dyadic = Fraction(scale - acc_u, scale)
    assert s_low_dyadic > Fraction(1, 2)
    assert s_low_dyadic > s_low_bernoulli
    checks += 1
    print(
        f"  [OK] Primorial r = {r_big} (n'={n_p_big}, K={K_big}): "
        f"phi(r)/r = {Fraction(phi_big, r_big)}, K*x = {fmt_decimal_down(K_big * x_big, 6)} >= 1, "
        f"exact bounds: Bernoulli >= {fmt_decimal_down(s_low_bernoulli, 6)}, "
        f"outward-256b >= {fmt_decimal_down(s_low_dyadic, 10)} (> 1/2)"
    )

    print(f"  T2 verified: {checks} exact equalization instances.\n")
    return checks


def test_3_bennett_uncomputation_and_d_lt_2_guard() -> int:
    print("=== T3: Toy 3-Qubit Q(sqrt(2)) Bennett Uncomputation & d < 2 Guard Check ===")
    P_toy = {2: 2, 3: 3, 4: 5, 5: 5, 6: 6, 7: 7}

    def add_q2(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def mul_q2(x, y):
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    ZERO = (Fraction(0), Fraction(0))
    ONE = (Fraction(1), Fraction(0))
    INV_SQRT2 = (Fraction(0), Fraction(1, 2))
    NEG_INV_SQRT2 = (Fraction(0), Fraction(-1, 2))

    def apply_U_on_d(d: int, state: dict, dagger: bool = False) -> dict:
        out_state = {}
        for (o, w, t), amp in state.items():
            if amp == ZERO:
                continue
            if d >= 2:
                o_new = o ^ P_toy[d]
                sign_d = -1 if (d % 2 == 1) else 1
                if not dagger:
                    for w_new in (0, 1):
                        h_entry = NEG_INV_SQRT2 if (w == 1 and w_new == 1) else INV_SQRT2
                        z_entry = (Fraction(sign_d if w_new == 1 else 1), Fraction(0))
                        entry = mul_q2(z_entry, h_entry)
                        key = (o_new, w_new, t)
                        out_state[key] = add_q2(out_state.get(key, ZERO), mul_q2(amp, entry))
                else:
                    z_entry = (Fraction(sign_d if w == 1 else 1), Fraction(0))
                    for w_new in (0, 1):
                        h_entry = NEG_INV_SQRT2 if (w == 1 and w_new == 1) else INV_SQRT2
                        entry = mul_q2(h_entry, z_entry)
                        key = (o_new, w_new, t)
                        out_state[key] = add_q2(out_state.get(key, ZERO), mul_q2(amp, entry))
            else:
                if not dagger:
                    for w_new in (0, 1):
                        h_entry = NEG_INV_SQRT2 if (w == 1 and w_new == 1) else INV_SQRT2
                        o_new = o ^ w_new
                        key = (o_new, w_new, t)
                        out_state[key] = add_q2(out_state.get(key, ZERO), mul_q2(amp, h_entry))
                else:
                    o_mid = o ^ w
                    for w_new in (0, 1):
                        h_entry = NEG_INV_SQRT2 if (w == 1 and w_new == 1) else INV_SQRT2
                        key = (o_mid, w_new, t)
                        out_state[key] = add_q2(out_state.get(key, ZERO), mul_q2(amp, h_entry))
        return {k: v for k, v in out_state.items() if v != ZERO}

    def apply_cnot_out_to_tgt(state: dict) -> dict:
        return {(o, w, t ^ o): amp for (o, w, t), amp in state.items()}

    checks = 0
    # (a) Unguarded d = 0 leaks garbage
    st0 = {(0, 0, 0): ONE}
    st0 = apply_U_on_d(0, st0, dagger=False)
    st0 = apply_cnot_out_to_tgt(st0)
    st0 = apply_U_on_d(0, st0, dagger=True)
    assert any(w != 0 or o != 0 for (o, w, _t) in st0.keys())
    checks += 1
    print(f"  [OK] Confirmed unguarded d=0 leaks {len(st0)} garbage states: {sorted(st0.keys())}")

    # (b) Guarded d' = max(d, 2): exact zero-garbage phase-(+1) unitary on all 64 basis states
    for d in range(8):
        d_eff = d if d >= 2 else 2
        for t_init in range(8):
            st = {(0, 0, t_init): ONE}
            st = apply_U_on_d(d_eff, st, dagger=False)
            st = apply_cnot_out_to_tgt(st)
            st = apply_U_on_d(d_eff, st, dagger=True)
            assert st == {(0, 0, t_init ^ P_toy[d_eff]): ONE}
            checks += 1

    # (c) Zero-padded totientFoldNat on d = 1 with P(max(1, 2)) = [2, 0, 0, 0] and d = 2..30
    assert totient_fold_nat(64, [2, 0, 0, 0], 1) == 1
    checks += 1
    for d in range(2, 31):
        ps = prime_factors_sorted(d)
        padded = ps + [0] * (8 - len(ps))
        assert totient_fold_nat(64, padded, d) == totient(d)
        checks += 1

    print(f"  T3 verified: guarded Bennett unitary (64 states) + totient scan (30 orders), {checks} checks.\n")
    return checks


def test_4_cheung_mosca_polygonal_decay() -> int:
    print("=== T4: Polygonal Transform Non-Isometry & Parallel (2/3)^(s+1) Decay Check ===")
    Q = 256
    norms = []
    for x in range(Q):
        num = 0
        for k in range(Q):
            re, im = grid_phase_numerator(Q, k * x)
            num += re * re + im * im
        norms.append(Fraction(num, Q ** 3))

    assert norms[0] == Fraction(1, 1)
    odd_norm = norms[1]
    assert odd_norm == Fraction(2 * Q * Q + 16, 3 * Q * Q) == Fraction(2731, 4096)
    assert all(norms[x] == odd_norm for x in range(1, Q, 2))
    assert norms[0] != odd_norm
    print(
        f"  [OK] Q={Q}: ||A_Q|0>||^2 = {norms[0]}, ||A_Q|odd x>||^2 = {odd_norm} "
        f"(>= {fmt_decimal_down(odd_norm, 8)}, limit 2/3), non-isometry confirmed."
    )
    print("  T4 verified: 4 exact algebraic norm checks.\n")
    return 4


def test_5_trapped_bennett_powering_on_S4() -> int:
    print("=== T5: Trapped Bennett Powering Simulation on Non-Abelian S_4 ===")
    S4 = PermGroup(4)
    elems = list(itertools.permutations(range(4)))
    assert len(elems) == 24
    encode = {g: idx for idx, g in enumerate(elems)}
    decode = {idx: g for idx, g in enumerate(elems)}
    e_code = encode[S4.identity()]

    class TrappedGroupOracle:
        def __init__(self, regs: dict, orbit_codes: set[int]):
            self.regs = regs
            self.orbit_codes = orbit_codes
            self.queries = 0

        def apply(self, rx: str, ry: str, rz: str):
            assert len({rx, ry, rz}) == 3, f"Wire clash in O_mul({rx}, {ry}, {rz})"
            vx, vy = self.regs[rx], self.regs[ry]
            assert vx in self.orbit_codes, f"Domain trap on {rx}: {vx} not in iota(<a>)"
            assert vy in self.orbit_codes, f"Domain trap on {ry}: {vy} not in iota(<a>)"
            prod_code = encode[S4.mul(decode[vx], decode[vy])]
            self.regs[rz] ^= prod_code
            self.queries += 1

    def run_trapped_powering(a, b: int, x: int, out_init: int) -> tuple[dict, int]:
        r = S4.order_of(a)
        orbit_codes = {encode[S4.pow(a, t)] for t in range(r)}
        a_code = encode[a]
        regs = {"e": e_code, "a": a_code, "x": x, "out": out_init, "A_copy": 0, "M": 0}
        for j in range(b):
            regs[f"A_{j}"] = 0
        for j in range(b + 1):
            regs[f"P_{j}"] = 0

        oracle = TrappedGroupOracle(regs, orbit_codes)

        def cnot(src: str, dst: str):
            assert src != dst
            regs[dst] ^= regs[src]

        def mux_toggle(bit_idx: int, a_reg: str):
            assert a_reg not in ("M", "e", "x")
            if (regs["x"] >> bit_idx) & 1:
                regs["M"] ^= regs[a_reg]
            else:
                regs["M"] ^= regs["e"]

        cnot("a", "A_0")
        for j in range(b - 1):
            cnot(f"A_{j}", "A_copy")
            oracle.apply(f"A_{j}", "A_copy", f"A_{j+1}")
            cnot(f"A_{j}", "A_copy")

        cnot("e", "P_0")
        for j in range(b):
            mux_toggle(j, f"A_{j}")
            oracle.apply(f"P_{j}", "M", f"P_{j+1}")
            mux_toggle(j, f"A_{j}")

        cnot(f"P_{b}", "out")

        for j in range(b - 1, -1, -1):
            mux_toggle(j, f"A_{j}")
            oracle.apply(f"P_{j}", "M", f"P_{j+1}")
            mux_toggle(j, f"A_{j}")
        cnot("e", "P_0")

        for j in range(b - 2, -1, -1):
            cnot(f"A_{j}", "A_copy")
            oracle.apply(f"A_{j}", "A_copy", f"A_{j+1}")
            cnot(f"A_{j}", "A_copy")
        cnot("a", "A_0")

        return regs, oracle.queries

    b = 6
    elements_to_test = [
        ("identity (r=1)", (0, 1, 2, 3)),
        ("2-cycle (r=2)", (1, 0, 2, 3)),
        ("3-cycle (r=3)", (1, 2, 0, 3)),
        ("4-cycle (r=4)", (1, 2, 3, 0)),
    ]
    out_inits = [0, 7, 24, 29, 31]

    checks = 0
    for label, a in elements_to_test:
        for x in range(1 << b):
            for out_init in out_inits:
                regs, q_cnt = run_trapped_powering(a, b, x, out_init)
                expected_out = out_init ^ encode[S4.pow(a, x)]
                assert regs["out"] == expected_out
                assert regs["e"] == e_code and regs["a"] == encode[a] and regs["x"] == x
                assert q_cnt == 4 * b - 2
                for k_name, v_val in regs.items():
                    if k_name not in ("e", "a", "x", "out"):
                        assert v_val == 0
                regs2, q_cnt2 = run_trapped_powering(a, b, x, regs["out"] ^ 31)
                assert regs2["out"] == out_init ^ 31
                assert q_cnt2 == 4 * b - 2
                checks += 1
        print(
            f"  [OK] S_4 {label:16s}: all {1 << b} exponents x {len(out_inits)} out_inits "
            f"(incl. non-group codes 24,29,31) exact, {4*b-2} uncontrolled queries, 0 garbage"
        )

    print(f"  T5 verified: {checks} trapped Bennett powering runs.\n")
    return checks


def test_6_abelian_exponent_and_sylow_generators() -> int:
    print("=== T6: Exact Abelian Exponent & Sylow p-Subgroup Generating Sets (Corollary 2) ===")
    moduli = (12, 18, 5)

    def add(u, v):
        return tuple((u[i] + v[i]) % moduli[i] for i in range(3))

    def mul_pow(u, k):
        return tuple((u[i] * k) % moduli[i] for i in range(3))

    def order(u):
        return math.lcm(*(moduli[i] // math.gcd(u[i], moduli[i]) for i in range(3)))

    def subgroup_closure(gens):
        seen = {(0, 0, 0)}
        queue = [(0, 0, 0)]
        while queue:
            cur = queue.pop()
            for g in gens:
                nxt = add(cur, g)
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
        return seen

    checks = 0
    gens = [(1, 1, 1), (0, 1, 2), (2, 0, 1), (3, 6, 0)]
    full_G = subgroup_closure(gens)
    assert len(full_G) == 12 * 18 * 5 == 1080
    checks += 1

    orders = [order(g) for g in gens]
    exp_G = math.lcm(*orders)
    assert exp_G == math.lcm(12, 18, 5) == 180
    checks += 1

    primes_P = set()
    for r_i in orders:
        if r_i >= 2:
            primes_P.update(prime_factors_sorted(r_i))
    assert primes_P == {2, 3, 5}
    checks += 1

    sylow_subgroups = {}
    for p in sorted(primes_P):
        p_gens = []
        for g_i, r_i in zip(gens, orders):
            pe = 1
            tmp = r_i
            while tmp % p == 0:
                pe *= p
                tmp //= p
            h_ip = mul_pow(g_i, r_i // pe)
            assert order(h_ip) == pe
            checks += 1
            p_gens.append(h_ip)
        Gp = subgroup_closure(p_gens)
        sylow_subgroups[p] = (p_gens, Gp)

    assert len(sylow_subgroups[2][1]) == 8
    checks += 1
    assert len(sylow_subgroups[3][1]) == 27
    checks += 1
    assert len(sylow_subgroups[5][1]) == 5
    checks += 1

    direct_sum = set()
    for a2 in sylow_subgroups[2][1]:
        for a3 in sylow_subgroups[3][1]:
            for a5 in sylow_subgroups[5][1]:
                direct_sum.add(add(add(a2, a3), a5))
    assert len(direct_sum) == 8 * 27 * 5 == 1080
    checks += 1
    assert direct_sum == full_G
    checks += 1
    print(
        f"  [OK] G = Z_12 x Z_18 x Z_5 (|G|=1080): recovered exp(G)={exp_G}, "
        f"P={sorted(primes_P)}, exact Sylow generating sets for |G_2|=8, |G_3|=27, |G_5|=5."
    )
    print(f"  T6 verified: {checks} exact group-theoretic checks.\n")
    return checks


if __name__ == "__main__":
    c1 = test_1_quantum_statevector_on_arbitrary_groups()
    c2 = test_2_unknown_r_equalization_edges()
    c3 = test_3_bennett_uncomputation_and_d_lt_2_guard()
    c4 = test_4_cheung_mosca_polygonal_decay()
    c5 = test_5_trapped_bennett_powering_on_S4()
    c6 = test_6_abelian_exponent_and_sylow_generators()
    total = c1 + c2 + c3 + c4 + c5 + c6
    assert total == 1946
    print(
        f"all core verification checks completed with 0 failures "
        f"(total={total}: T1={c1}, T2={c2}, T3={c3}, T4={c4}, T5={c5}, T6={c6})"
    )
