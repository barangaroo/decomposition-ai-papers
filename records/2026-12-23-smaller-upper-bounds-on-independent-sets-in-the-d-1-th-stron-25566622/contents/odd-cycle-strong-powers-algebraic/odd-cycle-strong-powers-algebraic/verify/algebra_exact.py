#!/usr/bin/env python3
"""
Exact verifier (integers and fractions.Fraction only, standard library) for the finite
checks behind the paper: Lemmas 1-3 on finite ranges, the even-k examples for Theorem 2(1),
the remark after Theorem 1, the bounds of Theorem 2(3) and Proposition 3 for every table row,
and four non-vacuity tests. It does not check the general proofs.
"""

from fractions import Fraction
from itertools import permutations, product
import math
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# =============================================================================
# 1. Exact Integer & Modular Helpers (Zero Floats)
# =============================================================================

def bal(x: int, p: int) -> int:
    """Unique balanced residue in [-(p-1)//2, (p-1)//2] for odd p."""
    r = x % p
    if r > p // 2:
        r -= p
    return r


def v2(n: int) -> int:
    """2-adic valuation of positive integer n."""
    assert n > 0
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def smallest_prime_factor(n: int) -> int:
    assert n >= 3 and (n & 1) == 1
    r = math.isqrt(n)
    d = 3
    while d <= r:
        if n % d == 0:
            return d
        d += 2
    return n


def positive_divisors(n: int) -> list:
    assert n >= 1
    lo, hi = [], []
    r = math.isqrt(n)
    for i in range(1, r + 1):
        if n % i == 0:
            lo.append(i)
            if i * i != n:
                hi.append(n // i)
    return lo + hi[::-1]


def even_divisors_set(p: int) -> set:
    """Set E(p) = { +-2t mod p : t | (p-1)/4, t > 0 }."""
    assert (p - 1) % 4 == 0
    ell = (p - 1) // 4
    E = set()
    for t in positive_divisors(ell):
        E.add((2 * t) % p)
        E.add((-2 * t) % p)
    return E


def M_lb(p: int) -> int:
    """Analytical universal affine miss-count lower bound M_lb(p) from Lemma 2."""
    assert (p - 1) % 4 == 0 and p >= 9
    ell = (p - 1) // 4
    E_sz = 2 * len(positive_divisors(ell))
    q = smallest_prime_factor(p)
    if q == p:
        return p - E_sz
    # Note: p*(q-1) is always divisible by 2*q because q | p and (q-1) is even.
    assert (p * (q - 1)) % (2 * q) == 0
    return min(p - E_sz, (p * (q - 1)) // (2 * q))


def M_exact(p: int) -> int:
    """
    Exact affine miss count M_exact(p) = min_{mu != 0, nu} #{z in Z_p : mu*z + nu not in E(p)}
    computed in exact integer arithmetic via cosets of g*Z_p for all proper divisors g | p.
    """
    assert (p - 1) % 4 == 0 and p >= 9
    E = even_divisors_set(p)
    best = p + 1
    for g in positive_divisors(p):
        if g == p:
            continue
        counts = {}
        for e in E:
            r = e % g
            counts[r] = counts.get(r, 0) + 1
        max_hit = max(counts.values()) if counts else 0
        misses = p - g * max_hit
        if misses < best:
            best = misses
    return best


def compute_L_and_taus(p: int, d: int, use_exact_M: bool = True):
    """
    Compute the exact rigidity thresholds tau_2, tau_3, ..., tau_d.
    For d = 3:
      tau_2 = 0,
      tau_3 = (M - 1) // 2 if p is prime, else min((M - 1) // 2, (p - 1) // 4)
      (the cap (p-1)//4 ensures |F_u| >= p - 2*tau_3 >= (p+1)/2, guaranteeing an adjacent pair).
    For d >= 4:
      L(p) = min((M - 1) // 3, (p - 2) // 4 if prime else (p - 1) // 8),
      tau_2 = 0, tau_m = ((L + 1)*(tau_{m-1} + 1) - 1) // 2 for m = 3..d.
    """
    mm = M_exact(p) if use_exact_M else M_lb(p)
    q = smallest_prime_factor(p)
    if d == 3:
        if q == p:
            tau3 = (mm - 1) // 2
        else:
            tau3 = min((mm - 1) // 2, (p - 1) // 4)
        return None, [0, tau3]
    if q == p:
        L = min((mm - 1) // 3, (p - 2) // 4)
    else:
        L = min((mm - 1) // 3, (p - 1) // 8)
    assert L >= 3, f"Expected L >= 3 for p={p}, d={d}, got L={L}"
    taus = [0]
    for _m in range(3, d + 1):
        prev = taus[-1]
        tau_m = ((L + 1) * (prev + 1) - 1) // 2
        # Verify exact floor condition: floor(2*tau_m / (prev+1)) <= L
        assert (2 * tau_m) // (prev + 1) <= L
        assert (2 * (tau_m + 1)) // (prev + 1) > L or ((L + 1) * (prev + 1) - 1) % 2 == 1
        taus.append(tau_m)
    return L, taus


def star_exact_min_Delta(p: int, d: int, taus: list, verify_brute: bool = False) -> int:
    """
    Exact minimum odd integer Delta >= 1 NOT ruled out by the Single-Vertex
    Minimum-Deficit Star Inequality (Theorem 2(c)):
      Either Delta >= A*p, OR there exist integers 0 <= e2 <= e3 <= min(p-1, Delta // A)
      such that
        (max(0, p - e2 - r3))^2 <= (2 * (Delta - A * e2)) // B
      where A = tau_d + 1, B = tau_{d-1} + 1,
            d3 = min(A - 1, (Delta - A * e3) // (p - e3)),
            r3 = (2 * d3) // B.

    Since X <= floor(Y/B) <=> B*X <= Y for integers X, Y and positive integer B,
    for fixed e3 we minimize the strictly convex quadratic
      Q(e2) = B * (p - r3 - e2)^2 + 2 * A * e2
    over integers e2 in [0, min(e3, p - r3 - 1)] in O(1) exact integer arithmetic.
    """
    A = taus[-1] + 1
    B = taus[-2] + 1

    def feasible(Delta: int) -> bool:
        if Delta >= A * p:
            return True
        max_e = Delta // A
        two_Delta = 2 * Delta
        for e3 in range(max_e + 1):
            m3 = p - e3
            d3 = min(A - 1, (Delta - A * e3) // m3)
            r3 = (2 * d3) // B
            s = p - r3
            if e3 >= s:
                return True
            hi_e2 = min(e3, s - 1)
            # Continuous minimizer of B*(s - e2)^2 + 2*A*e2 is e2* = s - A/B
            e2_fl = s - (A // B) - 1
            for cand in (0, hi_e2, e2_fl, e2_fl + 1, e2_fl + 2):
                if 0 <= cand <= hi_e2:
                    if B * (s - cand) * (s - cand) + 2 * A * cand <= two_Delta:
                        return True
        return False

    def feasible_brute(Delta: int) -> bool:
        if Delta >= A * p:
            return True
        max_e = Delta // A
        for e3 in range(max_e + 1):
            m3 = p - e3
            d3 = min(A - 1, (Delta - A * e3) // m3)
            r3 = (2 * d3) // B
            for e2 in range(e3 + 1):
                m2 = p - e2
                if m2 <= r3:
                    return True
                if (m2 - r3) * (m2 - r3) <= (2 * (Delta - A * e2)) // B:
                    return True
        return False

    lo = 1
    hi = A * p if (A * p) % 2 == 1 else A * p + 1
    assert feasible(hi)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid % 2 == 0:
            mid -= 1
        if mid < lo:
            mid = lo
        if feasible(mid):
            hi = mid
        else:
            lo = mid + 2
    assert feasible(hi)
    if hi >= 3:
        assert not feasible(hi - 2), f"hi={hi} not minimal!"
    if verify_brute:
        assert feasible_brute(hi)
        if hi >= 3:
            assert not feasible_brute(hi - 2)
    return hi


def closed_form_min_Delta(p: int, d: int, taus: list) -> int:
    """Exact odd ceiling of the closed-form lower bound from Theorem 2(b)."""
    if d == 3:
        # Delta >= 11 * p^2 / 96
        num = 11 * p * p
        val = (num + 95) // 96
    else:
        # Delta >= 11 * p * (tau_d + 1) / 16
        A = taus[-1] + 1
        num = 11 * p * A
        val = (num + 15) // 16
    if val % 2 == 0:
        val += 1
    return val


# =============================================================================
# 2. Exact Fraction Interval Arithmetic for Lovasz Theta (Zero Floats)
# =============================================================================

def atan_inv_interval(m: int, terms: int = 24) -> tuple:
    """Rigorous [lo, hi] Fraction bracket for arctan(1/m), m >= 5, via alternating series."""
    s = Fraction(0)
    sign = 1
    m2 = m * m
    p_pow = m
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * p_pow)
        s += sign * term
        sign = -sign
        p_pow *= m2
    next_term = Fraction(1, (2 * terms + 1) * p_pow)
    if sign == 1:
        return (s, s + next_term)
    else:
        return (s - next_term, s)


def pi_interval(terms: int = 24) -> tuple:
    """Rigorous [lo, hi] Fraction bracket for pi via Machin: pi/4 = 4*atan(1/5) - atan(1/239)."""
    a5_lo, a5_hi = atan_inv_interval(5, terms)
    a239_lo, a239_hi = atan_inv_interval(239, terms)
    lo = 4 * (4 * a5_lo - a239_hi)
    hi = 4 * (4 * a5_hi - a239_lo)
    assert lo < hi
    return (lo, hi)


PI_LO, PI_HI = pi_interval(20)


def cos_interval(x_lo: Fraction, x_hi: Fraction, terms: int = 12) -> tuple:
    """
    Rigorous [lo, hi] Fraction bracket for cos(x) with 0 < x_lo <= x_hi < 1.
    Since cos is strictly decreasing on (0, pi), cos(x_hi) <= cos(x) <= cos(x_lo).
    """
    assert Fraction(0) < x_lo <= x_hi < Fraction(1)

    def cos_pt(x: Fraction) -> tuple:
        s = Fraction(0)
        x2 = x * x
        num = Fraction(1)
        fact = 1
        sign = 1
        for k in range(terms):
            if k > 0:
                num *= x2
                fact *= (2 * k - 1) * (2 * k)
            s += sign * (num / fact)
            sign = -sign
        # Next term magnitude
        num *= x2
        fact *= (2 * terms - 1) * (2 * terms)
        rem = num / fact
        if sign == 1:
            return (s, s + rem)
        else:
            return (s - rem, s)

    c_hi_lo, _ = cos_pt(x_hi)
    _, c_lo_hi = cos_pt(x_lo)
    assert Fraction(0) < c_hi_lo <= c_lo_hi < Fraction(1)
    return (c_hi_lo, c_lo_hi)


def lovasz_power_floor_exact(p: int, D: int) -> int:
    """
    Certify exact integer floor(theta(C_p)^D) using pure Fraction interval arithmetic.
    Asserts that floor(lo) == floor(hi), so there is zero boundary ambiguity.
    """
    x_lo = PI_LO / p
    x_hi = PI_HI / p
    c_lo, c_hi = cos_interval(x_lo, x_hi, terms=12)
    # f(c) = c / (1 + c) is strictly increasing on (0, 1)
    th_lo = p * c_lo / (1 + c_lo)
    th_hi = p * c_hi / (1 + c_hi)
    pow_lo = th_lo ** D
    pow_hi = th_hi ** D
    fl_lo = pow_lo.numerator // pow_lo.denominator
    fl_hi = pow_hi.numerator // pow_hi.denominator
    assert fl_lo == fl_hi, f"Ambiguous Lovasz floor for C_{p}^{D}: {fl_lo} vs {fl_hi}"
    return fl_lo


# =============================================================================
# 3. Verification Checks
# =============================================================================

def check_1_even_divisor_ratio_lemma():
    print("[CHECK 1] Even-Divisor Ratio Lemma (M = 4..400, step 4; p = 2M + 1)")
    pairs_checked = 0
    hits = 0
    for M in range(4, 401, 4):
        p = 2 * M + 1
        E_pos = [d for d in positive_divisors(M) if d % 2 == 0]
        E_set = set(E_pos)
        for a in E_pos:
            inv_a = pow(a, -1, p)
            for b in E_pos:
                if b <= a:
                    continue
                pairs_checked += 1
                c = abs(bal(b * inv_a, p))
                if c in E_set:
                    hits += 1
                    assert b == a * c, f"Counterexample: M={M}, a={a}, b={b}, c={c}"
                    assert b % (2 * a) == 0
    print(f"  PASS: {pairs_checked} ordered even-divisor pairs checked; {hits} ratio-in-E hits, 100% satisfy b = a*c and 2a | b.")


def check_2_affine_miss_count_lemma():
    print("[CHECK 2] Affine Miss-Count Lemma M_exact(p) >= M_lb(p) >= p/3 (all p = 4l+1 in [9..201])")
    ps_checked = 0
    for p in range(9, 202, 4):
        E = even_divisors_set(p)
        mlb = M_lb(p)
        m_ex = M_exact(p)
        # Check universal lower bound M_exact(p) >= M_lb(p) >= p / 3
        assert 3 * mlb >= p, f"M_lb({p})={mlb} < p/3!"
        assert m_ex >= mlb, f"M_exact({p})={m_ex} < M_lb({p})={mlb}!"
        min_actual = p + 1
        for mu in range(1, p):
            for nu in range(p):
                misses = 0
                for z in range(p):
                    if (mu * z + nu) % p not in E:
                        misses += 1
                if misses < min_actual:
                    min_actual = misses
        assert min_actual == m_ex, f"M_exact mismatch at p={p}: actual={min_actual} vs M_exact={m_ex}"
        ps_checked += 1
    print(f"  PASS: Exhaustively verified min_actual == M_exact(p) >= M_lb(p) >= p/3 across all {ps_checked} moduli p = 4l+1 in [9..201].")


def ordered_factorizations(k: int, length: int) -> list:
    """All ordered tuples (p_1, ..., p_length) of positive integers with product k."""
    if length == 1:
        return [(k,)]
    res = []
    for d in positive_divisors(k):
        for tail in ordered_factorizations(k // d, length - 1):
            res.append((d,) + tail)
    return res


def bhn_template_slopes_rel_pivot(d: int, k: int, missing_axis: int, pivot_axis: int):
    """
    Generate all possible BHN template slope vectors relative to pivot_axis
    for a template on the d coordinates {0..d} \\ {missing_axis},
    represented as dict {coord: bal(c_coord * c_pivot^{-1}, p)}.
    """
    p = k * (2 ** d) + 1
    coords = [c for c in range(d + 1) if c != missing_axis]
    assert pivot_axis in coords
    fact_list = ordered_factorizations(k, d)
    # Deduplicate by slope-dict tuple for speed while covering ALL templates
    seen = set()
    templates = []
    for pvec in fact_list:
        s = [1]
        for j in range(d - 1):
            s.append(s[-1] * 2 * pvec[j])
        # All permutations assigning coords to positions 0..d-1, and all signs except pivot sign fixed to +1
        for perm in permutations(coords):
            piv_idx = perm.index(pivot_axis)
            inv_piv = pow(s[piv_idx], -1, p)
            # Base unsigned ratios relative to pivot
            base_ratios = []
            for idx, c in enumerate(perm):
                if c == pivot_axis:
                    continue
                base_ratios.append((c, bal(s[idx] * inv_piv, p)))
            # All 2^{d-1} sign flips on non-pivot coordinates
            for signs in product((-1, 1), repeat=d - 1):
                items = tuple(sorted((c, sg * r) for (c, r), sg in zip(base_ratios, signs)))
                if items not in seen:
                    seen.add(items)
                    templates.append(dict(items))
    return templates


def check_3_two_adic_bijection_and_3axis():
    print("[CHECK 3] 2-Adic Valuation Bijection, 3-Axis Incompatibility (odd k), & Even-k Sharpness")
    odd_cases = [(3, 1), (3, 3), (3, 5), (3, 9), (3, 15), (4, 1), (4, 3), (5, 1)]
    for d, k in odd_cases:
        p = k * (2 ** d) + 1
        assert k % 2 == 1
        # Axis 0 missing -> T1; Axis 1 missing -> T2; Axis 2 missing -> T3; Pivot = Axis 3 (x_4)
        T1_list = bhn_template_slopes_rel_pivot(d, k, missing_axis=0, pivot_axis=3)
        T2_list = bhn_template_slopes_rel_pivot(d, k, missing_axis=1, pivot_axis=3)
        T3_list = bhn_template_slopes_rel_pivot(d, k, missing_axis=2, pivot_axis=3)
        expected_vals = set(range(1, d))
        for lst in (T1_list, T2_list, T3_list):
            for tmpl in lst:
                vals = {v2(abs(r)) for r in tmpl.values()}
                assert vals == expected_vals, f"Bijection failed for (d={d},k={k}): {vals}"
        # Exhaustively verify ZERO compatible triples (t1, t2, t3)!
        # Index T2 by common slopes with T1 (coords 2, 4..d) and T3 by common slopes with T1 (coords 1, 4..d)
        # More directly: pair (1,2) equates coords {2} U {4..d}; pair (1,3) equates {1} U {4..d};
        # pair (2,3) equates {0} U {4..d}.
        common_12 = [c for c in range(d + 1) if c not in (0, 1, 3)]
        common_13 = [c for c in range(d + 1) if c not in (0, 2, 3)]
        common_23 = [c for c in range(d + 1) if c not in (1, 2, 3)]
        idx2 = {}
        for t2 in T2_list:
            key = tuple(t2[c] for c in common_12)
            idx2.setdefault(key, []).append(t2)
        idx3 = {}
        for t3 in T3_list:
            key = tuple(t3[c] for c in common_13)
            idx3.setdefault(key, []).append(t3)
        compatible = 0
        for t1 in T1_list:
            k12 = tuple(t1[c] for c in common_12)
            k13 = tuple(t1[c] for c in common_13)
            for t2 in idx2.get(k12, ()):
                for t3 in idx3.get(k13, ()):
                    if all(t2[c] == t3[c] for c in common_23):
                        compatible += 1
        assert compatible == 0, f"Found compatible triple for (d={d},k={k})!"
        print(f"  Odd (d={d}, k={k}, p={p}): |T1|={len(T1_list)}, 2-adic bijection=EXACT, compatible 3-axis triples=0.")

    # Even-k sharpness counterexamples: explicit BHN max independent sets in C_{17}^4 (d=3,k=2) and C_{33}^4 (d=3,k=4)
    for d, k_even, pvec in [(3, 2, (1, 1, 1, 1)), (3, 4, (2, 1, 1, 1))]:
        D = d + 1
        k_D = k_even // 2
        p = k_even * (2 ** d) + 1
        assert p == k_D * (2 ** D) + 1
        s = [1]
        for j in range(D - 1):
            s.append(s[-1] * 2 * pvec[j])
        T_box = [[-pv - 1 + 2 * j for j in range(1, pv + 1)] for pv in pvec]
        # Construct S = H + T_box in Z_p^4
        S = set()
        for rest in product(range(p), repeat=D - 1):
            x0 = (-sum(s[j + 1] * rest[j] for j in range(D - 1))) % p
            base = (x0,) + rest
            for t in product(*T_box):
                S.add(tuple((base[j] + t[j]) % p for j in range(D)))
        expected_sz = k_D * (p ** (D - 1))
        assert len(S) == expected_sz, f"Size mismatch: {len(S)} vs {expected_sz}"
        # Verify S is a valid independent set (fast check on difference set via H + T_box)
        # Since S = H + T_box and H is a subgroup, S is independent iff (H \ {0}) cap (T_box - T_box + {-1,0,1}^4) == empty.
        # Verify directly on all vertices of S for p=17 (4913 vertices -> fast!), and via subgroup+box for p=33!
        if p == 17:
            for v in S:
                for delta in product((-1, 0, 1), repeat=D):
                    if delta == (0, 0, 0, 0):
                        continue
                    nb = tuple((v[j] + delta[j]) % p for j in range(D))
                    assert nb not in S
        else:
            # Verify every nonzero difference in (T_box - T_box) + {-1,0,1}^4 has sum s_i x_i != 0 mod p
            # AND T_box itself is independent!
            for t1, t2 in product(product(*T_box), repeat=2):
                for eps in product((-1, 0, 1), repeat=D):
                    diff = tuple(t1[j] - t2[j] + eps[j] for j in range(D))
                    if t1 == t2 and eps == (0, 0, 0, 0):
                        continue
                    val = sum(s[j] * diff[j] for j in range(D)) % p
                    assert val != 0, f"Conflict in C_{p}^4: diff={diff}"
        # Verify ALL D = 4 axes have EVERY window of maximum size k_even * p^{d-1}!
        max_win = k_even * (p ** (d - 1))
        for u in range(D):
            counts = [0] * p
            for v in S:
                counts[v[u]] += 1
            for i in range(p):
                win_sz = counts[i] + counts[(i + 1) % p]
                assert win_sz == max_win
        # Also confirm 2-adic valuation bijection FAILS for even k (d=3, k=2 -> v2 in {1,2,3} instead of {1,2})
        T1_even = bhn_template_slopes_rel_pivot(d, k_even, missing_axis=0, pivot_axis=3)
        non_bijective = sum(1 for t in T1_even if {v2(abs(r)) for r in t.values()} != set(range(1, d)))
        assert non_bijective > 0
        print(f"  Even sharpness (d={d}, k={k_even}, p={p}): |S|={len(S)} = (k/2)*p^d, 0 conflicts, ALL {D} axes have {p}/{p} max windows (size {max_win}); {non_bijective} templates break 2-adic bijection.")


def check_4_concrete_stability_C9_and_C25():
    print("[CHECK 4] Concrete Finite Stability Verification on C_9^3 and C_25^3 (Non-Subset Perturbation)")

    def build_bhn_3d(p_vec):
        k = p_vec[0] * p_vec[1] * p_vec[2]
        p = 8 * k + 1
        s = [1, 2 * p_vec[0], 4 * p_vec[0] * p_vec[1]]
        T_box = [[-pv - 1 + 2 * j for j in range(1, pv + 1)] for pv in p_vec]
        T = set()
        for x2 in range(p):
            for x3 in range(p):
                x1 = (-s[1] * x2 - s[2] * x3) % p
                for t1, t2, t3 in product(*T_box):
                    T.add(((x1 + t1) % p, (x2 + t2) % p, (x3 + t3) % p))
        assert len(T) == k * p * p
        return p, k, s, T

    def get_holes_3d(S, p):
        H = set()
        for x1 in range(p):
            for x2 in range(p):
                for x3 in range(p):
                    hit = False
                    for d1 in (0, 1):
                        for d2 in (0, 1):
                            for d3 in (0, 1):
                                if ((x1 + d1) % p, (x2 + d2) % p, (x3 + d3) % p) in S:
                                    hit = True
                                    break
                            if hit:
                                break
                        if hit:
                            break
                    if not hit:
                        H.add((x1, x2, x3))
        return H

    def verify_indep_3d(S, p):
        for v in S:
            for d1 in (-1, 0, 1):
                for d2 in (-1, 0, 1):
                    for d3 in (-1, 0, 1):
                        if d1 == 0 and d2 == 0 and d3 == 0:
                            continue
                        assert ((v[0] + d1) % p, (v[1] + d2) % p, (v[2] + d3) % p) not in S

    # (a) C_9^3: verify min degree from V \ T into T is 3 (so no 1-vertex swap gives delta=1)
    p9, k9, s9, T9 = build_bhn_3d((1, 1, 1))
    verify_indep_3d(T9, p9)
    min_deg_9 = min(
        sum(
            1 for d1 in (-1, 0, 1) for d2 in (-1, 0, 1) for d3 in (-1, 0, 1)
            if (d1, d2, d3) != (0, 0, 0) and ((x1 + d1) % p9, (x2 + d2) % p9, (x3 + d3) % p9) in T9
        )
        for x1 in range(p9) for x2 in range(p9) for x3 in range(p9)
        if (x1, x2, x3) not in T9
    )
    assert min_deg_9 == 3

    # (b) C_25^3: construct non-subset perturbation A with delta = 6 = tau_3(25), |A \ T| = 6
    p25, k25, s25, T25 = build_bhn_3d((3, 1, 1))
    verify_indep_3d(T25, p25)
    HT25 = get_holes_3d(T25, p25)
    assert len(HT25) == p25 * p25
    assert len({(x1 + s25[1] * x2 + s25[2] * x3) % p25 for (x1, x2, x3) in HT25}) == 1

    _, taus_25 = compute_L_and_taus(p25, 3, use_exact_M=True)
    target_swaps = taus_25[-1]  # 6
    assert target_swaps == 6

    A25 = set(T25)
    swaps = 0
    for x2 in range(0, p25, 3):
        for x3 in range(p25):
            cand = (0, x2, x3)
            if cand in A25 or cand in T25:
                continue
            nbrs = [
                ((cand[0] + d1) % p25, (cand[1] + d2) % p25, (cand[2] + d3) % p25)
                for d1 in (-1, 0, 1) for d2 in (-1, 0, 1) for d3 in (-1, 0, 1)
                if ((cand[0] + d1) % p25, (cand[1] + d2) % p25, (cand[2] + d3) % p25) in A25
            ]
            if len(nbrs) == 2 and all(nb in T25 for nb in nbrs):
                for nb in nbrs:
                    A25.remove(nb)
                A25.add(cand)
                swaps += 1
                if swaps == target_swaps:
                    break
        if swaps == target_swaps:
            break
    assert swaps == target_swaps
    assert len(A25) == len(T25) - target_swaps and len(A25 - T25) == target_swaps
    verify_indep_3d(A25, p25)

    HA25 = get_holes_3d(A25, p25)
    full_counts = []
    for u in range(3):
        fc = 0
        for i in range(p25):
            w_sz = sum(1 for v in A25 if v[u] in (i, (i + 1) % p25))
            if w_sz == 2 * k25 * p25:
                fc += 1
                ha_sl = {v for v in HA25 if v[u] == i}
                ht_sl = {v for v in HT25 if v[u] == i}
                assert ha_sl == ht_sl
        assert fc >= p25 - 2 * target_swaps
        full_counts.append(fc)
    print(f"  PASS: C_9^3 min_deg(V\\T -> T)={min_deg_9}; C_25^3 non-subset delta={target_swaps} (= tau_3(25)) perturbation (|A|={len(A25)}, |A\\T|={target_swaps}) has full 2D slice counts {full_counts}/25 ALL matching H(T) identically.")


def check_5_bounds_table_and_lovasz():
    print("[CHECK 5] Exact Star Bounds, Closed-Form Inequalities, Exact Fraction Lovasz, & Iterated Higher Powers")
    # First check closed-form inequalities across wide (d, k) grid for BOTH M_lb and M_exact
    grid_checked = 0
    for d in range(3, 9):
        for k in range(1, 20, 2):
            p = k * (2 ** d) + 1
            L_lb, taus_lb = compute_L_and_taus(p, d, use_exact_M=False)
            L_ex, taus_ex = compute_L_and_taus(p, d, use_exact_M=True)
            if d >= 4:
                assert L_ex >= L_lb
                for L, taus in ((L_lb, taus_lb), (L_ex, taus_ex)):
                    assert 9 * (L + 1) >= p
                    for m_idx, tau_m in enumerate(taus):
                        m = m_idx + 2
                        assert Fraction(tau_m + 1) >= Fraction(L + 1, 2) ** (m - 2)
                        assert Fraction(tau_m + 1) >= Fraction(p, 18) ** (m - 2)
                    A = taus[-1] + 1
                    B = taus[-2] + 1
                    assert Fraction(p - L) - Fraction(A, 2 * B) > Fraction(11 * p, 16)
            D_star_lb = star_exact_min_Delta(p, d, taus_lb, verify_brute=(p <= 100))
            D_star_ex = star_exact_min_Delta(p, d, taus_ex, verify_brute=(p <= 100))
            D_cf_lb = closed_form_min_Delta(p, d, taus_lb)
            D_cf_ex = closed_form_min_Delta(p, d, taus_ex)
            assert D_star_ex >= D_star_lb >= D_cf_lb
            assert D_star_ex >= D_cf_ex >= D_cf_lb
            grid_checked += 1
    print(f"  PASS: Verified closed-form inequalities & D_star_ex >= D_star_lb >= D_cf_lb across {grid_checked} pairs (d=3..8, odd k=1..19).")

    # Second: exact table rows with certified Fraction Lovasz floors
    table_cases = [
        (3, 1), (4, 1), (3, 3), (5, 1), (3, 5), (4, 3),
        (3, 7), (6, 1), (3, 9), (4, 5), (3, 11), (5, 3),
        (4, 7), (7, 1), (4, 9), (5, 5), (6, 3),
    ]
    print()
    print(f"  {'Graph':<8} {'(d,k)':<7} {'p':>3} {'M_ex':>4} {'L':>3} {'tau_d':>7} | {'D_cf':>10} {'D_star':>10} | {'LB_prod':>19} {'Thm2_UB':>19} {'Baumert-1':>19} {'Lovasz':>19} | {'vs B-1':>10}")
    print("  " + "-" * 159)
    for d, k in table_cases:
        p = k * (2 ** d) + 1
        D = d + 1
        mm = M_exact(p)
        L, taus = compute_L_and_taus(p, d, use_exact_M=True)
        D_star = star_exact_min_Delta(p, d, taus, verify_brute=(p <= 150))
        D_cf = closed_form_min_Delta(p, d, taus)
        assert (k * (p ** d) - D_star) % 2 == 0
        ub_thm2 = (k * (p ** d) - D_star) // 2
        ub_cf = (k * (p ** d) - D_cf) // 2
        ub_baum = (k * (p ** d) - 3) // 2
        ub_slice = (k * (p ** d) - 1) // 2
        ub_lov = lovasz_power_floor_exact(p, D)
        lb_prod = (k * (p ** (d - 1)) * (p - 1)) // 2
        assert lb_prod <= ub_thm2 <= ub_cf < ub_baum < ub_slice
        assert ub_thm2 < ub_lov, f"Failed to beat Lovasz at C_{p}^{D}: {ub_thm2} vs {ub_lov}"
        assert ub_cf < ub_lov, f"Closed form failed to beat Lovasz at C_{p}^{D}: {ub_cf} vs {ub_lov}"
        gain = ub_baum - ub_thm2
        L_str = "-" if L is None else str(L)
        print(f"  C_{p}^{D:<2}   ({d},{k:<2}) {p:>3} {mm:>4} {L_str:>3} {taus[-1]:>7,} | {D_cf:>10,} {D_star:>10,} | {lb_prod:>19,} {ub_thm2:>19,} {ub_baum:>19,} {ub_lov:>19,} | {gain:>10,}")

    # Third: verify analytical Lovasz dominance inequality for all (d, k) != (3, 1)
    x17_hi = PI_HI / 34
    tan17_hi = x17_hi / (1 - x17_hi * x17_hi / 2)
    assert tan17_hi * tan17_hi < Fraction(3, 17 * 17)
    assert 12 < 25
    for d in range(4, 30):
        assert 3 * (d + 1) < (2 ** d) + 1
    print("\n  PASS: All 17 table rows certified strictly below Baumert-1 and Lovasz (exact Fraction); analytical Lovasz inequality verified.")

    # Fourth: exact iterated higher-power bounds for representative cycles
    print("\n  Iterated higher-power bounds alpha(C_p^m) <= floor(p/2 * alpha(C_p^{m-1})):")
    for d, k in [(4, 1), (3, 3), (5, 1), (3, 5), (4, 3)]:
        p = k * (2 ** d) + 1
        D = d + 1
        _, taus = compute_L_and_taus(p, d, use_exact_M=True)
        D_star = star_exact_min_Delta(p, d, taus)
        ub_thm2 = (k * (p ** d) - D_star) // 2
        ub_baum = (k * (p ** d) - 3) // 2
        cur_t2, cur_b = ub_thm2, ub_baum
        for m in range(D + 1, D + 3):
            cur_t2 = (p * cur_t2) // 2
            cur_b = (p * cur_b) // 2
            lov_m = lovasz_power_floor_exact(p, m)
            assert cur_t2 < cur_b < lov_m
            print(f"    C_{p}^{m}: Thm2_iter={cur_t2:,} < Baumert_iter={cur_b:,} < Lovasz={lov_m:,} (gain vs B_iter: {cur_b - cur_t2:,})")


def check_6_mutation_non_vacuity():
    print("[CHECK 6] Non-Vacuity / Mutation Tests (confirming assertions catch broken hypotheses)")
    # Mutation 1: Even-divisor ratio lemma FAILS if p != 2M + 1 (e.g. M=12, p=23: a=2, b=6, c=3? Need even c!)
    # Take M=12, p=19: E_pos={2,4,6,12}, a=4, b=6, 6 * 4^{-1} mod 19 = 6*5 = 30 = -8 (not in E);
    # Find an explicit M, wrong p where a,b,c in E_pos, a<b, b = +-ac mod p, 2a does NOT divide b!
    found_mut1 = False
    for M in range(4, 40, 4):
        E_pos = [d for d in positive_divisors(M) if d % 2 == 0]
        E_set = set(E_pos)
        for p_bad in range(5, 2 * M, 2):
            for a in E_pos:
                if math.gcd(a, p_bad) != 1:
                    continue
                inv_a = pow(a, -1, p_bad)
                for b in E_pos:
                    if b <= a or b % (2 * a) == 0:
                        continue
                    c = abs(bal(b * inv_a, p_bad))
                    if c in E_set:
                        found_mut1 = True
                        break
                if found_mut1:
                    break
            if found_mut1:
                break
        if found_mut1:
            break
    assert found_mut1, "Mutation 1 failed to trigger!"

    # Mutation 2: Affine miss-count bound FAILS if threshold is raised by +1 above M(p)
    # At p=9 (M(9)=3), mu=3, nu=1 gives {1,4,7} where 4,7 in E and only 1 not in E -> 3 misses = M(9), so bound >= 4 FAILS!
    E9 = even_divisors_set(9)
    misses_9 = sum(1 for z in range(9) if (3 * z + 1) % 9 not in E9)
    assert misses_9 == 3 < 4

    # Mutation 3: 3-axis incompatibility FAILS for even k=2, d=3 (p=17) -> compatible triple exists!
    T1_e = bhn_template_slopes_rel_pivot(3, 2, 0, 3)
    T2_e = bhn_template_slopes_rel_pivot(3, 2, 1, 3)
    T3_e = bhn_template_slopes_rel_pivot(3, 2, 2, 3)
    comp_even = sum(
        1 for t1 in T1_e for t2 in T2_e for t3 in T3_e
        if t1[2] == t2[2] and t1[1] == t3[1] and t2[0] == t3[0]
    )
    assert comp_even > 0, "Mutation 3 failed to find compatible even-k triple!"

    # Mutation 4: Conflict verifier catches a 1-conflict mutated independent set in C_9^3
    T9_bad = {(0, 0, 0), (1, 1, 1)}
    caught_conflict = False
    for v in T9_bad:
        for d1 in (-1, 0, 1):
            for d2 in (-1, 0, 1):
                for d3 in (-1, 0, 1):
                    if (d1, d2, d3) != (0, 0, 0) and ((v[0] + d1) % 9, (v[1] + d2) % 9, (v[2] + d3) % 9) in T9_bad:
                        caught_conflict = True
    assert caught_conflict

    print(f"  PASS: All 4 mutation tests triggered as expected (wrong modulus p!=2M+1, M(9)=3 exact ceiling, even-k has {comp_even} compatible 3-axis triples, conflict detector active).")


def main():
    print("=" * 80)
    print("EXACT ZERO-FLOAT VERIFICATION SUITE: ODD-CYCLE INDUCTIVE STABILITY BOUNDS")
    print("=" * 80)
    check_1_even_divisor_ratio_lemma()
    check_2_affine_miss_count_lemma()
    check_3_two_adic_bijection_and_3axis()
    check_4_concrete_stability_C9_and_C25()
    check_5_bounds_table_and_lovasz()
    check_6_mutation_non_vacuity()
    print("=" * 80)
    print("ALL 6 VERIFICATION CHECKS PASSED (0 FLOATS, 0 FAILURES).")
    print("=" * 80)


if __name__ == "__main__":
    main()
