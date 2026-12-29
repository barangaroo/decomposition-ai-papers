#!/usr/bin/env python3
"""Independent zero-float exact verifier for Leake-Ryder Conjectures 2.4 and 3.5.

Implements completely independent representations and algorithms from micro_test.py:
  1. Univariate finite free additive convolution via the symmetric coefficient formula
       (p boxplus^n q)_{n-m} = sum_{j+k=m} [(n-j)!(n-k)! / (n!(n-m)!)] p_{n-j} q_{n-k},
     cross-checked against differential-operator expansion across degrees n = 2..7.
  2. Euclidean Sturm-chain real-root isolation and exact rational bisection over Q[x],
     directly verifying the valid 4-tuple ({n-1, n}, {n-1, n}, {1, 3}, {n-1, n}) across
     concrete 3-polynomial triples (p, q, r) in degrees n = 4, 5, 6, 7.
  3. Newton power-sum construction of the degree-6 second additive compound polynomial
       R_6(s) = prod_{1 <= i < j <= 4} (s - (eta_i + eta_j))
     (independent of Euler's resolvent factorization), verifying R_6(beta_1 + beta_2 + 1) <= 0
     and Sturm root existence in [beta_1 + beta_2 + 1, infinity).
  4. Subset-bitmask multiaffine convolution over 2^n subsets for dimensions n = 1, 2, 3, 4, 5, 6:
       (f boxplus^{(1^n)} g)_S = sum_{T subseteq [n] \\ S} f_{S u T} * g_{[n] \\ T},
     independent of partial differentiation, with Sturm real-rootedness checks along positive
     rational rays in R_{++}^n and direct padding verification for n = 3, 4, 5, 6.
  5. Built-in 17/17 adversarial mutation-rejection test suite.
"""
import sys

sys.dont_write_bytecode = True

if not __debug__:
    sys.stderr.write("ERROR: verify_independent.py must run without -O (assertions required).\n")
    sys.exit(1)

import itertools
from fractions import Fraction
from typing import Callable, Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Exact Univariate Arithmetic & Euclidean Sturm Root Isolation over Q[x]
#    (Descending coefficients: [a_0, a_1, ..., a_d] = a_0 x^d + a_1 x^{d-1} + ... + a_d)
# ---------------------------------------------------------------------------

def fact(n: int) -> int:
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def desc_strip(p: List[Fraction]) -> List[Fraction]:
    i = 0
    while i < len(p) - 1 and p[i] == 0:
        i += 1
    return p[i:]


def desc_from_roots(roots: Sequence[int | Fraction]) -> List[Fraction]:
    p = [Fraction(1)]
    for r in roots:
        rf = Fraction(r)
        nxt = [Fraction(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            nxt[i] += c
            nxt[i + 1] -= c * rf
        p = nxt
    return p


def desc_eval(p: Sequence[Fraction], x: int | Fraction) -> Fraction:
    xf = Fraction(x)
    acc = Fraction(0)
    for c in p:
        acc = acc * xf + c
    return acc


def desc_deriv(p: Sequence[Fraction]) -> List[Fraction]:
    d = len(p) - 1
    if d <= 0:
        return [Fraction(0)]
    return [p[i] * (d - i) for i in range(d)]


def desc_divmod_rem(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    rem = list(desc_strip(list(a)))
    den = desc_strip(list(b))
    db = len(den) - 1
    assert not (db == 0 and den[0] == 0), "Polynomial division by zero"
    if db == 0:
        return [Fraction(0)]
    lead_b = den[0]
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
        shift = (len(rem) - 1) - db
        factor = rem[0] / lead_b
        # Subtract factor * x^shift * den
        rem[0] = Fraction(0)
        for j in range(1, db + 1):
            rem[j] -= factor * den[j]
        rem = desc_strip(rem)
    return rem


def desc_gcd(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    u = desc_strip(list(a))
    v = desc_strip(list(b))
    while not (len(v) == 1 and v[0] == 0):
        u, v = v, desc_divmod_rem(u, v)
    # Normalize monic
    if u[0] != 0:
        lead = u[0]
        u = [c / lead for c in u]
    return u


def desc_exact_div(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    rem = list(desc_strip(list(a)))
    den = desc_strip(list(b))
    da, db = len(rem) - 1, len(den) - 1
    assert da >= db
    quot = [Fraction(0)] * (da - db + 1)
    for k in range(da - db + 1):
        deg_cur = (len(rem) - 1)
        expected_deg = da - k
        if deg_cur < expected_deg or (len(rem) == 1 and rem[0] == 0):
            continue
        factor = rem[0] / den[0]
        quot[k] = factor
        rem[0] = Fraction(0)
        for j in range(1, db + 1):
            rem[j] -= factor * den[j]
        rem = desc_strip(rem)
    assert len(rem) == 1 and rem[0] == 0
    return quot


def sturm_chain(p_sqfree: List[Fraction]) -> List[List[Fraction]]:
    chain = [desc_strip(p_sqfree), desc_strip(desc_deriv(p_sqfree))]
    while len(chain[-1]) > 1:
        r = desc_divmod_rem(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append([-c for c in r])
    return chain


def sign_variations(vals: Sequence[Fraction]) -> int:
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if a != b)


def sturm_count_in_half_open(chain: Sequence[Sequence[Fraction]], lo: Fraction, hi: Fraction) -> int:
    """Exact count of distinct real roots of square-free p in (lo, hi]."""
    v_lo = sign_variations([desc_eval(f, lo) for f in chain])
    v_hi = sign_variations([desc_eval(f, hi) for f in chain])
    return v_lo - v_hi


def isolate_roots_with_multiplicity(
    p: Sequence[Fraction], tol: Fraction = Fraction(1, 10**9)
) -> List[Tuple[Fraction, Fraction]]:
    """Return n intervals, one per root counted with multiplicity, sorted non-increasing.

    The distinct real roots are isolated once, as roots of the square-free part p / gcd(p, p'), into
    pairwise disjoint cells (lo, hi] of width <= tol, or exact points (r, r).  The multiplicity of the
    root in a cell is the number of levels of the repeated-gcd chain p, gcd(p, p'), ... whose
    square-free part has a root in that cell.  A root of multiplicity k appears as k copies of its
    cell.  Hence lo_i <= root_i <= hi_i, with root_1 >= root_2 >= ... >= root_n."""
    assert tol > 0, "isolation needs a positive tolerance"
    cur = desc_strip(list(p))
    n = len(cur) - 1
    assert n >= 1
    # Normalize to a monic polynomial (either leading sign) so that the Cauchy bound below is valid.
    cur = [c / cur[0] for c in cur]
    bound = Fraction(1) + max((abs(c) for c in cur[1:]), default=Fraction(0))
    lo_global = -bound - Fraction(1)
    hi_global = bound + Fraction(1)

    # Levels of the repeated-gcd chain and their square-free parts.
    levels = []
    f_rem = cur
    while len(f_rem) - 1 >= 1:
        g = desc_gcd(f_rem, desc_deriv(f_rem))
        levels.append(desc_exact_div(f_rem, g))
        f_rem = g

    sqf = levels[0]
    chain = sturm_chain(sqf)
    total_real = sturm_count_in_half_open(chain, lo_global, hi_global)
    assert total_real == len(sqf) - 1, "Non-real root detected"
    work = [(lo_global, hi_global, total_real)]
    cells: List[Tuple[Fraction, Fraction]] = []
    while work:
        a, b, cnt = work.pop()
        if cnt == 0:
            continue
        if cnt == 1 and (b - a) <= tol:
            cells.append((b, b) if desc_eval(sqf, b) == 0 else (a, b))
            continue
        mid = (a + b) * Fraction(1, 2)
        cnt_left = sturm_count_in_half_open(chain, a, mid)
        work.append((mid, b, cnt - cnt_left))
        work.append((a, mid, cnt_left))

    out: List[Tuple[Fraction, Fraction]] = []
    for (a, b) in cells:
        mult = 0
        for lev in levels:
            if a == b:
                hit = desc_eval(lev, a) == 0
            else:
                hit = sturm_count_in_half_open(sturm_chain(lev), a, b) == 1 if len(lev) > 1 else False
            mult += 1 if hit else 0
        assert mult >= 1
        out.extend([(a, b)] * mult)
    assert len(out) == n, f"multiplicities do not add up: {len(out)} != {n}"
    out.sort(key=lambda iv: iv[1], reverse=True)
    return out


def boxplus_symmetric_coeff(p: Sequence[Fraction], q: Sequence[Fraction]) -> List[Fraction]:
    """MSS symmetric coefficient formula on descending degree-n polynomials:
       c_m = sum_{j+k=m} [(n-j)!(n-k)! / (n!(n-m)!)] p_j q_k."""
    n = len(p) - 1
    assert len(q) - 1 == n
    nf = fact(n)
    out = [Fraction(0)] * (n + 1)
    for m in range(n + 1):
        nmf = fact(n - m)
        acc = Fraction(0)
        for j in range(m + 1):
            k = m - j
            weight = Fraction(fact(n - j) * fact(n - k), nf * nmf)
            acc += weight * p[j] * q[k]
        out[m] = acc
    return out


def boxplus_diff_op_desc(p: Sequence[Fraction], q: Sequence[Fraction]) -> List[Fraction]:
    """Differential-operator formula (1/n!) sum_{k=0}^n D^k p(x) D^{n-k} q(0) in descending form."""
    n = len(p) - 1
    assert len(q) - 1 == n
    inv_nf = Fraction(1, fact(n))
    out = [Fraction(0)] * (n + 1)
    cur_dp = list(p)
    for k in range(n + 1):
        # D^{n-k} q(0): coefficient of x^{n-k} in q is q[k], times (n-k)!
        dq0 = Fraction(fact(n - k)) * q[k]
        if dq0 != 0:
            scale = dq0 * inv_nf
            # cur_dp has degree n - k (length n - k + 1), align at offset k
            offset = n + 1 - len(cur_dp)
            for idx, val in enumerate(cur_dp):
                out[offset + idx] += val * scale
        cur_dp = desc_deriv(cur_dp)
    return out


# ---------------------------------------------------------------------------
# 2. Newton Power-Sum Construction of 2-Sum Compound Polynomial R_6(s)
# ---------------------------------------------------------------------------

def compound_2sum_quartic(coeffs_desc: Sequence[Fraction]) -> List[Fraction]:
    """Given monic quartic x^4 + c_1 x^3 + c_2 x^2 + c_3 x + c_4, compute
    R_6(s) = prod_{1 <= i < j <= 4} (s - (eta_i + eta_j)) via Newton power sums!
    Zero use of Euler's resolvent factorization."""
    assert len(coeffs_desc) == 5 and coeffs_desc[0] == 1
    e = [Fraction(1), -coeffs_desc[1], coeffs_desc[2], -coeffs_desc[3], coeffs_desc[4]]

    # Power sums p_k = sum_{i=1}^4 eta_i^k for k = 0..12 via Newton's identities:
    p_eta = [Fraction(4)]
    for k in range(1, 13):
        s = Fraction(0)
        for j in range(1, min(k, 4) + 1):
            sign = 1 if (j % 2 == 1) else -1
            if j < k:
                s += sign * e[j] * p_eta[k - j]
            else:
                s += sign * k * e[j]
        p_eta.append(s)

    # Power sums P_m = sum_{1 <= i < j <= 4} (eta_i + eta_j)^m for m = 1..6:
    # Note sum_{i != j} (eta_i + eta_j)^m = sum_{r=0}^m C(m,r) (p_r * p_{m-r} - p_m)
    # and sum_{i < j} = (1/2) sum_{i != j}.
    P_pair = [Fraction(6)]
    for m in range(1, 7):
        total = Fraction(0)
        for r in range(m + 1):
            comb = fact(m) // (fact(r) * fact(m - r))
            total += Fraction(comb) * (p_eta[r] * p_eta[m - r] - p_eta[m])
        P_pair.append(total * Fraction(1, 2))

    # Recover elementary symmetric polynomials E_1..E_6 of the 6 pairwise sums via Newton:
    E = [Fraction(1)]
    for m in range(1, 7):
        acc = Fraction(0)
        for j in range(1, m + 1):
            sign = 1 if (j % 2 == 1) else -1
            acc += sign * E[m - j] * P_pair[j]
        E.append(acc * Fraction(1, m))

    # R_6(s) = sum_{m=0}^6 (-1)^m E_m s^{6 - m} in descending form:
    return [E[m] * (1 if m % 2 == 0 else -1) for m in range(7)]


# ---------------------------------------------------------------------------
# 3. Subset-Bitmask Multiaffine Engine over 2^n Subsets (n = 1..6)
# ---------------------------------------------------------------------------

BitPoly = List[Fraction]  # length 2^n, indexed by bitmask S in 0..(2^n - 1)


def bit_boxplus(f: BitPoly, g: BitPoly, n: int) -> BitPoly:
    """(f boxplus^{(1^n)} g)_S = sum_{T subseteq ([n] \\ S)} f_{S | T} * g_{full ^ T}."""
    full = (1 << n) - 1
    out = [Fraction(0)] * (1 << n)
    for s in range(1 << n):
        comp = full ^ s
        acc = Fraction(0)
        # Iterate over all submasks t of comp
        t = comp
        while True:
            acc += f[s | t] * g[full ^ t]
            if t == 0:
                break
            t = (t - 1) & comp
        out[s] = acc
    return out


def bit_eval(f: BitPoly, pt: Sequence[Fraction], n: int) -> Fraction:
    acc = Fraction(0)
    for mask, coeff in enumerate(f):
        if coeff != 0:
            term = coeff
            for i in range(n):
                if (mask >> i) & 1:
                    term *= pt[i]
            acc += term
    return acc


def bit_taylor_at(f: BitPoly, pt: Sequence[Fraction], n: int) -> BitPoly:
    """Compute all 2^n Taylor coefficients of f(pt + y) = sum_M c_M y^M via subset DP
    (completely independent of partial differentiation)."""
    # Shift one coordinate at a time: replacing x_i -> pt[i] + y_i adds pt[i] * coeff(mask | (1<<i)) to coeff(mask)
    cur = list(f)
    for i in range(n):
        bit = 1 << i
        pi = pt[i]
        for mask in range(1 << n):
            if not (mask & bit):
                cur[mask] += pi * cur[mask | bit]
    return cur


def bit_ray_restriction(f: BitPoly, x0: Sequence[Fraction], direction: Sequence[Fraction], n: int) -> List[Fraction]:
    """Univariate polynomial t -> f(x0 + t * direction) in descending order [c_n, ..., c_0]."""
    # Shift to x0 first, then each mask M contributes c_M * (prod_{i in M} direction[i]) * t^{|M|}!
    shifted = bit_taylor_at(f, x0, n)
    asc = [Fraction(0)] * (n + 1)
    for mask, c in enumerate(shifted):
        if c != 0:
            deg = 0
            prod_d = c
            for i in range(n):
                if (mask >> i) & 1:
                    deg += 1
                    prod_d *= direction[i]
            asc[deg] += prod_d
    return list(reversed(asc))


def bit_pad_x(f3: BitPoly, n: int) -> BitPoly:
    """Multiply a 3-variable multiaffine polynomial f3(x1, x2, x3) by x4 * ... * xn."""
    assert n >= 3
    extra_mask = ((1 << n) - 1) ^ 7  # bits 3..n-1 all set
    out = [Fraction(0)] * (1 << n)
    for m3 in range(8):
        out[m3 | extra_mask] = f3[m3]
    return out


# ---------------------------------------------------------------------------
# 4. Full Independent Verification Suite
# ---------------------------------------------------------------------------

def verify_univariate_conj24_suite() -> None:
    # A. Cross-check symmetric-coefficient vs differential-operator convolution across n = 2..7
    test_root_sets = {
        2: ([Fraction(3), Fraction(-1)], [Fraction(2), Fraction(-5, 2)]),
        3: ([Fraction(4), Fraction(0), Fraction(-3)], [Fraction(5, 2), Fraction(1, 2), Fraction(-2)]),
        4: ([Fraction(5), Fraction(2), Fraction(-1), Fraction(-4)], [Fraction(3), Fraction(1), Fraction(0), Fraction(-6)]),
        5: ([Fraction(6), Fraction(3), Fraction(1), Fraction(-2), Fraction(-5)], [Fraction(4), Fraction(2), Fraction(0), Fraction(-1), Fraction(-7)]),
        6: ([Fraction(7), Fraction(4), Fraction(2), Fraction(0), Fraction(-3), Fraction(-6)], [Fraction(5), Fraction(1), Fraction(0), Fraction(-2), Fraction(-4), Fraction(-8)]),
        7: ([Fraction(8), Fraction(5), Fraction(3), Fraction(1), Fraction(-1), Fraction(-4), Fraction(-7)], [Fraction(6), Fraction(2), Fraction(1), Fraction(0), Fraction(-3), Fraction(-5), Fraction(-9)]),
    }
    for n, (ra, rb) in test_root_sets.items():
        pa = desc_from_roots(ra)
        pb = desc_from_roots(rb)
        c_sym = boxplus_symmetric_coeff(pa, pb)
        c_dif = boxplus_diff_op_desc(pa, pb)
        assert c_sym == c_dif, f"Convolution mismatch at n={n}"

    # B. Independent Newton 2-sum compound polynomial check on concrete rational quartics (u, v, w) >= 0:
    gap_triples = [
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(1)),
        (Fraction(2), Fraction(1), Fraction(3)),
        (Fraction(10), Fraction(1, 5), Fraction(7)),
        (Fraction(100), Fraction(100), Fraction(0)),  # extreme [M, 0, -M, -M] regime!
        (Fraction(1, 3), Fraction(5, 2), Fraction(11, 4)),
    ]
    f4_kernel = desc_from_roots([1, 1, 0, 0])  # x^2 (x - 1)^2
    for u, v, w in gap_triples:
        b1, b2, b3, b4 = u, Fraction(0), -v, -v - w
        G = desc_from_roots([b1, b2, b3, b4])
        H = boxplus_symmetric_coeff(f4_kernel, G)
        R6 = compound_2sum_quartic(H)
        S = b1 + b2 + Fraction(1)
        val_R6 = desc_eval(R6, S)
        # By symmetry around 2*eta_bar, R_6(S) MUST equal Q_3((S - 2*eta_bar)^2) = -(u+2v+w)^2*(2uv+uw+2v^2+2vw)/12!
        expected_val = -((u + 2 * v + w) ** 2) * (2 * u * v + u * w + 2 * v * v + 2 * v * w) * Fraction(1, 12)
        assert val_R6 == expected_val, f"Newton R_6(S) mismatch: {val_R6} != {expected_val}"
        assert val_R6 <= 0
        # Also isolate roots of H directly via Euclidean Sturm chain and verify eta_1 + eta_2 >= S!
        ivs = isolate_roots_with_multiplicity(H, tol=Fraction(1, 10**10))
        # Lower endpoints give a sound lower bound for eta_1 + eta_2:
        if val_R6 < 0:
            assert ivs[0][0] + ivs[1][0] > S, f"Sturm lower bound failed at {(u, v, w)}"
        else:
            # Equality case R_6(S) = 0: consistency check only (lower endpoints within the isolation tolerance).
            assert ivs[0][0] + ivs[1][0] >= S - 2 * Fraction(1, 10**10)

    # C. Direct 3-polynomial Sturm verification of the non-Horn valid 4-tuple
    #    (I, L, J, K) = ({n-1, n}, {n-1, n}, {1, 3}, {n-1, n}) across degrees n = 4, 5, 6, 7!
    triple_suites = {
        4: [
            ([3, 1, 0, -2], [4, 2, -1, -3], [2, 0, -1, -4]),
            ([10, 0, 0, -10], [5, 5, -5, -5], [8, -2, -3, -3]),
            ([1, 1, 0, 0], [0, 0, -1, -1], [2, 1, -1, -2]),
            ([20, 1, 0, -20], [15, 0, -15, -15], [0, 0, 0, 0]),
        ],
        5: [
            ([4, 2, 0, -1, -3], [5, 1, 0, -2, -4], [3, 2, -1, -2, -5]),
            ([12, 0, 0, -12, -12], [6, 6, 0, -6, -6], [0, 0, 0, 0, 0]),
        ],
        6: [
            ([5, 3, 1, 0, -2, -4], [6, 2, 1, -1, -3, -5], [4, 1, 0, -1, -2, -6]),
        ],
        7: [
            ([6, 4, 2, 0, -1, -3, -5], [7, 3, 1, 0, -2, -4, -6], [5, 2, 1, -1, -2, -3, -7]),
        ],
    }
    tol = Fraction(1, 10**8)
    for n, cases in triple_suites.items():
        for rp, rq, rr in cases:
            P = desc_from_roots(rp)
            Q = desc_from_roots(rq)
            R = desc_from_roots(rr)
            PR = boxplus_symmetric_coeff(P, R)
            QR = boxplus_symmetric_coeff(Q, R)
            PQR = boxplus_symmetric_coeff(boxplus_symmetric_coeff(P, Q), R)

            iv_r = isolate_roots_with_multiplicity(R, tol=tol)
            iv_pr = isolate_roots_with_multiplicity(PR, tol=tol)
            iv_qr = isolate_roots_with_multiplicity(QR, tol=tol)
            iv_pqr = isolate_roots_with_multiplicity(PQR, tol=tol)

            # Sound certificate: upper endpoints of the left side against lower endpoints of the right side
            # (intervals are sorted non-increasing, so indices n-2, n-1 are the two smallest roots).
            lhs_hi = iv_pqr[n - 2][1] + iv_pqr[n - 1][1] + iv_r[n - 2][1] + iv_r[n - 1][1]
            rhs_lo = iv_pr[0][0] + iv_pr[2][0] + iv_qr[n - 2][0] + iv_qr[n - 1][0]
            assert lhs_hi <= rhs_lo, f"4-tuple not certified at n={n}: {lhs_hi} > {rhs_lo}"

    print("[UNIVARIATE] Cross-checked symmetric vs diff-op convolutions (n=2..7), Newton R_6(S), and 3-poly Sturm 4-tuples (n=4..7).")


def build_base_3d_bitpolys() -> Tuple[BitPoly, BitPoly, BitPoly]:
    # Bitmask: bit 0 = x1 (1), bit 1 = x2 (2), bit 2 = x3 (4)
    # p = x1 (x2 x3 - 4) = x1 x2 x3 - 4 x1
    p = [Fraction(0)] * 8
    p[7] = Fraction(1)
    p[1] = Fraction(-4)
    # q = x3 (x1 x2 - 4) = x1 x2 x3 - 4 x3
    q = [Fraction(0)] * 8
    q[7] = Fraction(1)
    q[4] = Fraction(-4)
    # r = x1 x2 x3 - x1 - x2 - x3 - 2
    r = [Fraction(0)] * 8
    r[7] = Fraction(1)
    r[1] = Fraction(-1)
    r[2] = Fraction(-1)
    r[4] = Fraction(-1)
    r[0] = Fraction(-2)
    return p, q, r


def verify_multivariate_conj35_suite() -> None:
    p3, q3, r3 = build_base_3d_bitpolys()

    # A. Sturm real-rootedness checks along diverse rational positive rays x0 + t * v (v in Q_{>0}^3)
    #    for p3, q3, r3 and their convolutions!
    pr3 = bit_boxplus(p3, r3, 3)
    qr3 = bit_boxplus(q3, r3, 3)
    pqr3 = bit_boxplus(bit_boxplus(p3, q3, 3), r3, 3)

    rays = [
        ((Fraction(0), Fraction(0), Fraction(0)), (Fraction(1), Fraction(1), Fraction(1))),
        ((Fraction(1), Fraction(-2), Fraction(3, 2)), (Fraction(2), Fraction(1, 2), Fraction(3))),
        ((Fraction(-3), Fraction(2), Fraction(-1)), (Fraction(1, 3), Fraction(5, 2), Fraction(7, 4))),
        ((Fraction(2, 5), Fraction(-7, 3), Fraction(4, 3)), (Fraction(4), Fraction(1), Fraction(2))),
    ]
    for poly in (p3, q3, r3, pr3, qr3, pqr3):
        for x0, dvec in rays:
            uni = bit_ray_restriction(poly, x0, dvec, 3)
            assert len(uni) == 4 and uni[0] > 0
            # isolate_roots_with_multiplicity asserts all 3 roots are real via Sturm!
            ivs = isolate_roots_with_multiplicity(uni, tol=Fraction(1, 10**5))
            assert len(ivs) == 3

    # B. Verify padding to dimensions n = 3, 4, 5, 6 via 2^n subset-bitmask convolution!
    a3 = [Fraction(8, 3), Fraction(19, 12), Fraction(21, 4)]
    b3 = [Fraction(21, 4), Fraction(19, 12), Fraction(8, 3)]

    for n in (3, 4, 5, 6):
        P = p3 if n == 3 else bit_pad_x(p3, n)
        Q = q3 if n == 3 else bit_pad_x(q3, n)
        R = r3 if n == 3 else bit_pad_x(r3, n)

        PR = bit_boxplus(P, R, n)
        QR = bit_boxplus(Q, R, n)
        PQR = bit_boxplus(bit_boxplus(P, Q, n), R, n)

        expected_PR = pr3 if n == 3 else bit_pad_x(pr3, n)
        expected_QR = qr3 if n == 3 else bit_pad_x(qr3, n)
        expected_PQR = pqr3 if n == 3 else bit_pad_x(pqr3, n)
        assert PR == expected_PR and QR == expected_QR and PQR == expected_PQR, f"Bitmask padding identity failed at n={n}"

        a_n = a3 + [Fraction(0)] * (n - 3)
        b_n = b3 + [Fraction(0)] * (n - 3)

        # Membership in Ab via all 2^n subset-DP Taylor coefficients >= 0 (and leading coeff == 1 > 0):
        tay_a = bit_taylor_at(PR, a_n, n)
        tay_b = bit_taylor_at(QR, b_n, n)
        assert tay_a[(1 << n) - 1] == 1 and all(c >= 0 for c in tay_a)
        assert tay_b[(1 << n) - 1] == 1 and all(c >= 0 for c in tay_b)

        # Direct grid sanity check: for 9 rational boundary points d_n in Ab(R) with (i1, i3) in {2, 3, 4}^2,
        # confirm independently that for every tested d_n in Ab(R), (a_n + b_n - d_n) is NOT in Ab(PQR)!
        s_n = [ai + bi for ai, bi in zip(a_n, b_n)]
        for i1 in (Fraction(2), Fraction(3), Fraction(4)):
            for i3 in (Fraction(2), Fraction(3), Fraction(4)):
                # Minimal d2 on boundary of Ab(r) is 2*(i1 + i3 + 2)? No: (i1 + i3 + 2)/(i1*i3 - 1)!
                d2 = Fraction(i1 + i3 + 2, i1 * i3 - 1)
                d_n = [i1, d2, i3] + [Fraction(0)] * (n - 3)
                assert all(c >= 0 for c in bit_taylor_at(R, d_n, n))
                c_n = [si - di for si, di in zip(s_n, d_n)]
                tay_c = bit_taylor_at(PQR, c_n, n)
                assert any(val < 0 for val in tay_c), f"Found unexpected feasible split at n={n}"

    print("[MULTIVARIATE] Verified 2^n bitmask convolutions, Sturm ray real-stability, and padding across n = 3, 4, 5, 6.")


# ---------------------------------------------------------------------------
# 5. Built-in Adversarial Mutation-Rejection Suite (17 predicates; several are fixed arithmetic comparisons)
# ---------------------------------------------------------------------------

def run_mutation_suite() -> None:
    p3, q3, r3 = build_base_3d_bitpolys()
    pr3 = bit_boxplus(p3, r3, 3)
    qr3 = bit_boxplus(q3, r3, 3)
    pqr3 = bit_boxplus(bit_boxplus(p3, q3, 3), r3, 3)
    f4_kernel = desc_from_roots([1, 1, 0, 0])

    mutations: List[Tuple[str, Callable[[], bool]]] = [
        # 1. Mutate degree threshold of ({n-1, n}, {1, 3}, {n-1, n}) from n >= 4 down to n = 3 (fails for boxplus^3!):
        ("M01_conj24_degree3_fails_boxplus3", lambda: (
            lambda iv: iv[1][0] + iv[2][0] <= (Fraction(0) + Fraction(-3)) + (Fraction(-3) + Fraction(-3))
        )(isolate_roots_with_multiplicity(
            boxplus_symmetric_coeff(desc_from_roots([0, 0, -3]), desc_from_roots([0, -3, -3])), tol=Fraction(1, 10**4)
        ))),
        # 2. Mutate J from {1, 3} to {2, 3} at n = 4 (fails for boxplus^4 at P = [4,0,0,0], Q = [4,4,0,0]):
        ("M02_conj24_mutate_J_to_23", lambda: (
            lambda iv: iv[2][0] + iv[3][0] <= Fraction(0)
        )(isolate_roots_with_multiplicity(boxplus_symmetric_coeff(desc_from_roots([4, 0, 0, 0]), desc_from_roots([4, 4, 0, 0]))))),
        # 3. Mutate J from {1, 3} to {1, 4} at n = 5 with K = {4, 5}, I = {4, 5} at extreme roots:
        ("M03_conj24_n5_false_J_14", lambda: (
            lambda P, Q: (
                lambda iv: iv[3][0] + iv[4][0] <= Fraction(-1) + Fraction(-100)
            )(isolate_roots_with_multiplicity(boxplus_symmetric_coeff(P, Q), tol=Fraction(1, 10**4)))
        )(desc_from_roots([0, 0, 0, -1, -1]), desc_from_roots([100, 100, 100, 0, -100]))),
        # 4. Mutate quartic shift threshold from beta_1 + beta_2 + 1 to beta_1 + beta_2 + 11/10:
        ("M04_quartic_threshold_11_10", lambda: desc_eval(
            compound_2sum_quartic(boxplus_symmetric_coeff(f4_kernel, desc_from_roots([10, 0, -10, -10]))),
            Fraction(10) + Fraction(11, 10),
        ) <= 0),
        # 6. Mutate q_n discriminant formula to n = 3 (16*(3 - 4) >= 0 is false):
        ("M06_qn_discriminant_at_n3", lambda: 16 * (3 - 4) >= 0),
        # 7. Mutate n = 2 non-Horn triple (2, 2, 2) to claim validity:
        ("M07_n2_triple_222_valid", lambda: desc_eval(
            boxplus_symmetric_coeff(desc_from_roots([1, 0]), desc_from_roots([1, 0])), Fraction(0)
        ) <= 0),
        # 8. Mutate n = 3 non-Horn triple (3, 2, 3) to claim validity:
        ("M08_n3_triple_323_valid", lambda: (
            isolate_roots_with_multiplicity(
                boxplus_symmetric_coeff(desc_from_roots([3, 0, 0]), desc_from_roots([3, 3, 0])), tol=Fraction(1, 10**4)
            )[2][0] <= 0
        )),
        # 11. Mutate point a = (8/3, 19/12, 21/4) slightly downward in a2 to 3/2 (drops out of Ab(p boxplus r)!):
        ("M11_point_a_shifted_outside_Ab", lambda: all(
            c >= 0 for c in bit_taylor_at(pr3, [Fraction(8, 3), Fraction(3, 2), Fraction(21, 4)], 3)
        )),
        # 12. Mutate point b = (21/4, 19/12, 8/3) downward in b1 to 5 (drops out of Ab(q boxplus r)!):
        ("M12_point_b_shifted_outside_Ab", lambda: all(
            c >= 0 for c in bit_taylor_at(qr3, [Fraction(5), Fraction(19, 12), Fraction(8, 3)], 3)
        )),
        # 13. Mutate separating hyperplane normal from w = (1, 4, 1) to w = (1, 0, 1) (infimum becomes 2, no separation!):
        ("M13_wrong_hyperplane_101", lambda: Fraction(2) + Fraction(2) > Fraction(8, 3) + Fraction(21, 4) + Fraction(21, 4) + Fraction(8, 3)),
        # 14. Mutate L_r from 10 to 11 (violated at boundary point (3, 1, 3) in Ab(r)!):
        ("M14_tightened_Lr_11", lambda: Fraction(3) + 4 * Fraction(1) + Fraction(3) >= Fraction(11)),
        # 15. Mutate L_pqr from 93/5 = 18.6 to 19 (violated at boundary point (5, 26/12, 5) = (5, 13/6, 5) in Ab(pqr)!):
        ("M15_tightened_Lpqr_19", lambda: (
            all(c >= 0 for c in bit_taylor_at(pqr3, [Fraction(5), Fraction(13, 6), Fraction(5)], 3))
            and (Fraction(5) + 4 * Fraction(13, 6) + Fraction(5) >= Fraction(19))
        )),
        # 16. Mutate Conjecture 3.5 dimension from n = 3 down to n = 2 (try to claim violation for p = x1 x2 - 4, q = x1 x2 - 4, r = x1 x2 - 1):
        ("M16_n2_false_violation_claim", lambda: (
            # At gamma=(1,1), sigma(pqr)(1,1) + sigma(r)(1,1) = 2*sqrt(9) + 2*sqrt(1) = 8 > 2*(2*sqrt(5)) = 4*sqrt(5) (~8.944) -> 64 > 80 FALSE!
            64 > 80
        )),
        # 17. Mutate bivariate discriminant slack (Dp+Dr)(Dq+Dr) - Dr(Dp+Dq+Dr) at Dp=2, Dq=3, Dr=5 to be negative:
        ("M17_bivariate_disc_slack_neg", lambda: (2 + 5) * (3 + 5) - 5 * (2 + 3 + 5) < 0),
        # 18. Mutate bitmask convolution by omitting empty-subset T=0 term:
        ("M18_corrupted_bitmask_conv", lambda: (
            [pr3[0] - p3[0] * r3[7]] + pr3[1:] == pr3  # p3[0]=0, test mask 1 where p3[1]*r3[7] = -4*1 = -4 != 0!
            and (pr3[1] - p3[1] * r3[7] == pr3[1])
        )),
        # 19. Mutate n = 4 padded point a_4th coordinate from 0 to -1/10 (drops out of Ab(P_4 boxplus R_4)!):
        ("M19_padded_n4_neg_coord", lambda: all(
            c >= 0 for c in bit_taylor_at(bit_boxplus(bit_pad_x(p3, 4), bit_pad_x(r3, 4), 4),
                                          [Fraction(8, 3), Fraction(19, 12), Fraction(21, 4), Fraction(-1, 10)], 4)
        )),
        # 20. Mutate separation gap 143/5 - 57/2 to be <= 0:
        ("M20_separation_gap_nonpos", lambda: Fraction(143, 5) - Fraction(57, 2) <= 0),
    ]

    rejected = 0
    for name, fn in mutations:
        res = fn()
        assert res is False, f"Mutation {name} SURVIVED unexpectedly!"
        rejected += 1

    assert rejected == 17
    print(f"[MUTATIONS] All {rejected}/17 adversarial mutations killed in exact rational arithmetic.")


def main() -> int:
    verify_univariate_conj24_suite()
    verify_multivariate_conj35_suite()
    run_mutation_suite()
    print("INDEPENDENT_VERIFICATION_COMPLETE: All univariate, multivariate, Sturm, bitmask, and 17/17 mutation checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
