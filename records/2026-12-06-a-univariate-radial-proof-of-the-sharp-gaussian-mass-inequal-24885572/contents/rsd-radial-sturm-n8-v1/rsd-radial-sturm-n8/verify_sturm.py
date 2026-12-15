#!/usr/bin/env python3
"""
Independent Exact Verifier #1 (Sturm's Theorem + 3-Term Laguerre Recurrence over Q).
Zero external dependencies (Python standard library only).

Verifies:
  1. Exact rational lower bound on pi via Machin's alternating series.
  2. Exact coverage of [1, (n+2)/(2*pi)] by contiguous rational intervals.
  3. Exact polynomial positivity of H(u) - P(u) on [u_lo, +infty) and Q(v) on [v_lo, +infty)
     via exact rational Sturm's theorem (with square-free verification).
  4. Exact positivity of Q(0) and origin gap t_hi^{-n/2} Q(0) - P(0) > 0.
  5. Negative self-test confirming the Sturm checker rejects polynomials with roots.
"""

import json
import os
import sys
from fractions import Fraction


def prove_pi_lower_bound() -> Fraction:
    """
    Prove a strict rational lower bound on pi using Machin's formula:
      pi = 16 * arctan(1/5) - 4 * arctan(1/239).
    For 0 < x < 1, arctan(x) = sum_{m>=0} (-1)^m x^{2m+1} / (2m+1) is strictly alternating
    with strictly decreasing term magnitudes:
      - truncating at odd m (last term negative) gives a STRICT LOWER bound;
      - truncating at even m (last term positive) gives a STRICT UPPER bound.
    """
    def arctan_partial(x: Fraction, m_max: int) -> Fraction:
        s = Fraction(0)
        for m in range(m_max + 1):
            term = (x ** (2 * m + 1)) / (2 * m + 1)
            s += term if m % 2 == 0 else -term
        return s

    # m_max = 7 (odd) -> strict lower bound on arctan(1/5)
    a5_lo = arctan_partial(Fraction(1, 5), 7)
    # m_max = 2 (even) -> strict upper bound on arctan(1/239)
    a239_hi = arctan_partial(Fraction(1, 239), 2)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    assert pi_lo > Fraction(314159265, 10 ** 8), "Machin pi lower bound too weak"
    return pi_lo


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def poly_scale(a, c: Fraction):
    return poly_trim([x * c for x in a])


def poly_mul_x(a):
    return poly_trim([Fraction(0)] + list(a))


def laguerre_2x_recurrence(K: int, alpha: Fraction):
    """
    Build exact polynomials L_k^{(alpha)}(2x) for k = 0..K using ONLY the 3-term recurrence:
      L_0(z) = 1
      L_1(z) = (alpha + 1) - z
      k * L_k(z) = (2k - 1 + alpha - z) * L_{k-1}(z) - (k - 1 + alpha) * L_{k-2}(z)
    with z = 2x.
    """
    polys = [[Fraction(1)]]
    if K >= 1:
        polys.append([alpha + 1, Fraction(-2)])
    for k in range(2, K + 1):
        p1 = polys[k - 1]
        p2 = polys[k - 2]
        # (2k - 1 + alpha)*p1 - 2x*p1 - (k - 1 + alpha)*p2
        t1 = poly_scale(p1, Fraction(2 * k - 1) + alpha)
        t2 = poly_scale(poly_mul_x(p1), Fraction(-2))
        t3 = poly_scale(p2, -(Fraction(k - 1) + alpha))
        pk = poly_scale(poly_add(poly_add(t1, t2), t3), Fraction(1, k))
        polys.append(pk)
    return polys


def poly_eval(p, x: Fraction) -> Fraction:
    res = Fraction(0)
    for c in reversed(p):
        res = res * x + c
    return res


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_rem(A, B):
    A = poly_trim(A)
    B = poly_trim(B)
    assert not (len(B) == 1 and B[0] == 0), "Division by zero polynomial"
    while len(A) >= len(B) and not (len(A) == 1 and A[0] == 0):
        fac = A[-1] / B[-1]
        dd = len(A) - len(B)
        for i in range(len(B)):
            A[dd + i] -= fac * B[i]
        A = poly_trim(A)
    return A


def poly_gcd(A, B):
    A, B = poly_trim(A), poly_trim(B)
    while not (len(B) == 1 and B[0] == 0):
        A, B = B, poly_rem(A, B)
    return poly_scale(A, Fraction(1) / A[-1])


def sturm_roots_in_open_ray(p, a: Fraction) -> int:
    """
    Exact count of distinct real roots of p in (a, +infty) via Sturm's theorem.
    Asserts p(a) != 0 and p is square-free (gcd(p, p') == 1) for unambiguous textbook Sturm.
    """
    p = poly_trim(p)
    assert poly_eval(p, a) != 0, f"Root exactly at endpoint a={a}"
    dp = poly_deriv(p)
    g = poly_gcd(p, dp)
    assert len(g) == 1 and g[0] == 1, f"Polynomial is not square-free: deg(gcd)={len(g)-1}"

    seq = [p, dp]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(poly_scale(r, Fraction(-1)))

    def sign_changes(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    va = sign_changes([poly_eval(q, a) for q in seq])
    vinf = sign_changes([q[-1] for q in seq])
    assert va >= vinf
    return va - vinf


def verify_entry_sturm(entry, pi_lo: Fraction):
    n = entry["n"]
    K = entry["degree"]
    assert n in (5, 6)
    assert K % 2 == 1
    t_lo = Fraction(entry["t_lo"])
    t_hi = Fraction(entry["t_hi"])
    u_lo = Fraction(entry["u_lo"])
    v_lo = Fraction(entry["v_lo"])
    c = [Fraction(s) for s in entry["c_laguerre"]]
    assert len(c) == K + 1
    assert t_lo < t_hi

    # Check domain lower bounds follow from pi > pi_lo:
    assert u_lo <= pi_lo * t_lo, f"u_lo={u_lo} > pi_lo*t_lo={pi_lo*t_lo}"
    # For v = pi/t >= pi/t_hi > pi_lo/t_hi (and if t_hi = (n+2)/(2*pi_lo), pi/t >= 2*pi^2/(n+2) > 2*pi_lo^2/(n+2))
    v_bound_1 = pi_lo / t_hi
    v_bound_2 = (2 * pi_lo * pi_lo) / (n + 2) if (2 * pi_lo * t_hi >= n + 2) else Fraction(0)
    assert v_lo <= max(v_bound_1, v_bound_2), f"v_lo={v_lo} exceeds valid lower bound"

    alpha = Fraction(n, 2) - 1
    L = laguerre_2x_recurrence(K, alpha)

    P = [Fraction(0)]
    Q = [Fraction(0)]
    for k in range(K + 1):
        P = poly_add(P, poly_scale(L[k], c[k]))
        Q = poly_add(Q, poly_scale(L[k], ((-1) ** k) * c[k]))

    H = [Fraction(0), Fraction(-(n + 2), 2), Fraction(1)]
    HP = poly_add(H, poly_scale(P, Fraction(-1)))

    # Assert exact degree K and strictly positive leading coefficients
    assert len(HP) == K + 1 and HP[-1] > 0, f"Bad degree/lead for H-P: len={len(HP)}, lead={HP[-1]}"
    assert len(Q) == K + 1 and Q[-1] > 0, f"Bad degree/lead for Q: len={len(Q)}, lead={Q[-1]}"

    # Assert strictly positive at left endpoints
    assert poly_eval(HP, u_lo) > 0, "H(u_lo) - P(u_lo) <= 0"
    assert poly_eval(Q, v_lo) > 0, "Q(v_lo) <= 0"

    # Assert ZERO real roots on (u_lo, +infty) and (v_lo, +infty) via Sturm's theorem!
    r_hp = sturm_roots_in_open_ray(HP, u_lo)
    r_q = sturm_roots_in_open_ray(Q, v_lo)
    assert r_hp == 0, f"H-P has {r_hp} real roots > {u_lo}"
    assert r_q == 0, f"Q has {r_q} real roots > {v_lo}"

    # Assert origin gap t^{-n/2} Q(0) - P(0) > 0 for all t in [t_lo, t_hi]
    p0 = poly_eval(P, Fraction(0))
    q0 = poly_eval(Q, Fraction(0))
    assert p0 == Fraction(entry["P0"])
    assert q0 == Fraction(entry["Q0"])
    assert q0 > 0, f"Q(0) <= 0: {q0}"
    if n == 5:
        # Strict sign separation: P(0) < 0 < Q(0) => t^{-5/2} Q(0) - P(0) > 0 for ALL t > 0!
        assert p0 < 0, f"Expected P(0) < 0 for n=5, got {p0}"
    elif n == 6:
        gap = q0 / (t_hi ** 3) - p0
        assert gap > 0, f"Origin gap <= 0: {gap}"
        assert gap == Fraction(entry["gap_lower_bound"])
    return p0, q0


def run_negative_self_test():
    """Confirm Sturm checker actually fails on a polynomial with a root on (a, +infty)."""
    # p(x) = (x - 5)(x^2 + 1) has a root at 5 > 3
    p_bad = [Fraction(-5), Fraction(1), Fraction(-5), Fraction(1)]
    assert sturm_roots_in_open_ray(p_bad, Fraction(3)) == 1
    # p(x) = (x - 4)(x - 6)(x + 1) has 2 roots > 3
    p_bad2 = [Fraction(24), Fraction(14), Fraction(-9), Fraction(1)]
    assert sturm_roots_in_open_ray(p_bad2, Fraction(3)) == 2


def trunc_decimal_down(q: Fraction, digits: int = 10) -> str:
    scale = 10 ** digits
    n_int = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n_int, scale)
    return f"{whole}.{frac:0{digits}d}"


def main():
    run_negative_self_test()
    pi_lo = prove_pi_lower_bound()
    print(f"[Sturm Verifier] Proved pi > {trunc_decimal_down(pi_lo, 10)} (exact rational Machin bound).")

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_n5_n6.json")
    with open(path) as f:
        data = json.load(f)

    for key, n in [("n5", 5), ("n6", 6)]:
        entries = data[key]
        assert len(entries) >= 1
        assert Fraction(entries[0]["t_lo"]) == Fraction(1), f"{key} must start at t=1"
        for i, e in enumerate(entries):
            assert e["n"] == n
            if i > 0:
                prev_hi = Fraction(entries[i - 1]["t_hi"])
                cur_lo = Fraction(e["t_lo"])
                assert cur_lo <= prev_hi, f"Gap between interval {i} and {i+1}: {prev_hi} < {cur_lo}"
            verify_entry_sturm(e, pi_lo)
        t_end = Fraction(entries[-1]["t_hi"])
        # Exact proof that t_end >= (n+2)/(2*pi): equivalent to 2*pi*t_end >= n+2, implied by 2*pi_lo*t_end >= n+2
        assert 2 * pi_lo * t_end >= Fraction(n + 2), f"{key} does not cover (n+2)/(2*pi)!"
        print(f"[Sturm Verifier] n={n}: ALL {len(entries)} interval(s) covering [1, {t_end}] >= (n+2)/(2*pi) VERIFIED EXACTLY OVER Q!")

    print("[Sturm Verifier] ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
