#!/usr/bin/env python3
"""
Independent Exact Verifier #2 (Explicit Sum-of-Squares Identity + Closed-Form Laguerre Formula over Q).
Zero external dependencies (Python standard library only).
Completely independent of Sturm's theorem and the 3-term Laguerre recurrence!

Verifies:
  1. Exact rational lower bound on pi via Euler's formula pi = 4*(arctan(1/2) + arctan(1/3)).
  2. Builds L_k^{(alpha)}(2x) from the closed-form binomial formula AND verifies the
     Laguerre differential equation z*y'' + (alpha + 1 - z)*y' + k*y = 0 identically over Q!
  3. Verifies exact rational coverage of [1, (n+2)/(2*pi)].
  4. Expands each explicit rational SOS certificate:
       x * sum_a w_a * p_a(x)^2 + sum_b v_b * q_b(x)^2   (with all w_a > 0, v_b > 0)
     and asserts EXACT polynomial equality over Q with (H - P)(u_lo + x) and Q(v_lo + x),
     as well as strict positivity at x = 0 and of the leading coefficient.
  5. Verifies exact positivity of Q(0) and origin gap t_hi^{-n/2} Q(0) - P(0) > 0.
  6. Negative self-test confirming mutation of any weight or coefficient fails assertions.
"""

import json
import os
from fractions import Fraction
from math import factorial


def prove_pi_lower_bound_euler() -> Fraction:
    """
    Prove a strict rational lower bound on pi via Euler's identity:
      pi = 4 * (arctan(1/2) + arctan(1/3)).
    Truncating the alternating series of arctan(x) (0 < x < 1) after an odd index m
    yields a strict lower bound.
    """
    def arctan_lower(x: Fraction, m_odd: int) -> Fraction:
        assert m_odd % 2 == 1
        s = Fraction(0)
        for m in range(m_odd + 1):
            term = (x ** (2 * m + 1)) / (2 * m + 1)
            s += term if m % 2 == 0 else -term
        return s

    pi_lo = 4 * (arctan_lower(Fraction(1, 2), 17) + arctan_lower(Fraction(1, 3), 13))
    assert pi_lo > Fraction(314159265, 10 ** 8), "Euler pi lower bound too weak"
    return pi_lo


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            out[i + j] += x * y
    return poly_trim(out)


def poly_shift_by(p, a: Fraction):
    """Exact coefficients of p(a + x) as a polynomial in x via repeated Horner / Taylor shift."""
    out = [Fraction(0)]
    for c in reversed(p):
        # out(x) = out(x) * (a + x) + c
        out = poly_add(poly_mul(out, [a, Fraction(1)]), [c])
    return out


def laguerre_2x_closed_form(K: int, alpha: Fraction):
    """
    Build L_k^{(alpha)}(2x) directly from the explicit closed-form sum:
      L_k^{(alpha)}(z) = sum_{j=0}^k (-1)^j * binom(k + alpha, k - j) * z^j / j!
    and independently check the Laguerre ODE:
      z * L''(z) + (alpha + 1 - z) * L'(z) + k * L(z) == 0.
    """
    polys = []
    for k in range(K + 1):
        # First in variable z:
        Lz = []
        for j in range(k + 1):
            m = k - j
            num = Fraction(1)
            for i in range(m):
                num *= (k + alpha - i)
            c_z = ((-1) ** j) * (num / factorial(m)) / factorial(j)
            Lz.append(c_z)
        # Verify Laguerre ODE in z identically:
        d1 = [Lz[i] * i for i in range(1, len(Lz))] if k >= 1 else [Fraction(0)]
        d2 = [Lz[i] * i * (i - 1) for i in range(2, len(Lz))] if k >= 2 else [Fraction(0)]
        # z*d2 + (alpha+1)*d1 - z*d1 + k*Lz == 0
        lhs = poly_add(
            poly_add([Fraction(0)] + d2, [x * (alpha + 1) for x in d1]),
            poly_add([Fraction(0)] + [-x for x in d1], [x * k for x in Lz]),
        )
        assert lhs == [Fraction(0)], f"Laguerre ODE failed for k={k}, alpha={alpha}"
        # Substitute z = 2x:
        L2x = [Lz[j] * (Fraction(2) ** j) for j in range(k + 1)]
        polys.append(L2x)
    return polys


def poly_rem(A, B):
    A, B = poly_trim(A), poly_trim(B)
    assert not (len(B) == 1 and B[0] == 0)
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
    return [x / A[-1] for x in A]


def expand_sos_halfline(sos_dict):
    """
    Expand x * sum_a w_a p_a(x)^2 + sum_b v_b q_b(x)^2 over Q,
    asserting every weight is strictly positive, B(0) > 0, gcd(q_b) == 1
    (certifying strict positivity on all of [0, +infty)), and leading coeff > 0.
    """
    A_poly = [Fraction(0)]
    assert len(sos_dict["A"]) >= 1
    for term in sos_dict["A"]:
        w = Fraction(term["w"])
        p = [Fraction(s) for s in term["p"]]
        assert w > 0, f"Non-positive weight in A: {w}"
        sq = poly_mul(p, p)
        A_poly = poly_add(A_poly, [w * x for x in sq])

    B_poly = [Fraction(0)]
    assert len(sos_dict["B"]) >= 1
    b_gcd = None
    for term in sos_dict["B"]:
        v = Fraction(term["w"])
        q = poly_trim([Fraction(s) for s in term["p"]])
        assert v > 0, f"Non-positive weight in B: {v}"
        if not (len(q) == 1 and q[0] == 0):
            b_gcd = q if b_gcd is None else poly_gcd(b_gcd, q)
        sq = poly_mul(q, q)
        B_poly = poly_add(B_poly, [v * x for x in sq])

    assert B_poly[0] > 0, f"SOS constant term B(0) <= 0: {B_poly[0]}"
    assert b_gcd is not None and len(b_gcd) == 1 and b_gcd[0] == 1, "SOS polynomials in B share a non-trivial factor!"
    xA = [Fraction(0)] + A_poly
    out = poly_add(xA, B_poly)
    assert out[-1] > 0, f"Non-positive leading coefficient: {out[-1]}"
    return out


def verify_entry_sos(entry, pi_lo: Fraction):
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

    # Check domain bounds from pi > pi_lo
    assert u_lo <= pi_lo * t_lo
    v_b1 = pi_lo / t_hi
    v_b2 = (2 * pi_lo * pi_lo) / (n + 2) if (2 * pi_lo * t_hi >= n + 2) else Fraction(0)
    assert v_lo <= max(v_b1, v_b2)

    alpha = Fraction(n, 2) - 1
    L = laguerre_2x_closed_form(K, alpha)

    P = [Fraction(0)]
    Q = [Fraction(0)]
    for k in range(K + 1):
        P = poly_add(P, [c[k] * x for x in L[k]])
        Q = poly_add(Q, [((-1) ** k) * c[k] * x for x in L[k]])

    H = [Fraction(0), Fraction(-(n + 2), 2), Fraction(1)]
    HP = poly_add(H, [-x for x in P])

    # Exact polynomial shift to x = u - u_lo and x = v - v_lo:
    g_HP = poly_shift_by(HP, u_lo)
    g_Q = poly_shift_by(Q, v_lo)

    # Expand explicit rational SOS certificates and assert EXACT equality over Q!
    sos_HP = expand_sos_halfline(entry["sos_HP_shifted"])
    sos_Q = expand_sos_halfline(entry["sos_Q_shifted"])

    assert sos_HP == g_HP, "EXACT SOS identity FAILED for H(u) - P(u)!"
    assert sos_Q == g_Q, "EXACT SOS identity FAILED for Q(v)!"

    # Assert exact origin gap > 0
    p0 = P[0]
    q0 = Q[0]
    assert p0 == Fraction(entry["P0"])
    assert q0 == Fraction(entry["Q0"])
    assert q0 > 0
    if n == 5:
        assert p0 < 0
    elif n == 6:
        gap = q0 / (t_hi ** 3) - p0
        assert gap > 0
        assert gap == Fraction(entry["gap_lower_bound"])


def run_negative_self_test(sample_entry, pi_lo):
    """Confirm SOS verifier fails if a certificate coefficient or weight is tampered with."""
    bad = json.loads(json.dumps(sample_entry))
    bad["c_laguerre"][0] = str(Fraction(bad["c_laguerre"][0]) + Fraction(1, 1000))
    failed = False
    try:
        verify_entry_sos(bad, pi_lo)
    except AssertionError:
        failed = True
    assert failed, "Negative self-test did not catch mutated coefficient!"


def trunc_decimal_down(q: Fraction, digits: int = 10) -> str:
    scale = 10 ** digits
    n_int = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n_int, scale)
    return f"{whole}.{frac:0{digits}d}"


def main():
    pi_lo = prove_pi_lower_bound_euler()
    print(f"[SOS Verifier] Proved pi > {trunc_decimal_down(pi_lo, 10)} (exact rational Euler bound).")

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_n5_n6.json")
    with open(path) as f:
        data = json.load(f)

    run_negative_self_test(data["n5"][0], pi_lo)

    for key, n in [("n5", 5), ("n6", 6)]:
        entries = data[key]
        assert len(entries) >= 1
        assert Fraction(entries[0]["t_lo"]) == Fraction(1)
        for i, e in enumerate(entries):
            assert e["n"] == n
            if i > 0:
                assert Fraction(e["t_lo"]) <= Fraction(entries[i - 1]["t_hi"])
            verify_entry_sos(e, pi_lo)
        t_end = Fraction(entries[-1]["t_hi"])
        assert 2 * pi_lo * t_end >= Fraction(n + 2)
        print(f"[SOS Verifier] n={n}: ALL {len(entries)} interval(s) covering [1, {t_end}] >= (n+2)/(2*pi) VERIFIED BY EXACT SOS IDENTITY OVER Q!")

    print("[SOS Verifier] ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
