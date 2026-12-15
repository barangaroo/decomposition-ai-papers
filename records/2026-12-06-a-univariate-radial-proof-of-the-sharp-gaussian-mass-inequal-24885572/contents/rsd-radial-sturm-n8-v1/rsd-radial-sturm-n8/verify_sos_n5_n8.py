#!/usr/bin/env python3
"""
Independent Exact Verifier #2 for dimensions n = 5, 6, 7, 8:
  - Exact rational pi lower bound via Euler's formula pi = 4*(arctan(1/2) + arctan(1/3)).
  - Exact rational exp(-x) lower bound via direct alternating Taylor series of exp(-x).
  - Exact recursive binary-tree coverage verification of Omega_n.
  - Closed-form binomial Laguerre formula + Laguerre ODE verification over Q.
  - Pure algebraic exact Sum-of-Squares (SOS) identity verification over Q:
      x * sum_a w_a p_a(x)^2 + sum_b v_b q_b(x)^2 == F(a + x)
    with all weights strictly positive and constant term B(0) > 0.
  - Exact rational origin-and-axis gap assertion for every leaf.
  - Negative self-tests.

Zero external dependencies (Python standard library only).
Completely independent of Sturm's theorem and the 3-term Laguerre recurrence!
"""

import json
import os
from fractions import Fraction
from math import factorial, isqrt


def prove_pi_lower_bound_euler() -> Fraction:
    """Euler's formula: pi = 4*(arctan(1/2) + arctan(1/3))."""
    def arctan_lower(x: Fraction, m_odd: int) -> Fraction:
        assert m_odd % 2 == 1
        s = Fraction(0)
        for m in range(m_odd + 1):
            term = (x ** (2 * m + 1)) / (2 * m + 1)
            s += term if m % 2 == 0 else -term
        return s

    pi_lo = 4 * (arctan_lower(Fraction(1, 2), 17) + arctan_lower(Fraction(1, 3), 13))
    assert pi_lo > Fraction(314159265, 10 ** 8)
    return pi_lo


def exp_neg_lower_alternating(x: Fraction, m_odd: int = 35) -> Fraction:
    """
    Direct lower bound on exp(-x) = sum_{k>=0} (-1)^k x^k / k! for x > 0.
    For k >= floor(x) + 1, the terms strictly alternate in sign and strictly decrease in magnitude;
    thus truncating at an odd index m_odd > x yields a STRICT LOWER BOUND on exp(-x).
    """
    assert x > 0 and m_odd % 2 == 1 and m_odd > x
    s = Fraction(0)
    term = Fraction(1)
    for k in range(m_odd + 1):
        s += term if k % 2 == 0 else -term
        term = term * x / (k + 1)
    assert s > 0
    return s


def rat_sqrt_bounds(q: Fraction, bits: int = 80):
    assert q > 0
    scale = 1 << bits
    r = isqrt((q.numerator * scale * scale) // q.denominator)
    lo = Fraction(r, scale)
    hi = Fraction(r + 1, scale)
    assert lo > 0 and lo * lo <= q <= hi * hi
    return lo, hi


def s_bounds_exact(n: int, U2: Fraction, V2: Fraction, pi_lo: Fraction):
    if n % 2 == 0:
        h = n // 2
        s_lo = (pi_lo / U2) ** h
        s_hi = min(Fraction(1), (V2 / pi_lo) ** h)
    else:
        s_lo, _ = rat_sqrt_bounds((pi_lo / U2) ** n)
        _, r_hi = rat_sqrt_bounds((V2 / pi_lo) ** n)
        s_hi = min(Fraction(1), r_hi)
    assert 0 < s_lo <= s_hi <= 1
    return s_lo, s_hi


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


def poly_shift(p, a: Fraction):
    out = [Fraction(0)]
    for c in reversed(p):
        out = poly_add(poly_mul(out, [a, Fraction(1)]), [c])
    return out


def laguerre_2x_closed_form(K: int, alpha: Fraction):
    """Build L_k^{(alpha)}(2x) by closed-form binomial sum and verify Laguerre ODE identically."""
    polys = []
    for k in range(K + 1):
        Lz = []
        for j in range(k + 1):
            m = k - j
            num = Fraction(1)
            for i in range(m):
                num *= (k + alpha - i)
            Lz.append(((-1) ** j) * (num / factorial(m)) / factorial(j))
        # Verify ODE: z*L'' + (alpha + 1 - z)*L' + k*L == 0
        d1 = [Lz[i] * i for i in range(1, len(Lz))] if k >= 1 else [Fraction(0)]
        d2 = [Lz[i] * i * (i - 1) for i in range(2, len(Lz))] if k >= 2 else [Fraction(0)]
        lhs = poly_add(
            poly_add([Fraction(0)] + d2, [x * (alpha + 1) for x in d1]),
            poly_add([Fraction(0)] + [-x for x in d1], [x * k for x in Lz]),
        )
        assert lhs == [Fraction(0)], f"Laguerre ODE check failed for k={k}, alpha={alpha}"
        polys.append([Lz[j] * (Fraction(2) ** j) for j in range(k + 1)])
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
    A = [Fraction(0)]
    assert len(sos_dict["A"]) >= 1
    for term in sos_dict["A"]:
        w = Fraction(term["w"])
        p = [Fraction(s) for s in term["p"]]
        assert w > 0, f"Non-positive SOS weight in A: {w}"
        A = poly_add(A, [w * x for x in poly_mul(p, p)])

    B = [Fraction(0)]
    assert len(sos_dict["B"]) >= 1
    b_gcd = None
    for term in sos_dict["B"]:
        v = Fraction(term["w"])
        q = poly_trim([Fraction(s) for s in term["p"]])
        assert v > 0, f"Non-positive SOS weight in B: {v}"
        if not (len(q) == 1 and q[0] == 0):
            b_gcd = q if b_gcd is None else poly_gcd(b_gcd, q)
        B = poly_add(B, [v * x for x in poly_mul(q, q)])

    # Strict positivity on ALL of [0, +infty): B(x) = sum v_b q_b(x)^2 > 0 everywhere on R if gcd(q_b) == 1!
    assert B[0] > 0, f"SOS constant term B(0) <= 0: {B[0]}"
    assert b_gcd is not None and len(b_gcd) == 1 and b_gcd[0] == 1, "SOS polynomials in B share a non-trivial factor!"
    out = poly_add([Fraction(0)] + A, B)
    assert out[-1] > 0, f"Non-positive leading coefficient: {out[-1]}"
    return out


def verify_tree_sos(node, n: int, U1_exp: Fraction, U2_exp: Fraction, V1_exp: Fraction, V2_exp: Fraction,
                    pi_lo: Fraction, L_cache: dict) -> dict:
    assert Fraction(node["U1"]) == U1_exp
    assert Fraction(node["U2"]) == U2_exp
    assert Fraction(node["V1"]) == V1_exp
    assert Fraction(node["V2"]) == V2_exp
    assert U1_exp < U2_exp and V1_exp < V2_exp

    ntype = node["type"]
    if ntype == "split_U":
        Um = Fraction(node["split"])
        assert U1_exp < Um < U2_exp
        c1 = verify_tree_sos(node["left"], n, U1_exp, Um, V1_exp, V2_exp, pi_lo, L_cache)
        c2 = verify_tree_sos(node["right"], n, Um, U2_exp, V1_exp, V2_exp, pi_lo, L_cache)
        return {"cert": c1["cert"] + c2["cert"], "empty": c1["empty"] + c2["empty"], "min_gap": min(c1["min_gap"], c2["min_gap"])}

    if ntype == "split_V":
        Vm = Fraction(node["split"])
        assert V1_exp < Vm < V2_exp
        c1 = verify_tree_sos(node["left"], n, U1_exp, U2_exp, V1_exp, Vm, pi_lo, L_cache)
        c2 = verify_tree_sos(node["right"], n, U1_exp, U2_exp, Vm, V2_exp, pi_lo, L_cache)
        return {"cert": c1["cert"] + c2["cert"], "empty": c1["empty"] + c2["empty"], "min_gap": min(c1["min_gap"], c2["min_gap"])}

    if ntype == "empty":
        assert U2_exp * V2_exp < pi_lo * pi_lo
        return {"cert": 0, "empty": 1, "min_gap": Fraction(10 ** 9)}

    assert ntype == "cert"
    K = node["degree"]
    assert K % 2 == 1 and K >= 3
    if K not in L_cache:
        L_cache[K] = laguerre_2x_closed_form(K, Fraction(n, 2) - 1)
    L = L_cache[K]

    li, lp, ld = [Fraction(s) for s in node["weights"]]
    assert li >= 0 and lp >= 0 and ld >= 0 and (li + lp + ld > 0)
    c = [Fraction(s) for s in node["c_laguerre"]]
    assert len(c) == K + 1

    Vmin_valid = max(V1_exp, (pi_lo * pi_lo) / U2_exp)
    Vmin_node = Fraction(node["V_min_eff"])
    assert Vmin_node <= Vmin_valid and Vmin_node < V2_exp

    P = [Fraction(0)]
    Q = [Fraction(0)]
    for k in range(K + 1):
        P = poly_add(P, [c[k] * x for x in L[k]])
        Q = poly_add(Q, [((-1) ** k) * c[k] * x for x in L[k]])

    Fp = poly_add([Fraction(0), -li * Fraction(n + 2, 2) - lp, li], [-x for x in P])
    Fd = poly_add(Q, [Fraction(0), -ld])

    # Shift to x = u - U1 and x = v - V_min_eff and assert EXACT SOS polynomial equality over Q!
    g_p = poly_shift(Fp, U1_exp)
    g_d = poly_shift(Fd, Vmin_node)

    sos_p = expand_sos_halfline(node["sos_Fp_shifted"])
    sos_d = expand_sos_halfline(node["sos_Fd_shifted"])
    assert sos_p == g_p, "EXACT SOS equality FAILED for F_p!"
    assert sos_d == g_d, "EXACT SOS equality FAILED for F_d!"

    # Independent alternating-series exact gap check!
    assert U1_exp > 2 and Vmin_node > 0
    cU_lo = (U2_exp * U2_exp) * exp_neg_lower_alternating(U2_exp)
    cV_lo = min(
        (Vmin_node * Vmin_node) * exp_neg_lower_alternating(Vmin_node),
        (V2_exp * V2_exp) * exp_neg_lower_alternating(V2_exp),
    )
    s_lo, s_hi = s_bounds_exact(n, U2_exp, V2_exp, pi_lo)
    W_lo = 2 * (n - 1) * ld * cV_lo + Q[0]
    gap = 2 * (n - 1) * lp * cU_lo - P[0] + min(s_lo * W_lo, s_hi * W_lo)
    assert gap > 0, f"Leaf gap <= 0: {float(gap)}"
    return {"cert": 1, "empty": 0, "min_gap": gap}


def _first_leaf(node):
    while node["type"] in ("split_U", "split_V"):
        node = node["left"]
    assert node["type"] == "cert"
    return node


def _must_fail(data, n, mutate, label, pi_lo):
    """Apply `mutate` to a deep copy of the tree for dimension n; the verifier must raise AssertionError."""
    bad = json.loads(json.dumps(data["dimensions"][str(n)]["tree"]))
    mutate(bad)
    U0, U1, V0, V1 = [Fraction(s) for s in data["dimensions"][str(n)]["root_box"]]
    try:
        verify_tree_sos(bad, n, U0, U1, V0, V1, pi_lo, {})
    except AssertionError:
        return
    raise AssertionError(f"Negative self-test did not catch: {label}")


def run_negative_self_tests(data, pi_lo):
    # 1. Splits: (a) inconsistent child box, (b) split point moved outside the parent box
    def split_child_box(t):
        key = "U2" if t["type"] == "split_U" else "V2"
        t["left"][key] = str(Fraction(t["left"][key]) - Fraction(1, 1000))
    def split_point_outside(t):
        key = "U2" if t["type"] == "split_U" else "V2"
        t["split"] = str(Fraction(t[key]) + 1)
    for n in (6, 7, 8):
        assert data["dimensions"][str(n)]["tree"]["type"] in ("split_U", "split_V")
        _must_fail(data, n, split_child_box, f"child box mismatch n={n}", pi_lo)
        _must_fail(data, n, split_point_outside, f"split outside parent n={n}", pi_lo)

    for n in (5, 6, 7, 8):
        # 2. Laguerre coefficients
        def coef0(t):
            lf = _first_leaf(t); lf["c_laguerre"][0] = str(Fraction(lf["c_laguerre"][0]) + 1)
        def coefK(t):
            lf = _first_leaf(t); lf["c_laguerre"][-1] = str(-Fraction(lf["c_laguerre"][-1]))
        _must_fail(data, n, coef0, f"coefficient c_0 n={n}", pi_lo)
        _must_fail(data, n, coefK, f"coefficient c_K n={n}", pi_lo)

        # 3. Leaf weights (lambda_iso, lambda_p, lambda_d)
        def wneg(t):
            lf = _first_leaf(t); lf["weights"][0] = "-1"
        def wzero(t):
            lf = _first_leaf(t); lf["weights"] = ["0", "0", "0"]
        def wbig(t):
            lf = _first_leaf(t); lf["weights"][0] = str(Fraction(lf["weights"][0]) + 1000)
        _must_fail(data, n, wneg, f"negative weight n={n}", pi_lo)
        _must_fail(data, n, wzero, f"zero weights n={n}", pi_lo)
        _must_fail(data, n, wbig, f"inflated lambda_iso n={n}", pi_lo)

        # 4. SOS witnesses: negated A weight, perturbed A polynomial, common factor in B
        def sos_neg(t):
            lf = _first_leaf(t)
            lf["sos_Fp_shifted"]["A"][0]["w"] = str(-Fraction(lf["sos_Fp_shifted"]["A"][0]["w"]))
        def sos_poly(t):
            lf = _first_leaf(t)
            lf["sos_Fd_shifted"]["A"][0]["p"][0] = str(Fraction(lf["sos_Fd_shifted"]["A"][0]["p"][0]) + 1)
        def sos_scale_B(t):
            lf = _first_leaf(t)
            for term in lf["sos_Fp_shifted"]["B"]:
                term["w"] = str(Fraction(term["w"]) * 2)
        _must_fail(data, n, sos_neg, f"negated SOS weight n={n}", pi_lo)
        _must_fail(data, n, sos_poly, f"perturbed SOS polynomial n={n}", pi_lo)
        _must_fail(data, n, sos_scale_B, f"scaled SOS B weights n={n}", pi_lo)

    # 5. The gcd(B-terms)=1 guard itself rejects a common factor
    common = {"A": [{"w": "1", "p": ["1"]}],
              "B": [{"w": "1", "p": ["0", "1", "1"]}, {"w": "1", "p": ["0", "1", "2"]}]}
    try:
        expand_sos_halfline(common)
    except AssertionError:
        pass
    else:
        raise AssertionError("gcd guard failed to reject common factor in B")


def trunc_decimal_down(q: Fraction, digits: int = 10) -> str:
    """Format rational q > 0 truncated strictly downward to `digits` decimal places."""
    scale = 10 ** digits
    n_int = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n_int, scale)
    return f"{whole}.{frac:0{digits}d}"


def main():
    pi_lo = prove_pi_lower_bound_euler()
    print(f"[SOS Verifier n=5..8] Proved pi > {trunc_decimal_down(pi_lo, 10)} (Euler exact bound).")

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_n5_n8.json")
    with open(path) as f:
        data = json.load(f)

    run_negative_self_tests(data, pi_lo)

    for n in (5, 6, 7, 8):
        dim = data["dimensions"][str(n)]
        assert dim["n"] == n
        U0, U_top, V0, V_top = [Fraction(s) for s in dim["root_box"]]
        assert U0 < pi_lo
        assert U_top >= Fraction(n + 2, 2)
        assert V_top >= Fraction(n + 2, 2)
        assert V0 < (2 * pi_lo * pi_lo) / Fraction(n + 2)

        stats = verify_tree_sos(dim["tree"], n, U0, U_top, V0, V_top, pi_lo, {})
        assert stats["cert"] == dim["cert_leaves"]
        assert stats["empty"] == dim["empty_leaves"]
        print(f"[SOS Verifier]   n={n}: PASS! ({stats['cert']:2d} cert leaves, {stats['empty']} empty, "
              f"exact min_gap = +{float(stats['min_gap']):.6f}, 100% of Omega_{n} verified by exact SOS!)")

    print("[SOS Verifier n=5..8] ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
