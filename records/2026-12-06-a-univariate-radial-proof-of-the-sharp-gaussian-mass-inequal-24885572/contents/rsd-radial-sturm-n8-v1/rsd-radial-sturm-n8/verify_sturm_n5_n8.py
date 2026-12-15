#!/usr/bin/env python3
"""
Independent Exact Verifier #1 for dimensions n = 5, 6, 7, 8:
  - Exact rational pi lower bound via Machin's alternating series.
  - Exact rational exp(-x) lower bound via 1 / (truncated exp(x) Taylor + geometric remainder).
  - Exact recursive binary-tree coverage verification of Omega_n.
  - Exact 3-term Laguerre recurrence over Q.
  - Exact square-free Sturm's theorem over Q for every leaf polynomial F_p and F_d.
  - Exact rational origin-and-axis gap assertion for every leaf.
  - Negative self-tests confirming every assertion actually catches tampering.

Zero external dependencies (Python standard library only).
"""

import json
import os
from fractions import Fraction
from math import isqrt


def prove_pi_lower_bound_machin() -> Fraction:
    """Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    def arctan_partial(x: Fraction, m_max: int) -> Fraction:
        s = Fraction(0)
        for m in range(m_max + 1):
            term = (x ** (2 * m + 1)) / (2 * m + 1)
            s += term if m % 2 == 0 else -term
        return s

    # m_max = 7 (odd) => strict lower bound on arctan(1/5)
    # m_max = 2 (even) => strict upper bound on arctan(1/239)
    pi_lo = 16 * arctan_partial(Fraction(1, 5), 7) - 4 * arctan_partial(Fraction(1, 239), 2)
    assert pi_lo > Fraction(314159265, 10 ** 8)
    return pi_lo


def exp_neg_lower_via_inv(x: Fraction, M: int = 30) -> Fraction:
    """Strict lower bound on exp(-x) = 1/exp(x) via Taylor upper bound on exp(x)."""
    assert x > 0 and M + 2 > x
    s = Fraction(0)
    term = Fraction(1)
    for k in range(M + 1):
        s += term
        term = term * x / (k + 1)
    e_hi = s + term / (1 - x / (M + 2))
    return Fraction(1) / e_hi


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


def poly_scale(a, c: Fraction):
    return poly_trim([x * c for x in a])


def poly_mul_x(a):
    return poly_trim([Fraction(0)] + list(a))


def poly_eval(p, x: Fraction) -> Fraction:
    res = Fraction(0)
    for c in reversed(p):
        res = res * x + c
    return res


def poly_deriv(p):
    return poly_trim([p[i] * i for i in range(1, len(p))]) if len(p) > 1 else [Fraction(0)]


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
    return poly_scale(A, Fraction(1) / A[-1])


def laguerre_2x_recurrence(K: int, alpha: Fraction):
    polys = [[Fraction(1)]]
    if K >= 1:
        polys.append([alpha + 1, Fraction(-2)])
    for k in range(2, K + 1):
        p1, p2 = polys[k - 1], polys[k - 2]
        t1 = poly_scale(p1, Fraction(2 * k - 1) + alpha)
        t2 = poly_scale(poly_mul_x(p1), Fraction(-2))
        t3 = poly_scale(p2, -(Fraction(k - 1) + alpha))
        polys.append(poly_scale(poly_add(poly_add(t1, t2), t3), Fraction(1, k)))
    return polys


def sturm_roots_in_open_ray(p, a: Fraction) -> int:
    p = poly_trim(p)
    assert poly_eval(p, a) != 0, f"Root at left endpoint a={a}"
    dp = poly_deriv(p)
    g = poly_gcd(p, dp)
    assert len(g) == 1 and g[0] == 1, "Polynomial is not square-free"
    seq = [p, dp]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(poly_scale(r, Fraction(-1)))

    def sc(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    va = sc([poly_eval(q, a) for q in seq])
    vinf = sc([q[-1] for q in seq])
    assert va >= vinf
    return va - vinf


def verify_tree_sturm(node, n: int, U1_exp: Fraction, U2_exp: Fraction, V1_exp: Fraction, V2_exp: Fraction,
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
        c1 = verify_tree_sturm(node["left"], n, U1_exp, Um, V1_exp, V2_exp, pi_lo, L_cache)
        c2 = verify_tree_sturm(node["right"], n, Um, U2_exp, V1_exp, V2_exp, pi_lo, L_cache)
        return {"cert": c1["cert"] + c2["cert"], "empty": c1["empty"] + c2["empty"], "min_gap": min(c1["min_gap"], c2["min_gap"])}

    if ntype == "split_V":
        Vm = Fraction(node["split"])
        assert V1_exp < Vm < V2_exp
        c1 = verify_tree_sturm(node["left"], n, U1_exp, U2_exp, V1_exp, Vm, pi_lo, L_cache)
        c2 = verify_tree_sturm(node["right"], n, U1_exp, U2_exp, Vm, V2_exp, pi_lo, L_cache)
        return {"cert": c1["cert"] + c2["cert"], "empty": c1["empty"] + c2["empty"], "min_gap": min(c1["min_gap"], c2["min_gap"])}

    if ntype == "empty":
        # Must prove entire box lies strictly outside Omega_n (U*V <= U2*V2 < pi_lo^2 < pi^2)
        assert U2_exp * V2_exp < pi_lo * pi_lo, "Empty leaf not strictly outside Omega_n!"
        return {"cert": 0, "empty": 1, "min_gap": Fraction(10 ** 9)}

    assert ntype == "cert", f"Unknown node type: {ntype}"
    K = node["degree"]
    assert K % 2 == 1 and K >= 3
    if K not in L_cache:
        L_cache[K] = laguerre_2x_recurrence(K, Fraction(n, 2) - 1)
    L = L_cache[K]

    li, lp, ld = [Fraction(s) for s in node["weights"]]
    assert li >= 0 and lp >= 0 and ld >= 0 and (li + lp + ld > 0)
    c = [Fraction(s) for s in node["c_laguerre"]]
    assert len(c) == K + 1

    # Valid lower bound on V for any (U, V) in Omega_n intersect [U1, U2] x [V1, V2]:
    #   V >= V1 AND V >= pi^2 / U > pi_lo^2 / U2  =>  V >= max(V1, pi_lo^2 / U2).
    Vmin_valid = max(V1_exp, (pi_lo * pi_lo) / U2_exp)
    Vmin_node = Fraction(node["V_min_eff"])
    assert Vmin_node <= Vmin_valid, f"V_min_eff={Vmin_node} exceeds valid lower bound {Vmin_valid}"
    assert Vmin_node < V2_exp

    P = [Fraction(0)]
    Q = [Fraction(0)]
    for k in range(K + 1):
        P = poly_add(P, poly_scale(L[k], c[k]))
        Q = poly_add(Q, poly_scale(L[k], ((-1) ** k) * c[k]))

    # F_p(u) = li * u*(u - (n+2)/2) - lp * u - P(u)
    Fp = poly_add([Fraction(0), -li * Fraction(n + 2, 2) - lp, li], poly_scale(P, Fraction(-1)))
    # F_d(v) = Q(v) - ld * v
    Fd = poly_add(Q, [Fraction(0), -ld])

    assert len(Fp) == K + 1 and Fp[-1] > 0
    assert len(Fd) == K + 1 and Fd[-1] > 0
    assert poly_eval(Fp, U1_exp) > 0
    assert poly_eval(Fd, Vmin_node) > 0
    assert sturm_roots_in_open_ray(Fp, U1_exp) == 0, "F_p has a real root > U1!"
    assert sturm_roots_in_open_ray(Fd, Vmin_node) == 0, "F_d has a real root > V_min!"

    # Exact rational origin-and-axis gap:
    # Since U1 >= U0 > 2 (check U1_exp > 2), x^2 e^{-x} is strictly decreasing on [U1, U2], so min is at U2!
    assert U1_exp > 2
    cU_lo = (U2_exp * U2_exp) * exp_neg_lower_via_inv(U2_exp)
    # On [Vmin_node, V2_exp] subset (0, infty), unimodal x^2 e^{-x} achieves min at an endpoint:
    assert Vmin_node > 0
    cV_lo = min(
        (Vmin_node * Vmin_node) * exp_neg_lower_via_inv(Vmin_node),
        (V2_exp * V2_exp) * exp_neg_lower_via_inv(V2_exp),
    )
    s_lo, s_hi = s_bounds_exact(n, U2_exp, V2_exp, pi_lo)
    p0 = poly_eval(P, Fraction(0))
    q0 = poly_eval(Q, Fraction(0))
    W_lo = 2 * (n - 1) * ld * cV_lo + q0
    gap = 2 * (n - 1) * lp * cU_lo - p0 + min(s_lo * W_lo, s_hi * W_lo)
    assert gap > 0, f"Leaf gap <= 0: {float(gap)}"
    return {"cert": 1, "empty": 0, "min_gap": gap}


def _first_leaf(node, kind="cert"):
    if node["type"] == kind:
        return node
    if node["type"] in ("split_U", "split_V"):
        return _first_leaf(node["left"], kind)
    return None


def _first_split(node):
    if node["type"] in ("split_U", "split_V"):
        return node
    return None


def _must_fail(data, n, mutate, label, pi_lo):
    """Apply `mutate` to a deep copy of the tree for dimension n; the verifier must raise AssertionError."""
    bad = json.loads(json.dumps(data["dimensions"][str(n)]["tree"]))
    mutate(bad)
    U0, U1, V0, V1 = [Fraction(s) for s in data["dimensions"][str(n)]["root_box"]]
    try:
        verify_tree_sturm(bad, n, U0, U1, V0, V1, pi_lo, {})
    except AssertionError:
        return
    raise AssertionError(f"Negative self-test did not catch: {label}")


def run_negative_self_tests(data, pi_lo):
    # 1. Sturm catches polynomials with a root on the ray
    assert sturm_roots_in_open_ray([Fraction(-5), Fraction(1), Fraction(-5), Fraction(1)], Fraction(3)) == 1
    assert sturm_roots_in_open_ray([Fraction(24), Fraction(14), Fraction(-9), Fraction(1)], Fraction(3)) == 2

    # 2. Splits: (a) inconsistent child box, (b) split point moved outside the parent box
    def split_child_box(t):
        t["left"]["U2" if t["type"] == "split_U" else "V2"] = str(
            Fraction(t["left"]["U2" if t["type"] == "split_U" else "V2"]) - Fraction(1, 1000))
    def split_point_outside(t):
        key = "U2" if t["type"] == "split_U" else "V2"
        t["split"] = str(Fraction(t[key]) + 1)
    for n in (6, 7, 8):
        assert _first_split(data["dimensions"][str(n)]["tree"]) is not None
        _must_fail(data, n, split_child_box, f"child box mismatch n={n}", pi_lo)
        _must_fail(data, n, split_point_outside, f"split outside parent n={n}", pi_lo)

    # 3. Coefficients: perturb c_0 and c_K of the first certified leaf, in every dimension
    for n in (5, 6, 7, 8):
        def coef0(t):
            lf = _first_leaf(t); lf["c_laguerre"][0] = str(Fraction(lf["c_laguerre"][0]) + 1)
        def coefK(t):
            lf = _first_leaf(t); lf["c_laguerre"][-1] = str(-Fraction(lf["c_laguerre"][-1]))
        _must_fail(data, n, coef0, f"coefficient c_0 n={n}", pi_lo)
        _must_fail(data, n, coefK, f"coefficient c_K n={n}", pi_lo)

    # 4. Weights: negative weight, all-zero weights, and (lambda_iso, lambda_p, lambda_d) -> huge lambda_iso
    for n in (5, 6, 7, 8):
        def wneg(t):
            lf = _first_leaf(t); lf["weights"][0] = "-1"
        def wzero(t):
            lf = _first_leaf(t); lf["weights"] = ["0", "0", "0"]
        def wbig(t):
            lf = _first_leaf(t); lf["weights"][0] = str(Fraction(lf["weights"][0]) + 1000)
        _must_fail(data, n, wneg, f"negative weight n={n}", pi_lo)
        _must_fail(data, n, wzero, f"zero weights n={n}", pi_lo)
        _must_fail(data, n, wbig, f"inflated lambda_iso n={n}", pi_lo)


def trunc_decimal_down(q: Fraction, digits: int = 10) -> str:
    """Format rational q > 0 truncated strictly downward to `digits` decimal places."""
    scale = 10 ** digits
    n_int = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n_int, scale)
    return f"{whole}.{frac:0{digits}d}"


def main():
    pi_lo = prove_pi_lower_bound_machin()
    print(f"[Sturm Verifier n=5..8] Proved pi > {trunc_decimal_down(pi_lo, 10)} (Machin exact bound).")

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_n5_n8.json")
    with open(path) as f:
        data = json.load(f)

    run_negative_self_tests(data, pi_lo)

    for n in (5, 6, 7, 8):
        dim = data["dimensions"][str(n)]
        assert dim["n"] == n
        U0, U_top, V0, V_top = [Fraction(s) for s in dim["root_box"]]
        # Assert root box strictly contains Omega_n = {pi <= U <= (n+2)/2, V <= (n+2)/2, U*V >= pi^2}:
        assert U0 < pi_lo, f"n={n}: U0 >= pi_lo"
        assert U_top >= Fraction(n + 2, 2), f"n={n}: U_top < (n+2)/2"
        assert V_top >= Fraction(n + 2, 2), f"n={n}: V_top < (n+2)/2"
        # Smallest possible V in Omega_n is pi^2 / ((n+2)/2) > 2*pi_lo^2 / (n+2):
        assert V0 < (2 * pi_lo * pi_lo) / Fraction(n + 2), f"n={n}: V0 too large"

        stats = verify_tree_sturm(dim["tree"], n, U0, U_top, V0, V_top, pi_lo, {})
        assert stats["cert"] == dim["cert_leaves"]
        assert stats["empty"] == dim["empty_leaves"]
        print(f"[Sturm Verifier] n={n}: PASS! ({stats['cert']:2d} cert leaves, {stats['empty']} empty, "
              f"exact min_gap = +{float(stats['min_gap']):.6f}, 100% of Omega_{n} covered)")

    print("[Sturm Verifier n=5..8] ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
