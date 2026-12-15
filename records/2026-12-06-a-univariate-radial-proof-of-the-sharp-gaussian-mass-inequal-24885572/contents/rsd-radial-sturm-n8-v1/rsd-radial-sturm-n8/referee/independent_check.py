#!/usr/bin/env python3
"""
Independent From-Scratch Third Exact Checker (Referee Audit).
Does NOT import any code from the author's verifiers.

Performs:
1. Numerical verification of Lemma 3.3 (Laguerre Fourier eigenfunction identity)
   via direct radial Hankel transform integration for n = 5, 6, 7, 8, k = 0..9.
2. Independent exact check of the explicit n = 5 polynomial in PROOF_N5_N8.md
   using Rodrigues' formula for L_k^{(alpha)}(z).
3. Completely independent exact certification of certificates_n5_n8.json and
   certificates_n5_n6.json using:
   - Stormer's formula for exact rational lower bound on pi;
   - Repeated-squaring alternating Taylor bound for exact rational lower bound on exp(-x);
   - Rodrigues' formula for L_k^{(alpha)}(2x);
   - Elementary Bernstein-basis / tail-shift positivity certification on [a, +infty)
     (no Sturm sequences, no reading of JSON SOS witnesses!).
4. Concrete lattice verification of Lemma 3.1, Lemma 3.2, and Proposition 3.4
   on Z^5, Z^6, Z^7, Z^8, scaled D_5, scaled D_8, and E_8.
5. Adversarial mutation tests against all four author verifiers (on copies in referee/).
"""

import copy
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import factorial, isqrt

import numpy as np
from scipy import integrate, special


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # package root (parent of referee/)


# ---------------------------------------------------------------------------
# 1. Exact rational arithmetic helpers (completely from scratch)
# ---------------------------------------------------------------------------

def stormer_pi_lower() -> Fraction:
    """
    Stormer's identity: pi = 24*arctan(1/8) + 8*arctan(1/57) + 4*arctan(1/239).
    Since all three terms are positive and 0 < x < 1, truncating each alternating
    series at an odd index m gives a strict rational lower bound on pi.
    """
    def atan_lo(x: Fraction, m_odd: int) -> Fraction:
        assert m_odd % 2 == 1
        total = Fraction(0)
        p = x
        x2 = x * x
        for m in range(m_odd + 1):
            term = p / (2 * m + 1)
            total += term if (m % 2 == 0) else -term
            p *= x2
        return total

    pi_lo = 24 * atan_lo(Fraction(1, 8), 9) + 8 * atan_lo(Fraction(1, 57), 5) + 4 * atan_lo(Fraction(1, 239), 3)
    assert pi_lo > Fraction(31415926535, 10**10)
    # Cross-check against 30-digit pi (exact rational check: pi_lo < 3.1415926535897932385)
    assert pi_lo < Fraction(31415926535897932385, 10**19)
    return pi_lo


def exp_neg_lower_halving(x: Fraction) -> Fraction:
    """
    Independent exact lower bound on exp(-x) for x > 0:
    Choose m so y = x / 2^m <= 1/4. Then alternating series of exp(-y) truncated
    at odd k = 9 gives a strict positive lower bound b < exp(-y);
    raising to 2^m gives b^{2^m} < exp(-x).
    """
    assert x > 0
    m = 0
    y = x
    while y > Fraction(1, 4):
        y /= 2
        m += 1
    # Truncate exp(-y) = sum_{k>=0} (-y)^k / k! at odd k = 9 (strict lower bound since y <= 1/4 < 1)
    b = Fraction(0)
    term = Fraction(1)
    for k in range(10):
        b += term if (k % 2 == 0) else -term
        term = term * y / (k + 1)
    assert b > 0
    for _ in range(m):
        b = b * b
    return b


def p_clean(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def p_add(a, b):
    n = max(len(a), len(b))
    return p_clean([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def p_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, c1 in enumerate(a):
        if c1:
            for j, c2 in enumerate(b):
                if c2:
                    out[i + j] += c1 * c2
    return p_clean(out)


def p_eval(p, x: Fraction) -> Fraction:
    val = Fraction(0)
    for c in reversed(p):
        val = val * x + c
    return val


def p_shift(p, a: Fraction):
    """Exact polynomial g(y) = p(a + y)."""
    out = [Fraction(0)]
    for c in reversed(p):
        out = p_add(p_mul(out, [a, Fraction(1)]), [c])
    return out


def laguerre_2x_rodrigues(K: int, alpha: Fraction):
    """
    Compute L_k^{(alpha)}(z) via Rodrigues' formula:
      L_k^{(alpha)}(z) = (z^{-alpha} e^z / k!) * (d/dz)^k (e^{-z} z^{k+alpha})
    Implemented symbolically on expressions e^{-z} z^{alpha} * q(z):
      D[e^{-z} z^{alpha + j}] = e^{-z} z^{alpha} * ((alpha + j) z^{j-1} - z^j).
    Starting from z^k (exponent offset alpha), apply the operator D_alpha k times
    and divide by k!, then substitute z = 2x.
    """
    polys = []
    for k in range(K + 1):
        # Represent f(z) = e^{-z} * sum_j coeff[j] * z^{alpha + j}, j >= 0
        # Start at z^{alpha + k}:
        coeff = [Fraction(0)] * k + [Fraction(1)]
        for step in range(k):
            # Differentiate: c_j * z^{alpha+j} e^{-z} -> c_j * (alpha+j) * z^{alpha+j-1} e^{-z} - c_j * z^{alpha+j} e^{-z}
            # Note: since we start at j=k and differentiate k times, j=0 only appears after step k-1!
            nxt = [Fraction(0)] * len(coeff)
            for j, c in enumerate(coeff):
                if c == 0:
                    continue
                if j == 0:
                    raise AssertionError("Unexpected negative power in Rodrigues formula")
                nxt[j - 1] += c * (alpha + j)
                nxt[j] -= c
            coeff = nxt
        inv_kf = Fraction(1, factorial(k))
        Lz = [c * inv_kf for c in coeff]
        L2x = [Lz[j] * (Fraction(2) ** j) for j in range(k + 1)]
        polys.append(p_clean(L2x))
    return polys


def bernstein_coeffs_on_interval(p, l: Fraction, r: Fraction):
    """
    Given polynomial p(x) of degree d, compute exact coefficients of
      h(t) = (1 + t)^d * p((l + r*t) / (1 + t)) = sum_{j=0}^d b_j t^j.
    Note: b_j = C(d, j) * B_j where B_j are Bernstein coefficients on [l, r].
    If all b_j > 0, then p(x) > 0 for all x in [l, r] trivially (no root theorem needed!).
    """
    d = len(p) - 1
    # h(t) = sum_{i=0}^d p[i] * (l + r*t)^i * (1 + t)^{d - i}
    # Precompute powers
    pow_lr = [[Fraction(1)]]
    for _ in range(d):
        pow_lr.append(p_mul(pow_lr[-1], [l, r]))
    pow_1t = [[Fraction(1)]]
    for _ in range(d):
        pow_1t.append(p_mul(pow_1t[-1], [Fraction(1), Fraction(1)]))
    h = [Fraction(0)]
    for i, ci in enumerate(p):
        if ci != 0:
            term = p_mul(pow_lr[i], pow_1t[d - i])
            h = p_add(h, [ci * x for x in term])
    # Pad to length d+1 so trailing zeros are visible!
    while len(h) < d + 1:
        h.append(Fraction(0))
    return h


def certify_strictly_positive_ray_elementary(p, a: Fraction, max_depth: int = 40) -> int:
    """
    Certify STRICT positivity p(x) > 0 for ALL x >= a by pure positive-coefficient
    decompositions:
      1. Shift g(y) = p(a + y) for y >= 0.
      2. Find M >= 0 (power of 2, or 0) such that g(M + z) has ALL coefficients > 0.
         (Proves p(x) > 0 for all x >= a + M!)
      3. On [0, M] (if M > 0), recursively bisect until on every subinterval [l, r]
         all Möbius-Bernstein coefficients of g on [l, r] are STRICTLY > 0.
    Returns number of elementary subintervals used. Raises AssertionError if fails.
    """
    p = p_clean(p)
    assert len(p) >= 2 and p[-1] > 0, "Need positive leading coefficient"
    g = p_shift(p, a)
    assert g[0] > 0, f"p({a}) = {g[0]} <= 0"

    if all(c > 0 for c in g):
        return 1

    # Find M = 2^k such that g(M + z) has all coefficients > 0
    M = Fraction(1)
    while not all(c > 0 for c in p_shift(g, M)):
        M *= 2
        assert M <= Fraction(1 << 20), "Failed to find positive tail shift M"

    # Now certify g(y) > 0 on [0, M] via Bernstein bisection
    stack = [(Fraction(0), M, 0)]
    count = 1  # tail [M, infty)
    while stack:
        l, r, depth = stack.pop()
        assert depth <= max_depth, f"Bernstein bisection exceeded max_depth on [{l}, {r}]"
        b = bernstein_coeffs_on_interval(g, l, r)
        if all(c > 0 for c in b):
            count += 1
        else:
            mid = (l + r) / 2
            assert p_eval(g, mid) > 0, f"Non-positive value at midpoint {a + mid}"
            stack.append((mid, r, depth + 1))
            stack.append((l, mid, depth + 1))
    return count


def sqrt_bounds_exact(q: Fraction, bits: int = 90):
    assert q > 0
    S = 1 << bits
    r = isqrt((q.numerator * S * S) // q.denominator)
    lo = Fraction(r, S)
    hi = Fraction(r + 1, S)
    assert lo > 0 and lo * lo <= q <= hi * hi
    return lo, hi


# ---------------------------------------------------------------------------
# 2. Check Lemma 3.3 numerically via Hankel transform
# ---------------------------------------------------------------------------

def check_lemma_3_3_hankel():
    print("=== [1] Numerical Hankel-Transform Verification of Lemma 3.3 ===")
    max_err = 0.0
    count = 0
    for n in (5, 6, 7, 8):
        alpha = n / 2.0 - 1.0
        for t in (0.7, 1.0, 1.35):
            for xi_norm in (0.0, 0.4, 1.1, 2.3):
                for k in range(10):
                    # Exact Laguerre polynomial via scipy.special.eval_genlaguerre
                    if xi_norm == 0.0:
                        # int_{R^n} g_k(x) dx = S_{n-1} * int_0^infty g_k(r) r^{n-1} dr
                        S_n1 = 2.0 * (math.pi ** (n / 2.0)) / math.gamma(n / 2.0)
                        val, _ = integrate.quad(
                            lambda r: special.eval_genlaguerre(k, alpha, 2.0 * math.pi * t * r * r)
                                      * math.exp(-math.pi * t * r * r) * (r ** (n - 1)),
                            0.0, np.inf, epsabs=1e-13, epsrel=1e-12, limit=200
                        )
                        num_ft = S_n1 * val
                    else:
                        # Radial nD FT: 2*pi * |xi|^{1-n/2} * int_0^infty f(r) J_{n/2-1}(2*pi*|xi|*r) r^{n/2} dr
                        val, _ = integrate.quad(
                            lambda r: special.eval_genlaguerre(k, alpha, 2.0 * math.pi * t * r * r)
                                      * math.exp(-math.pi * t * r * r)
                                      * special.jv(alpha, 2.0 * math.pi * xi_norm * r)
                                      * (r ** (n / 2.0)),
                            0.0, np.inf, epsabs=1e-13, epsrel=1e-12, limit=300
                        )
                        num_ft = 2.0 * math.pi * (xi_norm ** (1.0 - n / 2.0)) * val
                    formula_ft = ((-1) ** k) * (t ** (-n / 2.0)) * special.eval_genlaguerre(
                        k, alpha, 2.0 * math.pi * (xi_norm ** 2) / t
                    ) * math.exp(-math.pi * (xi_norm ** 2) / t)
                    err = abs(num_ft - formula_ft)
                    if err > max_err:
                        max_err = err
                    count += 1
                    assert err < 1e-10, f"Lemma 3.3 mismatch at n={n}, t={t}, |xi|={xi_norm}, k={k}: {num_ft} vs {formula_ft}"
    print(f"  Verified {count} (n, t, |xi|, k) cases across n=5..8, k=0..9: max abs error = {max_err:.3e}")


# ---------------------------------------------------------------------------
# 3. Check explicit n=5 polynomial printed in PROOF_N5_N8.md lines 175-179
# ---------------------------------------------------------------------------

def check_explicit_n5_manuscript():
    print("\n=== [2] Independent Check of Explicit n=5 Polynomial (PROOF_N5_N8.md §4.3) ===")
    c = [Fraction(-143, 200), Fraction(23, 200), Fraction(7, 50), Fraction(-7, 100), Fraction(3, 200), Fraction(1, 100)]
    L = laguerre_2x_rodrigues(5, Fraction(3, 2))
    P = [Fraction(0)]
    Q = [Fraction(0)]
    for k in range(6):
        P = p_add(P, [c[k] * x for x in L[k]])
        Q = p_add(Q, [((-1) ** k) * c[k] * x for x in L[k]])
    Fp = p_add([Fraction(0), Fraction(-7, 2), Fraction(1)], [-x for x in P])
    Fd = Q

    # Coefficients printed in PROOF_N5_N8.md lines 177-178:
    Fp_paper = [Fraction(139, 6400), Fraction(-15937, 6400), Fraction(177, 400), Fraction(51, 200), Fraction(-4, 75), Fraction(1, 375)]
    Fd_paper = [Fraction(1119, 12800), Fraction(-465, 256), Fraction(149, 200), Fraction(7, 200), Fraction(-1, 30), Fraction(1, 375)]
    assert Fp == Fp_paper, f"Fp mismatch: {Fp} vs {Fp_paper}"
    assert Fd == Fd_paper, f"Fd mismatch: {Fd} vs {Fd_paper}"
    assert P[0] == Fraction(-139, 6400)
    assert Q[0] == Fraction(1119, 12800)

    n_fp = certify_strictly_positive_ray_elementary(Fp, Fraction(157, 50))
    n_fd = certify_strictly_positive_ray_elementary(Fd, Fraction(281, 100))
    print(f"  EXACT match with lines 177-178! Elementary Bernstein certification: Fp ({n_fp} pieces) > 0 on [157/50, inf), Fd ({n_fd} pieces) > 0 on [281/100, inf).")


# ---------------------------------------------------------------------------
# 4. Completely independent verification of certificates_n5_n8.json & n5_n6.json
# ---------------------------------------------------------------------------

def verify_n5_n8_independent(pi_lo: Fraction):
    print("\n=== [3] Independent Elementary-Bernstein Verification of certificates_n5_n8.json ===")
    t0 = time.perf_counter()
    with open(os.path.join(ROOT, "certificates_n5_n8.json")) as f:
        data = json.load(f)

    def check_node(node, n, U1, U2, V1, V2, L_cache):
        assert Fraction(node["U1"]) == U1 and Fraction(node["U2"]) == U2
        assert Fraction(node["V1"]) == V1 and Fraction(node["V2"]) == V2
        assert U1 < U2 and V1 < V2
        tp = node["type"]
        if tp == "split_U":
            Um = Fraction(node["split"])
            assert U1 < Um < U2
            a = check_node(node["left"], n, U1, Um, V1, V2, L_cache)
            b = check_node(node["right"], n, Um, U2, V1, V2, L_cache)
            return a[0] + b[0], a[1] + b[1], min(a[2], b[2]), a[3] + b[3]
        if tp == "split_V":
            Vm = Fraction(node["split"])
            assert V1 < Vm < V2
            a = check_node(node["left"], n, U1, U2, V1, Vm, L_cache)
            b = check_node(node["right"], n, U1, U2, Vm, V2, L_cache)
            return a[0] + b[0], a[1] + b[1], min(a[2], b[2]), a[3] + b[3]
        if tp == "empty":
            assert U2 * V2 < pi_lo * pi_lo
            return 0, 1, Fraction(10**9), 0
        assert tp == "cert"
        K = node["degree"]
        assert K >= 1 and K % 2 == 1
        if K not in L_cache:
            L_cache[K] = laguerre_2x_rodrigues(K, Fraction(n, 2) - 1)
        L = L_cache[K]
        li, lp, ld = [Fraction(s) for s in node["weights"]]
        assert li >= 0 and lp >= 0 and ld >= 0 and (li + lp + ld > 0)
        c = [Fraction(s) for s in node["c_laguerre"]]
        assert len(c) == K + 1

        # Independent valid V_min on box intersect Omega_n
        Vmin_valid = max(V1, (pi_lo * pi_lo) / U2)
        Vmin = Fraction(node["V_min_eff"])
        assert Fraction(0) < Vmin <= Vmin_valid and Vmin < V2

        P = [Fraction(0)]
        Q = [Fraction(0)]
        for k in range(K + 1):
            P = p_add(P, [c[k] * x for x in L[k]])
            Q = p_add(Q, [((-1) ** k) * c[k] * x for x in L[k]])
        Fp = p_add([Fraction(0), -li * Fraction(n + 2, 2) - lp, li], [-x for x in P])
        Fd = p_add(Q, [Fraction(0), -ld])

        pieces_p = certify_strictly_positive_ray_elementary(Fp, U1)
        pieces_d = certify_strictly_positive_ray_elementary(Fd, Vmin)

        assert U1 > 2
        cU_lo = U2 * U2 * exp_neg_lower_halving(U2)
        cV_lo = min(Vmin * Vmin * exp_neg_lower_halving(Vmin), V2 * V2 * exp_neg_lower_halving(V2))
        if n % 2 == 0:
            s_lo = (pi_lo / U2) ** (n // 2)
            s_hi = min(Fraction(1), (V2 / pi_lo) ** (n // 2))
        else:
            s_lo, _ = sqrt_bounds_exact((pi_lo / U2) ** n)
            _, r_hi = sqrt_bounds_exact((V2 / pi_lo) ** n)
            s_hi = min(Fraction(1), r_hi)
        assert Fraction(0) < s_lo <= s_hi <= Fraction(1)
        W_lo = 2 * (n - 1) * ld * cV_lo + Q[0]
        gap = 2 * (n - 1) * lp * cU_lo - P[0] + min(s_lo * W_lo, s_hi * W_lo)
        assert gap > 0, f"gap <= 0 at n={n}: {float(gap)}"
        return 1, 0, gap, pieces_p + pieces_d

    for n in (5, 6, 7, 8):
        dim = data["dimensions"][str(n)]
        U0, Ut, V0, Vt = [Fraction(s) for s in dim["root_box"]]
        assert U0 < pi_lo
        assert Ut >= Fraction(n + 2, 2)
        assert Vt >= Fraction(n + 2, 2)
        assert V0 < (2 * pi_lo * pi_lo) / Fraction(n + 2)
        cert, emp, min_gap, total_pieces = check_node(dim["tree"], n, U0, Ut, V0, Vt, {})
        assert cert == dim["cert_leaves"] and emp == dim["empty_leaves"]
        print(f"  n={n}: VERIFIED ({cert:2d} leaves, {emp} empty, min_gap=+{float(min_gap):.6f}, {total_pieces} Bernstein+tail pieces)")
    print(f"  Done in {time.perf_counter() - t0:.3f}s")


def verify_n5_n6_independent(pi_lo: Fraction):
    print("\n=== [4] Independent Elementary-Bernstein Verification of certificates_n5_n6.json ===")
    t0 = time.perf_counter()
    with open(os.path.join(ROOT, "certificates_n5_n6.json")) as f:
        data = json.load(f)
    for key, n in [("n5", 5), ("n6", 6)]:
        entries = data[key]
        assert len(entries) >= 1 and Fraction(entries[0]["t_lo"]) == Fraction(1)
        total_pieces = 0
        min_gap = Fraction(10**9)
        for i, e in enumerate(entries):
            assert e["n"] == n
            t_lo, t_hi = Fraction(e["t_lo"]), Fraction(e["t_hi"])
            u_lo, v_lo = Fraction(e["u_lo"]), Fraction(e["v_lo"])
            assert t_lo < t_hi
            if i > 0:
                assert t_lo <= Fraction(entries[i - 1]["t_hi"])
            assert u_lo <= pi_lo * t_lo
            assert v_lo <= pi_lo / t_hi  # Stronger direct check (we already saw used_b2=False!)
            K = e["degree"]
            c = [Fraction(s) for s in e["c_laguerre"]]
            assert len(c) == K + 1
            L = laguerre_2x_rodrigues(K, Fraction(n, 2) - 1)
            P = [Fraction(0)]
            Q = [Fraction(0)]
            for k in range(K + 1):
                P = p_add(P, [c[k] * x for x in L[k]])
                Q = p_add(Q, [((-1) ** k) * c[k] * x for x in L[k]])
            HP = p_add([Fraction(0), Fraction(-(n + 2), 2), Fraction(1)], [-x for x in P])
            total_pieces += certify_strictly_positive_ray_elementary(HP, u_lo)
            total_pieces += certify_strictly_positive_ray_elementary(Q, v_lo)
            assert Q[0] > 0
            if n == 5:
                assert P[0] < 0
                gap = -P[0]
            else:
                gap = Q[0] / (t_hi ** 3) - P[0]
                assert gap > 0
            min_gap = min(min_gap, gap)
        t_end = Fraction(entries[-1]["t_hi"])
        assert 2 * pi_lo * t_end >= Fraction(n + 2)
        print(f"  n={n}: VERIFIED ({len(entries)} intervals covering [1, {t_end}], min_gap=+{float(min_gap):.6e}, {total_pieces} Bernstein+tail pieces)")
    print(f"  Done in {time.perf_counter() - t0:.3f}s")


# ---------------------------------------------------------------------------
# 5. Concrete Lattice Tests of Lemma 3.1, Lemma 3.2, Proposition 3.4
# ---------------------------------------------------------------------------

def gen_lattice_vectors(B, R_max):
    """
    Generate all nonzero vectors v = B z with ||v||^2 <= R_max^2 via sphere decoding
    (Cholesky / QR recursion).
    """
    B = np.asarray(B, dtype=float)
    n = B.shape[0]
    Q, R = np.linalg.qr(B)
    # Ensure positive diagonal of R
    signs = np.sign(np.diag(R))
    signs[signs == 0] = 1.0
    R = R * signs[:, None]
    vecs = []
    R2 = R_max * R_max

    def rec(idx, partial_y, rem_r2, z_cur):
        if idx < 0:
            if any(z_cur):
                vecs.append(B @ np.array(z_cur, dtype=float))
            return
        # R[idx, idx] * z_idx + sum_{j>idx} R[idx, j] * z_j = shift + R[idx,idx]*z_idx
        shift = float(np.dot(R[idx, idx + 1:], z_cur[idx + 1:])) if idx < n - 1 else 0.0
        rad = math.sqrt(max(0.0, rem_r2)) / R[idx, idx]
        center = -shift / R[idx, idx]
        lo = math.ceil(center - rad - 1e-12)
        hi = math.floor(center + rad + 1e-12)
        for z_val in range(lo, hi + 1):
            y_i = shift + R[idx, idx] * z_val
            new_rem = rem_r2 - y_i * y_i
            if new_rem >= -1e-12:
                z_cur[idx] = z_val
                rec(idx - 1, None, max(0.0, new_rem), z_cur)
        z_cur[idx] = 0

    rec(n - 1, None, R2, [0] * n)
    return np.array(vecs)


def build_standard_lattices():
    """Return dict of (name, n, B) with det(B) = 1."""
    out = []
    for n in (5, 6, 7, 8):
        out.append((f"Z^{n}", n, np.eye(n)))
    # D_n scaled to det 1: D_n has det 2, so scale by 2^{-1/n}
    for n in (5, 8):
        B = np.eye(n)
        B[0, 0] = 2.0
        for i in range(1, n):
            B[0, i] = 1.0
        # Wait: check D_n basis: (2,0,..), (1,1,0,..), (1,0,1,..)... sum of coords is even!
        # det(B) = 2.
        assert abs(abs(np.linalg.det(B)) - 2.0) < 1e-12
        B = B * (2.0 ** (-1.0 / n))
        out.append((f"D_{n}_unit", n, B))
    # E_8 (unimodular, det = 1)
    B_e8 = np.zeros((8, 8))
    B_e8[0, 0] = 2.0
    for i in range(1, 7):
        B_e8[i - 1, i] = -1.0
        B_e8[i, i] = 1.0
    B_e8[:, 7] = 0.5
    # Check standard E_8: D_8 union (D_8 + (1/2,...,1/2)):
    # Better explicit basis: e1+e2, e2-e1, e3-e2, e4-e3, e5-e4, e6-e5, e7-e6, (1/2,...,1/2)
    B_e8 = np.zeros((8, 8))
    B_e8[0, 0], B_e8[1, 0] = 1.0, 1.0
    for j in range(1, 7):
        B_e8[j - 1, j] = -1.0
        B_e8[j, j] = 1.0
    B_e8[:, 7] = 0.5
    # Verify det = 1 and even integral Gram matrix
    G = B_e8.T @ B_e8
    assert abs(abs(np.linalg.det(B_e8)) - 1.0) < 1e-12
    assert np.max(np.abs(G - np.round(G))) < 1e-12
    assert np.all(np.round(np.diag(G)) % 2 == 0)
    out.append(("E_8", 8, B_e8))
    return out


def find_leaf(node, U, V):
    if node["type"] == "cert":
        return node
    if node["type"] == "split_U":
        Um = float(Fraction(node["split"]))
        return find_leaf(node["left"] if U <= Um else node["right"], U, V)
    if node["type"] == "split_V":
        Vm = float(Fraction(node["split"]))
        return find_leaf(node["left"] if V <= Vm else node["right"], U, V)
    raise AssertionError("Hit empty leaf for valid lattice!")


def check_concrete_lattices():
    print("\n=== [5] Concrete Lattice Verification of Lemmas 3.1–3.2 and Proposition 3.4 ===")
    with open(os.path.join(ROOT, "certificates_n5_n8.json")) as f:
        data = json.load(f)

    for name, n, B in build_standard_lattices():
        B_dual = np.linalg.inv(B).T
        # Choose cutoff so exp(-pi * R^2) < 1e-16 -> R^2 > 12 (for n=8, R=3.3 gives enough shells cleanly)
        R_p = 3.1 if n == 8 else 3.5
        R_d = 3.1 if n == 8 else 3.5
        Vp = gen_lattice_vectors(B, R_p)
        Vd = gen_lattice_vectors(B_dual, R_d)
        norms2_p = np.sum(Vp * Vp, axis=1)
        norms2_d = np.sum(Vd * Vd, axis=1)
        a = math.sqrt(float(np.min(norms2_p)))
        b = math.sqrt(float(np.min(norms2_d)))
        v1 = Vp[int(np.argmin(norms2_p))]
        w1 = Vd[int(np.argmin(norms2_d))]
        e1 = v1 / a
        f1 = w1 / b

        # Pick t = 1.0 (and check if U, V in Omega_n)
        t = 1.0
        U = math.pi * t * a * a
        V = math.pi * b * b / t

        # 1. Check Lemma 3.1 eq (5) vs finite-difference Laplacian on Frobenius ONB of X
        u_vals = math.pi * t * norms2_p
        lap_formula = ((n - 1) / n) * float(np.sum(u_vals * (u_vals - (n + 2) / 2.0) * np.exp(-u_vals)))
        # Build Frobenius ONB of X
        onb = []
        # diagonal traceless (Helmert basis)
        for k in range(1, n):
            M = np.zeros((n, n))
            for i in range(k):
                M[i, i] = 1.0
            M[k, k] = -float(k)
            M /= math.sqrt(k * (k + 1))
            onb.append(M)
        for i in range(n):
            for j in range(i + 1, n):
                M = np.zeros((n, n))
                M[i, j] = M[j, i] = 1.0 / math.sqrt(2.0)
                onb.append(M)
        assert len(onb) == (n - 1) * (n + 2) // 2

        # Compute exact sum of g_{E_k}''(0) from eq (4) and via central finite difference
        def theta_def(E, s_val):
            evals, evecs = np.linalg.eigh(E)
            expM = np.einsum("ik,k,jk->ij", evecs, np.exp(s_val * evals), evecs)
            q = np.einsum("ij,jk,ik->i", Vp, expM, Vp)
            return 1.0 + float(np.sum(np.exp(-math.pi * t * q)))

        h = 1e-4
        th0 = 1.0 + float(np.sum(np.exp(-u_vals)))
        lap_fd = 0.0
        for E in onb:
            lap_fd += (theta_def(E, h) - 2.0 * th0 + theta_def(E, -h)) / (h * h)
        assert abs(lap_formula - lap_fd) < 1e-4, f"{name}: Laplacian mismatch {lap_formula} vs {lap_fd}"

        # 2. Check Lemma 3.2 for A_{v1} and A_{w1}
        Av1 = (n * np.outer(e1, e1) - np.eye(n)) / math.sqrt(n * (n - 1))
        Aw1 = (n * np.outer(f1, f1) - np.eye(n)) / math.sqrt(n * (n - 1))
        # Verify exact matrix identity (8)
        assert np.max(np.abs(Av1 @ Av1 - (1.0 / n) * np.eye(n) - ((n - 2) / math.sqrt(n * (n - 1))) * Av1)) < 1e-14
        # Check stationarity g'_{Av1}(0)
        yAy = np.einsum("ij,jk,ik->i", Vp, Av1, Vp)
        g1 = -math.pi * t * float(np.sum(yAy * np.exp(-u_vals)))
        yA2y = np.einsum("ij,jk,ik->i", Vp, Av1 @ Av1, Vp)
        g2_p = float(np.sum(((math.pi * t * yAy) ** 2 - math.pi * t * yA2y) * np.exp(-u_vals)))
        g2_p_fd = (theta_def(Av1, h) - 2.0 * th0 + theta_def(Av1, -h)) / (h * h)
        assert abs(g2_p - g2_p_fd) < 1e-4
        # For stationary lattices (all Z^n, D_n, E_8 have g1 == 0!), check Lemma 3.2 lower bound (6):
        assert abs(g1) < 1e-11, f"{name} not stationary? g1={g1}"
        lb_6 = 2.0 * (n - 1) * (U ** 2) * math.exp(-U) - float(np.sum(u_vals * np.exp(-u_vals)))
        assert n * g2_p >= lb_6 - 1e-9, f"{name}: Lemma 3.2 (6) violated!"

        v_vals = math.pi * norms2_d / t
        wAw = np.einsum("ij,jk,ik->i", Vd, Aw1, Vd)
        wA2w = np.einsum("ij,jk,ik->i", Vd, Aw1 @ Aw1, Vd)
        g1_d = -(math.pi / t) * float(np.sum(wAw * np.exp(-v_vals)))
        assert abs(g1_d) < 1e-11
        g2_d = float(np.sum((((math.pi / t) * wAw) ** 2 - (math.pi / t) * wA2w) * np.exp(-v_vals)))
        lb_7 = (t ** (-n / 2.0)) * (2.0 * (n - 1) * (V ** 2) * math.exp(-V) - float(np.sum(v_vals * np.exp(-v_vals))))
        assert n * (t ** (-n / 2.0)) * g2_d >= lb_7 - 1e-9, f"{name}: Lemma 3.2 (7) violated!"

        # 3. Evaluate the actual certificate from certificates_n5_n8.json if (U, V) in Omega_n!
        in_omega = (U >= math.pi - 1e-12 and U <= (n + 2) / 2.0 + 1e-12 and V <= (n + 2) / 2.0 + 1e-12 and U * V >= math.pi**2 - 1e-12)
        if in_omega:
            leaf = find_leaf(data["dimensions"][str(n)]["tree"], U, V)
            li, lp, ld = [float(Fraction(x)) for x in leaf["weights"]]
            c = [float(Fraction(x)) for x in leaf["c_laguerre"]]
            alpha = n / 2.0 - 1.0
            P_u = sum(c[k] * special.eval_genlaguerre(k, alpha, 2.0 * u_vals) for k in range(len(c)))
            Q_v = sum(((-1) ** k) * c[k] * special.eval_genlaguerre(k, alpha, 2.0 * v_vals) for k in range(len(c)))
            P0 = sum(c[k] * special.eval_genlaguerre(k, alpha, 0.0) for k in range(len(c)))
            Q0 = sum(((-1) ** k) * c[k] * special.eval_genlaguerre(k, alpha, 0.0) for k in range(len(c)))
            # Check Poisson summation (11):
            ps_lhs = float(np.sum(P_u * np.exp(-u_vals))) - (t ** (-n / 2.0)) * float(np.sum(Q_v * np.exp(-v_vals)))
            ps_rhs = (t ** (-n / 2.0)) * Q0 - P0
            ps_err = abs(ps_lhs - ps_rhs)
            # Check Conditions 1 & 2 pointwise on all generated lattice vectors:
            Fp_vals = li * u_vals * (u_vals - (n + 2) / 2.0) - lp * u_vals - P_u
            Fd_vals = Q_v - ld * v_vals
            assert np.min(Fp_vals) >= -1e-12, f"{name}: Fp < 0 on a vector!"
            assert np.min(Fd_vals) >= -1e-12, f"{name}: Fd < 0 on a vector!"
            # Actual LHS of Proposition 3.4 combination vs RHS (10):
            comb_lhs = li * (n / (n - 1)) * lap_formula + lp * n * g2_p + ld * n * (t ** (-n / 2.0)) * g2_d
            comb_rhs = 2.0 * (n - 1) * lp * (U ** 2) * math.exp(-U) - P0 + (t ** (-n / 2.0)) * (2.0 * (n - 1) * ld * (V ** 2) * math.exp(-V) + Q0)
            assert comb_lhs >= comb_rhs - 1e-8 and comb_rhs > 0
            print(f"  {name:9s} (n={n}, a={a:.4f}, b={b:.4f}): Delta_X={lap_formula:+.6f}, g''_v1={g2_p:+.6f}, "
                  f"Prop3.4 LHS={comb_lhs:+.6f} >= RHS={comb_rhs:+.6f} > 0 (PS err={ps_err:.2e})")
        else:
            print(f"  {name:9s} (n={n}, a={a:.4f}, b={b:.4f}): U={U:.4f}, V={V:.4f} outside Omega_{n} "
                  f"(Delta_X={lap_formula:+.6f} > 0 directly by Prop 7.2!)")
            assert lap_formula > 0


# ---------------------------------------------------------------------------
# 6. Adversarial Mutation Tests against all 4 Author Verifiers
# ---------------------------------------------------------------------------

def run_mutation_tests():
    print("\n=== [6] Adversarial Mutation Tests on Author Verifiers (in scratch temp dir) ===")
    with tempfile.TemporaryDirectory(prefix="referee_mut_") as tmpdir:
        # Copy all 4 scripts + 2 JSONs to tmpdir
        files = [
            "verify_sturm_n5_n8.py", "verify_sos_n5_n8.py", "certificates_n5_n8.json",
            "verify_sturm.py", "verify_sos.py", "certificates_n5_n6.json"
        ]
        for fn in files:
            with open(os.path.join(ROOT, fn), "rb") as src, open(os.path.join(tmpdir, fn), "wb") as dst:
                dst.write(src.read())

        def test_mut(desc, json_file, mut_fn, verifiers):
            orig_path = os.path.join(ROOT, json_file)
            mut_path = os.path.join(tmpdir, json_file)
            with open(orig_path) as f:
                d = json.load(f)
            mut_fn(d)
            with open(mut_path, "w") as f:
                json.dump(d, f)
            for v in verifiers:
                p = subprocess.run([sys.executable, os.path.join(tmpdir, v)], capture_output=True, text=True)
                assert p.returncode != 0, f"MUTATION NOT CAUGHT by {v}: {desc}"
            # Restore original
            with open(orig_path, "rb") as src, open(mut_path, "wb") as dst:
                dst.write(src.read())
            print(f"  CAUGHT by {verifiers}: {desc}")

        # Mutations for n5_n8
        def m_root_shrink(d):
            d["dimensions"]["8"]["root_box"][0] = "16/5"  # 3.2 > pi!
            d["dimensions"]["8"]["tree"]["U1"] = "16/5"

        def m_v_min_inflate(d):
            # Inflate V_min_eff on n=5 leaf above valid bound
            d["dimensions"]["5"]["tree"]["V_min_eff"] = "3"

        def m_fake_empty(d):
            # Replace n=6 left leaf with fake "empty" leaf that intersects Omega_6
            d["dimensions"]["6"]["tree"]["left"] = {
                "type": "empty",
                "U1": d["dimensions"]["6"]["tree"]["left"]["U1"],
                "U2": d["dimensions"]["6"]["tree"]["left"]["U2"],
                "V1": d["dimensions"]["6"]["tree"]["left"]["V1"],
                "V2": d["dimensions"]["6"]["tree"]["left"]["V2"],
            }
            d["dimensions"]["6"]["cert_leaves"] -= 1
            d["dimensions"]["6"]["empty_leaves"] += 1

        def m_neg_weight(d):
            d["dimensions"]["5"]["tree"]["weights"] = ["1", "-1/1000", "0"]

        def m_sos_tamper(d):
            node = d["dimensions"]["8"]["tree"]
            while node["type"] != "cert":
                node = node["left"]
            node["sos_Fp_shifted"]["B"][0]["p"][0] = "999"

        def m_c_laguerre_n8(d):
            # Find first cert leaf in n=8 and perturb c_0 slightly
            node = d["dimensions"]["8"]["tree"]
            while node["type"] != "cert":
                node = node["left"]
            node["c_laguerre"][0] = str(Fraction(node["c_laguerre"][0]) + Fraction(1, 2))

        test_mut("n=8 root box U0=3.2 > pi", "certificates_n5_n8.json", m_root_shrink,
                 ["verify_sturm_n5_n8.py", "verify_sos_n5_n8.py"])
        test_mut("n=5 V_min_eff=3 > valid bound", "certificates_n5_n8.json", m_v_min_inflate,
                 ["verify_sturm_n5_n8.py", "verify_sos_n5_n8.py"])
        test_mut("n=6 fake empty leaf overlapping Omega_6", "certificates_n5_n8.json", m_fake_empty,
                 ["verify_sturm_n5_n8.py", "verify_sos_n5_n8.py"])
        test_mut("n=5 negative weight lp=-1/1000", "certificates_n5_n8.json", m_neg_weight,
                 ["verify_sturm_n5_n8.py", "verify_sos_n5_n8.py"])
        test_mut("n=8 perturbed c_0 on leaf", "certificates_n5_n8.json", m_c_laguerre_n8,
                 ["verify_sturm_n5_n8.py", "verify_sos_n5_n8.py"])
        test_mut("n=8 corrupted SOS polynomial coeff", "certificates_n5_n8.json", m_sos_tamper,
                 ["verify_sos_n5_n8.py"])

        # Mutations for n5_n6
        def m_gap_t(d):
            d["n6"][3]["t_lo"] = str(Fraction(d["n6"][3]["t_lo"]) + Fraction(1, 10000))

        def m_short_tend(d):
            d["n6"][-1]["t_hi"] = "5/4"  # 1.25 < 4/pi = 1.2732

        def m_bad_ulo(d):
            d["n6"][0]["u_lo"] = "32/10"  # 3.2 > pi * 1

        test_mut("n=6 gap between intervals [2] and [3]", "certificates_n5_n6.json", m_gap_t,
                 ["verify_sturm.py", "verify_sos.py"])
        test_mut("n=6 t_end=5/4 < 4/pi", "certificates_n5_n6.json", m_short_tend,
                 ["verify_sturm.py", "verify_sos.py"])
        test_mut("n=6 u_lo=3.2 > pi*t_lo", "certificates_n5_n6.json", m_bad_ulo,
                 ["verify_sturm.py", "verify_sos.py"])


def main():
    pi_lo = stormer_pi_lower()
    trunc10 = (pi_lo.numerator * 10**10) // pi_lo.denominator
    print(f"Independent Stormer exact bound: pi > {trunc10 / 1e10:.10f} (strictly < pi, truncated downward)")
    check_lemma_3_3_hankel()
    check_explicit_n5_manuscript()
    verify_n5_n8_independent(pi_lo)
    verify_n5_n6_independent(pi_lo)
    check_concrete_lattices()
    run_mutation_tests()
    print("\nALL INDEPENDENT REFEREE CHECKS PASSED.")


if __name__ == "__main__":
    main()
