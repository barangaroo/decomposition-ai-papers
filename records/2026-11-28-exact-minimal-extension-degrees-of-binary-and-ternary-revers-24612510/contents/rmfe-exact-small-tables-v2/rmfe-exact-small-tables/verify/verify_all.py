#!/usr/bin/env python3
"""
Clean-room independent RMFE verifier (Python) for X-14 campaign.
Zero shared code with campaign searchers or C++ verifier.

Supports:
- Arbitrary prime base field F_q (q = 2, 3, 5, ...)
- Arbitrary extension degree m (polynomial representation over F_q)
- Symmetric (phi_1 = phi_2) and asymmetric/bilinear (phi_1 != phi_2) RMFEs
- Rabin irreducibility certification of modulus polynomial f(x)
- Exact F_q linear algebra construction of psi and basis verification
- Exhaustive q^(2k)-pair check when q^(2k) <= 65536
- Alternate irreducible polynomial isomorphism transfer + full re-verification
- Mandatory tamper-rejection test suite
"""

import argparse
import json
import random
import sys
from typing import List, Optional, Tuple


# ---------------------------------------------------------------------------
# Exact F_q polynomial arithmetic (list of coeffs low-to-high, trimmed)
# ---------------------------------------------------------------------------

def poly_trim(a: List[int], q: int) -> List[int]:
    r = [c % q for c in a]
    while r and r[-1] == 0:
        r.pop()
    return r


def poly_add(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res[i] = (va + vb) % q
    return poly_trim(res, q)


def poly_sub(a: List[int], b: List[int], q: int) -> List[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res[i] = (va - vb) % q
    return poly_trim(res, q)


def poly_mul(a: List[int], b: List[int], q: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ca * cb) % q
    return poly_trim(res, q)


def poly_divmod(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int]]:
    a = poly_trim(a, q)
    b = poly_trim(b, q)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, q)
    rem = list(a)
    quot = [0] * max(0, len(a) - len(b) + 1)
    while len(rem) - 1 >= db and rem:
        deg_diff = (len(rem) - 1) - db
        coeff = (rem[-1] * inv_lc) % q
        quot[deg_diff] = coeff
        for i in range(db + 1):
            rem[deg_diff + i] = (rem[deg_diff + i] - coeff * b[i]) % q
        rem = poly_trim(rem, q)
    return poly_trim(quot, q), rem


def poly_mod(a: List[int], f: List[int], q: int) -> List[int]:
    return poly_divmod(a, f, q)[1]


def poly_mul_mod(a: List[int], b: List[int], f: List[int], q: int) -> List[int]:
    return poly_mod(poly_mul(a, b, q), f, q)


def poly_pow_mod(base: List[int], exp: int, f: List[int], q: int) -> List[int]:
    res = [1]
    b = poly_mod(base, f, q)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, b, f, q)
        b = poly_mul_mod(b, b, f, q)
        e >>= 1
    return res


def poly_gcd(a: List[int], b: List[int], q: int) -> List[int]:
    a = poly_trim(a, q)
    b = poly_trim(b, q)
    while b:
        _, r = poly_divmod(a, b, q)
        a, b = b, r
    if a:
        inv_lc = pow(a[-1], -1, q)
        a = [(c * inv_lc) % q for c in a]
    return a


def prime_factors(n: int) -> List[int]:
    factors = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            factors.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        factors.append(x)
    return factors


def is_prime(q: int) -> bool:
    if q < 2:
        return False
    d = 2
    while d * d <= q:
        if q % d == 0:
            return False
        d += 1
    return True


def is_irreducible(f: List[int], q: int) -> bool:
    """Rabin's irreducibility test over F_q."""
    f = poly_trim(f, q)
    m = len(f) - 1
    if m < 1:
        return False
    if m == 1:
        return True
    x_poly = [0, 1]
    # Check x^(q^m) == x mod f
    xp = list(x_poly)
    for _ in range(m):
        xp = poly_pow_mod(xp, q, f, q)
    if poly_sub(xp, x_poly, q) != []:
        return False
    # Check gcd(x^(q^(m/p)) - x, f) == 1 for each prime p | m
    for p in prime_factors(m):
        e_steps = m // p
        xp_sub = list(x_poly)
        for _ in range(e_steps):
            xp_sub = poly_pow_mod(xp_sub, q, f, q)
        g = poly_gcd(poly_sub(xp_sub, x_poly, q), f, q)
        if len(g) != 1:
            return False
    return True


def int_to_poly(val: int, q: int) -> List[int]:
    if val == 0:
        return []
    coeffs = []
    while val > 0:
        coeffs.append(val % q)
        val //= q
    return poly_trim(coeffs, q)


def poly_to_int(p: List[int], q: int) -> int:
    val = 0
    base = 1
    for c in p:
        val += (c % q) * base
        base *= q
    return val


def pad_vec(p: List[int], m: int) -> List[int]:
    return p + [0] * (m - len(p))


# ---------------------------------------------------------------------------
# Field isomorphism: map F_q[x]/(f) -> F_q[y]/(g)
# ---------------------------------------------------------------------------

def find_alternate_irreducible(f: List[int], q: int, seed: int = 1337) -> List[int]:
    """Find a deterministic monic irreducible polynomial g != f of the same degree."""
    f_norm = poly_trim(f, q)
    inv_lc = pow(f_norm[-1], -1, q)
    f_monic = [(c * inv_lc) % q for c in f_norm]
    m = len(f_monic) - 1

    # First try sparse polynomials (trinomials / pentanomials)
    for c0 in range(1, q):
        for i in range(1, m):
            for ci in range(1, q):
                cand = [0] * (m + 1)
                cand[m] = 1
                cand[i] = ci
                cand[0] = c0
                if cand != f_monic and is_irreducible(cand, q):
                    return cand

    rng = random.Random(seed + 1000 * m + q)
    for _ in range(10000):
        cand = [rng.randrange(q) for _ in range(m)] + [1]
        if cand[0] == 0:
            cand[0] = rng.randrange(1, q)
        if cand != f_monic and is_irreducible(cand, q):
            return cand
    raise RuntimeError(f"Could not find alternate irreducible polynomial of degree {m} over F_{q}")


# Polynomials over K = F_q[y]/(g(y)) for Cantor-Zassenhaus root finding of f(X) in K[X]

def K_add(a: List[int], b: List[int], q: int) -> List[int]:
    return poly_add(a, b, q)


def K_sub(a: List[int], b: List[int], q: int) -> List[int]:
    return poly_sub(a, b, q)


def K_mul(a: List[int], b: List[int], g: List[int], q: int) -> List[int]:
    return poly_mul_mod(a, b, g, q)


def K_inv(a: List[int], g: List[int], q: int) -> List[int]:
    # Extended Euclidean algorithm in F_q[y]
    r0, r1 = poly_trim(g, q), poly_trim(a, q)
    t0, t1 = [], [1]
    while r1:
        qu, r2 = poly_divmod(r0, r1, q)
        r0, r1 = r1, r2
        t0, t1 = t1, poly_sub(t0, poly_mul(qu, t1, q), q)
    if len(r0) != 1:
        raise ZeroDivisionError("Element not invertible in K")
    inv_c = pow(r0[0], -1, q)
    return poly_mod([(c * inv_c) % q for c in t0], g, q)


def KX_trim(P: List[List[int]]) -> List[List[int]]:
    r = list(P)
    while r and not r[-1]:
        r.pop()
    return r


def KX_add(A: List[List[int]], B: List[List[int]], q: int) -> List[List[int]]:
    n = max(len(A), len(B))
    res = []
    for i in range(n):
        va = A[i] if i < len(A) else []
        vb = B[i] if i < len(B) else []
        res.append(K_add(va, vb, q))
    return KX_trim(res)


def KX_sub(A: List[List[int]], B: List[List[int]], q: int) -> List[List[int]]:
    n = max(len(A), len(B))
    res = []
    for i in range(n):
        va = A[i] if i < len(A) else []
        vb = B[i] if i < len(B) else []
        res.append(K_sub(va, vb, q))
    return KX_trim(res)


def KX_mul(A: List[List[int]], B: List[List[int]], g: List[int], q: int) -> List[List[int]]:
    if not A or not B:
        return []
    res = [[] for _ in range(len(A) + len(B) - 1)]
    for i, ca in enumerate(A):
        if ca:
            for j, cb in enumerate(B):
                if cb:
                    res[i + j] = K_add(res[i + j], K_mul(ca, cb, g, q), q)
    return KX_trim(res)


def KX_divmod(A: List[List[int]], B: List[List[int]], g: List[int], q: int):
    A = KX_trim(A)
    B = KX_trim(B)
    db = len(B) - 1
    inv_lc = K_inv(B[-1], g, q)
    rem = list(A)
    quot = [[] for _ in range(max(0, len(A) - len(B) + 1))]
    while len(rem) - 1 >= db and rem:
        dd = (len(rem) - 1) - db
        coeff = K_mul(rem[-1], inv_lc, g, q)
        quot[dd] = coeff
        for i in range(db + 1):
            if B[i]:
                rem[dd + i] = K_sub(rem[dd + i], K_mul(coeff, B[i], g, q), q)
        rem = KX_trim(rem)
    return KX_trim(quot), rem


def KX_mod(A: List[List[int]], M: List[List[int]], g: List[int], q: int) -> List[List[int]]:
    return KX_divmod(A, M, g, q)[1]


def KX_mul_mod(A: List[List[int]], B: List[List[int]], M: List[List[int]], g: List[int], q: int) -> List[List[int]]:
    return KX_mod(KX_mul(A, B, g, q), M, g, q)


def KX_pow_mod(base: List[List[int]], exp: int, M: List[List[int]], g: List[int], q: int) -> List[List[int]]:
    res = [[1]]
    b = KX_mod(base, M, g, q)
    e = exp
    while e > 0:
        if e & 1:
            res = KX_mul_mod(res, b, M, g, q)
        b = KX_mul_mod(b, b, M, g, q)
        e >>= 1
    return res


def KX_gcd(A: List[List[int]], B: List[List[int]], g: List[int], q: int) -> List[List[int]]:
    A = KX_trim(A)
    B = KX_trim(B)
    while B:
        _, R = KX_divmod(A, B, g, q)
        A, B = B, R
    if A:
        inv_lc = K_inv(A[-1], g, q)
        A = [K_mul(c, inv_lc, g, q) if c else [] for c in A]
    return A


def eval_poly_in_K(p: List[int], alpha: List[int], g: List[int], q: int) -> List[int]:
    """Evaluate p(alpha) in K = F_q[y]/(g(y)) using Horner's method."""
    res: List[int] = []
    for c in reversed(p):
        res = K_mul(res, alpha, g, q)
        if c:
            res = K_add(res, [c], q)
    return res


def find_root_in_K(f: List[int], g: List[int], q: int, seed: int = 42) -> List[int]:
    """
    Find a root alpha of irreducible f(X) (deg m) in K = F_q[y]/(g(y)) (deg m)
    using Cantor-Zassenhaus equal-degree splitting over K[X].
    """
    m = len(g) - 1
    # Lift f(X) into K[X]
    H = [[c] if c else [] for c in f]
    rng = random.Random(seed + m * 37 + q)

    while len(H) - 1 > 1:
        # Random linear polynomial T(X) = a*X + b over K
        a = poly_trim([rng.randrange(q) for _ in range(m)], q)
        if not a:
            a = [1]
        b = poly_trim([rng.randrange(q) for _ in range(m)], q)
        T = [b, a]
        if q == 2:
            # Trace polynomial Tr_{K/F_2}(T) = sum_{i=0}^{m-1} T^(2^i) mod H
            cur = KX_mod(T, H, g, q)
            tr = list(cur)
            for _ in range(m - 1):
                cur = KX_mul_mod(cur, cur, H, g, q)
                tr = KX_add(tr, cur, q)
            D = KX_gcd(H, tr, g, q)
        else:
            # T^((q^m - 1)/2) - 1 mod H
            exp = (q ** m - 1) // 2
            pw = KX_pow_mod(T, exp, H, g, q)
            D = KX_gcd(H, KX_sub(pw, [[1]], q), g, q)

        if 1 <= len(D) - 1 < len(H) - 1:
            # Pick smaller degree factor
            Q, _ = KX_divmod(H, D, g, q)
            H = D if len(D) <= len(Q) else Q

    # Now H(X) = c0 + c1*X, root is -c0 / c1
    c0 = H[0] if len(H) > 0 else []
    c1 = H[1]
    neg_c0 = K_sub([], c0, q)
    alpha = K_mul(neg_c0, K_inv(c1, g, q), g, q)
    # Self-check: f(alpha) == 0 in K
    if eval_poly_in_K(f, alpha, g, q) != []:
        raise RuntimeError("Root check failed during field isomorphism!")
    return alpha


# ---------------------------------------------------------------------------
# Exact F_q linear algebra: solve for psi: F_q^m -> F_q^k
# ---------------------------------------------------------------------------

def solve_psi_exact(
    q: int,
    m: int,
    f: List[int],
    u_polys: List[List[int]],
    v_polys: List[List[int]],
) -> Tuple[bool, Optional[List[List[int]]], str]:
    """
    Given u_0..u_{k-1} and v_0..v_{k-1} in F_q[x]/(f), solve for an F_q-linear map
    psi: F_q^m -> F_q^k such that:
        psi(u_i * v_i) = e_i   for all 0 <= i < k
        psi(u_i * v_j) = 0     for all 0 <= i, j < k, i != j
    Returns (ok, psi_matrix_m_by_k, reason).
    """
    k = len(u_polys)
    if len(v_polys) != k:
        return False, None, "Mismatched lengths of u and v"

    # Build linear system: each row is (vec of length m, target of length k)
    # Eliminate over F_q
    pivots = {}  # col -> (vec_m, tgt_k)

    for i in range(k):
        for j in range(k):
            prod = poly_mul_mod(u_polys[i], v_polys[j], f, q)
            vec = pad_vec(prod, m)
            tgt = [0] * k
            if i == j:
                tgt[i] = 1

            for col in sorted(pivots.keys()):
                factor = vec[col]
                if factor != 0:
                    pv, pt = pivots[col]
                    for c in range(col, m):
                        vec[c] = (vec[c] - factor * pv[c]) % q
                    for c in range(k):
                        tgt[c] = (tgt[c] - factor * pt[c]) % q

            # Find first nonzero entry in vec
            pcol = -1
            for c in range(m):
                if vec[c] != 0:
                    pcol = c
                    break
            if pcol == -1:
                if any(t != 0 for t in tgt):
                    return False, None, f"Inconsistent linear system at pair ({i},{j})"
            else:
                inv = pow(vec[pcol], -1, q)
                vec = [(x * inv) % q for x in vec]
                tgt = [(x * inv) % q for x in tgt]
                pivots[pcol] = (vec, tgt)

    # Back-substitution to obtain psi(e_col) in F_q^k for col = 0..m-1
    psi = [[0] * k for _ in range(m)]
    for col in sorted(pivots.keys(), reverse=True):
        pv, pt = pivots[col]
        val = list(pt)
        for c in range(col + 1, m):
            if pv[c] != 0:
                for t in range(k):
                    val[t] = (val[t] - pv[c] * psi[c][t]) % q
        psi[col] = val

    return True, psi, "OK"


def apply_linear_map(vec: List[int], mat: List[List[int]], q: int, out_dim: int) -> List[int]:
    out = [0] * out_dim
    for i, c in enumerate(vec):
        if c:
            row = mat[i]
            for j in range(out_dim):
                out[j] = (out[j] + c * row[j]) % q
    return out


def verify_witness(
    q: int,
    m: int,
    f_poly: List[int],
    u_polys: List[List[int]],
    v_polys: Optional[List[List[int]]] = None,
    check_alt_poly: bool = True,
    exhaustive_limit: int = 65536,
    explicit_psi: Optional[List[List[int]]] = None,
) -> Tuple[bool, dict]:
    """
    Full clean-room verification of an RMFE witness.
    """
    info = {
        "q": q,
        "k": len(u_polys),
        "m": m,
        "symmetric": v_polys is None,
        "irreducible": False,
        "basis_ok": False,
        "exhaustive_pairs": 0,
        "alt_poly_ok": False,
        "error": None,
    }
    if not is_prime(q):
        info["error"] = f"Base field q={q} is not prime"
        return False, info

    f = poly_trim(f_poly, q)
    if len(f) - 1 != m:
        info["error"] = f"Modulus degree {len(f)-1} != m={m}"
        return False, info

    if not is_irreducible(f, q):
        info["error"] = "Modulus polynomial is NOT irreducible"
        return False, info
    info["irreducible"] = True

    k = len(u_polys)
    u_norm = [poly_mod(poly_trim(u, q), f, q) for u in u_polys]
    v_norm = u_norm if v_polys is None else [poly_mod(poly_trim(v, q), f, q) for v in v_polys]

    if explicit_psi is not None:
        psi = explicit_psi
        if len(psi) != m or any(len(row) != k for row in psi):
            info["error"] = "Explicit psi has wrong dimensions"
            return False, info
    else:
        ok, psi, reason = solve_psi_exact(q, m, f, u_norm, v_norm)
        if not ok or psi is None:
            info["error"] = reason
            return False, info

    # 1. Exact basis check: psi(u_i * v_j) == delta_{ij} e_i
    for i in range(k):
        for j in range(k):
            prod = pad_vec(poly_mul_mod(u_norm[i], v_norm[j], f, q), m)
            got = apply_linear_map(prod, psi, q, k)
            want = [1 if (i == j and t == i) else 0 for t in range(k)]
            if got != want:
                info["error"] = f"Basis check failed at ({i},{j}): got {got}, want {want}"
                return False, info
    info["basis_ok"] = True

    # 2. Exhaustive q^(2k)-pair check when feasible
    total_pairs = q ** (2 * k)
    if total_pairs <= exhaustive_limit:
        n_vecs = q ** k
        # Precompute phi_1(x) and phi_2(y)
        vecs = []
        phi1 = []
        phi2 = []
        for idx in range(n_vecs):
            x = []
            tmp = idx
            for _ in range(k):
                x.append(tmp % q)
                tmp //= q
            vecs.append(x)
            p1: List[int] = []
            p2: List[int] = []
            for i, ci in enumerate(x):
                if ci:
                    p1 = poly_add(p1, [(c * ci) % q for c in u_norm[i]], q)
                    p2 = poly_add(p2, [(c * ci) % q for c in v_norm[i]], q)
            phi1.append(p1)
            phi2.append(p2)

        checked = 0
        for ix in range(n_vecs):
            x = vecs[ix]
            p1 = phi1[ix]
            y_start = ix if v_polys is None else 0
            for iy in range(y_start, n_vecs):
                y = vecs[iy]
                prod = pad_vec(poly_mul_mod(p1, phi2[iy], f, q), m)
                got = apply_linear_map(prod, psi, q, k)
                want = [(x[t] * y[t]) % q for t in range(k)]
                if got != want:
                    info["error"] = f"Exhaustive check failed at x={x}, y={y}: got {got}, want {want}"
                    return False, info
                checked += 1 if (v_polys is not None or ix == iy) else 2
        info["exhaustive_pairs"] = checked

    # 3. Alternate irreducible polynomial transfer check
    if check_alt_poly:
        g = find_alternate_irreducible(f, q)
        alpha = find_root_in_K(f, g, q)
        u_alt = [eval_poly_in_K(u, alpha, g, q) for u in u_norm]
        v_alt = None if v_polys is None else [eval_poly_in_K(v, alpha, g, q) for v in v_norm]
        alt_ok, alt_info = verify_witness(
            q, m, g, u_alt, v_alt, check_alt_poly=False, exhaustive_limit=exhaustive_limit
        )
        if not alt_ok:
            info["error"] = f"Alternate polynomial check failed: {alt_info['error']}"
            return False, info
        info["alt_poly_ok"] = True
        info["alt_poly"] = g

    return True, info


# ---------------------------------------------------------------------------
# Gate 0 witnesses + tamper-rejection test suite
# ---------------------------------------------------------------------------

GATE0_WITNESSES = [
    {"name": "(2,3)_2", "q": 2, "m": 3, "poly_int": 0xB, "u_ints": [1, 2]},
    {"name": "(3,5)_2", "q": 2, "m": 5, "poly_int": 0x25, "u_ints": [1, 2, 29]},
    {"name": "(4,8)_2", "q": 2, "m": 8, "poly_int": 0x11B, "u_ints": [1, 2, 19, 228]},
    {"name": "(5,10)_2", "q": 2, "m": 10, "poly_int": 0x409, "u_ints": [1, 2, 376, 453, 641]},
    {"name": "(6,13)_2", "q": 2, "m": 13, "poly_int": 0x201B, "u_ints": [1, 1654, 6528, 1357, 5440, 2714]},
    {"name": "(6,14)_2", "q": 2, "m": 14, "poly_int": 0x402B, "u_ints": [1, 6226, 4827, 10240, 16219, 4914]},
]


def parse_witness_entry(entry: dict) -> Tuple[str, int, int, List[int], List[List[int]], Optional[List[List[int]]]]:
    q = int(entry.get("q", 2))
    m = int(entry["m"])

    if "poly" in entry and isinstance(entry["poly"], list):
        f_poly = [int(c) % q for c in entry["poly"]]
    elif "poly_coeffs" in entry:
        f_poly = [int(c) % q for c in entry["poly_coeffs"]]
    elif "poly_hex" in entry:
        f_poly = int_to_poly(int(entry["poly_hex"], 0), q)
    elif "poly_int" in entry:
        f_poly = int_to_poly(int(entry["poly_int"]), q)
    elif "poly" in entry and isinstance(entry["poly"], (int, str)):
        val = int(entry["poly"], 0) if isinstance(entry["poly"], str) else int(entry["poly"])
        f_poly = int_to_poly(val, q)
    else:
        raise ValueError(f"Witness missing modulus polynomial: {entry.keys()}")

    def parse_vec_list(raw):
        if raw and isinstance(raw[0], list):
            return [[int(c) % q for c in p] for p in raw]
        return [int_to_poly(int(x), q) for x in raw]

    if "u_polys" in entry:
        u_polys = parse_vec_list(entry["u_polys"])
    elif "u_vecs" in entry:
        u_polys = parse_vec_list(entry["u_vecs"])
    elif "u_ints" in entry:
        u_polys = parse_vec_list(entry["u_ints"])
    elif "u_base3_ids" in entry:
        u_polys = parse_vec_list(entry["u_base3_ids"])
    elif "u" in entry:
        u_polys = parse_vec_list(entry["u"])
    else:
        raise ValueError(f"Witness missing u: {entry.keys()}")

    v_polys = None
    for vk in ("v_polys", "v_vecs", "v_ints", "v"):
        if vk in entry and entry[vk] is not None:
            v_polys = parse_vec_list(entry[vk])
            break

    name = entry.get("name") or f"({len(u_polys)},{m})_{q}"
    return name, q, m, f_poly, u_polys, v_polys


def run_tamper_tests() -> bool:
    print("\n--- Tamper-Rejection Tests ---")
    all_rejected = True

    # Test 1: Reducible polynomial x^8 + 1 = (x+1)^8 over F_2
    ok1, info1 = verify_witness(2, 8, int_to_poly(0x101, 2), [int_to_poly(x, 2) for x in [1, 2, 19, 228]])
    print(f"[Tamper 1] Reducible modulus (x^8+1): rejected={not ok1} ({info1['error']})")
    all_rejected &= (not ok1)

    # Test 2: Bit-flip in tight (4,8)_2 witness u[3] ^= 1
    ok2, info2 = verify_witness(2, 8, int_to_poly(0x11B, 2), [int_to_poly(x, 2) for x in [1, 2, 19, 229]])
    print(f"[Tamper 2] Perturbed tight witness (4,8)_2 u[3]^=1: rejected={not ok2} ({info2['error']})")
    all_rejected &= (not ok2)

    # Test 3: Duplicate basis element in (5,10)_2
    ok3, info3 = verify_witness(2, 10, int_to_poly(0x409, 2), [int_to_poly(x, 2) for x in [1, 2, 376, 453, 453]])
    print(f"[Tamper 3] Duplicate element in (5,10)_2: rejected={not ok3} ({info3['error']})")
    all_rejected &= (not ok3)

    # Test 4: Corrupt explicit psi matrix by flipping 1 bit on valid (6,13)_2
    f13 = int_to_poly(0x201B, 2)
    u13 = [int_to_poly(x, 2) for x in [1, 1654, 6528, 1357, 5440, 2714]]
    ok_sol, psi13, _ = solve_psi_exact(2, 13, f13, u13, u13)
    assert ok_sol and psi13 is not None
    psi13_bad = [list(row) for row in psi13]
    psi13_bad[0][0] ^= 1
    ok4, info4 = verify_witness(2, 13, f13, u13, check_alt_poly=False, explicit_psi=psi13_bad)
    print(f"[Tamper 4] Corrupted psi (1 bit flip on (6,13)_2): rejected={not ok4} ({info4['error']})")
    all_rejected &= (not ok4)

    # Test 5: Impossible parameters (4,7)_2 candidate
    ok5, info5 = verify_witness(2, 7, int_to_poly(0x83, 2), [int_to_poly(x, 2) for x in [1, 2, 4, 8]])
    print(f"[Tamper 5] Invalid (4,7)_2 candidate: rejected={not ok5} ({info5['error']})")
    all_rejected &= (not ok5)

    return all_rejected


def main():
    parser = argparse.ArgumentParser(description="Clean-room Python RMFE verifier")
    parser.add_argument("--gate0", action="store_true", help="Verify all Gate 0 witnesses + tamper tests")
    parser.add_argument("--json", type=str, help="Path to JSON file containing witnesses")
    parser.add_argument("--no-alt-poly", action="store_true", help="Skip alternate irreducible polynomial transfer")
    args = parser.parse_args()

    if not args.gate0 and not args.json:
        args.gate0 = True

    entries = []
    if args.gate0:
        entries.extend(GATE0_WITNESSES)
    if args.json:
        with open(args.json, "r") as fh:
            data = json.load(fh)
        if isinstance(data, dict) and "witnesses" in data:
            entries.extend(data["witnesses"])
        elif isinstance(data, list):
            entries.extend(data)
        elif isinstance(data, dict):
            # Support grouped dicts like {"bilinear_f2": [...], "symmetric_f3": [...]}
            found_lists = False
            for k_grp, v_grp in data.items():
                if isinstance(v_grp, list) and v_grp and isinstance(v_grp[0], dict):
                    entries.extend(v_grp)
                    found_lists = True
            if not found_lists:
                entries.append(data)
        else:
            raise ValueError("Unrecognized JSON structure")

    all_ok = True
    print(f"=== Python Clean-Room Verifier ({len(entries)} witnesses) ===")
    for entry in entries:
        name, q, m, f_poly, u_polys, v_polys = parse_witness_entry(entry)
        ok, info = verify_witness(
            q, m, f_poly, u_polys, v_polys, check_alt_poly=not args.no_alt_poly
        )
        mode = "sym" if info["symmetric"] else "asym"
        exh = f"{info['exhaustive_pairs']} pairs" if info["exhaustive_pairs"] else "basis-exact"
        alt = "alt-poly OK" if info["alt_poly_ok"] else ("alt-poly SKIP" if args.no_alt_poly else "alt-poly FAIL")
        status = "PASS" if ok else f"FAIL ({info['error']})"
        print(f"  {name:14s} [F_{q}, k={info['k']}, m={m}, {mode}] | {exh:14s} | {alt:13s} | {status}")
        all_ok &= ok

    if args.gate0:
        tamper_ok = run_tamper_tests()
        all_ok &= tamper_ok

    print(f"\nOVERALL PYTHON VERIFIER STATUS: {'PASS' if all_ok else 'FAIL'}")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
