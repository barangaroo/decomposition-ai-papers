#!/usr/bin/env python3
"""
Exact verifier (Python 3 standard library) for the four certificate files in ../certs:
  delsarte_unique_sum_certs.json      Theorem 4 (binomial majorants, Newton majorants, Table 3)
                                      and Theorem 6(a) (Delsarte-Krawtchouk dual certificates, Table 2)
  f5_12_6_6_unique_sum_census.json    Theorem 6(b) (the 31 stored [12,6,6]_5 codes)
  zonotope_macwilliams_certs.json     Proposition 9 value 145/27 and Theorem 10 (Table 4, 1008/1296)
  transpose_asymmetry_certs.json      Theorem 7(b)

Only int and fractions.Fraction arithmetic is used. Floating-point literals, duplicate JSON keys
and JSON booleans in integer fields are rejected. Every printed line follows the assertions it
summarises. The program does not check the proofs on paper, the completeness of the cited
classification of [12,6,6]_5 codes, or the pairwise inequivalence of the 31 stored codes.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import math
import os
import sys
from fractions import Fraction


def load_json_no_floats(path: str):
    def reject_float(s: str):
        raise ValueError(f"Floating-point literal rejected in {path}: {s}")

    def reject_const(s: str):
        raise ValueError(f"Non-finite constant rejected in {path}: {s}")

    def no_duplicates(pairs):
        keys = [k for k, _ in pairs]
        if len(keys) != len(set(keys)):
            raise ValueError(f"Duplicate JSON key rejected in {path}: {keys}")
        return dict(pairs)

    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    # Strict single-document check (json.loads rejects trailing garbage by default)
    obj = json.loads(raw, parse_float=reject_float, parse_constant=reject_const,
                     object_pairs_hook=no_duplicates)
    reject_misplaced_bools(obj, path)
    return obj


BOOL_KEYS = {"ajt_holds_M", "ajt_holds_MT", "P_1_1_M_zero", "P_1_1_MT_zero", "identical_poly"}


def reject_misplaced_bools(obj, path, key=None):
    """JSON true/false is accepted only in the five boolean fields; elsewhere it is an error."""
    if isinstance(obj, bool):
        if key not in BOOL_KEYS:
            raise ValueError(f"JSON boolean in non-boolean field {key!r} rejected in {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            reject_misplaced_bools(v, path, k)
    elif isinstance(obj, list):
        for v in obj:
            reject_misplaced_bools(v, path, key)
    elif key in BOOL_KEYS:
        raise ValueError(f"Field {key!r} must be a JSON boolean in {path}")


def is_prime(n: int) -> bool:
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def parse_exact_int_str(s: str) -> int:
    if not isinstance(s, str) or len(s) == 0:
        raise ValueError(f"Expected integer string, got {s!r}")
    if s[0] == "-":
        digits = s[1:]
    else:
        digits = s
    if not digits.isdigit():
        raise ValueError(f"Invalid integer string: {s!r}")
    return int(s)


def parse_reduced_frac(pair) -> Fraction:
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"Expected [num, den] pair, got {pair!r}")
    num = parse_exact_int_str(pair[0])
    den = parse_exact_int_str(pair[1])
    if den <= 0:
        raise ValueError(f"Non-positive denominator: {den}")
    if math.gcd(abs(num), den) != 1:
        raise ValueError(f"Fraction {num}/{den} is not in lowest terms")
    return Fraction(num, den)


def krawtchouk(k: int, x: int, N: int, q: int) -> int:
    s = 0
    for j in range(k + 1):
        if j <= x and k - j <= N - x:
            term = math.comb(x, j) * math.comb(N - x, k - j) * ((q - 1) ** (k - j))
            s += -term if (j & 1) else term
    return s


def matrix_rank_mod_p(mat, p: int) -> int:
    rows = len(mat)
    cols = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(val * inv) % p for val in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def binomial_majorant_certifies(p: int, n: int, d: int) -> bool:
    """True iff F*_{p,n,d} majorises (p-1)^{-w} on {d..2n} and U(p,n,d) < 2 (exact)."""
    N = 2 * n
    if not (N - p + 2 > d):
        return False
    denom = math.comb(N - d, p - 1)
    # F*(w) >= (p-1)^{-w}, multiplied by denom*(p-1)^N > 0
    lhs_const = denom * (p - 1) ** (p - 2)
    for w in range(d, N + 1):
        if math.comb(N - w, p - 1) * (p - 1) ** (N - d) + lhs_const < denom * (p - 1) ** (N - w):
            return False
    U = (1 + Fraction((p ** (n - p + 1) - 1) * math.comb(N, p - 1), denom * (p - 1) ** d)
         + Fraction(p ** n - 1, (p - 1) ** (N - p + 2)))
    return U < 2


def verify_delsarte_unique_sum(cert_dir: str):
    path = os.path.join(cert_dir, "delsarte_unique_sum_certs.json")
    data = load_json_no_floats(path)
    expected_keys = {
        "primes_covered",
        "binomial_lagrange_certs",
        "newton_degree_p_minus_1_certs",
        "full_delsarte_dual_certs",
    }
    assert set(data.keys()) == expected_keys, f"Unexpected keys: {data.keys()}"

    primes = data["primes_covered"]
    expected_primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 79]
    assert primes == expected_primes, "primes_covered mismatch"
    for p in primes:
        assert is_prime(p) and p >= 5
        # Ball (2012) MDS obstruction arithmetic: 2*(p-1) > p + 1 for all p >= 5
        assert 2 * (p - 1) > p + 1

    # 1. Verify all closed-form Binomial-Lagrange certificates F*_{p,n,d}
    bl_certs = data["binomial_lagrange_certs"]
    assert len(bl_certs) == 89
    seen_n_p = set()
    seen_n_p1 = set()
    seen_3half = set()
    seen_finite_base = set()
    seen_max = {}
    seen_bl = set()
    for rec in bl_certs:
        assert set(rec.keys()) == {"tag", "p", "n", "d_perp", "d_primal", "upper_bound"}
        tag = rec["tag"]
        p = rec["p"]
        n = rec["n"]
        dp = rec["d_perp"]
        d = rec["d_primal"]
        bl_key = (tag, p, n, d)
        assert bl_key not in seen_bl, f"Duplicate F* record: {bl_key}"
        seen_bl.add(bl_key)
        ub_claimed = parse_reduced_frac(rec["upper_bound"])
        assert p in primes and is_prime(p)
        assert dp == p and 3 <= d <= p and n >= p
        N = 2 * n
        assert N - p + 2 > d
        if tag == "n_eq_p_d3":
            assert n == p and d == 3
            seen_n_p.add(p)
        elif tag == "n_eq_p_plus_1_d3":
            assert n == p + 1 and d == 3 and p >= 11
            seen_n_p1.add(p)
        elif tag == "n_eq_floor_3p_div_2_dp":
            assert n == (3 * p) // 2 and d == p
            seen_3half.add(p)
        elif tag == "finite_base_dp":
            assert p in (5, 7, 11, 13, 17) and d == p and p <= n < (3 * p) // 2
            seen_finite_base.add((p, n))
        elif tag == "max_n_closed_form_dp":
            assert d == p and n > (3 * p) // 2
            assert p not in seen_max, f"Two max_n records for p={p}"
            seen_max[p] = n
        else:
            raise AssertionError(f"Unknown tag: {tag}")

        # Exact pointwise verification F*(w) >= (p-1)^{-w} for EVERY w in [d, N]
        denom = math.comb(N - d, p - 1)
        c_const = Fraction(1, (p - 1) ** (N - p + 2))
        for w in range(d, N + 1):
            fx = Fraction(math.comb(N - w, p - 1), denom * ((p - 1) ** d)) + c_const
            assert fx >= Fraction(1, (p - 1) ** w), f"Pointwise F* failed at ({p},{n},{d},w={w})"
        # Exact closed-form upper bound
        T1 = Fraction((p ** (n - p + 1) - 1) * math.comb(N, p - 1), denom * ((p - 1) ** d))
        T2 = Fraction(p ** n - 1, (p - 1) ** (N - p + 2))
        U = 1 + T1 + T2
        # Cross-check expectation directly via binomial summation for p <= 23
        if p <= 23:
            direct = Fraction(0)
            for x in range(N + 1):
                fx = Fraction(math.comb(N - x, p - 1), denom * ((p - 1) ** d)) + c_const
                direct += math.comb(N, x) * ((p - 1) ** x) * fx
            F0 = Fraction(math.comb(N, p - 1), denom * ((p - 1) ** d)) + c_const
            assert 1 + direct / (p ** n) - F0 == U
        assert U == ub_claimed, f"F* bound mismatch for {rec}"
        assert U < 2, f"F* bound >= 2 for {rec}"

    assert seen_n_p == set(primes)
    assert seen_n_p1 == {p for p in primes if p >= 11}
    assert seen_3half == set(primes)
    expected_finite_base = {(p, n) for p in (5, 7, 11, 13, 17) for n in range(p, (3 * p) // 2)}
    assert seen_finite_base == expected_finite_base

    # Table 3, last column: n_max(p) is the largest n such that every n' in [p, n] is certified
    # with d = p; n_max(p) + 1 is not. A max_n record exists exactly when n_max(p) > floor(3p/2).
    nmax_table = {}
    for p in primes:
        n = p
        while binomial_majorant_certifies(p, n, p):
            n += 1
        nmax = n - 1
        assert nmax >= (3 * p) // 2, f"regime (c) range fails at p={p}"
        nmax_table[p] = nmax
        if nmax > (3 * p) // 2:
            assert seen_max.get(p) == nmax, f"max_n record for p={p} is not maximal (computed {nmax})"
        else:
            assert p not in seen_max, f"unexpected max_n record for p={p}"
    assert set(seen_max) == {p for p in primes if nmax_table[p] > (3 * p) // 2}

    # 2. Verify degree-(p-1) Newton interpolating majorants
    newton_certs = data["newton_degree_p_minus_1_certs"]
    assert len(newton_certs) == 2
    seen_newton = set()
    for rec in newton_certs:
        assert set(rec.keys()) == {"p", "n", "d_perp", "d_primal", "nodes", "newton_coeffs", "upper_bound"}
        p, n, dp, d = rec["p"], rec["n"], rec["d_perp"], rec["d_primal"]
        seen_newton.add((p, n, dp, d))
        N = 2 * n
        assert is_prime(p) and dp == p and d >= 3
        nodes = rec["nodes"]
        assert len(nodes) == p
        assert all(isinstance(v, int) and not isinstance(v, bool) for v in nodes)
        assert nodes[0] == d and all(nodes[i] < nodes[i + 1] for i in range(p - 1)) and nodes[-1] <= N
        # Recompute divided differences from scratch
        dd = [Fraction(1, (p - 1) ** w) for w in nodes]
        coeffs = [dd[0]]
        for k in range(1, p):
            for i in range(p - 1, k - 1, -1):
                dd[i] = (dd[i] - dd[i - 1]) / (nodes[i] - nodes[i - k])
            coeffs.append(dd[k])
        stored_coeffs = [parse_reduced_frac(pair) for pair in rec["newton_coeffs"]]
        assert coeffs == stored_coeffs, "Newton coefficients mismatch"

        def eval_F(x):
            val = coeffs[-1]
            for k in range(p - 2, -1, -1):
                val = val * (x - nodes[k]) + coeffs[k]
            return val

        for w in range(d, N + 1):
            assert eval_F(w) >= Fraction(1, (p - 1) ** w), f"Newton pointwise failed at w={w}"
        s = sum(math.comb(N, x) * ((p - 1) ** x) * eval_F(x) for x in range(N + 1))
        U = 1 + s / (p ** n) - eval_F(0)
        assert U == parse_reduced_frac(rec["upper_bound"])
        assert U < 2
    assert seen_newton == {(5, 6, 5, 3), (7, 8, 7, 3)}, "Newton cert parameter set mismatch"

    # 3. Verify all 7 full Delsarte-Krawtchouk dual certificates
    dual_certs = data["full_delsarte_dual_certs"]
    assert len(dual_certs) == 7
    seen_dual = set()
    for rec in dual_certs:
        assert set(rec.keys()) == {
            "p", "n", "d_perp", "d_primal", "active_w", "active_k",
            "common_denominator", "lambda_numerators", "upper_bound",
        }
        p, n, dp, d = rec["p"], rec["n"], rec["d_perp"], rec["d_primal"]
        seen_dual.add((p, n, dp, d))
        N = 2 * n
        assert is_prime(p) and dp == p and 3 <= d <= p and n >= p
        D = parse_exact_int_str(rec["common_denominator"])
        assert D > 0
        u_nums = [parse_exact_int_str(s) for s in rec["lambda_numerators"]]
        assert len(u_nums) == N + 1
        active_w = rec["active_w"]
        active_k = rec["active_k"]
        assert len(active_w) == len(active_k)
        assert sorted(set(active_w)) == active_w and active_w[0] == 0 and active_w[-1] <= N
        assert sorted(set(active_k)) == active_k and active_k[0] >= dp and active_k[-1] <= N
        for w in range(N + 1):
            if w not in active_w:
                assert u_nums[w] == 0, f"Nonzero lambda outside active_w at w={w}"
        # Dual sign constraint: lam_w <= 0 for all w >= d
        for w in range(d, N + 1):
            assert u_nums[w] <= 0, f"Dual sign violation lam[{w}] > 0"
        lam = [Fraction(u, D) for u in u_nums]
        z_rat = Fraction(p - 2, 2 * (p - 1))
        scale_4p = Fraction(4, p) ** n
        # Dual feasibility G(k) >= (4/p)^n * z^k for ALL k in [dp, N], equality on active_k
        for k in range(dp, N + 1):
            Gk = sum(lam[w] * krawtchouk(w, k, N, p) for w in range(N + 1))
            tgt = scale_4p * (z_rat ** k)
            assert Gk >= tgt, f"Dual Krawtchouk violation at ({p},{n}) k={k}"
            if k in active_k:
                assert Gk == tgt, f"Active basis equality violated at ({p},{n}) k={k}"
        G0 = sum(lam[w] * math.comb(N, w) * ((p - 1) ** w) for w in range(N + 1))
        ub = scale_4p + (p ** n) * lam[0] - G0
        assert ub == parse_reduced_frac(rec["upper_bound"])
        assert ub < 2
    assert seen_dual == {
        (5, 5, 5, 3), (5, 6, 5, 3), (5, 7, 5, 4), (5, 8, 5, 5),
        (7, 7, 7, 3), (7, 8, 7, 3), (7, 12, 7, 7),
    }, "Full Delsarte dual parameter set mismatch"

    print(f"delsarte_unique_sum_certs.json: {len(bl_certs)} binomial-majorant bounds, {len(newton_certs)} Newton majorants "
          f"and {len(dual_certs)} Delsarte-Krawtchouk dual certificates checked, all bounds below 2.")
    print("n_max(p) for p = " + ", ".join(f"{p}: {nmax_table[p]}" for p in primes) + ".")


def verify_f5_12_6_6_census(cert_dir: str):
    path = os.path.join(cert_dir, "f5_12_6_6_unique_sum_census.json")
    data = load_json_no_floats(path)
    assert set(data.keys()) == {
        "q", "n", "k", "d_target", "num_classes", "min_W_C_perp", "max_W_C_perp", "classes"
    }
    p, n_len, k_dim, d_tgt = data["q"], data["n"], data["k"], data["d_target"]
    assert (p, n_len, k_dim, d_tgt) == (5, 12, 6, 6)
    classes = data["classes"]
    assert data["num_classes"] == 31 and len(classes) == 31

    min_W = None
    max_W = None
    seen_G = set()
    invertible_blocks = 0
    for idx, rec in enumerate(classes):
        assert set(rec.keys()) == {
            "class_index", "G", "d_min_C", "d_min_C_perp", "A", "B", "W_C_at_1_4", "W_C_perp_at_1_4"
        }
        assert rec["class_index"] == idx + 1
        G = rec["G"]
        G_key = tuple(tuple(r) for r in G)
        assert G_key not in seen_G, f"Duplicate G matrix at class {idx+1}"
        seen_G.add(G_key)
        assert len(G) == k_dim and all(len(r) == n_len for r in G)
        assert all(isinstance(x, int) and not isinstance(x, bool) and 0 <= x < p for r in G for x in r)
        assert matrix_rank_mod_p(G, p) == k_dim, f"Rank-deficient G at class {idx+1}"
        assert all(G[r][:k_dim] == [int(c == r) for c in range(k_dim)] for r in range(k_dim)), "G not systematic"
        if matrix_rank_mod_p([row[k_dim:] for row in G], p) == k_dim:
            invertible_blocks += 1

        # Enumerate all 5^6 = 15625 codewords from G
        vecs = [[0] * n_len]
        for row in G:
            nxt = []
            for v in vecs:
                for c in range(p):
                    if c == 0:
                        nxt.append(v)
                    else:
                        nxt.append([(v[j] + c * row[j]) % p for j in range(n_len)])
            vecs = nxt
        A = [0] * (n_len + 1)
        for v in vecs:
            A[sum(1 for x in v if x != 0)] += 1
        assert A == rec["A"], f"Weight dist A mismatch at class {idx+1}"
        assert A[0] == 1 and sum(A) == p ** k_dim

        # Exact Krawtchouk dual weight enumerator
        B_num = [sum(A[w] * krawtchouk(r, w, n_len, p) for w in range(n_len + 1)) for r in range(n_len + 1)]
        assert all(val % (p ** k_dim) == 0 for val in B_num)
        B = [val // (p ** k_dim) for val in B_num]
        assert B == rec["B"], f"Dual weight dist B mismatch at class {idx+1}"
        assert B[0] == 1 and sum(B) == p ** k_dim

        d_primal = min(w for w in range(1, n_len + 1) if A[w] > 0)
        d_dual = min(w for w in range(1, n_len + 1) if B[w] > 0)
        assert d_primal == rec["d_min_C"] == 6
        assert d_dual == rec["d_min_C_perp"] == 6

        W_C = sum(A[w] * Fraction(1, 4 ** w) for w in range(n_len + 1))
        W_dual_direct = sum(B[w] * Fraction(1, 4 ** w) for w in range(n_len + 1))
        W_dual_mw = (Fraction(4, 5) ** 6) * sum(A[w] * (Fraction(3, 8) ** w) for w in range(n_len + 1))
        assert W_dual_direct == W_dual_mw
        assert W_C == parse_reduced_frac(rec["W_C_at_1_4"]) and W_C < 2
        assert W_dual_direct == parse_reduced_frac(rec["W_C_perp_at_1_4"]) and W_dual_direct < 2

        if min_W is None or W_dual_direct < min_W:
            min_W = W_dual_direct
        if max_W is None or W_dual_direct > max_W:
            max_W = W_dual_direct

    assert min_W == parse_reduced_frac(data["min_W_C_perp"])
    assert max_W == parse_reduced_frac(data["max_W_C_perp"])
    assert invertible_blocks == 29
    print(f"f5_12_6_6_unique_sum_census.json: 31 stored [12,6,6]_5 codes checked, W_(C-perp)(1/4) in [{min_W}, {max_W}], below 2; "
          f"{invertible_blocks} of the 31 stored systematic matrices [I|M] have M invertible.")


def mds_weight_dist_exact(d: int, m: int, p: int):
    dmin = d - m + 1
    B = [0] * (d + 1)
    B[0] = 1
    for w in range(dmin, d + 1):
        s = 0
        for j in range(0, w - dmin + 1):
            term = math.comb(w, j) * (p ** (w - dmin + 1 - j) - 1)
            s += -term if (j & 1) else term
        B[w] = math.comb(d, w) * s
    return B


def verify_zonotope_macwilliams(cert_dir: str):
    path = os.path.join(cert_dir, "zonotope_macwilliams_certs.json")
    data = load_json_no_floats(path)
    assert set(data.keys()) == {
        "packings", "first_moment_separation_C7_d5", "markov_sharpness_census_5_2_7"
    }

    packings = data["packings"]
    assert len(packings) == 11
    packing_by_label = {}
    # label -> (p, d, m, t, K) exactly as in Table 4 of the paper
    expected_params = {
        "C5_d3_t1": (5, 3, 2, 1, 2), "C5_d4_t1": (5, 4, 3, 1, 5), "C7_d4_t1": (7, 4, 2, 1, 2),
        "C7_d5_t1": (7, 5, 3, 1, 7), "C7_d6_t1": (7, 6, 3, 1, 3), "C11_d4_t1": (11, 4, 2, 1, 6),
        "C13_d4_t1": (13, 4, 2, 1, 8), "C7sq_d3_t2": (7, 3, 2, 2, 1), "C11sq_d3_t2": (11, 3, 2, 2, 3),
        "C13sq_d3_t2": (13, 3, 2, 2, 4), "C13sq_d5_t2": (13, 5, 3, 2, 4),
    }
    for rec in packings:
        assert set(rec.keys()) == {
            "label", "p", "d", "m", "k_code", "t", "eval_points", "lambda", "P_lambda",
            "dual_weight_dist_B", "macwilliams_energy", "zonotope_size",
            "K_translates", "translates", "certified_alpha",
        }
        p, d, m, k_code, t = rec["p"], rec["d"], rec["m"], rec["k_code"], rec["t"]
        assert rec["label"] in expected_params, f"Unknown packing label {rec['label']!r}"
        assert (p, d, m, t, rec["K_translates"]) == expected_params[rec["label"]], \
            f"Parameters of {rec['label']} differ from the stated table"
        assert is_prime(p) and p >= 5
        assert 1 <= m < d <= p and k_code == d - m
        assert 1 <= t <= (p - 1) // 2

        eval_pts = rec["eval_points"]
        lam = rec["lambda"]
        assert len(eval_pts) == d and len(set(eval_pts)) == d
        assert all(isinstance(a, int) and not isinstance(a, bool) and 0 <= a < p for a in eval_pts)
        assert len(lam) == d
        assert all(isinstance(v, int) and not isinstance(v, bool) and 1 <= v < p for v in lam)

        # Verify P_lambda matches Vandermonde scaled by lambda
        P_expected = [[(pow(eval_pts[c], r, p) * lam[c]) % p for c in range(d)] for r in range(m)]
        assert rec["P_lambda"] == P_expected, f"P_lambda mismatch for {rec['label']}"
        assert matrix_rank_mod_p(P_expected, p) == m

        # Directly enumerate all p^m codewords of C^perp = rowspan(P_lambda) to verify MDS & B!
        vecs = [[0] * d]
        for row in P_expected:
            nxt = []
            for v in vecs:
                for coeff in range(p):
                    if coeff == 0:
                        nxt.append(v)
                    else:
                        nxt.append([(v[j] + coeff * row[j]) % p for j in range(d)])
            vecs = nxt
        B_enum = [0] * (d + 1)
        for v in vecs:
            B_enum[sum(1 for x in v if x != 0)] += 1
        B_mds = mds_weight_dist_exact(d, m, p)
        assert B_enum == B_mds == rec["dual_weight_dist_B"], f"MDS weight dist mismatch for {rec['label']}"

        # Verify MacWilliams energy BOTH via MacWilliams transform AND closed-form MDS formula
        u = Fraction(p - 1 - 2 * t, (2 * t + 1) * (p - 1))
        W_mw = Fraction((2 * t + 1) ** d, p ** m) * sum(B_enum[w] * (u ** w) for w in range(d + 1))
        x = Fraction(2 * t, p - 1)
        W_closed = 1 + sum(
            math.comb(d, r) * ((1 - x) ** r) * (x ** (d - r)) * (p ** (d - m - r) - 1)
            for r in range(d - m + 1)
        )
        assert W_mw == W_closed == parse_reduced_frac(rec["macwilliams_energy"])
        assert W_mw < 3, f"Energy >= 3 for {rec['label']}"

        # Enumerate zonotope Sigma_t(P_lambda) = P_lambda({0..t}^d) and verify collision-free!
        base = t + 1
        sig = []
        sig_set = set()
        for idx in range(base ** d):
            v = [0] * m
            tmp = idx
            for c in range(d):
                dig = tmp % base
                tmp //= base
                if dig:
                    for r in range(m):
                        v[r] = (v[r] + dig * P_expected[r][c]) % p
            tup = tuple(v)
            assert tup not in sig_set, f"Zonotope collision in {rec['label']}"
            sig_set.add(tup)
            sig.append(tup)
        assert len(sig) == base ** d == rec["zonotope_size"]

        # Verify disjointness of all K translates t_i + Sigma_t(P_lambda) in F_p^m
        translates = rec["translates"]
        K = rec["K_translates"]
        assert len(translates) == K >= 1
        for tr in translates:
            assert len(tr) == m and all(isinstance(v, int) and not isinstance(v, bool) and 0 <= v < p for v in tr)
        used = set()
        for tr in translates:
            for s in sig:
                pt = tuple((tr[r] + s[r]) % p for r in range(m))
                assert pt not in used, f"Overlapping translates in {rec['label']}"
                used.add(pt)
        assert len(used) == K * (base ** d)
        assert rec["certified_alpha"] == K * (p ** (d - m))
        assert rec["label"] not in packing_by_label, f"Duplicate packing label: {rec['label']}"
        packing_by_label[rec["label"]] = rec

    assert set(packing_by_label.keys()) == {
        "C5_d3_t1", "C5_d4_t1", "C7_d4_t1", "C7_d5_t1", "C7_d6_t1",
        "C11_d4_t1", "C13_d4_t1", "C7sq_d3_t2", "C11sq_d3_t2", "C13sq_d3_t2", "C13sq_d5_t2",
    }, "Packing label set mismatch"

    # Verify first-moment separation record
    sep = data["first_moment_separation_C7_d5"]
    assert set(sep.keys()) == {
        "p", "d", "m_direct", "k_direct", "t", "dual_weight_dist_B",
        "W_MDS_direct", "coset_seed_label", "coset_seed_alpha",
    }
    assert (sep["p"], sep["d"], sep["m_direct"], sep["k_direct"], sep["t"]) == (7, 5, 2, 3, 1)
    B_sep = mds_weight_dist_exact(5, 2, 7)
    assert B_sep == sep["dual_weight_dist_B"]
    x_sep = Fraction(2, 6)
    W_sep = 1 + sum(math.comb(5, r) * ((1 - x_sep) ** r) * (x_sep ** (5 - r)) * (7 ** (3 - r) - 1) for r in range(4))
    assert W_sep == parse_reduced_frac(sep["W_MDS_direct"]) == Fraction(145, 27)
    assert W_sep >= 3
    seed_rec = packing_by_label[sep["coset_seed_label"]]
    assert seed_rec["certified_alpha"] == sep["coset_seed_alpha"] == 343

    # Independently re-run full exhaustive 1296-scaling Markov sharpness census on [5,2,4]_7
    ms = data["markov_sharpness_census_5_2_7"]
    assert set(ms.keys()) == {
        "p", "d", "m", "t", "eval_points", "total_projective_scalings",
        "collision_free_count", "collision_free_fraction", "markov_lower_bound",
    }
    assert (ms["p"], ms["d"], ms["m"], ms["t"]) == (7, 5, 3, 1)
    ev = ms["eval_points"]
    assert ev == [0, 1, 2, 3, 4]
    P0 = [[pow(a, r, 7) for a in ev] for r in range(3)]
    total = 0
    cf = 0
    for tail in itertools.product(range(1, 7), repeat=4):
        total += 1
        lam = (1,) + tail
        P = [[(P0[r][c] * lam[c]) % 7 for c in range(5)] for r in range(3)]
        seen = set()
        ok = True
        for mask in range(32):
            v0 = v1 = v2 = 0
            for c in range(5):
                if (mask >> c) & 1:
                    v0 += P[0][c]
                    v1 += P[1][c]
                    v2 += P[2][c]
            key = (v0 % 7, v1 % 7, v2 % 7)
            if key in seen:
                ok = False
                break
            seen.add(key)
        if ok:
            cf += 1
    assert total == ms["total_projective_scalings"] == 1296
    assert cf == ms["collision_free_count"] == 1008
    cf_frac = Fraction(cf, total)
    W_52 = parse_reduced_frac(packing_by_label["C7_d5_t1"]["macwilliams_energy"])
    markov_lb = 1 - (W_52 - 1) / 2
    assert cf_frac == parse_reduced_frac(ms["collision_free_fraction"]) == markov_lb == parse_reduced_frac(ms["markov_lower_bound"])

    print(f"zonotope_macwilliams_certs.json: {len(packings)} packings checked; W_MDS[5,3]_7(1/3) = {W_sep}; "
          f"{cf} of {total} scalings of [5,2,4]_7 collision-free = {cf_frac} = Markov bound.")


def group_ring_product(M, p: int, k1: int, k2: int):
    n = len(M)
    N = p ** n
    poly = [0] * N
    poly[0] = 1
    factors = []
    for i in range(n):
        e = [0] * n
        e[i] = 1
        factors.extend([e] * k1)
    for row in M:
        factors.extend([row] * k2)
    for vec in factors:
        nxt = [0] * N
        for idx, val in enumerate(poly):
            if val:
                nxt[idx] = (nxt[idx] + val) % p
                v = [0] * n
                tmp = idx
                for i in range(n - 1, -1, -1):
                    v[i] = tmp % p
                    tmp //= p
                j = 0
                for i in range(n):
                    j = j * p + ((v[i] + vec[i]) % p)
                nxt[j] = (nxt[j] - val) % p
        poly = nxt
    return poly


def verify_transpose_asymmetry(cert_dir: str):
    path = os.path.join(cert_dir, "transpose_asymmetry_certs.json")
    data = load_json_no_floats(path)
    assert set(data.keys()) == {"f3_ajt_asymmetry", "f5_group_ring_asymmetry"}

    # 1. F_3 (n=3) AJT asymmetry
    f3 = data["f3_ajt_asymmetry"]
    assert set(f3.keys()) == {
        "p", "n", "M", "det_M_mod_p", "ajt_holds_M", "ajt_holds_MT",
        "MT_ajt_witness_x", "MT_ajt_witness_y", "P_1_1_M_zero", "P_1_1_MT_zero",
    }
    p, n = f3["p"], f3["n"]
    assert (p, n) == (3, 3)
    M = f3["M"]
    assert len(M) == 3 and all(len(r) == 3 for r in M)
    assert all(isinstance(v, int) and not isinstance(v, bool) and 0 <= v < 3 for r in M for v in r)
    det = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    ) % 3
    assert det == f3["det_M_mod_p"] and det != 0
    MT = [[M[j][i] for j in range(3)] for i in range(3)]
    has_M = any(
        all(sum(M[i][j] * x[j] for j in range(3)) % 3 != 0 for i in range(3))
        for x in itertools.product([1, 2], repeat=3)
    )
    assert has_M == f3["ajt_holds_M"] is False
    xw = f3["MT_ajt_witness_x"]
    assert len(xw) == 3 and all(v in (1, 2) for v in xw)
    yw = [sum(MT[i][j] * xw[j] for j in range(3)) % 3 for i in range(3)]
    assert yw == f3["MT_ajt_witness_y"] and all(v in (1, 2) for v in yw)
    assert f3["ajt_holds_MT"] is True
    assert all(v == 0 for v in group_ring_product(M, 3, 1, 1)) == f3["P_1_1_M_zero"] is True
    assert all(v == 0 for v in group_ring_product(MT, 3, 1, 1)) == f3["P_1_1_MT_zero"] is True

    # 2. F_5 (n=2) group-ring asymmetry
    f5 = data["f5_group_ring_asymmetry"]
    assert set(f5.keys()) == {"p", "n", "M", "det_M_mod_p", "cases"}
    assert (f5["p"], f5["n"]) == (5, 2)
    M5 = f5["M"]
    assert len(M5) == 2 and all(len(r) == 2 for r in M5)
    assert all(isinstance(v, int) and not isinstance(v, bool) and 0 <= v < 5 for r in M5 for v in r)
    det5 = (M5[0][0] * M5[1][1] - M5[0][1] * M5[1][0]) % 5
    assert det5 == f5["det_M_mod_p"] and det5 != 0
    M5T = [[M5[0][0], M5[1][0]], [M5[0][1], M5[1][1]]]
    assert len(f5["cases"]) == 3
    seen_f5_cases = set()
    for rec in f5["cases"]:
        assert set(rec.keys()) == {"k1", "k2", "support_size_M", "support_size_MT", "identical_poly"}
        k1, k2 = rec["k1"], rec["k2"]
        seen_f5_cases.add((k1, k2))
        assert k1 >= 1 and k2 >= 1 and k1 + k2 <= 4
        pm = group_ring_product(M5, 5, k1, k2)
        pmt = group_ring_product(M5T, 5, k1, k2)
        assert sum(1 for x in pm if x != 0) == rec["support_size_M"]
        assert sum(1 for x in pmt if x != 0) == rec["support_size_MT"]
        assert (pm == pmt) == rec["identical_poly"]
        if k1 + k2 == 4:
            assert rec["identical_poly"] is True
        else:
            assert rec["support_size_M"] != rec["support_size_MT"]
    assert seen_f5_cases == {(1, 1), (1, 2), (2, 2)}, "F_5 (k1,k2) case set mismatch"

    print("transpose_asymmetry_certs.json: the F_3 (n = 3) and F_5 (n = 2) examples of Theorem 7(b) checked.")


def main():
    cert_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "certs"
    )
    verify_delsarte_unique_sum(cert_dir)
    verify_f5_12_6_6_census(cert_dir)
    verify_zonotope_macwilliams(cert_dir)
    verify_transpose_asymmetry(cert_dir)
    print("All assertions of check.py hold.")


if __name__ == "__main__":
    main()
