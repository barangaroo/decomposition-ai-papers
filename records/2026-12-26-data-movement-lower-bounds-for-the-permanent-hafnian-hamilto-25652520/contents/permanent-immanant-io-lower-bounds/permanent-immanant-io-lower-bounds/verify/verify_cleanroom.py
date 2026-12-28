#!/usr/bin/env python3
"""
Third verifier, written separately from micro_test.py and verifier_exact.py (no shared code),
for the paper "Data-movement lower bounds for the permanent, hafnian, Hamiltonian cycle polynomials
  and immanants, conditional on unrefereed openai/math results and an earlier preprint".
Pure Python standard library (int, Fraction, math); no floating point in assertions.
Refuses python3 -O.

Checks:
  Suite 1: Theorem 1 and Corollary 1.1 via Maya-diagram Murnaghan-Nakayama characters (N=3..20),
           direct S_N class multiplication (N=6,7,8), the class-size sum with |C_(3,3)| = 40 binom(N,6),
           the A_4 cycle products used in the proof, and a modular gcd witness showing that the
           characteristic hypothesis of Theorem 2a(3) cannot be dropped.
  Suite 2: all six pullbacks of Lemma 2.1 over Z via separate evaluators in
           R_3 = Z[A,B,C]/((A)^2+(B)^2+(C)^2) (Per_N, det_N sign, Imm_lambda for all lambda of 6,
           X^(5) relay N=5,6,7,9, X^(3,3) N=6,7,8,9, Haf_2N 2N=6..12 by bitmask DP, HC_N N=3..7 by
           Held-Karp DP, UHC_N step 3 for N=9..15,18, and the failure of step 2 at N=6 and N=12).
  Suite 3: exact Fraction Sturm counts for H_max < 217/100 (0 roots) and H_max > 216/100 (2 roots),
           exact integer-power checks of c_tr and (100/217)^(8/9), the transition of B_Imm(N) at
           N=12, the nilpotent-jet compiler of Lemma 3.1 over F_2/F_3/F_5/Q with a denominator pole
           at the base point, a counterexample showing why border outputs with X-denominators
           (K(X)[delta]_(delta)) are excluded, and the exponent arithmetic of Theorem 3a(3).
  Suite 4: nine deliberately false variants, each of which must be rejected.
The upstream file anchors are checked separately by upstream_audit.py.
"""

import math
import sys
from fractions import Fraction
from itertools import permutations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")



# ===========================================================================
# Clean-Room Algebraic Primitives (Maya-diagram characters, R_3 ring, Sturm)
# ===========================================================================

def gen_partitions(n, cap=None):
    if cap is None:
        cap = n
    if n == 0:
        return [()]
    out = []
    for x in range(min(n, cap), 0, -1):
        for tail in gen_partitions(n - x, x):
            out.append((x,) + tail)
    return out


def partition_to_maya(lam):
    """
    Encode partition lam as an integer bitmask of bead positions b_i = lam_i + k - 1 - i >= 0
    (strictly decreasing nonnegative integers). Removing an r-rim-hook = shifting one bit down by r
    into an empty slot; sign = (-1)^(number of set bits strictly between old and new positions).
    """
    k = len(lam)
    mask = 0
    for i, part in enumerate(lam):
        mask |= 1 << (part + k - 1 - i)
    return mask


_MAYA_CACHE = {}


def chi_maya(lam, cycle_type):
    """Clean-room Murnaghan-Nakayama via Maya-diagram bitmasks."""
    n = sum(lam)
    assert sum(cycle_type) == n
    mask = partition_to_maya(lam)
    # Strip trailing 1-cycles? No, keep full cycle_type tuple; memoize on (mask, ct).
    def rec(m, ct_idx, ct):
        if ct_idx == len(ct):
            # Must be the empty partition (lowest k bits set, i.e., m & (m + 1) == 0)
            return 1 if (m & (m + 1)) == 0 else 0
        key = (m, ct_idx, ct)
        if key in _MAYA_CACHE:
            return _MAYA_CACHE[key]
        r = ct[ct_idx]
        acc = 0
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            pos = lsb.bit_length() - 1
            tmp ^= lsb
            npos = pos - r
            if npos >= 0 and not ((m >> npos) & 1):
                # Bits strictly between npos and pos
                between_mask = ((1 << pos) - 1) ^ ((1 << (npos + 1)) - 1)
                hops = bin(m & between_mask).count("1")
                sgn = -1 if (hops & 1) else 1
                nm = (m ^ (1 << pos)) | (1 << npos)
                acc += sgn * rec(nm, ct_idx + 1, ct)
        _MAYA_CACHE[key] = acc
        return acc

    return rec(mask, 0, tuple(cycle_type))


def conj_class_cardinality(n, ct):
    freq = {}
    for L in ct:
        freq[L] = freq.get(L, 0) + 1
    cent = 1
    for L, mult in freq.items():
        cent *= (L ** mult) * math.factorial(mult)
    f = math.factorial(n)
    assert f % cent == 0
    return f // cent


def perm_mult_rtl(p, q):
    """Right-to-left composition (p o q)(i) = p[q[i]]."""
    return tuple(p[q[i]] for i in range(len(p)))


def perm_cycle_type(p):
    n = len(p)
    seen = [False] * n
    cyc = []
    for i in range(n):
        if not seen[i]:
            cur, length = i, 0
            while not seen[cur]:
                seen[cur] = True
                cur = p[cur]
                length += 1
            cyc.append(length)
    return tuple(sorted(cyc, reverse=True))


# Sparse R_3 = Z[A, B, C] / ((A)^2 + (B)^2 + (C)^2) element:
# dict mapping (a_key_or_None, b_key_or_None, c_key_or_None) -> int
def r3_add(u, v):
    out = dict(u)
    for k, val in v.items():
        nv = out.get(k, 0) + val
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def r3_mul(u, v):
    out = {}
    for (a1, b1, c1), v1 in u.items():
        for (a2, b2, c2), v2 in v.items():
            if (a1 is not None and a2 is not None) or (b1 is not None and b2 is not None) or (c1 is not None and c2 is not None):
                continue
            key = (a1 if a1 is not None else a2,
                   b1 if b1 is not None else b2,
                   c1 if c1 is not None else c2)
            nv = out.get(key, 0) + v1 * v2
            if nv:
                out[key] = nv
            else:
                out.pop(key, None)
    return out


def r3_scale(u, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in u.items()}


def r3_extract_111(elem):
    return {k: v for k, v in elem.items() if k[0] is not None and k[1] is not None and k[2] is not None}


def r3_const(elem):
    return elem.get((None, None, None), 0)


def expected_trace_abc(n1, n2, n3):
    return {((i, j), (j, k), (k, i)): 1 for i in range(n1) for j in range(n2) for k in range(n3)}


# Pure-Fraction Univariate Polynomial & Sturm Root Counter
def upoly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def upoly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return upoly_trim(res)


def upoly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return upoly_trim(res)


def upoly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return upoly_trim(res)


def upoly_pow(a, e):
    res = [Fraction(1)]
    base = list(a)
    while e > 0:
        if e & 1:
            res = upoly_mul(res, base)
        base = upoly_mul(base, base)
        e >>= 1
    return res


def upoly_deriv(a):
    if len(a) <= 1:
        return [Fraction(0)]
    return upoly_trim([a[i] * i for i in range(1, len(a))])


def upoly_divmod(a, b):
    a = upoly_trim(a)
    b = upoly_trim(b)
    assert not (len(b) == 1 and b[0] == 0), "Division by zero polynomial"
    db = len(b) - 1
    if len(a) - 1 < db:
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (len(a) - db)
    lb = b[-1]
    for k in range(len(a) - 1, db - 1, -1):
        if rem[k] != 0:
            coeff = rem[k] / lb
            q[k - db] = coeff
            for j in range(db + 1):
                rem[k - db + j] -= coeff * b[j]
    return upoly_trim(q), upoly_trim(rem)


def upoly_gcd(a, b):
    a, b = upoly_trim(a), upoly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = upoly_divmod(a, b)
        # Normalize to monic to prevent Fraction coefficient blowup
        if not (len(r) == 1 and r[0] == 0):
            lc = r[-1]
            r = [c / lc for c in r]
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a]


def sturm_count_positive_roots(p):
    """
    Exact count of distinct real roots of square-free part of p in (0, +infinity)
    via pure-Fraction Sturm sequence (Sturm's theorem).
    """
    p = upoly_trim(p)
    assert p[0] != 0, "Root at 0 must be checked separately"
    # Make square-free: f = p / gcd(p, p')
    dp = upoly_deriv(p)
    g = upoly_gcd(p, dp)
    f, rem = upoly_divmod(p, g)
    assert rem == [Fraction(0)]
    seq = [f, upoly_deriv(f)]
    while len(seq[-1]) > 1:
        _, r = upoly_divmod(seq[-2], seq[-1])
        if r == [Fraction(0)]:
            break
        neg_r = [-c for c in r]
        # Scale by positive constant to keep denominators small (preserves signs everywhere!)
        max_abs = max(abs(c) for c in neg_r)
        if max_abs > 0:
            neg_r = [c / max_abs for c in neg_r]
        seq.append(neg_r)

    def sign_changes(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    vals_at_0 = [poly[0] for poly in seq]
    vals_at_inf = [poly[-1] for poly in seq]  # leading coeff dominates as s -> +oo
    return sign_changes(vals_at_0) - sign_changes(vals_at_inf)


# ===========================================================================
# Suite 1: Theorem 1 & Corollary 1.1 (Clean-Room Audit)
# ===========================================================================

def audit_suite1_central_algebra(mutate=None):
    # 1a. Direct exhaustive group-algebra multiplication in Z[S_N] for N = 6, 7, 8
    for N in (6, 7, 8):
        trans = []
        for i in range(N):
            for j in range(i + 1, N):
                p = list(range(N))
                p[i], p[j] = j, i
                trans.append(tuple(p))
        assert len(trans) == math.comb(N, 2)

        prod2 = {}
        for a in trans:
            for b in trans:
                ab = perm_mult_rtl(a, b)
                prod2[ab] = prod2.get(ab, 0) + 1
        by_ct2 = {}
        for perm, mult in prod2.items():
            ct = perm_cycle_type(perm)
            if ct in by_ct2:
                assert by_ct2[ct] == mult, "Non-central product in C_2^2"
            else:
                by_ct2[ct] = mult
        e_ct = (1,) * N
        c3_ct = (3,) + (1,) * (N - 3)
        c22_ct = (2, 2) + (1,) * (N - 4)
        assert by_ct2 == {e_ct: math.comb(N, 2), c3_ct: 3, c22_ct: 2}

        cycs3 = []
        for i in range(N):
            for j in range(i + 1, N):
                for k in range(j + 1, N):
                    p1 = list(range(N))
                    p1[i], p1[j], p1[k] = j, k, i
                    p2 = list(range(N))
                    p2[i], p2[j], p2[k] = k, i, j
                    cycs3.append(tuple(p1))
                    cycs3.append(tuple(p2))
        assert len(cycs3) == 2 * math.comb(N, 3)

        prod3 = {}
        for a in cycs3:
            for b in cycs3:
                ab = perm_mult_rtl(a, b)
                prod3[ab] = prod3.get(ab, 0) + 1
        by_ct3 = {}
        for perm, mult in prod3.items():
            ct = perm_cycle_type(perm)
            if ct in by_ct3:
                assert by_ct3[ct] == mult, "Non-central product in C_3^2"
            else:
                by_ct3[ct] = mult
        c5_ct = (5,) + (1,) * (N - 5)
        c33_ct = (3, 3) + (1,) * (N - 6)
        assert by_ct3 == {
            e_ct: 2 * math.comb(N, 3),
            c3_ct: 3 * N - 8,
            c22_ct: 8,
            c5_ct: 5,
            c33_ct: 2,
        }

        # Verify class-size total sum (|C_(3,3)| = 40*binom(N,6))
        c33_factor = 20 if mutate == "proof106_class_size_20" else 40
        assert conj_class_cardinality(N, c33_ct) == 40 * math.comb(N, 6)
        total_pairs = (
            2 * math.comb(N, 3) * 1
            + (3 * N - 8) * (2 * math.comb(N, 3))
            + 8 * (3 * math.comb(N, 4))
            + 5 * (24 * math.comb(N, 5))
            + 2 * (c33_factor * math.comb(N, 6))
        )
        assert total_pairs == (2 * math.comb(N, 3)) ** 2, (
            f"Class-size sum mismatch at N={N}: {total_pairs} != {(2*math.comb(N,3))**2}"
        )

    # 1b. Verify right-to-left A_4 cycle products used in the proof of Theorem 1 on {0,1,2,3} = {1,2,3,x}
    # (1 2 3) -> 0->1, 1->2, 2->0, 3->3
    c123 = (1, 2, 0, 3)
    # (1 x 2) = (0 3 1): 0->3, 3->1, 1->0, 2->2
    c1x2 = (3, 0, 2, 1)
    # (1 2 x) = (0 1 3): 0->1, 1->3, 3->0, 2->2
    c12x = (1, 3, 2, 0)
    # Right-to-left: (1 x 2)(1 2 3) = (2 3 x) = (1 2 3) on indices {1,2,3}, fixing 0!
    p_a = perm_mult_rtl(c1x2, c123)
    assert p_a == (0, 2, 3, 1)  # i.e. (2 3 x), NOT (1 3 x)!
    # Right-to-left: (1 2 x)(1 2 3) = (1 x)(2 3) = (0 3)(1 2)!
    p_b = perm_mult_rtl(c12x, c123)
    assert p_b == (3, 2, 1, 0)  # i.e. (1 x)(2 3), NOT (1 3)(2 x)!

    # 1c. Independent Maya-diagram character table check for N = 3..20
    # Verify N=3..7 small-N coverage by {3,4,5}
    for N in range(3, 8):
        for lam in gen_partitions(N):
            vals = [chi_maya(lam, (r,) + (1,) * (N - r)) for r in (3, 4, 5) if r <= N]
            assert any(v != 0 for v in vals), f"Small-N vanishing at N={N}, lam={lam}"

    # Verify N=6..20 Theorem 1 eigenvalue identity & zero-exception coverage
    min_zero_free = 8 if mutate == "n8_zero_free" else 9
    modular_div_witness = None
    for N in range(6, 21):
        sz2 = conj_class_cardinality(N, (2,) + (1,) * (N - 2))
        sz3 = conj_class_cardinality(N, (3,) + (1,) * (N - 3))
        sz5 = conj_class_cardinality(N, (5,) + (1,) * (N - 5))
        sz33 = conj_class_cardinality(N, (3, 3) + (1,) * (N - 6))
        zeros = []
        for lam in gen_partitions(N):
            c3 = chi_maya(lam, (3,) + (1,) * (N - 3))
            c5 = chi_maya(lam, (5,) + (1,) * (N - 5))
            c33 = chi_maya(lam, (3, 3) + (1,) * (N - 6))
            if N <= 16:
                dim = chi_maya(lam, (1,) * N)
                c2 = chi_maya(lam, (2,) + (1,) * (N - 2))
                w2 = Fraction(sz2 * c2, dim)
                w3 = Fraction(sz3 * c3, dim)
                w5 = Fraction(sz5 * c5, dim)
                w33 = Fraction(sz33 * c33, dim)
                assert w2.denominator == w3.denominator == w5.denominator == w33.denominator == 1
                lhs = w3 * w3 - (3 * N - 20) * w3 - 5 * w5 - 2 * w33
                rhs = Fraction(2 * math.comb(N, 2) * (N - 8), 3) + 4 * w2 * w2
                assert lhs == rhs
            if c3 == 0 and c5 == 0 and c33 == 0:
                zeros.append(lam)
            elif N >= 9 and modular_div_witness is None:
                g = math.gcd(abs(c3), math.gcd(abs(c5), abs(c33)))
                if g > 1:
                    modular_div_witness = (N, lam, (c3, c5, c33), g)
        if N >= min_zero_free:
            assert zeros == [], f"Unexpected triple zero at N={N}: {zeros}"
        elif N == 8:
            assert zeros == [(4, 2, 1, 1)]
            assert chi_maya((4, 2, 1, 1), (7, 1)) == -1

    assert modular_div_witness is not None, "Expected at least one (N, lam) with gcd > 1"
    return modular_div_witness


# ===========================================================================
# Suite 2: ALL SIX Lemma 2.1 Pullbacks (Clean-Room Independent Evaluators)
# ===========================================================================

def r3_permanent_dp(mat):
    """Exact permanent over R_3 via bitmask DP (Ryser/subset DP over rows)."""
    n = len(mat)
    # dp[col_mask] = R_3 element summing over assignments of rows 0..popcount(mask)-1
    dp = {0: {(None, None, None): 1}}
    for row in range(n):
        ndp = {}
        row_nz = [(c, mat[row][c]) for c in range(n) if mat[row][c]]
        for mask, val in dp.items():
            for c, entry in row_nz:
                if (mask >> c) & 1:
                    continue
                prod = r3_mul(val, entry)
                if prod:
                    nmask = mask | (1 << c)
                    ndp[nmask] = r3_add(ndp.get(nmask, {}), prod)
        dp = ndp
    return dp.get((1 << n) - 1, {})


def r3_det_dp(mat):
    """Exact determinant over R_3 via bitmask DP with inversion sign."""
    n = len(mat)
    dp = {0: {(None, None, None): 1}}
    for row in range(n):
        ndp = {}
        row_nz = [(c, mat[row][c]) for c in range(n) if mat[row][c]]
        for mask, val in dp.items():
            for c, entry in row_nz:
                if (mask >> c) & 1:
                    continue
                # Number of already-chosen columns > c gives inversion parity
                inv_above = bin(mask >> (c + 1)).count("1")
                sgn = -1 if (inv_above & 1) else 1
                prod = r3_scale(r3_mul(val, entry), sgn)
                if prod:
                    nmask = mask | (1 << c)
                    ndp[nmask] = r3_add(ndp.get(nmask, {}), prod)
        dp = ndp
    return dp.get((1 << n) - 1, {})


def r3_immanant_by_ct(mat):
    """Exact cycle-type decomposed R_3 sum over all permutations with nonzero product."""
    n = len(mat)
    row_nz = [[(c, mat[r][c]) for c in range(n) if mat[r][c]] for r in range(n)]
    out_by_ct = {}
    used = [False] * n
    perm = [0] * n

    def rec(r, cur_r3):
        if r == n:
            ct = perm_cycle_type(perm)
            out_by_ct[ct] = r3_add(out_by_ct.get(ct, {}), cur_r3)
            return
        for c, entry in row_nz[r]:
            if used[c]:
                continue
            prod = r3_mul(cur_r3, entry)
            if not prod:
                continue
            used[c] = True
            perm[r] = c
            rec(r + 1, prod)
            used[c] = False

    rec(0, {(None, None, None): 1})
    return out_by_ct


def r3_hafnian_dp(adj_mat):
    """Exact Hafnian over R_3 via bitmask DP pairing the lowest unmatched vertex."""
    m = len(adj_mat)
    memo = {}

    def rec(mask):
        if mask == 0:
            return {(None, None, None): 1}
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << i)
        acc = {}
        tmp = rest
        while tmp:
            lsb = tmp & -tmp
            j = lsb.bit_length() - 1
            tmp ^= lsb
            e = adj_mat[i][j]
            if e:
                sub = rec(rest ^ (1 << j))
                prod = r3_mul(e, sub)
                if prod:
                    acc = r3_add(acc, prod)
        memo[mask] = acc
        return acc

    return rec((1 << m) - 1)


def r3_hc_held_karp(adj_mat):
    """Exact directed Hamiltonian Cycle polynomial over R_3 via Held-Karp DP starting at 0."""
    n = len(adj_mat)
    # dp[(mask, last)] = R_3 sum of directed paths 0 -> ... -> last visiting exactly mask
    dp = {(1, 0): {(None, None, None): 1}}
    for _ in range(1, n):
        ndp = {}
        for (mask, u), val in dp.items():
            for v in range(1, n):
                if (mask >> v) & 1:
                    continue
                e = adj_mat[u][v]
                if not e:
                    continue
                prod = r3_mul(val, e)
                if prod:
                    key = (mask | (1 << v), v)
                    ndp[key] = r3_add(ndp.get(key, {}), prod)
        dp = ndp
    full = (1 << n) - 1
    ans = {}
    for (mask, u), val in dp.items():
        if mask != full:
            continue
        e = adj_mat[u][0]
        if e:
            prod = r3_mul(val, e)
            if prod:
                ans = r3_add(ans, prod)
    return ans


def r3_uhc_held_karp(adj_mat):
    """
    Exact undirected Hamiltonian Cycle polynomial over R_3:
    Every undirected cycle through 0 has exactly 2 directed orientations (0->v1->...->vk->0
    and 0->vk->...->v1->0), so running directed Held-Karp on the symmetric adjacency matrix
    and dividing every integer coefficient by 2 (asserting evenness!) yields exact UHC_N!
    """
    doubled = r3_hc_held_karp(adj_mat)
    out = {}
    for k, v in doubled.items():
        assert v % 2 == 0, f"Odd undirected cycle count {v} for {k}"
        out[k] = v // 2
    return out


def mk_one():
    return {(None, None, None): 1}


def mk_A(i, j):
    return {((i, j), None, None): 1}


def mk_B(j, k):
    return {(None, (j, k), None): 1}


def mk_C(k, i, sign=1):
    return {(None, None, (k, i)): sign}


def audit_suite2_all_six_pullbacks(mutate=None):
    # Pullback 1: X^{(3)} for Per_N, det_N (sign check!), and ALL Imm_lambda at N=6
    for (n1, n2, n3) in [(1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 2, 2)]:
        N = n1 + n2 + n3
        M = [[{} for _ in range(N)] for _ in range(N)]
        for r in range(N):
            M[r][r] = mk_one()
        for i in range(n1):
            for j in range(n2):
                M[i][n1 + j] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                M[n1 + j][n1 + n2 + k] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                M[n1 + n2 + k][i] = mk_C(k, i, +1)

        per_res = r3_permanent_dp(M)
        assert r3_const(per_res) == 1
        assert r3_extract_111(per_res) == expected_trace_abc(n1, n2, n3)

        # Check det_N sign: with +C, a 3-cycle is EVEN so (det(X^{(3)}))_{111} == +tr(ABC)!
        det_res = r3_det_dp(M)
        assert r3_const(det_res) == 1
        assert r3_extract_111(det_res) == expected_trace_abc(n1, n2, n3)
        # With -C, it gives -tr(ABC):
        M_neg = [list(row) for row in M]
        for k in range(n3):
            for i in range(n1):
                M_neg[n1 + n2 + k][i] = mk_C(k, i, -1)
        det_neg = r3_det_dp(M_neg)
        assert r3_extract_111(det_neg) == {k: -v for k, v in expected_trace_abc(n1, n2, n3).items()}

        if N == 6:
            by_ct = r3_immanant_by_ct(M)
            ct3 = (3, 1, 1, 1)
            for lam in gen_partitions(6):
                imm111 = {}
                for ct, poly in by_ct.items():
                    t = r3_extract_111(poly)
                    if t:
                        assert ct == ct3
                        imm111 = r3_add(imm111, r3_scale(t, chi_maya(lam, ct)))
                chi_val = chi_maya(lam, ct3)
                exp_imm = {k: v * chi_val for k, v in expected_trace_abc(n1, n2, n3).items()} if chi_val else {}
                assert imm111 == exp_imm

    # Pullback 2: X^{(5)} 5-block relay for (5, 1^{N-5}) — including N=5, 6, 7, 9!
    for (n1, n2, n3) in [(1, 1, 1), (1, 2, 1), (1, 2, 2), (1, 3, 3)]:
        N = 3 * n1 + n2 + n3
        M5 = [[{} for _ in range(N)] for _ in range(N)]
        for r in range(N):
            M5[r][r] = mk_one()
        for i in range(n1):
            for j in range(n2):
                M5[i][n1 + j] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                M5[n1 + j][n1 + n2 + k] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                M5[n1 + n2 + k][n1 + n2 + n3 + i] = mk_C(k, i)
        for i in range(n1):
            M5[n1 + n2 + n3 + i][2 * n1 + n2 + n3 + i] = mk_one()
            if mutate != "x5_drop_relay51":
                M5[2 * n1 + n2 + n3 + i][i] = mk_one()

        by_ct = r3_immanant_by_ct(M5)
        ct5 = (5,) + (1,) * (N - 5)
        nz_111 = {ct: r3_extract_111(p) for ct, p in by_ct.items() if r3_extract_111(p)}
        assert list(nz_111.keys()) == [ct5], f"X^(5) cycle types mismatch at N={N}: {list(nz_111.keys())}"
        assert nz_111[ct5] == expected_trace_abc(n1, n2, n3)
        if N == 9:
            # Verify end-to-end on 3-core partition (5,3,1) |- 9:
            # chi(3) == 0 and chi(3,3) == 0 (3-core obstruction!), so ONLY X^{(5)} works!
            lam_3core = (5, 3, 1)
            assert chi_maya(lam_3core, (3, 1, 1, 1, 1, 1, 1)) == 0
            assert chi_maya(lam_3core, (3, 3, 1, 1, 1)) == 0
            c5_val = chi_maya(lam_3core, ct5)
            assert c5_val != 0
            imm5_111 = r3_scale(nz_111[ct5], c5_val)
            assert imm5_111 == {k: v * c5_val for k, v in expected_trace_abc(n1, n2, n3).items()}

    # Pullback 3: X^{(3,3)} = P_3 oplus X^{(3)} (plus optional diagonal padding for N mod 3 != 0)
    for (n1, n2, n3, pad) in [(1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 2), (2, 2, 2, 0)]:
        p_size = 2 if mutate == "x33_use_P2" else 3
        N = p_size + n1 + n2 + n3 + pad
        M33 = [[{} for _ in range(N)] for _ in range(N)]
        for r in range(p_size):
            M33[r][(r + 1) % p_size] = mk_one()
        for r in range(p_size, N):
            M33[r][r] = mk_one()
        off = p_size
        for i in range(n1):
            for j in range(n2):
                M33[off + i][off + n1 + j] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                M33[off + n1 + j][off + n1 + n2 + k] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                M33[off + n1 + n2 + k][off + i] = mk_C(k, i)

        by_ct = r3_immanant_by_ct(M33)
        ct33 = (3, 3) + (1,) * (N - 6)
        nz_111 = {ct: r3_extract_111(p) for ct, p in by_ct.items() if r3_extract_111(p)}
        assert list(nz_111.keys()) == [ct33], f"X^(3,3) cycle type mismatch at N={N}: {list(nz_111.keys())}"
        assert nz_111[ct33] == expected_trace_abc(n1, n2, n3)

    # Pullback 4: Hafnian X^{Haf} via independent bitmask DP for 2N = 6, 8, 10, 12
    for (n1, n2, n3) in [(1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 2, 2)]:
        N = n1 + n2 + n3
        V = 2 * N
        Mh = [[{} for _ in range(V)] for _ in range(V)]
        for r in range(N):
            Mh[2 * r][2 * r + 1] = Mh[2 * r + 1][2 * r] = mk_one()
        for i in range(n1):
            for j in range(n2):
                u, v = 2 * i + 1, 2 * (n1 + j)
                assert not Mh[u][v]
                Mh[u][v] = Mh[v][u] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                u, v = 2 * (n1 + j) + 1, 2 * (n1 + n2 + k)
                assert not Mh[u][v]
                Mh[u][v] = Mh[v][u] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                u, v = 2 * (n1 + n2 + k) + 1, 2 * i
                assert not Mh[u][v]
                Mh[u][v] = Mh[v][u] = mk_C(k, i)
        haf_res = r3_hafnian_dp(Mh)
        assert r3_const(haf_res) == 1
        assert r3_extract_111(haf_res) == expected_trace_abc(n1, n2, n3)

    # Pullback 5: Directed HC_N (3-opt cycle surgery) via independent Held-Karp DP for N = 3..7
    for (n1, n2, n3) in [(1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 2, 2), (3, 2, 2)]:
        N = n1 + n2 + n3
        Mhc = [[{} for _ in range(N)] for _ in range(N)]
        for r in range(N):
            Mhc[r][(r + 1) % N] = mk_one()
        for i in range(n1):
            for j in range(n2):
                col = (n1 + j + 1) % N
                assert not Mhc[i][col], "A-arc collision in HC"
                Mhc[i][col] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                col = (n1 + n2 + k + 1) % N
                assert not Mhc[n1 + j][col], "B-arc collision in HC"
                Mhc[n1 + j][col] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                col = (i + 1) % N
                assert not Mhc[n1 + n2 + k][col], "C-arc collision in HC"
                Mhc[n1 + n2 + k][col] = mk_C(k, i)
        hc_res = r3_hc_held_karp(Mhc)
        assert r3_const(hc_res) == 1
        assert r3_extract_111(hc_res) == expected_trace_abc(n1, n2, n3)

    # Pullback 6: Undirected HC_N (step-3 spacing) across ALL N mod 3 residues: N = 9..15, 18!
    step = 2 if mutate == "uhc_step2" else 3
    uhc_cases = [
        (1, 1, 1, 0),  # N = 9  (0 mod 3)
        (1, 1, 1, 1),  # N = 10 (1 mod 3)
        (1, 1, 1, 2),  # N = 11 (2 mod 3)
        (2, 1, 1, 0),  # N = 12 (0 mod 3)
        (2, 1, 1, 1),  # N = 13 (1 mod 3)
        (2, 1, 1, 2),  # N = 14 (2 mod 3)
        (2, 2, 1, 0),  # N = 15 (0 mod 3)
        (2, 2, 2, 0),  # N = 18 (0 mod 3)
    ]
    for (n1, n2, n3, pad) in uhc_cases:
        m = n1 + n2 + n3
        N = step * m + pad
        Mu = [[{} for _ in range(N)] for _ in range(N)]
        for r in range(N):
            nxt = (r + 1) % N
            Mu[r][nxt] = Mu[nxt][r] = mk_one()
        for i in range(n1):
            for j in range(n2):
                u, v = step * i, step * (n1 + j) + 1
                assert not Mu[u][v], "A-chord collision in UHC"
                Mu[u][v] = Mu[v][u] = mk_A(i, j)
        for j in range(n2):
            for k in range(n3):
                u, v = step * (n1 + j), step * (n1 + n2 + k) + 1
                assert not Mu[u][v], "B-chord collision in UHC"
                Mu[u][v] = Mu[v][u] = mk_B(j, k)
        for k in range(n3):
            for i in range(n1):
                u, v = step * (n1 + n2 + k), step * i + 1
                assert not Mu[u][v], "C-chord collision in UHC"
                Mu[u][v] = Mu[v][u] = mk_C(k, i)
        uhc_res = r3_uhc_held_karp(Mu)
        assert r3_const(uhc_res) == 1
        assert r3_extract_111(uhc_res) == expected_trace_abc(n1, n2, n3), (
            f"UHC mismatch at step={step}, ({n1},{n2},{n3},pad={pad})"
        )


# ===========================================================================
# Suite 3: Sturm Bounds, Exact Constants, Compiler, & Counterexample Audit
# ===========================================================================

def poly_eval_mod(p, q, deg_cap, mod=None):
    out = {}
    for m1, c1 in p.items():
        d1 = sum(m1)
        for m2, c2 in q.items():
            if d1 + sum(m2) > deg_cap:
                continue
            m = tuple(x + y for x, y in zip(m1, m2))
            v = out.get(m, 0) + c1 * c2
            if mod is not None:
                v %= mod
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def poly_add_mod(p, q, mod=None):
    out = dict(p)
    for m, c in q.items():
        v = out.get(m, 0) + c
        if mod is not None:
            v %= mod
        if v:
            out[m] = v
        else:
            out.pop(m, None)
    return out


def poly_inv_td(p, d, mod=None):
    k = len(next(iter(p)))
    z = (0,) * k
    a0 = p.get(z, 0)
    assert a0 != 0
    inv_a0 = pow(a0, mod - 2, mod) if mod is not None else Fraction(1, 1) / a0
    # Write p = a0 * (1 + u) -> p^{-1} = a0^{-1} * sum_{j=0}^d (-u)^j
    neg_u = {}
    for m, c in p.items():
        if m == z:
            continue
        val = (-c * inv_a0) % mod if mod is not None else (-c * inv_a0)
        if val:
            neg_u[m] = val
    acc = {z: 1}
    term = {z: 1}
    for _ in range(d):
        term = poly_eval_mod(term, neg_u, d, mod)
        if not term:
            break
        acc = poly_add_mod(acc, term, mod)
    return {m: ((c * inv_a0) % mod if mod is not None else c * inv_a0) for m, c in acc.items() if ((c * inv_a0) % mod if mod is not None else c * inv_a0) != 0}


def audit_suite3_sturm_constants_compiler(mutate=None):
    # 3a. Pure-Fraction Sturm proof of H_max < 217/100 and H_max > 216/100
    # P_C(s) = C^8 (1 + s^8)^9 - (1 + 3 s^3)^8
    def build_P(C_frac):
        one_plus_s8 = [Fraction(1)] + [Fraction(0)] * 7 + [Fraction(1)]
        one_plus_3s3 = [Fraction(1), Fraction(0), Fraction(0), Fraction(3)]
        t1 = [c * (C_frac ** 8) for c in upoly_pow(one_plus_s8, 9)]
        t2 = upoly_pow(one_plus_3s3, 8)
        return upoly_sub(t1, t2)

    C_test = Fraction(216, 100) if mutate == "sturm_216" else Fraction(217, 100)
    P_hi = build_P(C_test)
    assert P_hi[0] > 0 and P_hi[-1] > 0
    roots_hi = sturm_count_positive_roots(P_hi)
    assert roots_hi == 0, f"Sturm found {roots_hi} positive roots for C={C_test}"

    P_lo = build_P(Fraction(216, 100))
    roots_lo = sturm_count_positive_roots(P_lo)
    assert roots_lo == 2, f"Expected exactly 2 positive roots at C=216/100, got {roots_lo}"

    # 3b. Exact integer-power checks of the constants of Theorems 2a and 2b
    # c_tr_lo = 1600 / (217 * 18^{9/8}) in (0.285416, 0.285417)
    # Check (1600/217)^8 / 18^9 vs (285416/10^6)^8 and (285417/10^6)^8
    c_tr_8 = (Fraction(1600, 217) ** 8) / (18 ** 9)
    assert Fraction(285416, 10**6) ** 8 < c_tr_8 < Fraction(285417, 10**6) ** 8

    # (100/217)^{8/9} > 1/2 AND exact decimal interval (0.502255, 0.502256)!
    assert Fraction(100, 217) ** 8 > Fraction(1, 2) ** 9
    lo_bound = Fraction(5029, 10**4) if mutate == "proof199_decimal_0502985" else Fraction(502255, 10**6)
    hi_bound = Fraction(502256, 10**6)
    assert lo_bound ** 9 < Fraction(100, 217) ** 8, f"Claimed lower bound {lo_bound} exceeds (100/217)^(8/9)!"
    assert Fraction(100, 217) ** 8 < hi_bound ** 9

    # 3c. Exact analytic + finite proof of B_Imm(N) transition at N = 12 for ALL N >= 12
    assert Fraction(4, 3) ** 9 < 27  # proves a^9 / 27 < (a-1)^9 for all a = floor(N/3) >= 4!
    for N in range(9, 201):
        b33_4 = ((N - 3) // 3) ** 9
        b5_4 = ((N // 9) ** 3) * ((N // 3) ** 6)
        if N <= 11:
            assert b33_4 == 512 and b5_4 == 729 and b33_4 < b5_4
        else:
            assert b5_4 <= b33_4

    # 3d. Independent Lemma 3.1 T_d compiler test over F_2, F_3, F_5, Q with pole at X_const
    # Target: g(y1, y2) = Per_3([[1,0,0],[0,y1,y2],[0,y2,y1]]) = y1^2 + y2^2 (homog deg 2).
    # Algorithm divides by D(X) = X_{0,1} + X_{1,0} (vanishes at X_const = diag(1,0,0)!).
    # Line shift: Z_0 = [[1, 1, 0], [0, 0, 0], [0, 0, 0]] => D(X_0(eps)) = eps != 0!
    for mod, eps in [(2, 1), (3, 2), (5, 3), (None, Fraction(2, 5))]:
        # Variables (y1, y2)
        x00 = {(0, 0): 1}
        x01 = {(0, 0): eps}
        x10 = {(0, 0): 0}
        x11 = {(1, 0): 1}
        x12 = {(0, 1): 1}
        x21 = {(0, 1): 1}
        x22 = {(1, 0): 1}
        denom = poly_add_mod(x01, x10, mod)  # eps != 0
        # Compute Per_3(X) with a forced division by denom and re-multiplication:
        # w1 = 1 / denom; w2 = (x00*(x11*x22 + x12*x21) + x01*(x10*x22 + x12*x20)) * denom
        inner = poly_add_mod(poly_eval_mod(x11, x22, 2, mod), poly_eval_mod(x12, x21, 2, mod), mod)
        w1 = poly_inv_td(denom, 2, mod)
        w2 = poly_eval_mod(poly_eval_mod(x00, inner, 2, mod), denom, 2, mod)
        out = poly_eval_mod(w1, w2, 2, mod)
        deg2 = {m: v for m, v in out.items() if sum(m) == 2}
        assert deg2 == {(2, 0): 1, (0, 2): 1}

    # 3e. Counterexample: border outputs with X-denominators are excluded from the model
    # Under K(X)[delta]_(delta): let F(x1,x2,x3) = x1*x2, Pi(y1,y2) = (y1, y2, 0), so g(y1,y2) = y1*y2.
    # Take R(X, delta) = -x1*x2 / (x3 + delta) in K(X)[delta]_(delta) (regular at delta=0 in K(X)[delta]_(delta)!).
    # Then F_delta(X) = F(X) + delta*R(X, delta) = x3*x1*x2 / (x3 + delta).
    # Substituting X = Pi(Y) (x3 = 0) gives F_delta(Pi(Y)) = 0 for EVERY delta != 0!
    # Verify at concrete delta in Q\{0}:
    for delta in [Fraction(1, 2), Fraction(1, 7), Fraction(1, 1000)]:
        # Evaluate coefficient of y1*y2 in F_delta(y1, y2, 0):
        x3 = Fraction(0)
        coeff_y1y2 = Fraction(1) + delta * (Fraction(-1) / (x3 + delta))
        if mutate == "border_K_of_X_claim_equals_g":
            assert coeff_y1y2 == Fraction(1), "X-denominator border output unexpectedly recovers g(Y)"
        else:
            assert coeff_y1y2 == Fraction(0), "Counterexample must collapse to 0!"
        # Contrast with REPAIRED polynomial border model R(X, delta) in K[X][delta]_(delta):
        # e.g. R(X, delta) = (x1*x2 + x3) / (1 + delta) -> at x3=0, coeff_y1y2 = 1 + delta/(1+delta) -> 1 as delta -> 0!
        coeff_repaired = Fraction(1) + delta * (Fraction(1) / (1 + delta))
        assert coeff_repaired - Fraction(1) == delta / (1 + delta)

    # 3f. Exponent arithmetic of Theorem 3a(3): E >= C+1 alone is not enough; E - alpha(d+1) >= C+1 is
    # Suppose c_0 = 1, b = 2, C = 10, choose d = 240 (even):
    # Check E = c0*d / (2*b*sqrt(ln d)) and alpha*(d+1) = c0*(d+1) / (3*b*sqrt(ln d)).
    # Using exact rational bounds on sqrt(ln 240): ln 240 ~ 5.4806 -> sqrt(ln 240) in (234/100, 235/100).
    # Note e^(548/100) < 240 < e^(549/100): check with exact rational bounds sqrt_ln = Fraction(2341, 1000)
    # (2.341^2 = 5.480281 < ln 240 < 2.342^2 = 5.484964).
    c0, b, C_target = Fraction(1), Fraction(2), Fraction(10)
    d_bad = 104  # E ~ 104 / (4 * 2.155) ~ 12.06 >= C + 1 = 11!
    # Exact bound: ln(104) in (4.64, 4.65) => sqrt(ln 104) in (2.15, 2.16).
    sqrt_ln_104_lo, sqrt_ln_104_hi = Fraction(215, 100), Fraction(216, 100)
    E_min = c0 * d_bad / (2 * b * sqrt_ln_104_hi)        # >= 12.037 >= C + 1 = 11
    alpha_d1_min = c0 * (d_bad + 1) / (3 * b * sqrt_ln_104_hi)  # >= 8.10
    E_max = c0 * d_bad / (2 * b * sqrt_ln_104_lo)        # <= 12.093
    assert E_min >= C_target + 1
    residual_max = E_max - alpha_d1_min  # <= 3.99 < C_target = 10!!
    if mutate == "proof259_E_ge_C_plus_1_suffices":
        assert residual_max >= C_target, "E >= C+1 alone does not leave exponent >= C"
    else:
        assert residual_max < C_target
    # Now verify REPAIRED condition: c0*(d - 2) / (6*b*sqrt(ln d)) >= C + 1 guarantees E - alpha*(d+1) >= C + 1!
    # At d_good = 360: sqrt(ln 360) < 2.43 (2.43^2 = 5.9049 > ln 360 ~ 5.8861).
    d_good = 360
    sqrt_ln_360_hi = Fraction(243, 100)
    repaired_gap = c0 * (d_good - 2) / (6 * b * sqrt_ln_360_hi)
    assert repaired_gap >= C_target + 1  # >= 12.27 >= 11!


# ===========================================================================
# Suite 4: nine deliberately false variants (all must be rejected)
# ===========================================================================

LETHAL_MUTATIONS = [
    ("RM1_proof106_class_size_20", lambda: audit_suite1_central_algebra(mutate="proof106_class_size_20")),
    ("RM2_n8_zero_free_false", lambda: audit_suite1_central_algebra(mutate="n8_zero_free")),
    ("RM3_x5_drop_relay51", lambda: audit_suite2_all_six_pullbacks(mutate="x5_drop_relay51")),
    ("RM4_x33_use_P2", lambda: audit_suite2_all_six_pullbacks(mutate="x33_use_P2")),
    ("RM5_uhc_step2_spurious", lambda: audit_suite2_all_six_pullbacks(mutate="uhc_step2")),
    ("RM6_sturm_216_too_tight", lambda: audit_suite3_sturm_constants_compiler(mutate="sturm_216")),
    ("RM7_proof199_decimal_0502985", lambda: audit_suite3_sturm_constants_compiler(mutate="proof199_decimal_0502985")),
    ("RM8_border_K_of_X_collapse", lambda: audit_suite3_sturm_constants_compiler(mutate="border_K_of_X_claim_equals_g")),
    ("RM9_proof259_E_ge_C_plus_1", lambda: audit_suite3_sturm_constants_compiler(mutate="proof259_E_ge_C_plus_1_suffices")),
]


def main():
    mod_wit = audit_suite1_central_algebra()
    audit_suite2_all_six_pullbacks()
    audit_suite3_sturm_constants_compiler()

    killed = 0
    for name, fn in LETHAL_MUTATIONS:
        caught = False
        try:
            fn()
        except AssertionError:
            caught = True
        assert caught, f"false variant {name} was not rejected"
        killed += 1

    print(
        f"THIRD VERIFIER: ALL CHECKS ASSERTED (identity (3) by multiplication N=6..8, characters N=3..20, gcd witness {mod_wit}, six projections by DP, "
        f"Sturm bounds, Theorem 3a(3) exponents; {killed}/{len(LETHAL_MUTATIONS)} false variants rejected)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
