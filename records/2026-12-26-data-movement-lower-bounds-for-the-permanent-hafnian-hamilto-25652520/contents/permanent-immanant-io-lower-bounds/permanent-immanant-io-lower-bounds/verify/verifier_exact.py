#!/usr/bin/env python3
"""
Second exact verifier (SymPy + Sturm real-root isolation; written separately from
micro_test.py, no shared code) for the paper "Data-movement lower bounds for the permanent, hafnian, Hamiltonian cycle polynomials
  and immanants, conditional on unrefereed openai/math results and an earlier preprint"

Every check listed below is executed directly (exact symbolic / integer / rational / GF(p) /
Sturm; zero floating-point assertions):
  1. Theorem 1 (Independent Jucys-Murphy content sums + Frobenius character recursion +
     direct S_N group-algebra multiplication):
     - Independently verifies the central-algebra identity in Z[S_N] via Frobenius content
       power sums p_1(lambda), p_2(lambda) and border-strip character recursion for all
       partitions of N = 6..18 (and N = 3..7 coverage + sharp uniqueness at N = 8).
     - Independently verifies every coefficient of C_2^2 and C_3^2 in Z[S_N] by direct
       permutation-product multiplication for N = 6, 7, 8, plus verifies the A_4 right-to-left
       products (1 x 2)(1 2 3) = (2 3 x) and (1 2 x)(1 2 3) = (1 x)(2 3) and class-size
       identity with |C_{(3,3)}| = 40 * binom(N, 6) symbolically in N.
  2. Lemma 2.1 & Theorems 2a/2b (All SIX symbolic R_3 pullbacks in SymPy + Sturm H_max):
     - Computes exact symbolic multivariate polynomials in Z[A, B, C] via SymPy for all six
       pullbacks of Lemma 2.1:
         (1) Per_N (N = 3, 5, 6), det_N (N = 6, verifying +tr(ABC) directly), and Imm_{(3,2,1)} (N = 6);
         (2) X^{(5)} 5-block relay (N = 7 at (1,2,2), N = 10 at (2,2,2), and 3-core Imm_{(5,3,1)} at N = 9);
         (3) X^{(3,3)} = P_3 oplus X^{(3)} (N = 6 at (1,1,1), N = 9 at (2,2,2), and Imm_{(3,3)} at N = 6);
         (4) Haf_{2N} (2N = 6, 10, 12);
         (5) Directed HC_N 3-opt cycle surgery (N = 3, 5, 6);
         (6) Undirected UHC_N step-3 3-opt across all N mod 3 (N = 9, 10, 11 at (1,1,1) and N = 18 at (2,2,2)),
             plus explicitly confirming step-2 failure at N = 12 (13 spurious cross-terms).
     - Proves H_max < 217/100 and H_max > 216/100 unconditionally via exact SymPy Sturm
       real-root counting on [0, +oo).
     - Certifies exact rational constant intervals:
         0.285416 < 1600 / (217 * 18^{9/8}) < 0.285417,
         0.502255 < (100 / 217)^{8/9} < 0.502256 (and > 1/2),
       and verifies the exact 4th-power inequality for B_Imm(N) (N = 9..100) plus the analytic
       inequality (4/3)^9 < 27 proving B_Imm(N) = floor(N/9)^{3/4} floor(N/3)^{3/2} for all N >= 12.
  3. Lemma 3.1 & Theorems 3a/3b (SymPy line-limit T_d compiler, polynomial-in-X border model,
     and exact exponent inequalities):
     - Symbolically verifies pole-bypassing line-limit compilation on Per_3(X_0(eps) + L(Y))
       with polynomial-in-X border perturbation R(X, delta) in K[X][delta]_{(delta)}, and
       explicitly exhibits the failure of X-denominators R = -F/(x_3 + delta) in K(X)[delta]_{(delta)}.
     - Verifies exact formal-series inversion in GF(2)[y1, y2]/(y1, y2)^4, GF(3), GF(5), QQ.
     - Verifies exact binomial bounds, Theorem 3a(3) repaired exponent algebra
       E - alpha*(d + 1) = c_0*(d - 2)/(6*b*sqrt(log d)) >= C + 1, and Theorem 3b(1)-(2)
       grid inequalities.
  4. Ten deliberately false variants (mutations), each of which must be rejected.
The upstream file anchors are checked separately by upstream_audit.py.
"""

import math
import sys
from collections import Counter
from itertools import permutations
import sympy as sp
from sympy import Rational, Poly, Symbol, Matrix, expand, eye, zeros, count_roots, oo

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")



# ---------------------------------------------------------------------------
# Suite 1: Independent SymPy / Frobenius + Direct S_N Verification of Theorem 1
# ---------------------------------------------------------------------------

def sym_partitions(n, limit=None):
    if limit is None:
        limit = n
    if n == 0:
        return [()]
    res = []
    for k in range(min(n, limit), 0, -1):
        for tail in sym_partitions(n - k, k):
            res.append((k,) + tail)
    return res


def content_power_sums(lam):
    """Return (p1, p2) where p_k(lam) = sum_{(i,j) in lam} (j - i)^k."""
    p1 = 0
    p2 = 0
    for i, rlen in enumerate(lam):
        for j in range(rlen):
            c = j - i
            p1 += c
            p2 += c * c
    return p1, p2


def frobenius_char_recursive(lam, mu, cache={}):
    """Independent Frobenius / rim-hook character evaluator using Young diagram shapes directly."""
    lam = tuple(r for r in lam if r > 0)
    if not mu:
        return 1 if not lam else 0
    key = (lam, mu)
    if key in cache:
        return cache[key]
    part = mu[0]
    tail = mu[1:]
    nrows = len(lam)
    acc = 0
    for r1 in range(nrows):
        for r2 in range(r1, nrows):
            removed = 0
            valid = True
            new_rows = list(lam)
            for i in range(r1, r2):
                target = lam[i + 1] - 1
                if target < 0 or target > lam[i]:
                    valid = False
                    break
                removed += lam[i] - target
                new_rows[i] = target
            if not valid:
                continue
            rem = part - removed
            if rem <= 0 or rem > lam[r2]:
                continue
            new_rows[r2] = lam[r2] - rem
            if r1 > 0 and new_rows[r1] > new_rows[r1 - 1]:
                continue
            if r2 + 1 < nrows and new_rows[r2] < new_rows[r2 + 1]:
                continue
            if any(new_rows[t] < new_rows[t + 1] for t in range(nrows - 1)):
                continue
            height = r2 - r1
            sign = -1 if (height % 2 == 1) else 1
            acc += sign * frobenius_char_recursive(tuple(new_rows), tail, cache)
    cache[key] = acc
    return acc


def cycle_type_perm(p):
    n = len(p)
    vis = [False] * n
    lens = []
    for idx in range(n):
        if not vis[idx]:
            L = 0
            cur = idx
            while not vis[cur]:
                vis[cur] = True
                cur = p[cur]
                L += 1
            lens.append(L)
    return tuple(sorted(lens, reverse=True))


def compose_rl(p, q):
    """Right-to-left composition (p o q)(i) = p[q[i]]."""
    return tuple(p[q[i]] for i in range(len(p)))


def verify_direct_SN_group_algebra(mutate=None):
    """Direct group-algebra multiplication of C_2^2 and C_3^2 in Z[S_N] for N = 6, 7, 8."""
    # Verify exact symbolic polynomial class-size sum identity (B3 check: 40*binom(N,6), NOT 20*binom(N,6)):
    N_sym = Symbol("N")
    c33_factor = 40 if mutate != "wrong_c33_size_20" else 20
    lhs_size = (
        2 * sp.binomial(N_sym, 3)
        + (3 * N_sym - 8) * 2 * sp.binomial(N_sym, 3)
        + 8 * 3 * sp.binomial(N_sym, 4)
        + 5 * 24 * sp.binomial(N_sym, 5)
        + 2 * c33_factor * sp.binomial(N_sym, 6)
    )
    rhs_size = (2 * sp.binomial(N_sym, 3)) ** 2
    assert expand(sp.expand_func(lhs_size - rhs_size)) == 0, f"Class-size identity failed: {expand(sp.expand_func(lhs_size - rhs_size))}"

    # Verify right-to-left A_4 products in Theorem 1 proof (indices 0=1, 1=2, 2=3, 3=x):
    c123 = (1, 2, 0, 3)       # (1 2 3)
    c1x2 = (3, 0, 2, 1)       # (1 x 2) = (1 2 x)^{-1}
    c12x = (1, 3, 2, 0)       # (1 2 x) = (1 x 2)^{-1}
    c23x = (0, 2, 3, 1)       # (2 3 x)
    c1x_23 = (3, 2, 1, 0)     # (1 x)(2 3)
    assert compose_rl(c1x2, c123) == c23x
    assert compose_rl(c12x, c23x) == c123
    assert compose_rl(c12x, c123) == c1x_23
    assert compose_rl(c1x2, c1x_23) == c123

    # Direct multiplication in Z[S_N] for N = 6, 7, 8:
    for N in (6, 7, 8):
        # Generate C_2 and C_3 directly without enumerating N!
        C2 = []
        for i in range(N):
            for j in range(i + 1, N):
                p = list(range(N))
                p[i], p[j] = j, i
                C2.append(tuple(p))
        C3 = []
        for i in range(N):
            for j in range(i + 1, N):
                for k in range(j + 1, N):
                    p1 = list(range(N))
                    p1[i], p1[j], p1[k] = j, k, i
                    p2 = list(range(N))
                    p2[i], p2[k], p2[j] = k, j, i
                    C3.append(tuple(p1))
                    C3.append(tuple(p2))

        c2_sq = Counter()
        for a in C2:
            for b in C2:
                c2_sq[compose_rl(a, b)] += 1
        # Check every element in C2^2 depends only on cycle type with exact coefficients:
        exp_c2 = {
            (1,) * N: math.comb(N, 2),
            (3,) + (1,) * (N - 3): 3,
            (2, 2) + (1,) * (N - 4): 2,
        }
        seen_c2_types = Counter()
        for perm, cnt in c2_sq.items():
            ct = cycle_type_perm(perm)
            assert ct in exp_c2 and cnt == exp_c2[ct], f"C2^2 mismatch at N={N}: {ct} -> {cnt}"
            seen_c2_types[ct] += 1
        assert len(seen_c2_types) == 3

        c3_sq = Counter()
        for a in C3:
            for b in C3:
                c3_sq[compose_rl(a, b)] += 1
        exp_c3 = {
            (1,) * N: 2 * math.comb(N, 3),
            (3,) + (1,) * (N - 3): 3 * N - 8,
            (2, 2) + (1,) * (N - 4): 8,
            (5,) + (1,) * (N - 5): 5,
            (3, 3) + (1,) * (N - 6): 2,
        }
        seen_c3_types = Counter()
        for perm, cnt in c3_sq.items():
            ct = cycle_type_perm(perm)
            assert ct in exp_c3 and cnt == exp_c3[ct], f"C3^2 mismatch at N={N}: {ct} -> {cnt}"
            seen_c3_types[ct] += 1
        assert len(seen_c3_types) == 5
        assert seen_c3_types[(3, 3) + (1,) * (N - 6)] == 40 * math.comb(N, 6)


def verify_suite1_central_identity(mutate=None):
    verify_direct_SN_group_algebra(mutate=mutate)

    # 1a. Verify Jucys-Murphy formulas omega_lam(2) = p1(lam) and omega_lam(3) = p2(lam) - binom(N, 2)
    #     AND our central identity for ALL partitions of N = 6..18!
    for N in range(6, 19):
        n_c2 = math.comb(N, 2)
        n_c3 = 2 * math.comb(N, 3)
        n_c5 = math.factorial(N) // (5 * math.factorial(N - 5))
        n_c33 = math.factorial(N) // (3 * 3 * 2 * math.factorial(N - 6))
        triple_zeros = []
        for lam in sym_partitions(N):
            dim = frobenius_char_recursive(lam, (1,) * N)
            chi2 = frobenius_char_recursive(lam, (2,) + (1,) * (N - 2))
            chi3 = frobenius_char_recursive(lam, (3,) + (1,) * (N - 3))
            chi5 = frobenius_char_recursive(lam, (5,) + (1,) * (N - 5))
            chi33 = frobenius_char_recursive(lam, (3, 3) + (1,) * (N - 6))

            p1, p2 = content_power_sums(lam)
            w2 = Rational(n_c2 * chi2, dim)
            w3 = Rational(n_c3 * chi3, dim)
            w5 = Rational(n_c5 * chi5, dim)
            w33 = Rational(n_c33 * chi33, dim)

            assert w2 == p1, f"JM p1 mismatch at {lam}: {w2} != {p1}"
            assert w3 == p2 - n_c2, f"JM p2 mismatch at {lam}: {w3} != {p2 - n_c2}"

            c_shift = 20 if mutate != "wrong_linear_coeff_19" else 19
            lhs = w3**2 - (3 * N - c_shift) * w3 - 5 * w5 - 2 * w33
            rhs = Rational(2 * n_c2 * (N - 8), 3) + 4 * w2**2
            assert lhs == rhs, f"Theorem 1 identity mismatch at N={N}, lam={lam}: {lhs} != {rhs}"

            if chi3 == 0 and chi5 == 0 and chi33 == 0:
                triple_zeros.append(lam)

        if mutate == "claim_no_zero_at_N8" and N == 8:
            assert len(triple_zeros) == 0
        elif N == 8:
            assert triple_zeros == [(4, 2, 1, 1)]
            assert frobenius_char_recursive((4, 2, 1, 1), (7, 1)) == -1
        elif N >= 9:
            assert len(triple_zeros) == 0, f"Found triple zero at N={N}: {triple_zeros}"

    # 1b. Verify small N = 3..7 exhaustively: every partition has nonzero character on some r in {3,4,5}
    for N in range(3, 8):
        for lam in sym_partitions(N):
            hits = [
                r for r in (3, 4, 5)
                if r <= N and frobenius_char_recursive(lam, (r,) + (1,) * (N - r)) != 0
            ]
            assert hits, f"No r in {{3,4,5}} for N={N}, lam={lam}"


# ---------------------------------------------------------------------------
# Suite 2: ALL SIX SymPy Symbolic R_3 Pullbacks & Exact Sturm H_max
# ---------------------------------------------------------------------------

def sympy_proj_R3(expr, A_vars, B_vars, C_vars):
    """Extract (const, (1,1,1)-part) of SymPy polynomial in Z[A,B,C]/((A)^2+(B)^2+(C)^2)."""
    all_v = list(A_vars) + list(B_vars) + list(C_vars)
    nA, nB = len(A_vars), len(B_vars)
    poly = Poly(expand(expr), *all_v)
    c0 = sp.Integer(0)
    t111 = sp.Integer(0)
    for mon, coeff in poly.terms():
        dA = sum(mon[:nA])
        dB = sum(mon[nA:nA + nB])
        dC = sum(mon[nA + nB:])
        if dA == 0 and dB == 0 and dC == 0:
            c0 += coeff
        elif dA == 1 and dB == 1 and dC == 1:
            term = coeff
            for k, e in enumerate(mon):
                if e:
                    term *= all_v[k]
            t111 += term
    return c0, expand(t111)


def sparse_perm_terms(M):
    """Yield (perm_tuple, product_expr) for all nonzero permutations of sparse SymPy matrix M."""
    n = M.rows
    row_nz = [[(j, M[i, j]) for j in range(n) if M[i, j] != 0] for i in range(n)]
    # Order rows by fewest nonzero entries for fast exact backtracking
    order = sorted(range(n), key=lambda r: len(row_nz[r]))
    used = [False] * n
    perm = [0] * n

    def bt(pos, acc):
        if pos == n:
            yield tuple(perm), acc
            return
        r = order[pos]
        for c, val in row_nz[r]:
            if not used[c]:
                used[c] = True
                perm[r] = c
                yield from bt(pos + 1, acc * val)
                used[c] = False

    yield from bt(0, sp.Integer(1))


def sympy_perm(M):
    return expand(sum(prod for _, prod in sparse_perm_terms(M)))


def sympy_det(M):
    acc = sp.Integer(0)
    for p, prod in sparse_perm_terms(M):
        ct = cycle_type_perm(p)
        sgn = -1 if sum(L - 1 for L in ct) % 2 else 1
        acc += sgn * prod
    return expand(acc)


def sympy_imm(M, lam):
    acc = sp.Integer(0)
    for p, prod in sparse_perm_terms(M):
        ct = cycle_type_perm(p)
        acc += frobenius_char_recursive(lam, ct) * prod
    return expand(acc)


def sympy_hc(M):
    n = M.rows
    adj = [[(j, M[i, j]) for j in range(n) if M[i, j] != 0] for i in range(n)]
    used = [False] * n
    used[0] = True
    acc = [sp.Integer(0)]

    def bt(u, depth, prod):
        if depth == n:
            if M[u, 0] != 0:
                acc[0] += prod * M[u, 0]
            return
        for v, w in adj[u]:
            if not used[v]:
                used[v] = True
                bt(v, depth + 1, prod * w)
                used[v] = False

    bt(0, 1, sp.Integer(1))
    return expand(acc[0])


def sympy_uhc(M):
    """Exact undirected Hamiltonian cycle polynomial UHC_N(M) over Z[vars] (counting each
    undirected cycle once, by breaking orientation symmetry v_1 < v_{N-1})."""
    n = M.rows
    adj = [[(j, M[i, j]) for j in range(n) if j != i and M[i, j] != 0] for i in range(n)]
    # Pre-check: degree-2 vertices force traversal direction cleanly; standard backtracking with
    # forced-degree-2 pruning is exact and instantaneous even at N = 18!
    used = [False] * n
    used[0] = True
    acc = [sp.Integer(0)]

    def bt(u, depth, first_step, prod):
        if depth == n:
            if M[u, 0] != 0 and first_step < u:
                acc[0] += prod * M[u, 0]
            return
        for v, w in adj[u]:
            if not used[v]:
                used[v] = True
                bt(v, depth + 1, v if depth == 1 else first_step, prod * w)
                used[v] = False

    bt(0, 1, -1, sp.Integer(1))
    return expand(acc[0])


def sympy_haf(M):
    m = M.rows
    memo = {}

    def rec(mask):
        if mask == 0:
            return sp.Integer(1)
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << i)
        acc = sp.Integer(0)
        for j in range(i + 1, m):
            if (rest >> j) & 1 and M[i, j] != 0:
                acc += M[i, j] * rec(rest ^ (1 << j))
        memo[mask] = expand(acc)
        return memo[mask]

    return rec((1 << m) - 1)


def build_X3(A, B, C):
    n1, n2 = A.shape
    n3 = B.cols
    N = n1 + n2 + n3
    M = eye(N)
    M[0:n1, n1:n1 + n2] = A
    M[n1:n1 + n2, n1 + n2:N] = B
    M[n1 + n2:N, 0:n1] = C
    return M


def build_X5(A, B, C):
    n1, n2 = A.shape
    n3 = B.cols
    N = 3 * n1 + n2 + n3
    M = eye(N)
    o1, o2, o3, o4, o5 = 0, n1, n1 + n2, n1 + n2 + n3, 2 * n1 + n2 + n3
    M[o1:o2, o2:o3] = A
    M[o2:o3, o3:o4] = B
    M[o3:o4, o4:o5] = C
    M[o4:o5, o5:N] = eye(n1)
    M[o5:N, o1:o2] = eye(n1)
    return M


def build_X33(A, B, C):
    n1, n2 = A.shape
    n3 = B.cols
    N = 3 + n1 + n2 + n3
    M = zeros(N, N)
    M[0, 1] = M[1, 2] = M[2, 0] = 1
    M[3:N, 3:N] = build_X3(A, B, C)
    return M


def build_Xhaf(A, B, C):
    n1, n2 = A.shape
    n3 = B.cols
    N = n1 + n2 + n3
    M = zeros(2 * N, 2 * N)
    for r in range(N):
        M[2 * r, 2 * r + 1] = M[2 * r + 1, 2 * r] = 1
    for i in range(n1):
        for j in range(n2):
            M[2 * i + 1, 2 * (n1 + j)] = M[2 * (n1 + j), 2 * i + 1] = A[i, j]
    for j in range(n2):
        for k in range(n3):
            M[2 * (n1 + j) + 1, 2 * (n1 + n2 + k)] = M[2 * (n1 + n2 + k), 2 * (n1 + j) + 1] = B[j, k]
    for k in range(n3):
        for i in range(n1):
            M[2 * (n1 + n2 + k) + 1, 2 * i] = M[2 * i, 2 * (n1 + n2 + k) + 1] = C[k, i]
    return M


def build_Xhc(A, B, C, wrong_shift=False):
    n1, n2 = A.shape
    n3 = B.cols
    N = n1 + n2 + n3
    M = zeros(N, N)
    for r in range(N):
        M[r, (r + 1) % N] = 1
    shift = 0 if wrong_shift else 1
    for i in range(n1):
        for j in range(n2):
            M[i, (n1 + j + shift) % N] = A[i, j]
    for j in range(n2):
        for k in range(n3):
            M[n1 + j, (n1 + n2 + k + shift) % N] = B[j, k]
    for k in range(n3):
        for i in range(n1):
            M[n1 + n2 + k, (i + shift) % N] = C[k, i]
    return M


def build_Xuhc(A, B, C, step=3, pad=0):
    n1, n2 = A.shape
    n3 = B.cols
    m = n1 + n2 + n3
    N = step * m + pad
    M = zeros(N, N)
    for r in range(N):
        nxt = (r + 1) % N
        M[r, nxt] = M[nxt, r] = 1
    for i in range(n1):
        ai = step * i
        for j in range(n2):
            bjp = step * (n1 + j) + 1
            M[ai, bjp] = M[bjp, ai] = A[i, j]
    for j in range(n2):
        bj = step * (n1 + j)
        for k in range(n3):
            ckp = step * (n1 + n2 + k) + 1
            M[bj, ckp] = M[ckp, bj] = B[j, k]
    for k in range(n3):
        ck = step * (n1 + n2 + k)
        for i in range(n1):
            aip = step * i + 1
            M[ck, aip] = M[aip, ck] = C[k, i]
    return M


def make_abc(n1, n2, n3):
    A = Matrix(n1, n2, lambda i, j: Symbol(f"a_{i}_{j}"))
    B = Matrix(n2, n3, lambda j, k: Symbol(f"b_{j}_{k}"))
    C = Matrix(n3, n1, lambda k, i: Symbol(f"c_{k}_{i}"))
    trABC = expand((A * B * C).trace())
    return A, B, C, list(A), list(B), list(C), trABC


def verify_suite2_pullbacks_and_sturm(mutate=None):
    # 2a. Pullback (1): Per_N (N=3, 5, 6), det_6 (+tr(ABC) directly!), and Imm_{(3,2,1)} (N=6)
    for n1, n2, n3 in ((1, 1, 1), (1, 2, 2), (2, 2, 2)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        Mp = build_X3(A, B, C)
        c0, t111 = sympy_proj_R3(sympy_perm(Mp), Av, Bv, Cv)
        assert c0 == 1 and expand(t111 - trABC) == 0
        if (n1, n2, n3) == (2, 2, 2):
            c0_d, t111_d = sympy_proj_R3(sympy_det(Mp), Av, Bv, Cv)
            assert c0_d == 1 and expand(t111_d - trABC) == 0
            chi_321_3 = frobenius_char_recursive((3, 2, 1), (3, 1, 1, 1))
            assert chi_321_3 == -2
            c0_i, t111_i = sympy_proj_R3(sympy_imm(Mp, (3, 2, 1)), Av, Bv, Cv)
            assert c0_i == 16 and expand(t111_i - chi_321_3 * trABC) == 0

    # 2b. Pullback (2): X^{(5)} 5-block relay (N=7 at (1,2,2), N=10 at (2,2,2), and 3-core Imm_{(5,3,1)} at N=9)
    for n1, n2, n3 in ((1, 2, 2), (2, 2, 2)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        M5 = build_X5(A, B, C)
        N5 = M5.rows
        # Verify every (1,1,1)-term has exact cycle type (5, 1^{N-5}) and sums to tr(ABC):
        t111_5 = sp.Integer(0)
        for p, prod in sparse_perm_terms(M5):
            _, part = sympy_proj_R3(prod, Av, Bv, Cv)
            if part != 0:
                assert cycle_type_perm(p) == (5,) + (1,) * (N5 - 5)
                t111_5 += part
        assert expand(t111_5 - trABC) == 0
    # Concrete 3-core immanant at N=9: lam = (5, 3, 1) has chi(3)=0, chi(3,3)=0, chi(5)=-3!
    assert frobenius_char_recursive((5, 3, 1), (3,) + (1,) * 6) == 0
    assert frobenius_char_recursive((5, 3, 1), (3, 3) + (1,) * 3) == 0
    chi_531_5 = frobenius_char_recursive((5, 3, 1), (5,) + (1,) * 4)
    assert chi_531_5 == -3
    A, B, C, Av, Bv, Cv, trABC = make_abc(1, 3, 3)
    M5_9 = build_X5(A, B, C)
    assert M5_9.rows == 9
    _, t111_3core = sympy_proj_R3(sympy_imm(M5_9, (5, 3, 1)), Av, Bv, Cv)
    assert expand(t111_3core - chi_531_5 * trABC) == 0

    # 2c. Pullback (3): X^{(3,3)} = P_3 oplus X^{(3)} (N=6 at (1,1,1), N=9 at (2,2,2), and Imm_{(3,3)} at N=6)
    for n1, n2, n3 in ((1, 1, 1), (2, 2, 2)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        M33 = build_X33(A, B, C)
        N33 = M33.rows
        t111_33 = sp.Integer(0)
        for p, prod in sparse_perm_terms(M33):
            _, part = sympy_proj_R3(prod, Av, Bv, Cv)
            if part != 0:
                assert cycle_type_perm(p) == (3, 3) + (1,) * (N33 - 6)
                t111_33 += part
        assert expand(t111_33 - trABC) == 0
        if (n1, n2, n3) == (1, 1, 1):
            # On (3, 3) at N=6: chi(5,1) = 0, chi(3,3) = 2!
            chi_33_33 = frobenius_char_recursive((3, 3), (3, 3))
            assert frobenius_char_recursive((3, 3), (5, 1)) == 0
            assert chi_33_33 == 2
            _, t111_33_imm = sympy_proj_R3(sympy_imm(M33, (3, 3)), Av, Bv, Cv)
            assert expand(t111_33_imm - chi_33_33 * trABC) == 0

    # 2d. Pullback (4): Haf_{2N} (2N = 6, 10, 12)
    for n1, n2, n3 in ((1, 1, 1), (1, 2, 2), (2, 2, 2)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        Mh = build_Xhaf(A, B, C)
        c0, t111 = sympy_proj_R3(sympy_haf(Mh), Av, Bv, Cv)
        assert c0 == 1 and expand(t111 - trABC) == 0

    # 2e. Pullback (5): Directed HC_N 3-opt cycle surgery (N = 3, 5, 6)
    for n1, n2, n3 in ((1, 1, 1), (1, 2, 2), (2, 2, 2)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        Mhc = build_Xhc(A, B, C, wrong_shift=(mutate == "hc_wrong_shift" and (n1, n2, n3) == (2, 2, 2)))
        c0, t111 = sympy_proj_R3(sympy_hc(Mhc), Av, Bv, Cv)
        assert c0 == 1 and expand(t111 - trABC) == 0

    # 2f. Pullback (6): Undirected UHC_N step-3 across all N mod 3 (N=9,10,11,18) + step-2 failure at N=12!
    for n1, n2, n3, pad in ((1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 2), (2, 2, 2, 0)):
        A, B, C, Av, Bv, Cv, trABC = make_abc(n1, n2, n3)
        Muhc = build_Xuhc(A, B, C, step=3, pad=pad)
        c0, t111 = sympy_proj_R3(sympy_uhc(Muhc), Av, Bv, Cv)
        assert c0 == 1 and expand(t111 - trABC) == 0

    # Verify Remark on step-2 failure at (2, 2, 2) (N = 12): exactly 13 spurious cross-terms!
    A, B, C, Av, Bv, Cv, trABC = make_abc(2, 2, 2)
    Muhc_step2 = build_Xuhc(A, B, C, step=2, pad=0)
    _, t111_step2 = sympy_proj_R3(sympy_uhc(Muhc_step2), Av, Bv, Cv)
    spurious_poly = Poly(expand(t111_step2 - trABC), *(Av + Bv + Cv))
    spurious_terms = sum(abs(int(c)) for _, c in spurious_poly.terms())
    if mutate == "uhc_step2_spurious":
        assert expand(t111_step2 - trABC) == 0
    else:
        assert spurious_terms == 13, f"Expected 13 spurious step-2 terms at N=12, got {spurious_terms}"

    # 2g. Exact Sturm real-root isolation for H_max < 217/100 (and H_max > 216/100)
    s = Symbol("s")
    C_hi = Rational(217, 100) if mutate != "sturm_216" else Rational(216, 100)
    P_hi = Poly(C_hi**8 * (1 + s**8)**9 - (1 + 3 * s**3)**8, s, domain="QQ")
    roots_hi = count_roots(P_hi, 0, oo)
    assert roots_hi == 0, f"Sturm failed: P_{C_hi}(s) has {roots_hi} roots in [0, oo)"
    assert P_hi.eval(0) > 0 and P_hi.LC() > 0

    P_lo = Poly(Rational(216, 100)**8 * (1 + s**8)**9 - (1 + 3 * s**3)**8, s, domain="QQ")
    assert count_roots(P_lo, 0, oo) >= 2

    # 2h. Exact rational constant certificates (zero float!):
    #   (i)  0.285416 < 1600 / (217 * 18^{9/8}) < 0.285417
    assert Rational(285416, 10**6)**8 * 217**8 * 18**9 < 1600**8 < Rational(285417, 10**6)**8 * 217**8 * 18**9
    #   (ii) 0.502255 < (100 / 217)^{8/9} < 0.502256  AND  > 1/2
    assert Rational(100, 217)**8 > Rational(1, 2)**9
    assert Rational(502255, 10**6)**9 < Rational(100, 217)**8 < Rational(502256, 10**6)**9

    # 2i. Exact 4th-power Immanant floor B_Imm(N) for N = 9..100 + analytic proof for all N >= 12:
    #   (4/3)^9 < 27 guarantees (a/(a-1))^9 < 27 for all a = floor(N/3) >= 4 (N >= 12)
    assert Rational(4, 3)**9 < 27
    for NN in range(9, 101):
        b33_4 = ((NN - 3) // 3)**9
        b5_4 = ((NN // 9)**3) * ((NN // 3)**6)
        if NN in (9, 10, 11):
            assert b33_4 < b5_4
        else:
            assert b5_4 <= b33_4


# ---------------------------------------------------------------------------
# Suite 3: SymPy Line-Limit Compiler, Polynomial-in-X Border Model & Exponents
# ---------------------------------------------------------------------------

def verify_suite3_line_limit_compiler(mutate=None):
    # 3a. Pole-bypassing line-limit compilation on Per_3(X) with polynomial-in-X border perturbation
    #     F_delta(X) = Per_3(X) + (delta / (1 + delta)) * G(X, delta) in K[X][delta]_{(delta)}:
    y1, y2, eps, delta = sp.symbols("y1 y2 eps delta")
    X_const = Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    Z_0 = Matrix([[2, 1, 3], [1, 1, 2], [2, 1, 1]])
    L_Y = Matrix([[0, 0, 0], [0, y1, y2], [0, y2, y1]])
    X_eps = (1 - eps) * X_const + eps * Z_0 + L_Y
    per_eps = sympy_perm(X_eps)
    # Add polynomial-in-X border perturbation (delta/(1+delta)) * (X_{0,0}^2 * X_{1,2} + delta * X_{2,2}^3):
    G_eps = X_eps[0, 0]**2 * X_eps[1, 2] + delta * X_eps[2, 2]**3
    F_border_eps = expand(per_eps + (delta / (1 + delta)) * G_eps)
    # Extract homogeneous degree-2 component in (y1, y2) as a rational function of (eps, delta):
    poly_Y = Poly(expand(F_border_eps * (1 + delta)), y1, y2)
    deg2_num = sum(
        coeff * y1**e1 * y2**e2
        for (e1, e2), coeff in poly_Y.terms()
        if e1 + e2 == 2
    )
    deg2_eps0 = expand(deg2_num.subs(eps, 0)) / (1 + delta)
    deg2_eps0_delta0 = expand(deg2_eps0.subs(delta, 0))
    expected_g = expand(y1**2 + y2**2)
    if mutate == "wrong_deg_extraction_1":
        deg1_num = sum(coeff * y1**e1 * y2**e2 for (e1, e2), coeff in poly_Y.terms() if e1 + e2 == 1)
        deg2_eps0_delta0 = expand(deg1_num.subs({eps: 0, delta: 0}))
    assert expand(deg2_eps0_delta0 - expected_g) == 0

    # Explicitly confirm X-denominator counterexample R = -F/(x_3 + delta) in K(X)[delta]_{(delta)}:
    # On slice Pi(y1, y2) = (y1, y2, 0), F_delta(Pi(y1, y2)) = (0 * y1*y2)/(0 + delta) == 0 != y1*y2!
    x1, x2, x3 = sp.symbols("x1 x2 x3")
    F_ce = x1 * x2
    F_delta_ce = sp.simplify(F_ce + delta * (-F_ce / (x3 + delta)))
    # Regular at delta=0 in K(X)[delta]_{(delta)} (x3 != 0 generically), yet vanishes identically at x3=0!
    assert sp.simplify(F_delta_ce.subs(delta, 0) - F_ce) == 0
    collapsed = sp.simplify(F_delta_ce.subs(x3, 0))
    if mutate == "border_x_denom_collapse":
        assert sp.simplify(collapsed - F_ce) == 0
    else:
        assert collapsed == 0

    # 3b. Exact formal-series inversion in GF(2), GF(3), GF(5), QQ mod (y1, y2)^4:
    u = y1 + y2
    inv_u = expand(1 - u + u**2 - u**3)
    for mod in (2, 3, 5, None):
        prod = Poly(expand((1 + u) * inv_u), y1, y2, modulus=mod) if mod else Poly(expand((1 + u) * inv_u), y1, y2)
        trunc = sum(c * y1**e1 * y2**e2 for (e1, e2), c in prod.terms() if e1 + e2 <= 3)
        assert trunc == 1, f"Formal series inverse failed at mod={mod}: {trunc}"

    # 3c. Exact binomial upper bounds and Theorem 3a(3) / 3b(1)-(2) exponent arithmetic:
    for M in range(1, 15):
        for d in range(2, 15):
            lhs = math.comb(M + d, d)
            rhs = Rational(3 * (M + d), d) ** d
            if mutate == "binom_underestimate":
                rhs = Rational(M + d, d) ** d
            assert lhs <= rhs, f"Binomial bound failed at M={M}, d={d}: {lhs} > {rhs}"

    # Verify Theorem 3a(3) repaired exponent algebra symbolically:
    #   E = c_0 * d / (2 * b * L), alpha = c_0 / (3 * b * L) => E - alpha * (d + 1) = c_0 * (d - 2) / (6 * b * L).
    c0_s, b_s, d_s, L_s = sp.symbols("c0 b d L", positive=True)
    E_expr = c0_s * d_s / (2 * b_s * L_s)
    alpha_expr = c0_s / (3 * b_s * L_s)
    residual = sp.simplify(E_expr - alpha_expr * (d_s + 1))
    assert sp.simplify(residual - c0_s * (d_s - 2) / (6 * b_s * L_s)) == 0
    # Concrete rational check at c0=1, b=2, C=10:
    #   Old broken choice d=104 (E >= 11) gives residual < 10; repaired choice d=350 gives residual >= 11!
    #   Use exact rational upper bound sqrt(log(d)) <= u_L: for d=104, e^4 < 104 < e^5 => log(104) > 4 => sqrt(log(104)) > 2;
    #   for d=350, 350 < e^6 => log(350) < 6 => sqrt(log(350)) < 5/2 (since (5/2)^2 = 25/4 = 6.25 > 6).
    assert Rational(104 - 2, 12 * 2) < 10  # proves old d=104 fails E - alpha(d+1) >= 10!
    if mutate == "thm3a3_old_E_eq_C_plus_1":
        assert Rational(104 - 2, 12 * 2) >= 10
    assert Rational(350 - 2, 12 * Rational(5, 2)) >= 11  # proves repaired d=350 gives residual >= C+1 = 11!

    # Verify Theorem 3b(2) inequality: r = floor(L^{1/6}) <= L^{1/6} => L / r^{3/2} >= L^{3/4}
    # Test on exact 6th-power and non-6th-power L = log_2(n): r^6 <= L => r^3 <= L^{1/2} => (L / r^{3/2})^4 = L^4 / r^6 >= L^3!
    for r_val in range(2, 10):
        for L_val in (r_val**6, r_val**6 + 1, (r_val + 1)**6 - 1):
            assert L_val**4 >= L_val**3 * r_val**6


# ---------------------------------------------------------------------------
# Suite 4: Ten deliberately false variants
# ---------------------------------------------------------------------------

IND_MUTANTS = [
    ("IM1_wrong_linear_coeff_19", lambda: verify_suite1_central_identity(mutate="wrong_linear_coeff_19")),
    ("IM2_claim_no_zero_at_N8", lambda: verify_suite1_central_identity(mutate="claim_no_zero_at_N8")),
    ("IM3_wrong_c33_size_20", lambda: verify_suite1_central_identity(mutate="wrong_c33_size_20")),
    ("IM4_hc_wrong_shift", lambda: verify_suite2_pullbacks_and_sturm(mutate="hc_wrong_shift")),
    ("IM5_uhc_step2_spurious", lambda: verify_suite2_pullbacks_and_sturm(mutate="uhc_step2_spurious")),
    ("IM6_sturm_216_fails", lambda: verify_suite2_pullbacks_and_sturm(mutate="sturm_216")),
    ("IM7_wrong_deg_extraction_1", lambda: verify_suite3_line_limit_compiler(mutate="wrong_deg_extraction_1")),
    ("IM8_border_x_denom_collapse", lambda: verify_suite3_line_limit_compiler(mutate="border_x_denom_collapse")),
    ("IM9_binom_underestimate", lambda: verify_suite3_line_limit_compiler(mutate="binom_underestimate")),
    ("IM10_thm3a3_old_E_eq_C_plus_1", lambda: verify_suite3_line_limit_compiler(mutate="thm3a3_old_E_eq_C_plus_1")),
]


def main():
    verify_suite1_central_identity()
    verify_suite2_pullbacks_and_sturm()
    verify_suite3_line_limit_compiler()

    killed = 0
    for name, fn in IND_MUTANTS:
        caught = False
        try:
            fn()
        except AssertionError:
            caught = True
        assert caught, f"CRITICAL: Independent mutant {name} survived!"
        killed += 1

    print(
        f"SECOND VERIFIER: ALL CHECKS ASSERTED (identity (3) by multiplication N=6..8 and on characters N=3..18, six projections symbolically, "
        f"216/100 < H_max < 217/100, border counterexample; {killed}/{len(IND_MUTANTS)} false variants rejected)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
