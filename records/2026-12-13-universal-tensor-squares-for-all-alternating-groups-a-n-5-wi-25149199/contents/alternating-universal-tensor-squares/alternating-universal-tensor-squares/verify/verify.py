#!/usr/bin/env python3
"""Main verifier for Universal Tensor Squares of All Alternating Simple Groups A_n (n >= 5).

Standard library only (plus a C++17 compiler for an_witness_search.cpp).
Pure exact integer arithmetic throughout; zero floating-point operations.
Output is fully deterministic (no wall-clock timings or local paths) so fresh-unzip
replays match archived logs byte for byte.

What this script verifies:
  1. Finite degrees n = 5..45 (41 degrees) and overlap n = 46..55 (10 degrees):
     compiles an_witness_search.cpp in a temporary directory and certifies an
     explicit non-self-conjugate partition mu_n |- n for each n via exact modulo-p
     Murnaghan-Nakayama border-strip DP (g(mu_n, mu_n, nu) != 0 or
     g(mu_n, mu_n, nu^t) != 0 mod P1 = 1000000007 for every nu |- n).
  2. Balance packing for all M in 9..60, 1 <= r <= floor(M/2), eps in {1, 2}:
     verifies disjoint output intervals and exact Young prefix bounds P_A(k)
     covering every target with H_4 <= K = 2M - 1 (or W_4 <= K).
  3. Intermediate capacity dichotomy for all 11 <= M <= 21, 1 <= r <= floor(M/2),
     eps in {1, 2} (plus r = 0 for 10 <= M <= 21): verifies all 256 independent
     boolean states of (W_f >= K + eps*f, H_f >= K + eps*f) (f = 1..4) without
     assuming monotonicity.
  4. Exact asymptotic inequalities for M >= 22 (exact polynomial positivity at
     M = 22 with positive derivatives for M >= 22, plus direct check M = 22..200).
  5. Exact boundary closure for all 21 degrees n = 46..66 (M in {9, 10}):
     rectangle bound (n = 46, 56, 57), exhaustive partition check for n = 47
     (0 partitions with max(W_4, H_4) <= 24), 256-state dichotomy (11 degrees),
     exhaustive Balance+Band enumeration for n = 66 (0 surviving) and
     n in {52, 53, 54, 55, 65} (84 surviving, all 84 covered by exact Young
     prefix bounds P_A(k) for the same Balance multiset A).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
import concurrent.futures
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CPP_SRC = HERE / "an_witness_search.cpp"
P1 = 1000000007
P2 = 1000000009


def conj(part):
    """Conjugate (transpose) of a partition given as a tuple/list of positive integers."""
    if not part:
        return ()
    return tuple(sum(1 for row in part if row >= j) for j in range(1, part[0] + 1))


def is_valid_partition(part, n):
    """Return True iff part is a weakly decreasing tuple of positive integers summing to n."""
    if not part:
        return n == 0
    return all(part[i] > 0 for i in range(len(part))) and all(
        part[i] >= part[i + 1] for i in range(len(part) - 1)
    ) and sum(part) == n


def canonical_params(n):
    """Unique (M, r, eps) with M = max{m >= 1 : N_m < n}, n = N_M + 2r + eps, eps in {1, 2}."""
    assert n >= 2
    M = 1
    while (M + 1) * (M + 2) // 2 < n:
        M += 1
    diff = n - M * (M + 1) // 2
    assert 1 <= diff <= M + 1
    eps = 1 if (diff % 2 == 1) else 2
    r = (diff - eps) // 2
    assert 0 <= r <= M // 2
    assert M * (M + 1) // 2 + 2 * r + eps == n
    return M, r, eps


def candidate_L(M, r):
    """Self-conjugate base diagram L(M, r) |- N_M + 2r (for M >= 4, 0 <= r <= M // 2)."""
    assert M >= 3 and 0 <= r <= M // 2
    if r == 0:
        L = tuple(range(M, 0, -1))
    else:
        assert M >= 4
        b = r // 2
        s = 1 + (r % 2)
        middle = list(range(M - 2, 2, -1))
        L = tuple([M + b + s - 1, M - 1 + b] + middle + [2] * (b + 1) + [1] * s)
    assert is_valid_partition(L, M * (M + 1) // 2 + 2 * r)
    assert L == conj(L), f"L({M}, {r}) is not self-conjugate: {L}"
    return L


def analytic_witness_mu(n):
    """Explicit non-self-conjugate partition mu_n = (L_1 + eps, L_2, ...) |- n for n >= 11."""
    M, r, eps = canonical_params(n)
    L = candidate_L(M, r)
    mu = (L[0] + eps,) + L[1:]
    assert is_valid_partition(mu, n)
    assert mu != conj(mu)
    assert conj(mu) == L + (1,) * eps
    return mu


def canonical_finite_witness(n):
    """Explicit non-self-conjugate finite witness mu_n |- n for n = 4..64."""
    assert 4 <= n <= 64
    if n == 6:
        return (4, 2)
    m = 1
    while (m + 1) * (m + 2) // 2 < n:
        m += 1
    d = n - m * (m + 1) // 2
    mu = (m + d,) + tuple(range(m - 1, 0, -1))
    assert is_valid_partition(mu, n)
    assert mu != conj(mu)
    return mu


def pack(total, parts_count):
    """Balanced division of total into parts_count positive integers differing by at most 1."""
    assert total >= 0 and parts_count >= 1
    q, rem = divmod(total, parts_count)
    return [q + (1 if i < rem else 0) for i in range(parts_count) if q + (1 if i < rem else 0) > 0]


def balance_multiset(M, r, eps):
    """Balance multiset A for mu_n^t = (L(M, r)^t, 1^eps) with M >= 9, 1 <= r <= M//2."""
    assert M >= 9 and 1 <= r <= M // 2 and eps in (1, 2)
    b = r // 2
    s = 1 + (r % 2)
    c = 2 * b + 2
    T = 2 * M - 1 + r
    sing = s + eps
    q_big = M + b - 1

    # Verify strictly ordered, pairwise disjoint output ranges:
    # singletons {1} < twos {2} < middle intervals in [3, M-2] < big pair [q_big, ...]
    intervals = [(1, 1), (2, 2)]
    A_mid = []
    mid_intervals = []
    u = M - 2
    while u >= 4:
        A_mid.extend(pack(2 * u - 1, 4))
        mid_intervals.append((u - 1, u))
        u -= 2
    if u == 3:
        A_mid.append(3)
        mid_intervals.append((3, 3))
    mid_intervals.reverse()
    intervals.extend(mid_intervals)
    big_hi = q_big + 1 if s == 1 else 2 * q_big + 3
    intervals.append((q_big, big_hi))
    for idx in range(len(intervals) - 1):
        assert intervals[idx][1] < intervals[idx + 1][0], f"Overlapping output ranges: {intervals}"

    if s == 1:
        A = pack(T, 4) + A_mid + [c, sing]
    else:
        # T = 2M - 1 + r is even (r odd) and T >= 18 > 12 = 3 * 4 >= 3 * sing
        assert T % 2 == 0 and T > 3 * sing
        A = pack(T + sing, 4) + A_mid + [c]

    n = M * (M + 1) // 2 + 2 * r + eps
    assert sum(A) == n
    return A


def young_prefix_sum(A, k):
    """P_A(k) = sum_{a in A} min(k, a)."""
    return sum(min(k, a) for a in A)


def verify_young_covered(A, col_heights):
    """Return True iff sum_{j=1}^k col_heights[j] <= P_A(k) for all k >= 1."""
    assert sum(col_heights) == sum(A), "Partition size must match multiset total"
    pref = 0
    max_a = max(A)
    for k in range(1, max_a + 1):
        if k <= len(col_heights):
            pref += col_heights[k - 1]
        if pref > young_prefix_sum(A, k):
            return False
    return True


def verify_balance_h4_bound(M, r, eps, A=None, K_bound=None):
    """Assert that multiset A covers every partition of n with H_4 <= K_bound (default 2M - 1)."""
    n = M * (M + 1) // 2 + 2 * r + eps
    K = (2 * M - 1) if K_bound is None else K_bound
    if A is None:
        A = balance_multiset(M, r, eps)
    assert sum(A) == n, f"Multiset sum mismatch: {sum(A)} != {n}"
    assert len(A) >= 2 * M - 4, f"|A|={len(A)} < 2M-4"
    assert max(A) <= M, f"max(A)={max(A)} > M={M}"
    assert n > K, "Target must have at least 4 columns"
    assert young_prefix_sum(A, 1) >= K - 3, f"P_A(1) < K-3 at M={M}, r={r}, eps={eps}"
    assert young_prefix_sum(A, 2) >= K - 2, f"P_A(2) < K-2 at M={M}, r={r}, eps={eps}"
    assert young_prefix_sum(A, 3) >= K - 1, f"P_A(3) < K-1 at M={M}, r={r}, eps={eps}"
    for k in range(4, max(A) + 1):
        assert young_prefix_sum(A, k) >= min(n, (k * K) // 4), (
            f"P_A({k})={young_prefix_sum(A, k)} < min({n}, {(k * K) // 4}) at M={M}, r={r}, eps={eps}"
        )


def verify_r0_case(M, eps):
    """Verify the r = 0 case n = N_M + eps (M >= 9, eps in {1, 2})."""
    assert M >= 9 and eps in (1, 2)
    n = M * (M + 1) // 2 + eps
    K = 2 * M - 1
    S = K + 4 * eps - 1
    x = S // 4
    # If cell (4, 4) is present, n <= 2S - 16 + (x - 4)^2 (for x >= 4).
    # If cell (4, 4) is absent:
    #   - if w_1 <= 3 or h_1 <= 3, then n <= S < N_M;
    #   - otherwise w_1 >= 4 and h_1 >= 4, so rows 1..4 and cols 1..4 overlap in >= 7 cells,
    #     giving n <= 2S - 7.
    bd_present = 0 if x < 4 else (2 * S - 16 + (x - 4) * (x - 4))
    bd_absent = max(S, 2 * S - 7)
    if (M, eps) != (9, 2):
        # For every case other than n = 47, even the raw overlap-1 bound 2S - 1 suffices.
        assert max(2 * S - 1, bd_present) < n
    assert max(bd_absent, bd_present) < n, f"r=0 bound failed at M={M}, eps={eps}"


def check_256_state_dichotomy(M, r, eps):
    """Exact 256-state independent boolean dichotomy (zero monotonicity assumed).

    Returns (passed, failing_masks), where each state (mW, mH) in {0..15}^2 fixes
    for every f in {1, 2, 3, 4} whether W_f >= K + eps*f and whether H_f >= K + eps*f.
    """
    assert M >= 9 and r >= 1 and eps in (1, 2)
    K = 2 * M - 1
    n = M * (M + 1) // 2 + 2 * r + eps
    failing = []
    for mW in range(16):
        for mH in range(16):
            D_H = []
            D_W = []
            for f in range(1, 5):
                if not ((mH >> (f - 1)) & 1):
                    D_H.append((f, K + eps * f - 1))
                else:
                    h1_min = (K + eps * f + f - 1) // f
                    qmax = min(8, (K - 7 - f) // f, h1_min - eps)
                    for q in range(1, qmax + 1):
                        D_W.append((q, 2 * r - 2 + q * (f + 1)))
                if not ((mW >> (f - 1)) & 1):
                    D_W.append((f, K + eps * f - 1))
                else:
                    w1_min = (K + eps * f + f - 1) // f
                    qmax = min(8, (K - 7 - f) // f, w1_min - eps)
                    for q in range(1, qmax + 1):
                        D_H.append((q, 2 * r - 2 + q * (f + 1)))

            # Valid one-step prefix propagation: H_{i+1} <= H_i + floor(H_i / i).
            D_H = D_H + [(i + 1, U + U // i) for (i, U) in D_H]
            D_W = D_W + [(j + 1, V + V // j) for (j, V) in D_W]

            contra = any(i >= 4 and U < K + 1 for i, U in D_H) or any(
                j >= 4 and V < K + 1 for j, V in D_W
            )
            if not contra:
                for i, U in D_H:
                    for j, V in D_W:
                        x = U // i
                        y = V // j
                        if x < j or y < i:
                            bd = U + V - 1
                        else:
                            bd = max(U + V - 1, U + V - i * j + (x - j) * (y - i))
                        if bd < n:
                            contra = True
                            break
                    if contra:
                        break
            if not contra:
                failing.append((mW, mH))
    return (len(failing) == 0), failing


def band_test_passes(w_pref, h_pref, K, r, eps):
    """Exact sufficient Band test on known exact prefixes w_pref (rows) and h_pref (cols)."""
    if not w_pref:
        return False
    w1 = w_pref[0]
    for d in range(1, min(4, len(w_pref)) + 1):
        if sum(w_pref[:d]) >= K + eps * d:
            qmax = min(8, (K - 7 - d) // d, w1 - eps)
            if qmax > 0:
                cap = sum(max(0, (h_pref[i] - d) // 2) for i in range(min(qmax, len(h_pref))))
                if cap >= r:
                    return True
    return False


def complete_from_diagonal_hooks(a, b):
    """Reconstruct complete (rows, cols) from exact Frobenius diagonal-hook prefixes a, b."""
    k = len(a)
    rows = list(a) + [sum(1 for j in range(k) if b[j] >= i) for i in range(k + 1, b[0] + 1)]
    cols = list(b) + [sum(1 for j in range(k) if a[j] >= i) for i in range(k + 1, a[0] + 1)]
    return tuple(rows), tuple(cols)


def enumerate_uncovered_partitions(M, r, eps):
    """Exact diagonal-hook enumeration of all partitions of n = N_M + 2r + eps (up to w_1 >= h_1)
    not covered by Balance (H_4 <= K or W_4 <= K) or Band (in either orientation)."""
    K = 2 * M - 1
    n = M * (M + 1) // 2 + 2 * r + eps
    uncovered = []

    def gen(a, b, left):
        k = len(a)
        if r == 0:
            # For r = 0, Band succeeds whenever W_4 >= K + 4*eps or H_4 >= K + 4*eps.
            thresh = K + 4 * eps
            if k >= 4 and (sum(a[:4]) >= thresh or sum(b[:4]) >= thresh):
                return
            if left == 0:
                rows, cols = complete_from_diagonal_hooks(a, b)
                if sum(rows[:4]) >= thresh or sum(cols[:4]) >= thresh:
                    return
                uncovered.append((rows, cols))
                return
        else:
            if k >= 4 and (sum(a[:4]) <= K or sum(b[:4]) <= K):
                return
            if band_test_passes(a, b, K, r, eps) or band_test_passes(b, a, K, r, eps):
                return
            if left == 0:
                rows, cols = complete_from_diagonal_hooks(a, b)
                if sum(rows[:4]) <= K or sum(cols[:4]) <= K:
                    return
                if band_test_passes(rows, cols, K, r, eps) or band_test_passes(cols, rows, K, r, eps):
                    return
                uncovered.append((rows, cols))
                return

        xmax = left if k == 0 else min(left, a[-1] - k)
        ymax_base = left if k == 0 else min(left, b[-1] - k)
        for x in range(1, xmax + 1):
            ymin = (left + x - 1) // x
            ymax = min(ymax_base, left + 1 - x)
            if k == 0:
                ymax = min(ymax, x)  # WLOG w_1 >= h_1
            for y in range(ymin, ymax + 1):
                gen(a + [x + k], b + [y + k], left + 1 - x - y)

    gen([], [], n)
    return uncovered


def verify_intermediate_capacity():
    """Verify all 11 <= M <= 21 cases (1 <= r <= M // 2, eps in {1, 2}) plus r = 0 for 10 <= M <= 21."""
    r0_count = 0
    for M in range(10, 22):
        for eps in (1, 2):
            verify_r0_case(M, eps)
            r0_count += 1

    triples = 0
    admissible_triples = 0
    for M in range(11, 22):
        for r in range(1, M // 2 + 1):
            for eps in (1, 2):
                ok, bad = check_256_state_dichotomy(M, r, eps)
                assert ok and not bad, f"256-state failed at M={M}, r={r}, eps={eps}: {bad[:3]}"
                triples += 1
                if 2 * r + eps <= M + 1:
                    admissible_triples += 1

    assert r0_count == 24
    assert triples == sum(2 * (M // 2) for M in range(11, 22)) == 170
    assert admissible_triples == sum(M - 1 for M in range(11, 22)) == 165
    print(
        f"intermediate capacity verified: {triples} (M,r,eps) triples for 11<=M<=21 "
        f"({admissible_triples} canonical, {triples * 256} boolean states, 0 failures; "
        f"{r0_count} r=0 cases for 10<=M<=21)"
    )
    return triples, admissible_triples


def verify_asymptotic_M22():
    """Verify all 7 exact algebraic inequalities for M >= 22 (zero monotonicity used)."""
    # Exact polynomial form P_i(M) > 0 for all M >= 22:
    # (1) N_M - (2M + 75) > 0              <=>  M^2 - 3M - 150 > 0
    # (2) 64*N_M - (M + 38)^2 > 0          <=>  31M^2 - 44M - 1444 > 0
    # (3) N_M - (4M + 9) > 0               <=>  M^2 - 7M - 18 > 0
    # (4) 12*N_M - (2M + 4)(2M + 6) > 0    <=>  2M^2 - 14M - 24 > 0
    # (5) 2M - (M + 14) > 0                <=>  M - 14 > 0
    # (6) N_M - (4M + 11) > 0              <=>  M^2 - 7M - 22 > 0
    # (7) 16*N_M - (2M + 6)^2 > 0          <=>  4M^2 - 16M - 36 > 0
    # For a quadratic a*M^2 + b*M + c with a >= 0: if a*M0^2 + b*M0 + c > 0 and
    # 2*a*M0 + b > 0, then it is strictly positive and strictly increasing for all M >= M0.
    polys = [
        (1, -3, -150),
        (31, -44, -1444),
        (1, -7, -18),
        (2, -14, -24),
        (0, 1, -14),
        (1, -7, -22),
        (4, -16, -36),
    ]
    M0 = 22
    for a, b, c in polys:
        assert a >= 0
        assert a * M0 * M0 + b * M0 + c > 0
        assert 2 * a * M0 + b > 0

    # Also verify band admissibility at M >= 22:
    # Case 1 (f=4, q=8): 4*8 + 7 + 4 = 43 <= 2M - 1, and ceil((2M-1)/4) >= 11 >= 8.
    # Case 2b (f=3, q=4): 3*4 + 7 + 3 = 22 <= 2M - 1, and ceil((2M-1)/3) >= 15 >= 4.
    assert 4 * 8 + 7 + 4 <= 2 * M0 - 1
    assert (2 * M0 - 1 + 3) // 4 >= 8
    assert 3 * 4 + 7 + 3 <= 2 * M0 - 1
    assert (2 * M0 - 1 + 2) // 3 >= 4

    # Direct integer verification across M = 22..200.
    for M in range(22, 201):
        N_M = M * (M + 1) // 2
        assert 2 * M + 75 < N_M
        assert (M + 38) ** 2 < 64 * N_M
        assert 4 * M + 9 < N_M
        assert (2 * M + 4) * (2 * M + 6) < 12 * N_M
        assert M + 14 < 2 * M
        assert 4 * M + 11 < N_M
        assert (2 * M + 6) ** 2 < 16 * N_M

    return len(polys)


def verify_balance_range():
    """Verify Balance H_4 <= K = 2M - 1 for all M in 9..60, 1 <= r <= M // 2, eps in {1, 2}."""
    checked = 0
    for M in range(9, 61):
        for r in range(1, M // 2 + 1):
            for eps in (1, 2):
                verify_balance_h4_bound(M, r, eps)
                checked += 1
    return checked


def verify_boundary_closure(degrees=None, A_override=None):
    """Verify exact closure of every boundary degree n in 46..66 (M in {9, 10})."""
    if degrees is None:
        degrees = list(range(46, 67))
    assert set(degrees) == set(range(46, 67)), "Boundary cover must include all 21 degrees 46..66"

    counts_by_n = {}
    total_young_checked = 0
    dichotomy_degrees = 0
    r0_degrees = 0

    for n in sorted(degrees):
        M, r, eps = canonical_params(n)
        assert M in (9, 10)
        if r == 0:
            verify_r0_case(M, eps)
            r0_degrees += 1
            if n == 47:
                unc47 = enumerate_uncovered_partitions(M, r, eps)
                assert len(unc47) == 0, f"Unexpected n=47 survivor: {unc47[:2]}"
                counts_by_n[47] = 0
        else:
            verify_balance_h4_bound(M, r, eps)
            ok, _ = check_256_state_dichotomy(M, r, eps)
            if ok:
                dichotomy_degrees += 1
            else:
                unc = enumerate_uncovered_partitions(M, r, eps)
                counts_by_n[n] = len(unc)
                A = A_override[n] if (A_override and n in A_override) else balance_multiset(M, r, eps)
                for rows, cols in unc:
                    assert verify_young_covered(A, cols) or verify_young_covered(A, rows), (
                        f"Uncovered partition at n={n}: {rows}"
                    )
                    total_young_checked += 1

    assert r0_degrees == 4  # n in {46, 47, 56, 57}
    assert dichotomy_degrees == 11  # n in {48..51, 58..64}
    assert counts_by_n == {47: 0, 52: 2, 53: 17, 54: 11, 55: 53, 65: 1, 66: 0}
    assert total_young_checked == 84
    print(
        "boundary closure verified: n=46..66 (21 degrees; 4 r=0, 11 256-state; "
        "n=47: 0 surviving; n=66: 0 surviving; n in {52,53,54,55,65}: 84/84 covered by exact Young prefix bounds)"
    )
    return counts_by_n


def partition_count(n):
    """Exact integer partition count p(n) via standard dynamic programming."""
    assert n >= 0
    dp = [1] + [0] * n
    for k in range(1, n + 1):
        for s in range(k, n + 1):
            dp[s] += dp[s - k]
    return dp[n]


def check_kronecker_coverage(residues_by_part, mu):
    """Exact checker for an A_n non-self-conjugate Kronecker residue table.

    residues_by_part maps every nu |- n to a pair (r1, r2) of residues mod (P1, P2).
    Asserts mu != mu^t, exact completeness len(residues_by_part) == p(n), and that
    for every nu, at least one of nu, nu^t has a nonzero residue.
    """
    assert mu != conj(mu), f"Self-conjugate witness rejected: {mu}"
    assert residues_by_part, "Empty Kronecker table"
    n = sum(mu)
    exp_pn = partition_count(n)
    assert len(residues_by_part) == exp_pn, (
        f"Incomplete Kronecker table for n={n}: got {len(residues_by_part)} != p({n})={exp_pn}"
    )
    for nu, (r1, r2) in residues_by_part.items():
        assert is_valid_partition(nu, n)
        cnu = conj(nu)
        assert cnu in residues_by_part, f"Missing conjugate partition {cnu}"
        cr1, cr2 = residues_by_part[cnu]
        assert (r1 % P1 != 0) or (cr1 % P1 != 0) or (r2 % P2 != 0) or (cr2 % P2 != 0), (
            f"Uncovered constituent nu={nu} for mu={mu}"
        )


def compile_cpp_verifier(out_path, sanitize=False):
    """Compile an_witness_search.cpp cleanly to out_path."""
    cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++")
    assert cxx is not None, "No C++17 compiler found in PATH"
    cmd = [cxx, "-std=c++17", "-Wall", "-Wextra", "-Werror"]
    if sanitize:
        cmd += ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    else:
        cmd += ["-O3"]
    cmd += [str(CPP_SRC), "-o", str(out_path)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    assert res.returncode == 0, f"C++ compilation failed:\n{res.stderr}"
    return out_path


def _run_one_degree(args):
    bin_path, n, mu = args
    mu_arg = ",".join(str(x) for x in mu)
    res = subprocess.run(
        [str(bin_path), str(n), "--mu", mu_arg],
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"Witness check failed at n={n} mu={mu}: {res.stderr.strip()}"
    line = res.stdout.strip()
    assert line.startswith(f"verified n={n} "), f"Unexpected output at n={n}: {line}"
    kv = dict(tok.split("=", 1) for tok in line.split()[1:])
    assert int(kv["n"]) == n
    assert ast.literal_eval(kv["mu"]) == mu
    exp_pn = partition_count(n)
    assert int(kv["p(n)"]) == exp_pn, f"Partition count mismatch at n={n}: {kv['p(n)']} != {exp_pn}"
    assert int(kv["zeros_p1"]) == 0
    assert int(kv["zeros_both"]) == 0
    return n, exp_pn, mu, int(kv["primes_used"])


def verify_finite_witnesses(n_min=5, n_max=45, overlap_max=55):
    """Compile and verify all finite witnesses n = 5..45 plus overlap n = 46..55."""
    workers = min(12, os.cpu_count() or 4)
    with tempfile.TemporaryDirectory() as tmpdir:
        bin_path = compile_cpp_verifier(Path(tmpdir) / "an_witness_search", sanitize=False)

        jobs = [(bin_path, n, canonical_finite_witness(n)) for n in range(overlap_max, n_min - 1, -1)]
        results = {}
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            for n, pn, mu, primes_used in ex.map(_run_one_degree, jobs):
                results[n] = (pn, mu, primes_used)

    core_parts = sum(results[n][0] for n in range(n_min, n_max + 1))
    overlap_parts = sum(results[n][0] for n in range(n_max + 1, overlap_max + 1))
    assert len(results) == overlap_max - n_min + 1
    assert all(results[n][2] == 1 for n in range(n_min, overlap_max + 1))
    assert core_parts == sum(partition_count(n) for n in range(n_min, n_max + 1))
    assert overlap_parts == sum(partition_count(n) for n in range(n_max + 1, overlap_max + 1))
    if (n_min, n_max, overlap_max) == (5, 45, 55):
        assert core_parts == 540623 and overlap_parts == 2444230

    print(
        f"finite witnesses verified: n={n_min}..{n_max} ({n_max - n_min + 1} degrees, "
        f"{core_parts} partitions) and overlap n={n_max + 1}..{overlap_max} "
        f"({overlap_max - n_max} degrees, {overlap_parts} partitions), all certified mod P1"
    )
    return results


def verify_full_coverage_table():
    """Confirm every integer n in 5..500 is covered by either finite (5..45) or analytic (n>=46)."""
    for n in range(5, 501):
        if n <= 45:
            mu = canonical_finite_witness(n)
            assert is_valid_partition(mu, n) and mu != conj(mu)
        else:
            M, r, eps = canonical_params(n)
            assert M >= 9
            mu = analytic_witness_mu(n)
            assert is_valid_partition(mu, n) and mu != conj(mu)


def main():
    verify_finite_witnesses(5, 45, 55)
    bal_count = verify_balance_range()
    asym_polys = verify_asymptotic_M22()
    triples, admissible_triples = verify_intermediate_capacity()
    counts_by_n = verify_boundary_closure()
    verify_full_coverage_table()
    assert bal_count == 1768 and asym_polys == 7
    assert triples == 170 and admissible_triples == 165
    assert sum(counts_by_n.values()) == 84
    print(
        f"balance and asymptotic checks verified: M=9..60 balance ({bal_count} triples, 0 failures), "
        f"M>=22 ({asym_polys} exact inequalities), full degree partition n=5..500"
    )
    print("all verification checks completed with 0 failures")


if __name__ == "__main__":
    main()
