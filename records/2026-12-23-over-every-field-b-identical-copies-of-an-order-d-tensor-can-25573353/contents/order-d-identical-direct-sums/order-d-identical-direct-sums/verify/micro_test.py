#!/usr/bin/env python3
"""
Primary exact float-free verifier for:
  Order-d identical-copy tensor direct sums, self-contained generalized
  thin star-contraction bounds, and concise symmetric/Waring savings.

Covers:
  - Theorem 3: General order-d backward-telescoping flag-cancellation identity
               over Z, exact cut counts, rank bounds, and balanced partitions.
  - Proposition 5 / Theorem 2: Linear-m (m in {2d-1, 2d}) grid border-rank
               identity: mod-m frequency conditions for d = 3..8, exact
               cyclotomic sums in Z[z]/(Phi_m(z)) for d = 3, 4,
               Lagrange extraction, block-coalescing linear map, and exact
               binomial-maximum inequalities.
  - Theorems 1 & 4: Integral inclusion-exclusion polarization over Z and F_2,
               dyadic/maximization ratio lemma, and exact rational-bracketing
               assertions for all table values (d = 3..8).

Usage:
  python3 micro_test.py          # Full verification (default)
  python3 micro_test.py --base   # Known d=3 baseline control
  python3 micro_test.py --mutate # Negative control: all 4 mutants must be killed
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact integer r-th root and cyclotomic polynomial arithmetic over Z
# ---------------------------------------------------------------------------

def iroot(n: int, r: int) -> int:
    """Exact floor(n^(1/r)) for integers n >= 0, r >= 1."""
    assert n >= 0 and r >= 1
    if n < 2:
        return n
    lo, hi = 1, 1 << ((n.bit_length() + r - 1) // r + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** r <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** r <= n < (lo + 1) ** r
    return lo


def poly_mul(a: list, b: list) -> list:
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    res[i + j] += ca * cb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_divmod_monic(a: list, b: list) -> tuple:
    """Exact polynomial division of a by monic polynomial b over Z."""
    assert b[-1] == 1
    rem = list(a)
    db = len(b) - 1
    if len(rem) < len(b):
        return [0], rem
    q = [0] * (len(rem) - db)
    for k in range(len(rem) - 1, db - 1, -1):
        coeff = rem[k]
        if coeff:
            q[k - db] = coeff
            for j in range(db + 1):
                rem[k - db + j] -= coeff * b[j]
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q, rem


def cyclotomic_poly(m: int) -> list:
    """Exact m-th cyclotomic polynomial Phi_m(z) in Z[z] via Mobius recursion."""
    # Compute Phi_d for all divisors d | m in increasing order
    divs = [k for k in range(1, m + 1) if m % k == 0]
    phis = {}
    for k in divs:
        # z^k - 1
        num = [0] * (k + 1)
        num[0] = -1
        num[k] = 1
        denom = [1]
        for d in divs:
            if d < k and k % d == 0:
                denom = poly_mul(denom, phis[d])
        q, rem = poly_divmod_monic(num, denom)
        assert rem == [0], f"Cyclotomic division remainder nonzero for k={k}"
        phis[k] = q
    return phis[m]


def zeta_pow_mod_phi(exp: int, m: int, phi: list) -> list:
    """Exact residue of z^(exp mod m) modulo Phi_m(z) in Z[z]."""
    e = exp % m
    p = [0] * (e + 1)
    p[e] = 1
    _, rem = poly_divmod_monic(p, phi)
    return rem


def poly_add(a: list, b: list) -> list:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_is_zero(a: list) -> bool:
    return all(c == 0 for c in a)


# ---------------------------------------------------------------------------
# 1. General Order-d Backward-Telescoping Flag-Cancellation Identity (Thm 3)
# ---------------------------------------------------------------------------

def gen_blocks(rem, sizes):
    if len(sizes) == 1:
        yield (tuple(rem),)
        return
    for comb in itertools.combinations(rem, sizes[0]):
        cset = set(comb)
        nxt = [x for x in rem if x not in cset]
        for rest in gen_blocks(nxt, sizes[1:]):
            yield (comb,) + rest


def blocks_to_flag(B):
    r = len(B)
    I = []
    acc = ()
    for t in range(r - 1):
        acc = tuple(sorted(acc + B[t]))
        I.append(acc)
    return tuple(I)


def flag_to_blocks(I, k):
    B = []
    prev = set()
    for s in I:
        B.append(tuple(sorted(set(s) - prev)))
        prev = set(s)
    B.append(tuple(sorted(set(range(k)) - prev)))
    return tuple(B)


def verify_flag_identity(d: int, k: int, ps: list, mutate_sign: bool = False) -> dict:
    """Exact Z-polynomial verification of Theorem 3's (d-1)-cut flag identity."""
    r = d - 1
    assert len(ps) == r and sum(ps) == k and all(p >= 1 for p in ps)
    sign = 1 if mutate_sign else -1

    def E(t, l, I):
        out = defaultdict(int)
        if t == r:
            out[(l, I)] += 1
            return out
        out[(l,) * (r - t) + (l, I)] += 1
        B = flag_to_blocks(I, k)
        for u in B[t]:
            new_It = tuple(sorted([x for x in I[t - 1] if x != l] + [u]))
            new_I = I[:t - 1] + (new_It,) + I[t:]
            sub = E(t + 1, l, new_I)
            for key, val in sub.items():
                out[(u,) + key] += sign * val
        return out

    all_flags = [blocks_to_flag(B) for B in gen_blocks(list(range(k)), ps)]
    expected_N = math.factorial(k)
    for p in ps:
        expected_N //= math.factorial(p)
    assert len(all_flags) == expected_N

    keys_per_t = [set() for _ in range(r)]
    max_terms_per_t = [0] * r
    flags_checked = 0

    for I in all_flags:
        B = flag_to_blocks(I, k)
        rhs = defaultdict(int)
        # Cut t = 1: sum_{i in B_1} a_i^(1) * M_1(i, I)
        for i in B[0]:
            keys_per_t[0].add((i, I))
            m1 = E(1, i, I)
            max_terms_per_t[0] = max(max_terms_per_t[0], len(m1))
            for key, val in m1.items():
                rhs[(i,) + key] += val

        # Cuts t = 2..r: sum_{u in B_t} a_u^(t) * M_t(I[I_{t-1} <- I_{t-1} + u])
        for t in range(2, r + 1):
            prev_I = set(I[t - 3]) if t >= 3 else set()
            for u in B[t - 1]:
                Itm1_p = tuple(sorted(I[t - 2] + (u,)))
                Ip = I[:t - 2] + (Itm1_p,) + I[t - 1:]
                keys_per_t[t - 1].add(Ip)
                mt_terms = 0
                for l in Itm1_p:
                    if l not in prev_I:
                        Itm1_l = tuple(x for x in Itm1_p if x != l)
                        I_l = Ip[:t - 2] + (Itm1_l,) + Ip[t - 1:]
                        sub = E(t, l, I_l)
                        mt_terms += len(sub)
                        for key, val in sub.items():
                            rhs[(l,) * (t - 1) + (u,) + key] += val
                max_terms_per_t[t - 1] = max(max_terms_per_t[t - 1], mt_terms)

        lhs = {(i,) * r + (i, I): 1 for i in range(k)}
        rhs_clean = {key: val for key, val in rhs.items() if val != 0}
        assert rhs_clean == lhs, f"Flag identity mismatch at d={d}, k={k}, ps={ps}, I={I}"
        flags_checked += 1

    # Verify exact closed-form key counts
    N = len(all_flags)
    assert len(keys_per_t[0]) == ps[0] * N
    for t in range(2, r + 1):
        assert len(keys_per_t[t - 1]) * (ps[t - 2] + 1) == ps[t - 1] * N

    # Verify exact proved term-count upper bound u_max <= (d - 1) * k^(d - 2) (Proposition 8)
    u_bound = (d - 1) * (k ** (d - 2))
    assert max(max_terms_per_t) <= u_bound

    return {
        "d": d,
        "k": k,
        "ps": ps,
        "flags_checked": flags_checked,
        "key_counts": [len(s) for s in keys_per_t],
        "max_terms": max_terms_per_t,
    }


def verify_balanced_partition_bounds() -> int:
    """Verify exact cut-ratio bound <= (d+1) k^(1/(d-1)) for k >= max(3, d-1)^(d-1)."""
    checked = 0
    for d in range(3, 8):
        r = d - 1
        k_min = max(3, r) ** r
        test_ks = [k_min, k_min + 1, k_min + 7, (max(3, r) + 1) ** r - 1, (max(3, r) + 1) ** r, 10 ** 6]
        for k in test_ks:
            s = iroot(k, r)
            assert s >= max(3, r)
            ps = [s ** t for t in range(1, r)]
            s_sum = sum(ps)
            assert s_sum < k
            p_last = k - s_sum
            ps.append(p_last)
            assert all(p >= 1 for p in ps) and sum(ps) == k
            # Exact rational sum of ratios: p_1 + sum_{t=2}^r p_t / (p_{t-1} + 1)
            total_ratio = Fraction(ps[0], 1)
            for t in range(1, r):
                total_ratio += Fraction(ps[t], ps[t - 1] + 1)
            # Assert total_ratio^r <= (d + 1)^r * k
            assert total_ratio ** r <= Fraction((d + 1) ** r * k, 1), (
                f"Ratio bound failed at d={d}, k={k}: total_ratio={float(total_ratio)}"
            )
            checked += 1
    return checked


# ---------------------------------------------------------------------------
# 2. Linear-m Order-d Schonhage-Fourier Border Identity (Prop 2.1 / Thm 2)
# ---------------------------------------------------------------------------

def verify_schonhage_fourier(d: int, m: int, explicit_sum: bool = True, mutate_v1_scale: int = 2) -> dict:
    """Exact verification in Z[z]/(Phi_m(z)) of Proposition 5."""
    r = d - 1
    phi = cyclotomic_poly(m)
    v1 = [[mutate_v1_scale] * r for _ in range(r - 1)] + [[-mutate_v1_scale * (r - 1)] * r]
    w = [[0] * r for _ in range(r)]
    for j in range(r):
        w[j][j] = 1
        w[j][(j + 1) % r] = -1
    v2 = [[(v1[j][q] + w[j][q]) % m for q in range(r)] for j in range(r)]
    v1m = [[x % m for x in row] for row in v1]

    # Frequency check on all proper nonempty subsets S subset [r]
    proper_cases = 0
    for mask in range(1, (1 << r) - 1):
        S = [j for j in range(r) if (mask >> j) & 1]
        for choices in itertools.product([0, 1], repeat=len(S)):
            nonzero_coord = False
            for q in S:
                val = sum((v1m[j][q] if c == 0 else v2[j][q]) for j, c in zip(S, choices)) % m
                if val != 0:
                    nonzero_coord = True
                    break
            assert nonzero_coord, f"Proper subset sum vanished at d={d}, m={m}, S={S}, choices={choices}"
            proper_cases += 1

    # Full set S = [r]
    full_zeros = []
    for choices in itertools.product([0, 1], repeat=r):
        vec = [sum((v1m[j][q] if c == 0 else v2[j][q]) for j, c in enumerate(choices)) % m for q in range(r)]
        if all(x == 0 for x in vec):
            full_zeros.append(choices)
    assert full_zeros == [(0,) * r, (1,) * r], f"Unexpected full zeros at d={d}, m={m}: {full_zeros}"

    # Full exact sum over Z_m^|S| in Z[z]/(Phi_m(z)) for smaller (d, m)
    exact_sums_checked = 0
    if explicit_sum:
        # Check every proper nonempty subset S and choice vector
        for mask in range(1, (1 << r) - 1):
            S = [j for j in range(r) if (mask >> j) & 1]
            for choices in itertools.product([0, 1], repeat=len(S)):
                acc = [0]
                for xs in itertools.product(range(m), repeat=len(S)):
                    exp_sum = 0
                    for j, c in zip(S, choices):
                        freq = v1m[j] if c == 0 else v2[j]
                        for idx_q, q in enumerate(S):
                            exp_sum += freq[q] * xs[idx_q]
                    acc = poly_add(acc, zeta_pow_mod_phi(exp_sum, m, phi))
                assert poly_is_zero(acc), f"Nonzero cyclotomic sum at d={d}, m={m}, S={S}, choices={choices}: {acc}"
                exact_sums_checked += 1

        # Full sum over Z_m^r for all 2^r choice vectors
        for choices in itertools.product([0, 1], repeat=r):
            acc = [0]
            for xs in itertools.product(range(m), repeat=r):
                exp_sum = 0
                for j, c in enumerate(choices):
                    freq = v1m[j] if c == 0 else v2[j]
                    for q in range(r):
                        exp_sum += freq[q] * xs[q]
                acc = poly_add(acc, zeta_pow_mod_phi(exp_sum, m, phi))
            if choices in ((0,) * r, (1,) * r):
                assert acc == [m ** r], f"Diagonal sum mismatch: got {acc}, expected {[m**r]}"
            else:
                assert poly_is_zero(acc), f"Off-diagonal sum nonzero: {choices} -> {acc}"
            exact_sums_checked += 1

    return {
        "d": d,
        "m": m,
        "proper_cases": proper_cases,
        "exact_sums_checked": exact_sums_checked,
    }


# ---------------------------------------------------------------------------
# 3. Exact Binomial-Maximum, Tiling, Lagrange, and Block-Coalescing (Thm 2)
# ---------------------------------------------------------------------------

def verify_binomial_and_tiling(mutate_drop_floor_factor: bool = False) -> int:
    """Verify exact inequality M^N / (2^(d-1)(N+1)) <= L_N^(d-1) <= M^N and tiling."""
    checked = 0
    for d in range(3, 8):
        r = d - 1
        for m in (2 * d - 1, 2 * d):
            M = m ** r + 1
            for b in range(1, 6):
                N = M * b - 1
                assert (N + 1) // M == b
                # Exact algebraic proof that a_b = C(N, b) * m^(r*(N-b)) is the unique/global maximum
                # of {a_j}_{j=0}^N in (m^r + 1)^N = sum_j a_j:
                #   a_b / a_{b-1} = (N - b + 1) / (b * m^r) >= 1
                #   a_{b+1} / a_b = (N - b) / ((b + 1) * m^r) <= 1
                assert (N - b + 1) >= b * (m ** r)
                assert (N - b) <= (b + 1) * (m ** r)
                # Hence a_b >= M^N / (N + 1) identically!
                # Check exact floor loss: Q = floor(C(N, b)^(1/r)) satisfies Q^r * 2^r >= C(N, b)
                comb_Nb = math.comb(N, b)
                Q = iroot(comb_Nb, r)
                assert Q ** r <= comb_Nb < (Q + 1) ** r
                factor = 1 if mutate_drop_floor_factor else (2 ** r)
                assert (Q ** r) * factor >= comb_Nb, (
                    f"Floor factor failed at d={d}, m={m}, b={b}: Q^r={Q**r}, C(N,b)={comb_Nb}"
                )
                # Direct full-integer expansion of M^N whenever N <= 1200 (exact end-to-end check)
                if N <= 1200:
                    a_b = comb_Nb * (m ** (r * (N - b)))
                    MN = M ** N
                    L_N = Q * (m ** (N - b))
                    L_N_pow = L_N ** r
                    assert a_b * (N + 1) >= MN
                    assert L_N_pow <= a_b <= MN
                    assert L_N_pow * factor * (N + 1) >= MN
                checked += 1
    return checked


def verify_lagrange_extraction() -> int:
    """Exact Q-verification of Lagrange extraction of coefficient [eps^k] from degree-E polynomial (E = 2k)."""
    checked = 0
    for k in (2, 3, 4, 6, 8):
        E = 2 * k
        pts = [Fraction(a) for a in range(E + 1)]
        # Compute c_{a, k} = [eps^k] prod_{b != a} (eps - pts[b]) / (pts[a] - pts[b])
        weights = []
        for a in range(E + 1):
            poly = [Fraction(1)]
            denom = Fraction(1)
            for b in range(E + 1):
                if b != a:
                    # multiply poly by (eps - pts[b])
                    nxt = [Fraction(0)] * (len(poly) + 1)
                    for i, c in enumerate(poly):
                        nxt[i] -= c * pts[b]
                        nxt[i + 1] += c
                    poly = nxt
                    denom *= (pts[a] - pts[b])
            weights.append(poly[k] / denom)
        # Check sum_a weights[a] * pts[a]^j == delta_{j, k} for all 0 <= j <= E
        for j in range(E + 1):
            val = sum(weights[a] * (pts[a] ** j) for a in range(E + 1))
            expected = Fraction(1) if j == k else Fraction(0)
            assert val == expected
            checked += 1
    return checked


def verify_block_coalescing() -> int:
    """Exact symbolic check of linear restriction S_{d-1}(L0; u0)^{oplus M1..Mr} -> S_{d-1}(M1 L0, ..., Mr L0; u0)."""
    checked = 0
    for d, L0, u0, Ms in [(3, 2, 2, (2, 3)), (4, 2, 2, (2, 2, 2))]:
        r = d - 1
        # Build direct sum of prod(Ms) copies of S_{r}(L0; u0)
        # Each term in copy R=(r1..rr) for x=(x1..xr) and s in [u0]:
        #   mode j (j=0..r-1): (R, x_j, s)  --linear map-->  ((R_j, x_j), s)
        #   mode r (output):   (R, x)       --linear map-->  ((R_0, x_0), ..., (R_{r-1}, x_{r-1}))
        mapped = defaultdict(int)
        for R in itertools.product(*(range(M_j) for M_j in Ms)):
            for x in itertools.product(range(L0), repeat=r):
                for s in range(u0):
                    modes = tuple(((R[j], x[j]), s) for j in range(r))
                    out_mode = tuple((R[j], x[j]) for j in range(r))
                    mapped[modes + (out_mode,)] += 1
        # Target S_r(M1 L0, ..., Mr L0; u0)
        target = defaultdict(int)
        for X in itertools.product(*(itertools.product(range(M_j), range(L0)) for M_j in Ms)):
            for s in range(u0):
                modes = tuple((X[j], s) for j in range(r))
                target[modes + (X,)] += 1
        assert dict(mapped) == dict(target)
        checked += len(target)
    return checked


# ---------------------------------------------------------------------------
# 4. Integral Inclusion-Exclusion Polarization & Table Values (Thms 1 & 4)
# ---------------------------------------------------------------------------

def verify_polarization(d: int, mutate_drop_term: bool = False) -> int:
    """Verify sum_{empty != I subset [d]} (-1)^(d-|I|) (sum_{i in I} u_i)^{otimes d} = sum_{sigma in S_d} u_{sigma(1)}...u_{sigma(d)}."""
    coeffs = defaultdict(int)
    subsets = []
    for size in range(1, d + 1):
        for I in itertools.combinations(range(d), size):
            subsets.append(I)
    if mutate_drop_term:
        subsets = subsets[:-1]  # Drop the full set [d]

    for I in subsets:
        sign = 1 if (d - len(I)) % 2 == 0 else -1
        for word in itertools.product(I, repeat=d):
            coeffs[word] += sign

    checked = 0
    for word in itertools.product(range(d), repeat=d):
        is_perm = (len(set(word)) == d)
        expected = 1 if is_perm else 0
        assert coeffs[word] == expected, f"Polarization failed at d={d}, word={word}: got {coeffs[word]}, exp {expected}"
        checked += 1
    assert len(subsets) == (2 ** d - 1) or mutate_drop_term
    return checked


def verify_exact_table_values() -> list:
    """Exact integer-power bracketing of every numerical entry in Table 2 of the paper."""
    # Columns: d, m_min=2d-1, M=m^(d-1)+1, two_copy_ratio = 2^(-(d-2)/(d-1)),
    # three_copy_ratio = 3^(-(d-2)/(d-1)), saving_frac = 1 - two_copy_ratio, alpha_d_min
    expected_table = [
        # (d, m, M, two_lo, two_hi, three_lo, three_hi, save_lo, save_hi, alpha_lo, alpha_hi)
        (3, 5, 26, Fraction(707106, 10**6), Fraction(707107, 10**6),
         Fraction(577350, 10**6), Fraction(577351, 10**6),
         Fraction(292893, 10**6), Fraction(292894, 10**6),
         Fraction(1636, 10**5), Fraction(1637, 10**5)),
        (4, 7, 344, Fraction(629960, 10**6), Fraction(629961, 10**6),
         Fraction(480749, 10**6), Fraction(480750, 10**6),
         Fraction(370039, 10**6), Fraction(370040, 10**6),
         Fraction(1034, 10**6), Fraction(1036, 10**6)),
        (5, 9, 6562, Fraction(594603, 10**6), Fraction(594604, 10**6),
         Fraction(438691, 10**6), Fraction(438692, 10**6),
         Fraction(405396, 10**6), Fraction(405397, 10**6),
         Fraction(4806, 10**8), Fraction(4809, 10**8)),
        (6, 11, 161052, Fraction(574349, 10**6), Fraction(574350, 10**6),
         Fraction(415243, 10**6), Fraction(415244, 10**6),
         Fraction(425650, 10**6), Fraction(425651, 10**6),
         Fraction(1794, 10**9), Fraction(1796, 10**9)),
        (7, 13, 4826810, Fraction(561231, 10**6), Fraction(561232, 10**6),
         Fraction(400312, 10**6), Fraction(400313, 10**6),
         Fraction(438768, 10**6), Fraction(438769, 10**6),
         Fraction(5597, 10**11), Fraction(5600, 10**11)),
        (8, 15, 170859376, Fraction(552044, 10**6), Fraction(552045, 10**6),
         Fraction(389976, 10**6), Fraction(389977, 10**6),
         Fraction(447955, 10**6), Fraction(447956, 10**6),
         Fraction(1497, 10**12), Fraction(1499, 10**12)),
    ]

    verified_rows = []
    for row in expected_table:
        d, m, M, two_lo, two_hi, three_lo, three_hi, save_lo, save_hi, a_lo, a_hi = row
        r = d - 1
        assert m == 2 * d - 1
        assert M == m ** r + 1
        # Exact integer-power check for 2^(-(d-2)/(d-1)):
        # two_lo^r < 2^(-(d-2)) < two_hi^r  <=>  (two_lo^r) * 2^(d-2) < 1 < (two_hi^r) * 2^(d-2)
        assert (two_lo ** r) * (2 ** (d - 2)) < 1 < (two_hi ** r) * (2 ** (d - 2))
        assert (three_lo ** r) * (3 ** (d - 2)) < 1 < (three_hi ** r) * (3 ** (d - 2))
        assert save_lo == 1 - two_hi and save_hi == 1 - two_lo
        # Exact integer-power check for alpha_d = r / (M * log_2(M)):
        # Compute exact bit_length of M^10000: 2^k <= M^10000 < 2^(k+1) => k/10000 <= log_2(M) < (k+1)/10000
        scale = 10000
        k_log = (M ** scale).bit_length() - 1
        assert (1 << k_log) <= (M ** scale) < (1 << (k_log + 1))
        log2_lo = Fraction(k_log, scale)
        log2_hi = Fraction(k_log + 1, scale)
        alpha_lo_exact = Fraction(r, M) / log2_hi
        alpha_hi_exact = Fraction(r, M) / log2_lo
        assert a_lo < alpha_lo_exact and alpha_hi_exact < a_hi, (
            f"alpha bracket failed at d={d}: [{float(a_lo)}, {float(a_hi)}] vs "
            f"[{float(alpha_lo_exact)}, {float(alpha_hi_exact)}]"
        )
        verified_rows.append((d, m, M))
    # Table 2 caption: alpha_3(6) = 2 / (37 log_2 37) lies in (1.0376e-2, 1.0377e-2)
    k6 = (37 ** 10000).bit_length() - 1
    assert Fraction(10376, 10**6) < Fraction(2, 37) / Fraction(k6 + 1, 10000)
    assert Fraction(2, 37) / Fraction(k6, 10000) < Fraction(10377, 10**6)
    return verified_rows


def run_base() -> None:
    """Known d=3 baseline control."""
    r1 = verify_flag_identity(3, 4, [1, 3])
    r2 = verify_flag_identity(3, 5, [2, 3])
    s1 = verify_schonhage_fourier(3, 5, explicit_sum=True)
    p1 = verify_polarization(3)
    # Check d=3 two-copy ratio bracket 1/sqrt(2) in (0.707106, 0.707107)
    assert Fraction(707106, 10**6) ** 2 < Fraction(1, 2) < Fraction(707107, 10**6) ** 2
    print(
        f"BASE PASS (d=3): flags_checked={r1['flags_checked'] + r2['flags_checked']}, "
        f"cyclotomic_sums={s1['exact_sums_checked']}, pol_words={p1}"
    )


def run_full() -> None:
    """Full exact verification of Theorems 1-4."""
    flag_cases = [
        (3, 2, [1, 1]),
        (3, 4, [1, 3]),
        (3, 5, [2, 3]),
        (3, 6, [2, 4]),
        (4, 3, [1, 1, 1]),
        (4, 5, [1, 1, 3]),
        (4, 6, [1, 2, 3]),
        (4, 7, [2, 2, 3]),
        (5, 4, [1, 1, 1, 1]),
        (5, 6, [1, 1, 2, 2]),
        (5, 7, [1, 2, 2, 2]),
        (6, 7, [1, 1, 1, 2, 2]),
    ]
    total_flags = 0
    for d, k, ps in flag_cases:
        res = verify_flag_identity(d, k, ps)
        total_flags += res["flags_checked"]

    part_checked = verify_balanced_partition_bounds()

    # Proposition 5: mod-m frequency conditions for every (d, m) below; exact cyclotomic
    # sums by enumeration only for d = 3, 4 here (stress.py recomputes the exact sums for
    # d = 5..8 by a different method, counting exponents by convolution).
    sf_cases = [
        (3, 5, True),
        (3, 6, True),
        (4, 7, True),
        (4, 8, True),
        (5, 9, False),
        (5, 10, False),
        (6, 11, False),
        (6, 12, False),
        (7, 13, False),
        (7, 14, False),
        (8, 15, False),
        (8, 16, False),
    ]
    total_proper = 0
    total_cyclosums = 0
    for d, m, expl in sf_cases:
        res = verify_schonhage_fourier(d, m, explicit_sum=expl)
        total_proper += res["proper_cases"]
        total_cyclosums += res["exact_sums_checked"]

    binom_checked = verify_binomial_and_tiling()
    lagrange_checked = verify_lagrange_extraction()
    coalesce_checked = verify_block_coalescing()

    pol_words = 0
    for d in (3, 4, 5, 6):
        pol_words += verify_polarization(d)

    table_rows = verify_exact_table_values()

    print(
        f"FULL PASS: flag_cases={len(flag_cases)} (flags={total_flags}), "
        f"balanced_partitions={part_checked}, "
        f"sf_cases={len(sf_cases)} (proper_checks={total_proper}, exact_cyclotomic_sums={total_cyclosums}), "
        f"binom_tiling={binom_checked}, lagrange={lagrange_checked}, "
        f"coalescing_terms={coalesce_checked}, pol_words={pol_words}, "
        f"table_rows={len(table_rows)}"
    )


def run_mutants() -> None:
    """Negative control: test ALL 4 mutants independently; every single one MUST fail."""
    mutants = [
        ("M1_wrong_sign_flag_recursion", lambda: verify_flag_identity(4, 6, [1, 2, 3], mutate_sign=True)),
        ("M2_zero_v1_fourier", lambda: verify_schonhage_fourier(4, 7, explicit_sum=False, mutate_v1_scale=0)),
        ("M3_drop_floor_factor_binom", lambda: verify_binomial_and_tiling(mutate_drop_floor_factor=True)),
        ("M4_drop_polarization_term", lambda: verify_polarization(4, mutate_drop_term=True)),
    ]
    killed = 0
    survived = []
    for name, fn in mutants:
        try:
            fn()
            survived.append(name)
        except AssertionError:
            killed += 1
            print(f"MUTANT KILLED: {name}")
    print(f"MUTANT SUMMARY: killed={killed}/{len(mutants)}")
    if survived:
        print(f"ERROR: SURVIVING MUTANTS: {survived}")
        sys.exit(0)  # a surviving mutant makes this negative control fail (exit 0)
    sys.exit(1)      # all mutants killed: the negative control succeeds with exit 1


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run d=3 baseline control")
    ap.add_argument("--mutate", action="store_true", help="Run all 4 independent mutant checks")
    args = ap.parse_args()
    if args.base:
        run_base()
    elif args.mutate:
        run_mutants()
    else:
        run_full()


if __name__ == "__main__":
    main()
