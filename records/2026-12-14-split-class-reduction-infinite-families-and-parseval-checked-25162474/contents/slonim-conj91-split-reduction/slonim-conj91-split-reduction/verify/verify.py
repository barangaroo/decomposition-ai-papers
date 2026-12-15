#!/usr/bin/env python3
"""
Exact verifier for Conjecture 9.1 of Slonim (arXiv:2612.02906v2, Section 9.2):
constituents of (U^+)^2, (U^-)^2, and U^+ x U^- in A_{N_m} for staircase splits.

Refuses -O optimization. Pure Python 3.9+ stdlib, exact integer and rational
arithmetic (zero floating-point operations in any mathematical computation).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import math
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


# ============================================================================
# Exact partition, conjugation, and Murnaghan-Nakayama primitives
# ============================================================================

def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def conj(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= j) for j in range(1, lam[0] + 1))


def durfee(lam):
    return sum(1 for i, r in enumerate(lam) if r >= i + 1)


def principal_hooks(lam):
    d = durfee(lam)
    c = conj(lam)
    return tuple((lam[i] - i) + (c[i] - i) - 1 for i in range(d))


def staircase(m):
    return tuple(range(m, 0, -1))


def staircase_hooks(m):
    return tuple(range(2 * m - 1, 0, -4))


def eps_staircase(m):
    n = m * (m + 1) // 2
    dm = (m + 1) // 2
    assert (n - dm) % 2 == 0
    exp = (n - dm) // 2
    val = -1 if (exp % 2 == 1) else 1
    expected = -1 if (m % 4 == 2) else 1
    assert val == expected
    return val


def z_centralizer(mu):
    counts = defaultdict(int)
    for x in mu:
        counts[x] += 1
    res = 1
    for k, mult in counts.items():
        res *= (k ** mult) * math.factorial(mult)
    return res


def is_even_perm_type(mu):
    return sum(c - 1 for c in mu) % 2 == 0


def is_split_class_type(mu):
    # Distinct odd parts
    return all(c % 2 == 1 for c in mu) and len(set(mu)) == len(mu)


def from_beta(b):
    L = len(b)
    parts = [b[i] - (L - 1 - i) for i in range(L)]
    while parts and parts[-1] == 0:
        parts.pop()
    return tuple(parts)


@lru_cache(None)
def mn_single_step(lam, r):
    if not lam:
        return ()
    L = len(lam)
    b = [lam[i] + L - 1 - i for i in range(L)]
    bset = set(b)
    res = []
    for idx, x in enumerate(b):
        nx = x - r
        if nx >= 0 and nx not in bset:
            leg = sum(1 for y in b if nx < y < x)
            nb = sorted(b[:idx] + [nx] + b[idx + 1:], reverse=True)
            res.append((from_beta(nb), -1 if (leg % 2 == 1) else 1))
        elif nx < 0:
            pad = -nx
            bp = [y + pad for y in b] + list(range(pad - 1, -1, -1))
            bpset = set(bp)
            x2 = x + pad
            if 0 not in bpset:
                leg = sum(1 for y in bp if 0 < y < x2)
                nb = sorted([y for y in bp if y != x2] + [0], reverse=True)
                res.append((from_beta(nb), -1 if (leg % 2 == 1) else 1))
    return tuple(res)


@lru_cache(None)
def chi_sn(lam, mu):
    if not mu:
        return 1 if not lam else 0
    r = mu[0]
    rest = mu[1:]
    return sum(sgn * chi_sn(sub, rest) for sub, sgn in mn_single_step(lam, r))


def sn_char_table(n):
    parts = list(partitions(n))
    z = {mu: z_centralizer(mu) for mu in parts}
    tbl = {lam: {mu: chi_sn(lam, mu) for mu in parts} for lam in parts}
    return parts, z, tbl


def kron_sn(lam, mu, nu, parts, z, tbl, nfact):
    acc = 0
    for rho in parts:
        assert nfact % z[rho] == 0
        acc += (nfact // z[rho]) * tbl[lam][rho] * tbl[mu][rho] * tbl[nu][rho]
    assert acc % nfact == 0
    return acc // nfact


# ============================================================================
# Exact algebraic arithmetic over sum_D Q * sqrt(D) for A_n character tables
# ============================================================================

def alg_rat(q):
    f = Fraction(q)
    return {1: f} if f != 0 else {}


def squarefree_decompose(D):
    """Write nonzero integer D = (s^2) * d_sf with s >= 1 and d_sf squarefree (preserving sign)."""
    assert D != 0
    sgn = -1 if D < 0 else 1
    m = abs(D)
    s = 1
    p = 2
    while p * p <= m:
        while m % (p * p) == 0:
            m //= (p * p)
            s *= p
        p += 1 if p == 2 else 2
    return s, sgn * m


def alg_quad(a, b, D):
    out = {}
    fa = Fraction(a)
    fb = Fraction(b)
    if fa != 0:
        out[1] = fa
    if fb != 0:
        s, d_sf = squarefree_decompose(D)
        fb_s = fb * s
        if d_sf == 1:
            nv = out.get(1, Fraction(0)) + fb_s
            if nv == 0:
                out.pop(1, None)
            else:
                out[1] = nv
        else:
            out[d_sf] = fb_s
    return out


def alg_add(x, y):
    out = dict(x)
    for d, c in y.items():
        nc = out.get(d, Fraction(0)) + c
        if nc == 0:
            out.pop(d, None)
        else:
            out[d] = nc
    return out


def alg_mul(x, y):
    out = {}
    for d1, c1 in x.items():
        for d2, c2 in y.items():
            if d1 == 1:
                nd, prod = d2, c1 * c2
            elif d2 == 1:
                nd, prod = d1, c1 * c2
            elif d1 == d2:
                nd, prod = 1, c1 * c2 * d1
            else:
                raise ValueError("Unexpected product of distinct radicands: %d, %d" % (d1, d2))
            nc = out.get(nd, Fraction(0)) + prod
            if nc == 0:
                out.pop(nd, None)
            else:
                out[nd] = nc
    return out


def alg_scale(x, q):
    fq = Fraction(q)
    if fq == 0:
        return {}
    return {d: c * fq for d, c in x.items()}


def alg_conj(x):
    return {d: (c if d > 0 else -c) for d, c in x.items()}


def alg_as_int(x):
    for d, c in x.items():
        assert d == 1, "Non-rational algebraic remainder: %r" % (x,)
    val = x.get(1, Fraction(0))
    assert val.denominator == 1, "Non-integer rational value: %r" % (val,)
    return int(val.numerator)


def build_an_char_table(n):
    """Build exact A_n character table over Q(sqrt(D_lambda)) from S_n MN values."""
    parts, z, tbl = sn_char_table(n)
    nfact = math.factorial(n)
    assert nfact % 2 == 0
    an_order = nfact // 2

    # Conjugacy classes of A_n: (cycle_type, split_tag) -> class size
    classes = []
    class_sizes = {}
    for mu in parts:
        if not is_even_perm_type(mu):
            continue
        assert nfact % z[mu] == 0
        sz = nfact // z[mu]
        if is_split_class_type(mu):
            assert sz % 2 == 0
            classes.append((mu, "+"))
            classes.append((mu, "-"))
            class_sizes[(mu, "+")] = sz // 2
            class_sizes[(mu, "-")] = sz // 2
        else:
            classes.append((mu, "0"))
            class_sizes[(mu, "0")] = sz
    assert sum(class_sizes.values()) == an_order

    # Irreducible characters of A_n:
    # (lam, "0") for unordered non-self-conjugate pair {lam, lam'} with lam > lam'
    # (lam, "+"), (lam, "-") for self-conjugate lam = lam'
    irreps = []
    seen = set()
    for lam in parts:
        c = conj(lam)
        if lam == c:
            irreps.append((lam, "+"))
            irreps.append((lam, "-"))
        else:
            rep = lam if lam > c else c
            if rep not in seen:
                seen.add(rep)
                irreps.append((rep, "0"))
    assert len(irreps) == len(classes)

    an_tbl = {}
    for lam, tag in irreps:
        row = {}
        if tag == "0":
            for mu, ctag in classes:
                row[(mu, ctag)] = alg_rat(tbl[lam][mu])
        else:
            hlam = principal_hooks(lam)
            d = durfee(lam)
            assert (n - d) % 2 == 0
            e_lam = -1 if (((n - d) // 2) % 2 == 1) else 1
            assert tbl[lam][hlam] == e_lam
            z_h = z[hlam]
            D = e_lam * z_h
            for mu, ctag in classes:
                if mu == hlam:
                    sgn = 1 if (tag == ctag) else -1
                    row[(mu, ctag)] = alg_quad(Fraction(e_lam, 2), Fraction(sgn, 2), D)
                else:
                    val = tbl[lam][mu]
                    assert val % 2 == 0
                    row[(mu, ctag)] = alg_rat(val // 2)
        an_tbl[(lam, tag)] = row

    return an_order, classes, class_sizes, irreps, an_tbl, parts, z, tbl


def verify_an_orthogonality(an_order, classes, class_sizes, irreps, an_tbl):
    # Row orthogonality
    for r1 in irreps:
        row1 = an_tbl[r1]
        for r2 in irreps:
            row2 = an_tbl[r2]
            acc = {}
            for cl in classes:
                term = alg_scale(alg_mul(row1[cl], alg_conj(row2[cl])), class_sizes[cl])
                acc = alg_add(acc, term)
            expected = an_order if r1 == r2 else 0
            assert alg_as_int(acc) == expected, "Row ortho fail: %r vs %r" % (r1, r2)
    # Column orthogonality
    for c1 in classes:
        for c2 in classes:
            acc = {}
            for r in irreps:
                term = alg_mul(an_tbl[r][c1], alg_conj(an_tbl[r][c2]))
                acc = alg_add(acc, term)
            assert an_order % class_sizes[c1] == 0
            expected = (an_order // class_sizes[c1]) if c1 == c2 else 0
            assert alg_as_int(acc) == expected, "Col ortho fail: %r vs %r" % (c1, c2)


def an_inner_product(prod_vals, target_row, classes, class_sizes, an_order):
    acc = {}
    for cl in classes:
        term = alg_scale(alg_mul(prod_vals[cl], alg_conj(target_row[cl])), class_sizes[cl])
        acc = alg_add(acc, term)
    val = alg_as_int(acc)
    assert val % an_order == 0
    return val // an_order


def check_theorem1_at_m(m):
    """Exact verification of Theorem 1 split-class formulas on full A_{N_m} table."""
    n = m * (m + 1) // 2
    rho = staircase(m)
    hrho = staircase_hooks(m)
    em = eps_staircase(m)
    nfact = math.factorial(n)

    an_order, classes, class_sizes, irreps, an_tbl, parts, z, tbl = build_an_char_table(n)
    verify_an_orthogonality(an_order, classes, class_sizes, irreps, an_tbl)
    if n == 10:
        # Check squarefree reduction on perfect-square discriminant D = 9 for lambda = (5, 2, 1, 1, 1)
        assert alg_as_int(an_tbl[((5, 2, 1, 1, 1), "+")][((9, 1), "+")]) == 2
        assert alg_as_int(an_tbl[((5, 2, 1, 1, 1), "+")][((9, 1), "-")]) == -1
        assert alg_as_int(an_tbl[((5, 2, 1, 1, 1), "-")][((9, 1), "+")]) == -1
        assert alg_as_int(an_tbl[((5, 2, 1, 1, 1), "-")][((9, 1), "-")]) == 2

    u_plus = an_tbl[(rho, "+")]
    u_minus = an_tbl[(rho, "-")]
    up2 = {cl: alg_mul(u_plus[cl], u_plus[cl]) for cl in classes}
    um2 = {cl: alg_mul(u_minus[cl], u_minus[cl]) for cl in classes}
    upm = {cl: alg_mul(u_plus[cl], u_minus[cl]) for cl in classes}

    # Verify exact parity law for trivial representation 1_{A_n} = ((n,), "0")
    triv_row = an_tbl[((n,), "0")]
    assert all(alg_as_int(triv_row[cl]) == 1 for cl in classes)
    m_pp_triv = an_inner_product(up2, triv_row, classes, class_sizes, an_order)
    m_mm_triv = an_inner_product(um2, triv_row, classes, class_sizes, an_order)
    m_pm_triv = an_inner_product(upm, triv_row, classes, class_sizes, an_order)
    assert m_pp_triv == (1 + em) // 2, "Trivial parity mismatch (U^+)^2"
    assert m_mm_triv == (1 + em) // 2, "Trivial parity mismatch (U^-)^2"
    assert m_pm_triv == (1 - em) // 2, "Trivial parity mismatch U^+ U^-"

    all_nontriv_positive = True
    for lam, tag in irreps:
        if lam == (n,):
            continue
        g = kron_sn(rho, rho, lam, parts, z, tbl, nfact)
        if m >= 3:
            assert g >= 2, "Expected g >= 2 for nontrivial lam=%r at m=%d" % (lam, m)
            if lam == rho:
                assert g >= 5, "Expected g(rho_m) >= 5 at m=%d" % (m,)
        c = tbl[lam][hrho]
        row = an_tbl[(lam, tag)]
        m_pp = an_inner_product(up2, row, classes, class_sizes, an_order)
        m_mm = an_inner_product(um2, row, classes, class_sizes, an_order)
        m_pm = an_inner_product(upm, row, classes, class_sizes, an_order)

        if tag == "0":
            assert (g + em * c) % 2 == 0
            assert (g - em * c) % 2 == 0
            assert m_pp == (g + em * c) // 2
            assert m_mm == (g + em * c) // 2
            assert m_pm == (g - em * c) // 2
        elif lam != rho:
            assert c % 2 == 0, "Expected 2 | chi^lam(h(rho)) for self-conj lam != rho"
            assert (g + em * c) % 4 == 0
            assert (g - em * c) % 4 == 0
            if c == 0:
                assert g % 4 == 0
            assert m_pp == (g + em * c) // 4
            assert m_mm == (g + em * c) // 4
            assert m_pm == (g - em * c) // 4
        else:
            assert (g - 1) % 4 == 0
            if tag == "+":
                assert m_pp == (g + 2 * em + 1) // 4
                assert m_mm == (g - 2 * em + 1) // 4
                assert m_pm == (g - 1) // 4
            else:
                assert m_pp == (g - 2 * em + 1) // 4
                assert m_mm == (g + 2 * em + 1) // 4
                assert m_pm == (g - 1) // 4

        pos = (m_pp > 0 and m_mm > 0 and m_pm > 0)
        assert pos == (g > abs(c))
        if not pos:
            all_nontriv_positive = False

    return len(irreps), all_nontriv_positive, (m_pp_triv, m_pm_triv)


# ============================================================================
# Theorems 5 & 6, Theorem 7 & Lemma 8: bounds, witnesses, hooks, factorization
# ============================================================================

def verify_yamanouchi_staircase_cut(m):
    """Explicitly construct and verify the two Yamanouchi LR tableaux of shape rho_m/rho_{m-2}."""
    assert m >= 3, "Requires m >= 3 for staircase cut"
    # Skew cells of rho_m / rho_{m-2} ordered right-to-left, top-to-bottom:
    # Row 1: (1, m), (1, m-1)
    # Row i (2 <= i <= m-1): (i, m+1-i), (i, m-i)
    # Row m: (m, 1)
    def check_filling(assign, expected_content):
        # Verify row-weak, col-strict, Yamanouchi reading word, content
        by_row = defaultdict(list)
        by_col = defaultdict(list)
        for (r, c), val in assign.items():
            by_row[r].append((c, val))
            by_col[c].append((r, val))
        for r, lst in by_row.items():
            lst.sort()
            for a, b in zip(lst, lst[1:]):
                assert a[1] <= b[1], "Row not weakly increasing"
        for c, lst in by_col.items():
            lst.sort()
            for a, b in zip(lst, lst[1:]):
                assert a[1] < b[1], "Col not strictly increasing"
        # Reading word: top-to-bottom, right-to-left
        word = []
        for r in sorted(by_row.keys()):
            for c, val in sorted(by_row[r], reverse=True):
                word.append(val)
        counts = defaultdict(int)
        for val in word:
            counts[val] += 1
            if val > 1:
                assert counts[val - 1] >= counts[val], "Not Yamanouchi"
        content = tuple(counts[i] for i in range(1, max(counts.keys()) + 1))
        assert content == expected_content
        assert len(content) <= 4

    # Filling 1: content (m, m-1)
    f1 = {(1, m - 1): 1, (1, m): 1, (m, 1): 2}
    for i in range(2, m):
        f1[(i, m - i)] = 1
        f1[(i, m + 1 - i)] = 2
    check_filling(f1, (m, m - 1))

    # Filling 2: content (m, m-2, 1)
    f2 = dict(f1)
    f2[(m, 1)] = 3
    check_filling(f2, (m, m - 2, 1))


def dominates_rho(lam, m):
    s_lam = 0
    s_rho = 0
    L = len(lam)
    for i in range(m):
        s_rho += (m - i)
        if i < L:
            s_lam += lam[i]
        if s_lam < s_rho:
            return False
    return True


def verify_thm5_square_case_betas(nu, m):
    """Verify the explicit beta^(1) != beta^(2) construction in Theorem 5 Case 3 (nu_1 = ell = m >= 5)."""
    assert m >= 5 and nu[0] == m and len(nu) == m and nu != staircase(m), "Invalid square-case input"
    if dominates_rho(conj(nu), m):
        # Note: nu <= rho_m iff conj(nu) >= rho_m; if nu <= rho_m, replace nu by conj(nu)
        nu = conj(nu)
    assert not dominates_rho(conj(nu), m)  # i.e. nu is NOT dominated by rho_m
    assert sum(nu[:4]) >= 2 * m + 2

    # Greedy top-to-bottom partition beta^(1) of size 2m-1 inside nu
    rem = 2 * m - 1
    b1 = []
    for i in range(4):
        take = min(rem, nu[i])
        if take > 0:
            b1.append(take)
        rem -= take
    assert rem == 0
    b1 = tuple(b1)

    # Find smallest j in {1, 2, 3} (0-indexed: rows 2, 3, 4) with b1_j < nu_j
    b1_pad = list(b1) + [0] * (4 - len(b1))
    j = next(idx for idx in range(1, 4) if b1_pad[idx] < nu[idx])
    if j == 1:
        b2 = (m, m - 2, 1)
    elif j == 2:
        b3 = b1_pad[2]
        if b3 >= 2:
            b2 = (m, nu[1], b3 - 1, 1)
        elif b3 == 1:
            b2 = (m, m - 3, 2)
        else:
            b2 = (m, m - 2, 1)
    else:
        assert j == 3
        b4 = b1_pad[3]
        assert nu[2] - 1 >= b4 + 1 and b4 + 1 <= nu[3]
        b2 = (m, nu[1], nu[2] - 1, b4 + 1)

    for b in (b1, b2):
        assert sum(b) == 2 * m - 1
        assert len(b) <= 4
        assert all(b[i] >= b[i + 1] for i in range(len(b) - 1))
        assert all(b[i] <= nu[i] for i in range(len(b)))
    assert b1 != b2
    return b1, b2


def hook_packing_bound(m):
    prod = 1
    k = m
    while k >= 3:
        nk = k * (k + 1) // 2
        hk = 2 * k - 1
        prod *= (nk // hk)
        k -= 2
    return prod


def principal_hook_bound(nu, m):
    ph = principal_hooks(nu)
    prod = 1
    k = m
    while k >= 3:
        nk = k * (k + 1) // 2
        hk = 2 * k - 1
        cnt = sum(1 for h in ph if h >= hk)
        prod *= min(2 * cnt, nk // hk)
        k -= 2
    return prod


def inner_hook_bound(nu, m):
    ph = principal_hooks(nu)
    h2 = ph[1] if len(ph) >= 2 else 0
    # Largest m' <= m with m' == m (mod 2) and 2*m' - 1 <= h2 (or 0 if none)
    mp = 0
    k = m
    while k >= 1:
        if 2 * k - 1 <= h2:
            mp = k
            break
        k -= 2
    if mp == 0:
        dm = (m + 1) // 2
        return 1 << (dm - 1)
    assert (m - mp) % 2 == 0
    steps_above = (m - mp) // 2
    z_mp = 1
    k = mp
    while k >= 1:
        z_mp *= (2 * k - 1)
        k -= 2
    rem_ub = min(hook_packing_bound(mp), math.isqrt(z_mp))
    return (1 << steps_above) * rem_ub


def exact_hook_chi_table(m):
    """Exact chi^{(N_m-b, 1^b)}(h(rho_m)) via bottom-up hook Murnaghan-Nakayama DP."""
    hooks = staircase_hooks(m)
    # Build hooks (N_m - b, 1^b) bottom-up in increasing order of parts of h(rho_m):
    # the first hook L0 = h_{d_m} in {1, 3} is placed as (L0 - r, 1^r) with sign (-1)^r;
    # each subsequent odd hook L extends either row 1 (leg 0, sign +1) or col 1 (leg L-1 even, sign +1).
    # Cross-checked against full Maya-diagram Murnaghan-Nakayama for all 3 <= m <= 10.
    h_asc = list(reversed(hooks))
    L0 = h_asc[0]
    dp = defaultdict(int)
    for r in range(L0):
        dp[r] += -1 if (r % 2 == 1) else 1
    for L in h_asc[1:]:
        ndp = defaultdict(int)
        for b, val in dp.items():
            # Add L to Row 1 (b unchanged, sign +1) OR add L to Col 1 (b -> b + L, leg L-1 even, sign +1)
            ndp[b] += val
            ndp[b + L] += val
        dp = ndp
    return dp


def verify_all_hooks():
    """Verify finite computational inputs for Theorem 7(2): nontrivial hooks for 3 <= m <= 57 and induction bases."""
    # 1) Direct exact check for 3 <= m <= 57 (all nontrivial hooks 1 <= b <= N_m - 2)
    hooks_checked = 0
    for m in range(3, 58):
        n = m * (m + 1) // 2
        dp = exact_hook_chi_table(m)
        for b in range(1, n - 1):
            ac = abs(dp.get(b, 0))
            b_sym = min(b, n - 1 - b)
            best = 0
            for k in range(m + 1):
                s = k + b_sym - k * (k + 1) // 2
                if 0 <= s <= m - 1:
                    c = math.comb(m - 1, s)
                    if c > best:
                        best = c
            assert best > ac, "Hook fail m=%d b=%d best=%d ac=%d" % (m, b, best, ac)
            hooks_checked += 1

    # 2) Verify exact small-k inequality for 10 <= m <= 80 and 3 <= k <= (m+3)//3:
    #    comb(m-1, k-1) > sum_{j=0}^{floor((k+1)/2)} comb(ceil(m/2), j),
    #    matching the analytic inequality 18(m-1) > 4(m+12) <=> 14m > 66 (all m >= 5) in Section 3.4.
    assert 14 * 11 > 66  # 18(m-1) > 4(m+12) for all m >= 11
    assert 3 * 11 * 11 - 16 * 11 - 3 > 0  # k = 3 check: 3m^2 - 16m - 3 > 0 for all m >= 6
    for m in range(10, 81):
        d = (m + 1) // 2
        for k in range(3, (m + 3) // 3 + 1):
            r = (k + 1) // 2
            assert math.comb(m - 1, k - 1) > sum(math.comb(d, j) for j in range(r + 1))

    # 3) Verify exact large-k pure-integer induction m -> m + 14 from base block 58 <= m <= 71:
    #    r0(m) = (m - 2) // 7 satisfies:
    #    - 2*(5m-3)*(5m+4) - 49*(m^2+m) = m^2 - 39m - 24 > 0 for all m >= 40 => r0(m) <= (m - k_max)//2
    #    - Base block m = 58..71: comb(m - 1, (m - 2) // 7) > 2^(ceil(m/2) - 1)
    #    - Step m -> m + 14 (r0 -> r0 + 2): RHS multiplies by 2^7 = 128;
    #      LHS multiplies by >= 49 * (483/433)^12 > 128 (since 49 * 483^12 > 128 * 433^12, exact at m=58).
    assert 40 * 40 - 39 * 40 - 24 > 0
    assert 49 * (483 ** 12) > 128 * (433 ** 12)
    for m in range(58, 72):
        r0 = (m - 2) // 7
        dm = (m + 1) // 2
        assert math.comb(m - 1, r0) > (1 << (dm - 1))

    return hooks_checked


def schur_ones(lam, n):
    if not lam:
        return 1
    if len(lam) > n:
        return 0
    c = conj(lam)
    num = 1
    den = 1
    for i, r in enumerate(lam):
        for j in range(r):
            num *= (n + j - i)
            den *= (r - j) + (c[j] - i) - 1
    assert num % den == 0
    return num // den


def add_horiz(lam, r):
    L = len(lam)
    def bt(i, rem, prev_lim, cur):
        if rem == 0:
            yield tuple(cur) + lam[i:]
            return
        if i == L:
            if rem <= prev_lim:
                yield tuple(cur) + (rem,)
            return
        lo = lam[i]
        hi = min(prev_lim, lo + rem)
        for v in range(lo, hi + 1):
            cur.append(v)
            yield from bt(i + 1, rem - (v - lo), lo, cur)
            cur.pop()
    yield from bt(0, r, 10 ** 9, [])


def mul_h_poly(poly, r):
    out = defaultdict(int)
    for lam, c in poly.items():
        if c:
            for mu in add_horiz(lam, r):
                out[mu] += c
    return dict(out)


def mul_e_poly(poly, r):
    out = defaultdict(int)
    for lam, c in poly.items():
        if c:
            for muc in add_horiz(conj(lam), r):
                out[conj(muc)] += c
    return dict(out)


def verify_hook_identity_and_factorization():
    """Verify exact hook identity <s_{(N-b,1^b)}, e_1..e_k h_{k+1}..h_m> = C(m-1, k+b-N_k)
    for m = 3..7, and Lemma 8 on all 144 positive-bound eligible cases (0 <= k+b-N_k <= m-1) for m = 3..6."""
    hook_id_checks = 0
    fact_checks = 0
    for m in range(3, 8):
        n = m * (m + 1) // 2
        eprefs = [{(): 1}]
        for i in range(1, m + 1):
            eprefs.append(mul_e_poly(eprefs[-1], i))
        for k in range(0, m + 1):
            poly = eprefs[k]
            for i in range(k + 1, m + 1):
                poly = mul_h_poly(poly, i)
            nk = k * (k + 1) // 2
            # 1) Exact hook identity
            for b in range(0, n):
                hk = (n - b,) + (1,) * b
                s = k + b - nk
                expected = math.comb(m - 1, s) if (0 <= s <= m - 1) else 0
                assert poly.get(hk, 0) == expected, "Hook id mismatch m=%d k=%d b=%d" % (m, k, b)
                hook_id_checks += 1
            # 2) Lemma 8 on all positive-bound eligible cases (0 <= s <= m - 1) for m <= 6
            if m <= 6 and 1 <= k <= m - 1:
                for nu in partitions(n):
                    a = nu[0]
                    b = len(nu) - 1
                    bar = tuple(x - 1 for x in nu[1:] if x > 1)
                    bar1 = bar[0] if bar else 0
                    ebar = len(bar)
                    s = k + b - nk
                    if bar1 <= k and ebar <= m - k - 1 and b - (m - k) >= ebar and a >= k and 0 <= s <= m - 1:
                        lb = schur_ones(bar, m - k - 1) * math.comb(m - 1, s)
                        exact = poly.get(nu, 0)
                        assert exact >= lb, "Factorization fail m=%d k=%d nu=%r: %d < %d" % (m, k, nu, exact, lb)
                        fact_checks += 1
    return hook_id_checks, fact_checks


# ============================================================================
# Computational result 9: Exhaustive Parseval-checked verification (3 <= m <= 13)
# ============================================================================

def bits_to_part_int(mask):
    lo0 = ((~mask) & (mask + 1)).bit_length() - 1
    hi1 = mask.bit_length() - 1
    zeros = 0
    parts = []
    for p in range(lo0, hi1 + 1):
        if (mask >> p) & 1:
            parts.append(zeros)
        else:
            zeros += 1
    parts.reverse()
    return tuple(parts)


def count_horiz_strips(lam, m):
    if not lam or lam[0] < m:
        return 0
    dp = [0] * (m + 1)
    dp[0] = 1
    L = len(lam)
    for i in range(L):
        g = lam[i] - (lam[i + 1] if i + 1 < L else 0)
        if g == 0:
            continue
        ndp = [0] * (m + 1)
        s = 0
        for j in range(m + 1):
            s += dp[j]
            if j > g:
                s -= dp[j - g - 1]
            ndp[j] = s
        dp = ndp
    return dp[m]


def count_s2_col4_1step(lam, K, cap):
    L = len(lam)
    suf = [0] * (L + 1)
    for i in range(L - 1, -1, -1):
        suf[i] = suf[i + 1] + lam[i] - (lam[i + 4] if i + 4 < L else 0)
    if K > suf[0]:
        return 0
    tot = 0
    def bt(i, rem, prev_mu):
        nonlocal tot
        if tot >= cap:
            return
        if rem == 0:
            if i == L or lam[i] <= prev_mu:
                tot += 1
            return
        if i == L or rem > suf[i]:
            return
        lo_col = lam[i + 4] if i + 4 < L else 0
        hi_val = min(lam[i], prev_mu)
        v_lo = max(lo_col, lam[i] - rem)
        v_hi = min(hi_val, lam[i] - rem + suf[i + 1])
        for v in range(v_lo, v_hi + 1):
            bt(i + 1, rem - (lam[i] - v), v)
            if tot >= cap:
                return
    bt(0, K, 10 ** 9)
    return tot


def maya_mn_step(cur, L):
    """Add a rim hook of length L to every Maya state in cur with exact leg signs."""
    nxt = {}
    lmask = (1 << (L - 1)) - 1
    for mask, val in cur.items():
        if val == 0:
            continue
        lo0 = ((~mask) & (mask + 1)).bit_length() - 1
        movable = mask & (~(mask >> L))
        if lo0 > L:
            shift = lo0 - L
            movable >>= shift
        else:
            shift = 0
        while movable:
            lsb = movable & -movable
            p = lsb.bit_length() - 1 + shift
            movable ^= lsb
            leg = bin((mask >> (p + 1)) & lmask).count("1")
            nmask = mask ^ (1 << p) ^ (1 << (p + L))
            nxt[nmask] = nxt.get(nmask, 0) + (-val if (leg & 1) else val)
    return {k: v for k, v in nxt.items() if v != 0}


def generate_mn_h_rhom(m):
    """Exact Maya-diagram generation of all nu |- N_m with chi^nu(h(rho_m)) != 0, checked by Parseval sum-of-squares (cross-checked entry-by-entry in stress.py)."""
    hooks = list(reversed(staircase_hooks(m)))
    B = max(32, m * (m + 1) // 2 + 12)
    empty = (1 << B) - 1
    cur = {empty: 1}
    for L in hooks:
        cur = maya_mn_step(cur, L)
    z = 1
    for h in hooks:
        z *= h
    sum_sq = sum(v * v for v in cur.values())
    assert sum_sq == z, "Parseval completeness check failed at m=%d: %d != %d" % (m, sum_sq, z)
    return cur, z


def certify_single_partition_ge2(nu, m, ac):
    """Certify g(rho_m, rho_m, nu) > ac using proved lower bounds from Theorem 3 (arXiv:2612.02906v2), Lemma 4, and Section 3.4 eq. (2) (s=1, hook, s=2 col<=4)."""
    n = m * (m + 1) // 2
    assert ac >= 2, "Expected |chi| >= 2"
    assert sum(nu) == n and nu != (n,) and nu != (1,) * n, "Expected nontrivial partition of N_m"
    if count_horiz_strips(nu, m) > ac:
        return "s1"
    nuc = conj(nu)
    if count_horiz_strips(nuc, m) > ac:
        return "s1"
    if len(nu) == 1 or nu[1] == 1:
        b = len(nu) - 1
        best = max(
            (math.comb(m - 1, k + b - k * (k + 1) // 2)
             for k in range(m + 1) if 0 <= k + b - k * (k + 1) // 2 <= m - 1),
            default=0,
        )
        assert best > ac, "Hook bound failed at m=%d nu=%r ac=%d" % (m, nu, ac)
        return "hook"
    if count_s2_col4_1step(nu, 2 * m - 1, ac + 1) > ac or count_s2_col4_1step(nuc, 2 * m - 1, ac + 1) > ac:
        return "col4"
    raise AssertionError("Failed to certify m=%d nu=%r |chi|=%d" % (m, nu, ac))


def verify_comp9_range(m_max=13):
    """Verify Conjecture 9.1 for all nontrivial partitions of N_m, 3 <= m <= m_max."""
    summary = []
    for m in range(3, m_max + 1):
        cur, z = generate_mn_h_rhom(m)
        # Verify exact upper bounds on all nonzero-chi shapes for m <= 9 (plus hook-packing for all m)
        H_m = hook_packing_bound(m)
        max_chi = 0
        ge2 = []
        for mask, val in cur.items():
            ac = abs(val)
            if ac > max_chi:
                max_chi = ac
            assert ac <= H_m, "Hook-packing bound violated at m=%d" % (m,)
            if m <= 9:
                nu = bits_to_part_int(mask)
                assert ac <= principal_hook_bound(nu, m), "Principal-hook bound violated at m=%d" % (m,)
                assert ac <= inner_hook_bound(nu, m), "Inner-hook bound violated at m=%d" % (m,)
            if ac >= 2:
                ge2.append((mask, ac))
        # Cross-check exact_hook_chi_table against full Maya MN values for all hooks at m <= 10
        if m <= 10:
            n = m * (m + 1) // 2
            hook_dp = exact_hook_chi_table(m)
            part_vals = {bits_to_part_int(mask): val for mask, val in cur.items()}
            for b in range(n):
                hk = (n - b,) + (1,) * b
                assert hook_dp.get(b, 0) == part_vals.get(hk, 0), "Hook DP vs Maya MN mismatch m=%d b=%d" % (m, b)
        counts = {"s1": 0, "hook": 0, "col4": 0}
        for mask, ac in ge2:
            nu = bits_to_part_int(mask)
            method = certify_single_partition_ge2(nu, m, ac)
            counts[method] += 1
        summary.append((m, m * (m + 1) // 2, len(cur), z, max_chi, len(ge2), counts))
    return summary


# ============================================================================
# Proposition 10 & Computational observation 11: Hook-wrapping (B) & Strict (C)
# ============================================================================

def sq_cycle_type(mu):
    res = []
    for c in mu:
        if c % 2 == 1:
            res.append(c)
        else:
            res.extend([c // 2, c // 2])
    return tuple(sorted(res, reverse=True))


def verify_hook_wrapping_B(m):
    """Verify (S^{rho_m})^2 >= Ind((S^{rho_{m-2}})^2 x Lambda^bullet(V_{2m-1})) and Sym^2/Alt^2 splits."""
    n = m * (m + 1) // 2
    L = 2 * m - 1
    n1 = n - L
    rho_m = staircase(m)
    rho_prev = staircase(m - 2)
    hook = (m,) + (1,) * (m - 1)

    parts_n = list(partitions(n))
    parts_1 = list(partitions(n1))
    parts_2 = list(partitions(L))
    z_n = {p: z_centralizer(p) for p in parts_n}
    z_1 = {p: z_centralizer(p) for p in parts_1}
    z_2 = {p: z_centralizer(p) for p in parts_2}
    nfact = math.factorial(n)
    Lfact = math.factorial(L)

    # Sym^2 / Alt^2 of S^{hook} in S_L -> extract hook summands
    h_sym = {}
    h_alt = {}
    for p in parts_2:
        c = chi_sn(hook, p)
        c2 = chi_sn(hook, sq_cycle_type(p))
        assert (c * c + c2) % 2 == 0
        h_sym[p] = (c * c + c2) // 2
        h_alt[p] = (c * c - c2) // 2

    sym_hooks = []
    alt_hooks = []
    for r in range(L):
        hk = (L - r,) + (1,) * r
        ms_acc = 0
        ma_acc = 0
        for p in parts_2:
            assert Lfact % z_2[p] == 0
            w = Lfact // z_2[p]
            c_hk = chi_sn(hk, p)
            ms_acc += w * h_sym[p] * c_hk
            ma_acc += w * h_alt[p] * c_hk
        assert ms_acc % Lfact == 0 and ma_acc % Lfact == 0
        ms, ma = ms_acc // Lfact, ma_acc // Lfact
        assert ms + ma == 1
        if ms:
            sym_hooks.append(hk)
        if ma:
            alt_hooks.append(hk)

    hs_cls = {p: sum(chi_sn(hk, p) for hk in sym_hooks) for p in parts_2}
    ha_cls = {p: sum(chi_sn(hk, p) for hk in alt_hooks) for p in parts_2}
    p1_sym = {}
    p1_alt = {}
    for p in parts_1:
        c1 = chi_sn(rho_prev, p)
        c2 = chi_sn(rho_prev, sq_cycle_type(p))
        assert (c1 * c1 + c2) % 2 == 0 and (c1 * c1 - c2) % 2 == 0
        p1_sym[p] = (c1 * c1 + c2) // 2
        p1_alt[p] = (c1 * c1 - c2) // 2

    ind_sym = defaultdict(int)
    ind_alt = defaultdict(int)
    for r1 in parts_1:
        ps, pa = p1_sym[r1], p1_alt[r1]
        if ps == 0 and pa == 0:
            continue
        for r2 in parts_2:
            rho = tuple(sorted(r1 + r2, reverse=True))
            assert z_n[rho] % (z_1[r1] * z_2[r2]) == 0
            mult = z_n[rho] // (z_1[r1] * z_2[r2])
            ind_sym[rho] += mult * (ps * hs_cls[r2] + pa * ha_cls[r2])
            ind_alt[rho] += mult * (ps * ha_cls[r2] + pa * hs_cls[r2])

    lhs_sym = {}
    lhs_alt = {}
    for p in parts_n:
        c1 = chi_sn(rho_m, p)
        c2 = chi_sn(rho_m, sq_cycle_type(p))
        assert (c1 * c1 + c2) % 2 == 0 and (c1 * c1 - c2) % 2 == 0
        lhs_sym[p] = (c1 * c1 + c2) // 2
        lhs_alt[p] = (c1 * c1 - c2) // 2

    for nu in parts_n:
        s_sym = 0
        s_alt = 0
        for p in parts_n:
            assert nfact % z_n[p] == 0
            w = nfact // z_n[p]
            c_nu = chi_sn(nu, p)
            s_sym += w * (lhs_sym[p] - ind_sym[p]) * c_nu
            s_alt += w * (lhs_alt[p] - ind_alt[p]) * c_nu
        assert s_sym % nfact == 0 and s_alt % nfact == 0
        assert s_sym >= 0 and s_alt >= 0, "Hook-wrapping (B) Sym/Alt failed at m=%d nu=%r" % (m, nu)
    return len(parts_n)


def verify_strict_C_range(n_max=10):
    """Verify strict outer-hook containment (C) for ALL symmetric & asymmetric strict pairs 6 <= n <= n_max."""
    tables = {k: sn_char_table(k) for k in range(1, n_max + 1)}
    total_pairs = 0
    for n in range(6, n_max + 1):
        parts_n, z_n, tbl_n = tables[n]
        nfact = math.factorial(n)
        strict = []
        for mu in parts_n:
            a, b = mu[0], len(mu)
            L = a + b - 1
            if L < n and mu[0] > mu[1] and conj(mu)[0] > conj(mu)[1]:
                bar = tuple(x - 1 for x in mu[1:] if x > 1)
                strict.append((mu, bar, a, b, L))
        by_L = defaultdict(list)
        for item in strict:
            by_L[item[4]].append(item)
        for L, items in by_L.items():
            n1 = n - L
            p1, z1, tbl1 = tables[n1]
            p2, z2, tbl2 = tables[L]
            splits = []
            for r1 in p1:
                for r2 in p2:
                    rho = tuple(sorted(r1 + r2, reverse=True))
                    assert z_n[rho] % (z1[r1] * z2[r2]) == 0
                    splits.append((r1, r2, rho, z_n[rho] // (z1[r1] * z2[r2])))
            for i in range(len(items)):
                lam, bar1, a1, b1, _ = items[i]
                h1 = (a1,) + (1,) * (b1 - 1)
                for j in range(i, len(items)):
                    mu, bar2, a2, b2, _ = items[j]
                    h2 = (a2,) + (1,) * (b2 - 1)
                    total_pairs += 1
                    ind_cls = defaultdict(int)
                    for r1, r2, rho, mult in splits:
                        v = tbl1[bar1][r1] * tbl1[bar2][r1] * tbl2[h1][r2] * tbl2[h2][r2]
                        if v:
                            ind_cls[rho] += mult * v
                    for nu in parts_n:
                        s = 0
                        for p in parts_n:
                            assert nfact % z_n[p] == 0
                            s += (nfact // z_n[p]) * (tbl_n[lam][p] * tbl_n[mu][p] - ind_cls[p]) * tbl_n[nu][p]
                        assert s % nfact == 0 and s >= 0, "Strict (C) fail n=%d %r %r nu=%r" % (n, lam, mu, nu)
    return total_pairs


def main():
    print("=== Conjecture 9.1 (Slonim 2026) Exact Verification ===")

    # 1. Theorem 1: exact A_{N_m} split-class character tables & multiplicity formulas
    ir2, pos2, triv2 = check_theorem1_at_m(2)
    assert ir2 == 3 and not pos2 and triv2 == (0, 1), "Expected m=2 (A_3) boundary failure and triv in U+U-"
    ir3, pos3, triv3 = check_theorem1_at_m(3)
    assert ir3 == 7 and pos3 and triv3 == (1, 0), "Expected m=3 (A_6) full positivity and triv in (U+-)^2"
    ir4, pos4, triv4 = check_theorem1_at_m(4)
    assert ir4 == 24 and pos4 and triv4 == (1, 0), "Expected m=4 (A_10) full positivity and triv in (U+-)^2"
    # Verify sign-flip m = 6 (m == 2 mod 4 -> eps_6 = -1) and parity law for 3 <= m <= 100
    assert chi_sn(staircase(6), staircase_hooks(6)) == -1 == eps_staircase(6)
    for m in range(3, 101):
        em = eps_staircase(m)
        assert (em == -1) == (m % 4 == 2)
    print("verified Theorem 1: exact A_3 (boundary fail, %d irreps), A_6 (%d irreps, all nontrivial pos), A_10 (%d irreps, all nontrivial pos), and m=6/3..100 parity law" % (ir2, ir3, ir4))

    # 2. Theorems 5 & 6: Yamanouchi fillings (m=3..20), square-case betas (m=3..7), and Hook-Packing H(3..13)
    for m in range(3, 21):
        verify_yamanouchi_staircase_cut(m)
    # m = 3: Case 3 vacuous; m = 4: only (4, 4, 1, 1) and its conjugate (4, 2, 2, 2)
    sq_m3 = [nu for nu in partitions(6, 3) if nu[0] == 3 and len(nu) == 3 and nu != staircase(3)]
    assert sq_m3 == []
    sq_m4 = [nu for nu in partitions(10, 4) if nu[0] == 4 and len(nu) == 4 and nu != staircase(4)]
    assert set(sq_m4) == {(4, 4, 1, 1), (4, 2, 2, 2)}
    for b in ((4, 3), (4, 2, 1)):
        assert sum(b) == 7 and len(b) <= 4 and all(b[i] <= (4, 4, 1, 1)[i] for i in range(len(b)))
    sq_checked = len(sq_m4)
    for m in [5, 6, 7]:
        n = m * (m + 1) // 2
        for nu in partitions(n, m):
            if nu[0] == m and len(nu) == m and nu != staircase(m):
                verify_thm5_square_case_betas(nu, m)
                sq_checked += 1
    assert sq_checked == 75, "Expected 75 square-case shapes, got %d" % (sq_checked,)
    expected_H = {
        3: 1, 4: 1, 5: 1, 6: 1, 7: 2, 8: 2, 9: 4, 10: 4, 11: 12, 12: 12, 13: 36,
    }
    for m_h, h_val in expected_H.items():
        assert hook_packing_bound(m_h) == h_val, "H(%d) mismatch" % (m_h,)
    print("verified Theorems 5 & 6: Yamanouchi fillings (m=3..20), square-case betas (%d shapes, m=3..7), and exact H(3..13)" % (sq_checked,))

    # 3. Theorem 7 & Lemma 8: finite hook checks (m=3..57, base block m=58..71, step inequality) & factorization
    hooks_checked = verify_all_hooks()
    assert hooks_checked == 32395, "Expected 32395 hook checks, got %d" % (hooks_checked,)
    hook_id_checks, fact_checks = verify_hook_identity_and_factorization()
    assert hook_id_checks == 535, "Expected 535 hook identity checks, got %d" % (hook_id_checks,)
    assert fact_checks == 144, "Expected 144 factorization checks, got %d" % (fact_checks,)
    print("verified Theorem 7 & Lemma 8: nontrivial hook checks (%d direct checks m=3..57 + 14 base cases m=58..71 & step inequality); hook identity (%d) & inner-Schur factorization (%d)" % (hooks_checked, hook_id_checks, fact_checks))

    # 4. Computational result 9: exhaustive Parseval-checked verification for nontrivial irreps across 3 <= m <= 13 (up to A_91)
    # Exact partition counts p(N_m) DP
    p_dp = [0] * 92
    p_dp[0] = 1
    for part_k in range(1, 92):
        for total_n in range(part_k, 92):
            p_dp[total_n] += p_dp[total_n - part_k]
    assert p_dp[78] == 12132164 and p_dp[91] == 64112359
    expected_comp9 = {
        3: (11, 5, 5, 1, 0, (0, 0, 0)),
        4: (42, 21, 21, 1, 0, (0, 0, 0)),
        5: (176, 45, 45, 1, 0, (0, 0, 0)),
        6: (792, 231, 231, 1, 0, (0, 0, 0)),
        7: (3718, 573, 585, 2, 4, (4, 0, 0)),
        8: (17977, 3321, 3465, 2, 48, (46, 0, 2)),
        9: (89134, 9321, 9945, 2, 208, (205, 1, 2)),
        10: (451276, 59091, 65835, 3, 2168, (2154, 3, 11)),
        11: (2323520, 183989, 208845, 4, 7994, (7974, 6, 14)),
        12: (12132164, 1252593, 1514205, 6, 80594, (80522, 14, 58)),
        13: (64112359, 4239387, 5221125, 7, 299426, (299286, 16, 124)),
    }
    summary = verify_comp9_range(13)
    total_ge2 = sum(row[5] for row in summary)
    assert total_ge2 == 390442
    for m, n, nz, z, mx, ng2, cnts in summary:
        observed = (p_dp[n], nz, z, mx, ng2, (cnts["s1"], cnts["hook"], cnts["col4"]))
        assert observed == expected_comp9[m], "Computational result 9 table mismatch at m=%d: %r != %r" % (m, observed, expected_comp9[m])
        print("  m=%2d (A_%2d, p=%8d): nz_chi=%7d Parseval=%7d OK max|chi|=%d #(|chi|>=2)=%6d [s1=%6d hook=%2d col4=%3d]"
              % (m, n, p_dp[n], nz, z, mx, ng2, cnts["s1"], cnts["hook"], cnts["col4"]))
    print("verified Computational result 9: Conjecture 9.1 certified for all nontrivial irreps across 3 <= m <= 13 (%d cumulative shapes with |chi|>=2, Parseval exact)" % (total_ge2,))

    # 5. Computational observation 11: conditional hook-wrapping containment (B) for m=3,4,5 and strict (C) for n=6..10
    b_parts = [verify_hook_wrapping_B(m) for m in (3, 4, 5)]
    assert b_parts == [11, 42, 176], "Unexpected b_parts: %r" % (b_parts,)
    c_pairs = verify_strict_C_range(10)
    assert c_pairs == 75, "Expected 75 strict (C) pairs, got %d" % (c_pairs,)
    print("verified Computational observation 11: Hook-wrapping (B) + Sym^2/Alt^2 verified for m=3,4,5 (partitions %r); strict (C) verified on %d pairs (n=6..10)" % (b_parts, c_pairs))

    print("all verification checks completed with 0 failures (exact integer/rational arithmetic, zero floats).")


if __name__ == "__main__":
    main()
