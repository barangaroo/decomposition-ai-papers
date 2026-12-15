#!/usr/bin/env python3
"""Exact cyclotomic verifier for:
  - Theorem 1: Universal tensor squares over R and Q for non-abelian finite
    simple groups (unconditional outside A_n; alternating groups A_n, n >= 5,
    conditional on [Pul26, Theorem 1] and, for n >= 46, [OAI26b]). Verifies the
    exceptional unitary family PSU_m(q) with m >= 3, gcd(m, 2(q+1)) = 1 on all
    7 exceptional tables in CTblLib v1.3.11 (U3(3), U3(4), U3(7), U3(9), U5(2),
    U5(3), U7(2)), 4 non-exceptional Steinberg controls (U3(5), U3(8), U3(11),
    U5(4)), and the exact SL_2(4) ~= A_5 character-table identities of Lemma 8.
  - Theorem 2: Sharp Q-realizability (m_Q(chi) = 1, Q(chi) = Q) outside the
    exceptional PSU_m(q) family (same unconditional-outside-A_n scope; provides
    self-contained exact m_Q = 1 certificates for all 26 sporadic simple groups
    and the Tits group 2F4(2)').

Uses 100% Python standard library exact integer, rational, and cyclotomic
arithmetic (zero floating-point operations in any mathematical computation),
with two independent exact cyclotomic arithmetic implementations sharing raw
table block extraction from the verbatim CTblLib v1.3.11 .tbl files:
  - Route A: canonical global Z-basis B_inf of Z[zeta_inf].
  - Route B: univariate integer polynomials modulo cyclotomic polynomials
             Phi_n(x) + exact rational Galois expectation in fractions.Fraction.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import functools
import hashlib
import json
import math
import re
import time
from fractions import Fraction
from pathlib import Path

# ---------------------------------------------------------------------------
# Verbatim CTblLib v1.3.11 (2025-05-25, GPL-3.0-or-later) SHA-256 manifest
# Archive ctbllib-1.3.11.tar.gz SHA-256:
#   f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434
# ---------------------------------------------------------------------------

EXPECTED_TBL_SHA256 = {
    "ctomathi.tbl": "8a4c1d706cfca4d58975b056c935d83be305fbabfb05b4f147df26b8df8c9a96",
    "ctoconja.tbl": "949d710a6146064f0c4336cbc61edf70f10ab2ac4cc14df84ce9f2e0e1ea9a7d",
    "ctofisc1.tbl": "60cbbc37c9042af8f9c19b402556ec85ce604d1042f3dab5ece61bf75259086b",
    "ctofisc2.tbl": "db8a850f2870b7ee3a8e40800fc2719aee2761ba8efa63d5a03a7a3887e7b577",
    "ctospora.tbl": "39854ca05e13eecbb1d2c60872d8de4d77b0a1d26c3da5b64767fdd442289a09",
    "ctomonst.tbl": "e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f",
    "ctotwis1.tbl": "c98913edec288dfcc671ea20a1beb48099ed63595fd1cc5e871b447db96fc8c2",
    "ctounit2.tbl": "577a0c1dcfe6d617d8725da0f24e8feac2cc03b1e88530179237fe0760b7a694",
    "ctounit3.tbl": "7f269dcf70f83359a657b67e0c00279c8791f51b8a4a665156b540e9ee64a1cf",
    "ctounit5.tbl": "10993cac030d835624440787bef4d40d03e3ebdecba3b620c1f5b39e0b7158e2",
    "ctounit6.tbl": "f7123d9a4f3fbd2fe322b31a2aa29bdf2e11b1d3d11125bb3c6858ae091e15aa",
}

# Sporadic + Tits specs:
# (display_name, ctbllib_id, tbl_file, expected_order, expected_k,
#  elem_witness_1based, elem_helper_1based_or_None,
#  sec_mQ1_witness_1based, sec_mQ1_helper_1based_or_None, is_sporadic)
# Secondary witnesses: 19 via Lemma 6 (18 strictly smaller degree + 2F4(2)' chi_18
# via chi_6^2) and 8 repeating the odd-degree elementary witness.
SPORADIC_SPECS = [
    ("M11",     "M11",     "ctomathi.tbl", 2**4 * 3**2 * 5 * 11,                                                          10,   9, None,  8,  2, True),
    ("M12",     "M12",     "ctomathi.tbl", 2**6 * 3**3 * 5 * 11,                                                          15,   8, None,  7,  2, True),
    ("M22",     "M22",     "ctomathi.tbl", 2**7 * 3**2 * 5 * 7 * 11,                                                      12,   6, None,  6, None, True),
    ("M23",     "M23",     "ctomathi.tbl", 2**7 * 3**2 * 5 * 7 * 11 * 23,                                                 17,  16, None, 16, None, True),
    ("M24",     "M24",     "ctomathi.tbl", 2**10 * 3**3 * 5 * 7 * 11 * 23,                                                26,  18, None, 18, None, True),
    ("J1",      "J1",      "ctoconja.tbl", 2**3 * 3 * 5 * 7 * 11 * 19,                                                    15,   6, None,  4,  4, True),
    ("J2",      "J2",      "ctoconja.tbl", 2**7 * 3**3 * 5**2 * 7,                                                        21,  13, None, 10,  6, True),
    ("J3",      "J3",      "ctoconja.tbl", 2**7 * 3**5 * 5 * 17 * 19,                                                     21,  13, None, 10,  6, True),
    ("J4",      "J4",      "ctoconja.tbl", 2**21 * 3**3 * 5 * 7 * 11**3 * 23 * 29 * 31 * 37 * 43,                         62,  22, None, 21, 14, True),
    ("Co1",     "Co1",     "ctoconja.tbl", 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23,                                    101,  30, None, 29,  6, True),
    ("Co2",     "Co2",     "ctoconja.tbl", 2**18 * 3**6 * 5**3 * 7 * 11 * 23,                                             60,  51, None, 25, 21, True),
    ("Co3",     "Co3",     "ctoconja.tbl", 2**10 * 3**7 * 5**3 * 7 * 11 * 23,                                             42,  23, None, 23, None, True),
    ("Fi22",    "Fi22",    "ctofisc1.tbl", 2**17 * 3**9 * 5**2 * 7 * 11 * 13,                                             65,  17, None, 17, None, True),
    ("Fi23",    "Fi23",    "ctofisc2.tbl", 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23,                                  98,  42, None, 20, 13, True),
    ("Fi24'",   "F3+",     "ctofisc2.tbl", 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29,                         108,  22, None, 20,  8, True),
    ("HS",      "HS",      "ctospora.tbl", 2**9 * 3**2 * 5**3 * 7 * 11,                                                   24,  13, None, 10,  3, True),
    ("McL",     "McL",     "ctospora.tbl", 2**7 * 3**6 * 5**3 * 7 * 11,                                                   24,  14, None,  9,  4, True),
    ("He",      "He",      "ctospora.tbl", 2**10 * 3**3 * 5**2 * 7**3 * 17,                                               33,  28, None, 12,  6, True),
    ("Ru",      "Ru",      "ctospora.tbl", 2**14 * 3**3 * 5**3 * 7 * 13 * 29,                                             36,  10, None, 10, None, True),
    ("Suz",     "Suz",     "ctospora.tbl", 2**13 * 3**7 * 5**2 * 7 * 11 * 13,                                             43,  10, None,  9,  2, True),
    ("ON",      "ON",      "ctospora.tbl", 2**9 * 3**4 * 5 * 7**3 * 11 * 19 * 31,                                         30,   8, None,  2,  7, True),
    ("HN",      "HN",      "ctospora.tbl", 2**14 * 3**6 * 5**6 * 7 * 11 * 19,                                             54,  24, None, 18,  4, True),
    ("Ly",      "Ly",      "ctospora.tbl", 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67,                                    53,  14, None, 12, 11, True),
    ("Th",      "Th",      "ctospora.tbl", 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31,                                    48,  21, None, 20,  3, True),
    ("B",       "B",       "ctomonst.tbl", 2**41 * 3**13 * 5**6 * 7**2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,               184,  27, None, 27, None, True),
    ("M",       "M",       "ctomonst.tbl", 2**46 * 3**20 * 5**9 * 7**6 * 11**2 * 13**3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71, 194, 31, None, 31, None, True),
    ("2F4(2)'", "2F4(2)'", "ctotwis1.tbl", 2**11 * 3**3 * 5**2 * 13,                                                      22,  18,    9, 18,  6, False),
]

# Unitary simple groups PSU_m(q) in CTblLib v1.3.11:
# (display_name, ctbllib_id, tbl_file, m, q, is_exceptional,
#  hc_witness_1based_or_None, singer_witness_1based_or_None)
UNITARY_SPECS = [
    ("PSU_3(3)",  "U3(3)",  "ctounit2.tbl", 3,  3, True,   11,  13),
    ("PSU_3(4)",  "U3(4)",  "ctounit2.tbl", 3,  4, True,   15,  19),
    ("PSU_3(5)",  "U3(5)",  "ctounit2.tbl", 3,  5, False, None, None),
    ("PSU_3(7)",  "U3(7)",  "ctounit2.tbl", 3,  7, True,   29,  45),
    ("PSU_3(8)",  "U3(8)",  "ctounit2.tbl", 3,  8, False, None, None),
    ("PSU_3(9)",  "U3(9)",  "ctounit2.tbl", 3,  9, True,   37,  69),
    ("PSU_3(11)", "U3(11)", "ctounit3.tbl", 3, 11, False, None, None),
    ("PSU_5(2)",  "U5(2)",  "ctounit3.tbl", 5,  2, True,   41,  46),
    ("PSU_5(3)",  "U5(3)",  "ctounit5.tbl", 5,  3, True,  132, 135),
    ("PSU_5(4)",  "U5(4)",  "ctounit5.tbl", 5,  4, False, None, None),
    ("PSU_7(2)",  "U7(2)",  "ctounit6.tbl", 7,  2, True,  224, 234),
]


def psu_order(m: int, q: int) -> int:
    ord_su = q ** (m * (m - 1) // 2)
    for k in range(2, m + 1):
        ord_su *= (q ** k - ((-1) ** k))
    d = math.gcd(m, q + 1)
    assert ord_su % d == 0
    return ord_su // d


def expected_hc_degree(m: int, q: int) -> int:
    if q >= 3:
        num = (q ** m + 1) * (q ** (m - 1) - 1)
        den = q * q - 1
        assert num % den == 0
        return (q ** ((m - 2) * (m - 3) // 2)) * (num // den)
    else:
        assert q == 2 and m >= 5
        num = (2 ** m + 1) * (2 ** (m - 1) - 1) * (2 ** (m - 2) + 1) * (2 ** (m - 3) - 1)
        den = (2 ** 4 - 1) * (2 ** 2 - 1)  # 45
        assert num % den == 0
        return 3 * (2 ** ((m - 4) * (m - 5) // 2)) * (num // den)


def expected_singer_degree(m: int, q: int) -> int:
    d = 1
    for k in range(1, m):
        d *= (q ** k - ((-1) ** k))
    return d


# ===========================================================================
# ROUTE A: Exact arithmetic in the canonical global Z-basis B_inf of Z[zeta_inf]
# ===========================================================================

def _factor_prime_powers(n: int):
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            q = 1
            while n % d == 0:
                n //= d
                e += 1
                q *= d
            res.append((d, e, q))
        d = 3 if d == 2 else d + 2
    if n > 1:
        res.append((n, 1, n))
    return res


@functools.lru_cache(maxsize=None)
def reduce_root_binf(num: int, den: int):
    assert den >= 1
    num %= den
    g = math.gcd(num, den)
    num //= g
    den //= g
    if den == 1:
        return (((0, 1), 1),)

    factors = _factor_prime_powers(den)
    factor_terms = []
    check_sum = 0
    for p, e, q in factors:
        M = den // q
        u = pow(M, -1, q)
        a = (num * u) % q
        assert 0 < a < q and a % p != 0
        check_sum += a * M
        step = q // p
        thresh = (p - 1) * step
        if a < thresh:
            factor_terms.append(((a, q, 1),))
        else:
            a0 = a - thresh
            terms = []
            for j in range(p - 1):
                ap = a0 + j * step
                gp = math.gcd(ap, q)
                terms.append((ap // gp, q // gp, -1))
            factor_terms.append(tuple(terms))
    assert check_sum % den == num

    acc = [(0, 1, 1)]
    for fterms in factor_terms:
        nxt = []
        for n1, d1, s1 in acc:
            for n2, d2, s2 in fterms:
                d_new = d1 * d2
                n_new = (n1 * d2 + n2 * d1) % d_new
                nxt.append((n_new, d_new, s1 * s2))
        acc = nxt

    out = []
    for n_out, d_out, s_out in acc:
        assert math.gcd(n_out, d_out) == 1
        out.append(((n_out, d_out), s_out))
    out.sort(key=lambda item: (item[0][1], item[0][0]))
    return tuple(out)


class Cyc:
    __slots__ = ("terms",)

    def __init__(self, terms: dict):
        self.terms = terms

    def __eq__(self, other):
        return isinstance(other, Cyc) and self.terms == other.terms

    def __repr__(self):
        return f"Cyc({self.terms})"


def cyc_from_dict(d: dict):
    clean = {k: v for k, v in d.items() if v != 0}
    if not clean:
        return 0
    if len(clean) == 1 and (0, 1) in clean:
        return clean[(0, 1)]
    return Cyc(clean)


@functools.lru_cache(maxsize=None)
def cyc_root(num: int, den: int):
    d = {}
    for k, s in reduce_root_binf(num, den):
        d[k] = d.get(k, 0) + s
    return cyc_from_dict(d)


def cyc_add(a, b):
    if isinstance(a, int) and isinstance(b, int):
        return a + b
    if isinstance(a, int):
        if a == 0:
            return b
        d = dict(b.terms)
        d[(0, 1)] = d.get((0, 1), 0) + a
        return cyc_from_dict(d)
    if isinstance(b, int):
        if b == 0:
            return a
        d = dict(a.terms)
        d[(0, 1)] = d.get((0, 1), 0) + b
        return cyc_from_dict(d)
    d = dict(a.terms)
    for k, v in b.terms.items():
        d[k] = d.get(k, 0) + v
    return cyc_from_dict(d)


def cyc_neg(a):
    if isinstance(a, int):
        return -a
    return Cyc({k: -v for k, v in a.terms.items()})


def cyc_sub(a, b):
    return cyc_add(a, cyc_neg(b))


def cyc_mul(a, b):
    if isinstance(a, int) and isinstance(b, int):
        return a * b
    if isinstance(a, int):
        if a == 0:
            return 0
        if a == 1:
            return b
        return Cyc({k: v * a for k, v in b.terms.items()})
    if isinstance(b, int):
        if b == 0:
            return 0
        if b == 1:
            return a
        return Cyc({k: v * b for k, v in a.terms.items()})
    d = {}
    for (n1, d1), v1 in a.terms.items():
        for (n2, d2), v2 in b.terms.items():
            prod = v1 * v2
            for k, s in reduce_root_binf(n1 * d2 + n2 * d1, d1 * d2):
                d[k] = d.get(k, 0) + prod * s
    return cyc_from_dict(d)


def cyc_pow(a, exp: int):
    assert isinstance(exp, int) and exp >= 0
    if exp == 0:
        return 1
    if isinstance(a, int):
        return a ** exp
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = cyc_mul(res, base)
        e >>= 1
        if e:
            base = cyc_mul(base, base)
    return res


def cyc_conj(a):
    if isinstance(a, int):
        return a
    d = {}
    for (n, den), v in a.terms.items():
        for k, s in reduce_root_binf(-n, den):
            d[k] = d.get(k, 0) + v * s
    return cyc_from_dict(d)


def cyc_galois(a, k: int):
    if isinstance(a, int):
        return a
    d = {}
    for (n, den), v in a.terms.items():
        assert math.gcd(k, den) == 1, f"Non-coprime Galois map k={k}, den={den}"
        for bk, s in reduce_root_binf(k * n, den):
            d[bk] = d.get(bk, 0) + v * s
    return cyc_from_dict(d)


def exact_weighted_inner_binf(weights, row_a, row_b_conj):
    int_acc = 0
    irr_acc = {}
    for w, a, b in zip(weights, row_a, row_b_conj):
        if a == 0 or b == 0:
            continue
        if isinstance(a, int) and isinstance(b, int):
            int_acc += w * a * b
        else:
            prod = cyc_mul(a, b)
            if isinstance(prod, int):
                int_acc += w * prod
            else:
                for key, coeff in prod.terms.items():
                    irr_acc[key] = irr_acc.get(key, 0) + w * coeff
    if irr_acc:
        int_acc += irr_acc.pop((0, 1), 0)
        for key, coeff in irr_acc.items():
            assert coeff == 0, f"Non-rational cyclotomic residual at {key}: {coeff}"
    return int_acc


def row_conductor_binf(row) -> int:
    lcm = 1
    for x in row:
        if not isinstance(x, int):
            for (_, den) in x.terms:
                lcm = lcm * den // math.gcd(lcm, den)
    return lcm


def galois_orbit_binf(row):
    N = row_conductor_binf(row)
    seen = set()
    orbit = []
    for k in range(1, N + 1):
        if math.gcd(k, N) == 1:
            img = [cyc_galois(x, k) for x in row]
            key = tuple(x if isinstance(x, int) else tuple(sorted(x.terms.items())) for x in img)
            if key not in seen:
                seen.add(key)
                orbit.append(img)
    return N, orbit


# ===========================================================================
# ROUTE B: Independent exact univariate polynomials mod Phi_n(x)
#          + exact rational Galois expectation E(zeta_n^k) = mu(d)/phi(d)
# ===========================================================================

@functools.lru_cache(maxsize=None)
def euler_phi(n: int) -> int:
    res = n
    for p, _, _ in _factor_prime_powers(n):
        res = res // p * (p - 1)
    return res


@functools.lru_cache(maxsize=None)
def mobius_mu(n: int) -> int:
    facs = _factor_prime_powers(n)
    for _, e, _ in facs:
        if e > 1:
            return 0
    return -1 if (len(facs) % 2 == 1) else 1


def _poly_trim(p):
    i = len(p) - 1
    while i > 0 and p[i] == 0:
        i -= 1
    return tuple(p[: i + 1])


def _poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    return _poly_trim(res)


def _poly_divmod_monic(a, b):
    assert b[-1] == 1
    rem = list(a)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return (0,), _poly_trim(rem)
    q = [0] * (len(rem) - db)
    for shift in range(len(rem) - 1 - db, -1, -1):
        coeff = rem[shift + db]
        if coeff:
            q[shift] = coeff
            for j in range(db + 1):
                rem[shift + j] -= coeff * b[j]
    return _poly_trim(q), _poly_trim(rem)


@functools.lru_cache(maxsize=None)
def cyclotomic_poly(n: int):
    assert n >= 1
    num = [0] * (n + 1)
    num[0] = -1
    num[n] = 1
    den = (1,)
    for d in range(1, n):
        if n % d == 0:
            den = _poly_mul(den, cyclotomic_poly(d))
    q, rem = _poly_divmod_monic(tuple(num), den)
    assert rem == (0,)
    assert len(q) - 1 == euler_phi(n) and q[-1] == 1
    return q


def _poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] += v
    return _poly_trim(res)


def _poly_neg(a):
    return tuple(-v for v in a)


def _poly_mul_mod(a, b, mod_poly):
    _, rem = _poly_divmod_monic(_poly_mul(a, b), mod_poly)
    return rem


def _poly_x_pow_mod(exp: int, order: int, mod_poly):
    e = exp % order
    p = [0] * (e + 1)
    p[e] = 1
    _, rem = _poly_divmod_monic(tuple(p), mod_poly)
    return rem


def _poly_embed(poly, n_from: int, n_to: int):
    assert n_to % n_from == 0
    if n_from == n_to:
        return poly
    step = n_to // n_from
    mod_to = cyclotomic_poly(n_to)
    res = (0,)
    for deg, coeff in enumerate(poly):
        if coeff:
            term = _poly_x_pow_mod(deg * step, n_to, mod_to)
            res = _poly_add(res, tuple(coeff * v for v in term))
    return res


def _poly_galois(poly, n: int, k: int):
    assert math.gcd(k, n) == 1
    mod_poly = cyclotomic_poly(n)
    res = (0,)
    for deg, coeff in enumerate(poly):
        if coeff:
            term = _poly_x_pow_mod(deg * k, n, mod_poly)
            res = _poly_add(res, tuple(coeff * v for v in term))
    return res


def _poly_galois_expectation(poly, n: int) -> Fraction:
    total = Fraction(0)
    for deg, coeff in enumerate(poly):
        if coeff:
            d = n // math.gcd(n, deg)
            m = mobius_mu(d)
            if m:
                total += Fraction(coeff * m, euler_phi(d))
    return total


def poly_mul_pair(p1_n1, p2_n2):
    p1, n1 = p1_n1
    p2, n2 = p2_n2
    if n1 == 1 and n2 == 1:
        return (p1[0] * p2[0],), 1
    if n1 == 1:
        c = p1[0]
        if c == 0:
            return (0,), 1
        return tuple(c * v for v in p2), n2
    if n2 == 1:
        c = p2[0]
        if c == 0:
            return (0,), 1
        return tuple(c * v for v in p1), n1
    lcm = n1 * n2 // math.gcd(n1, n2)
    e1 = _poly_embed(p1, n1, lcm)
    e2 = _poly_embed(p2, n2, lcm)
    return _poly_mul_mod(e1, e2, cyclotomic_poly(lcm)), lcm


def poly_add_pair(p1_n1, p2_n2):
    p1, n1 = p1_n1
    p2, n2 = p2_n2
    if n1 == n2:
        return _poly_add(p1, p2), n1
    lcm = n1 * n2 // math.gcd(n1, n2)
    e1 = _poly_embed(p1, n1, lcm)
    e2 = _poly_embed(p2, n2, lcm)
    return _poly_add(e1, e2), lcm


def galois_orbit_sum_poly(row_p):
    """Independently compute the Galois-orbit sum of a Route-B character row in Z[x]/(Phi_L(x))."""
    L = 1
    for _, n in row_p:
        L = L * n // math.gcd(L, n)
    emb = [_poly_embed(p, n, L) for (p, n) in row_p]
    seen = set()
    orb = []
    for a in range(1, max(L, 2)):
        if math.gcd(a, L) != 1:
            continue
        conj = tuple(_poly_galois(p, L, a) if L > 1 else p for p in emb)
        if conj not in seen:
            seen.add(conj)
            orb.append(conj)
    k = len(row_p)
    summed = [(0,)] * k
    for r in orb:
        summed = [_poly_add(summed[c], r[c]) for c in range(k)]
    vq_p = []
    for sp in summed:
        assert len(sp) == 1, f"Route B Galois-orbit sum not integer: {sp}"
        vq_p.append((sp, 1))
    return len(orb), vq_p


def exact_weighted_inner_poly(weights, row_a, row_b_conj) -> int:
    total = Fraction(0)
    for w, a, b in zip(weights, row_a, row_b_conj):
        if a[0] == (0,) or b[0] == (0,):
            continue
        p, n = poly_mul_pair(a, b)
        if n == 1:
            total += w * p[0]
        else:
            total += w * _poly_galois_expectation(p, n)
    assert total.denominator == 1, f"Non-integer Route B inner product: {total}"
    return total.numerator


# ===========================================================================
# GAP MOT block extraction & recursive-descent cyclotomic parser
# ===========================================================================

TOKEN_RE = re.compile(r"\s*(?:(\d+)|(E)|([+\-*^()]))")
GALOIS_RE = re.compile(r"^\[\s*GALOIS\s*,\s*\[\s*(\d+)\s*,\s*(-?\d+)\s*\]\s*\]$")
E_ORDER_RE = re.compile(r"E\((\d+)\)")


def tokenize_expr(s: str):
    tokens = []
    pos = 0
    n = len(s)
    while pos < n:
        if s[pos].isspace():
            pos += 1
            continue
        m = TOKEN_RE.match(s, pos)
        assert m is not None, f"Unexpected token at {pos} in {s!r}"
        if m.group(1) is not None:
            tokens.append(("INT", int(m.group(1))))
        elif m.group(2) is not None:
            tokens.append(("E", "E"))
        else:
            tokens.append(("OP", m.group(3)))
        pos = m.end()
    return tokens


def parse_expr_binf(expr_str: str):
    s = expr_str.strip()
    if s and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())):
        return int(s)
    tokens = tokenize_expr(s)
    idx = 0
    ntok = len(tokens)

    def peek():
        return tokens[idx] if idx < ntok else None

    def consume(expected=None):
        nonlocal idx
        tok = tokens[idx]
        if expected is not None:
            assert tok == expected, f"Expected {expected}, got {tok} in {s!r}"
        idx += 1
        return tok

    def parse_expr():
        val = parse_term()
        while True:
            t = peek()
            if t == ("OP", "+"):
                consume()
                val = cyc_add(val, parse_term())
            elif t == ("OP", "-"):
                consume()
                val = cyc_sub(val, parse_term())
            else:
                break
        return val

    def parse_term():
        val = parse_unary()
        while peek() == ("OP", "*"):
            consume()
            val = cyc_mul(val, parse_unary())
        return val

    def parse_unary():
        t = peek()
        if t == ("OP", "+"):
            consume()
            return parse_unary()
        if t == ("OP", "-"):
            consume()
            return cyc_neg(parse_unary())
        return parse_power()

    def parse_power():
        t = peek()
        if t == ("E", "E"):
            consume()
            consume(("OP", "("))
            nt = consume()
            assert nt[0] == "INT"
            order = nt[1]
            consume(("OP", ")"))
            if peek() == ("OP", "^"):
                consume()
                exp_val = parse_unary()
                assert isinstance(exp_val, int)
                return cyc_root(exp_val, order)
            return cyc_root(1, order)
        base = parse_atom()
        if peek() == ("OP", "^"):
            consume()
            exp_val = parse_unary()
            assert isinstance(exp_val, int)
            return cyc_pow(base, exp_val)
        return base

    def parse_atom():
        t = peek()
        assert t is not None, f"Unexpected EOF in {s!r}"
        if t[0] == "INT":
            consume()
            return t[1]
        if t == ("OP", "("):
            consume()
            val = parse_expr()
            consume(("OP", ")"))
            return val
        raise AssertionError(f"Unexpected token {t} in {s!r}")

    res = parse_expr()
    assert idx == ntok, f"Trailing tokens {tokens[idx:]} in {s!r}"
    return res


def parse_expr_poly(expr_str: str):
    s = expr_str.strip()
    if s and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())):
        return (int(s),), 1
    n_cond = 1
    for m in E_ORDER_RE.findall(s):
        v = int(m)
        n_cond = n_cond * v // math.gcd(n_cond, v)
    mod_poly = cyclotomic_poly(n_cond)
    tokens = tokenize_expr(s)
    idx = 0
    ntok = len(tokens)

    def peek():
        return tokens[idx] if idx < ntok else None

    def consume(expected=None):
        nonlocal idx
        tok = tokens[idx]
        if expected is not None:
            assert tok == expected
        idx += 1
        return tok

    def parse_int_unary():
        t = peek()
        if t == ("OP", "+"):
            consume()
            return parse_int_unary()
        if t == ("OP", "-"):
            consume()
            return -parse_int_unary()
        assert t is not None and t[0] == "INT"
        consume()
        return t[1]

    def parse_expr():
        val = parse_term()
        while True:
            t = peek()
            if t == ("OP", "+"):
                consume()
                val = _poly_add(val, parse_term())
            elif t == ("OP", "-"):
                consume()
                val = _poly_add(val, _poly_neg(parse_term()))
            else:
                break
        return val

    def parse_term():
        val = parse_unary()
        while peek() == ("OP", "*"):
            consume()
            val = _poly_mul_mod(val, parse_unary(), mod_poly)
        return val

    def parse_unary():
        t = peek()
        if t == ("OP", "+"):
            consume()
            return parse_unary()
        if t == ("OP", "-"):
            consume()
            return _poly_neg(parse_unary())
        return parse_power()

    def parse_power():
        t = peek()
        if t == ("E", "E"):
            consume()
            consume(("OP", "("))
            nt = consume()
            assert nt[0] == "INT"
            order = nt[1]
            consume(("OP", ")"))
            exp_val = 1
            if peek() == ("OP", "^"):
                consume()
                exp_val = parse_int_unary()
            step = n_cond // order
            return _poly_x_pow_mod(exp_val * step, n_cond, mod_poly)
        base = parse_atom()
        if peek() == ("OP", "^"):
            consume()
            exp_val = parse_int_unary()
            assert exp_val >= 0
            res = (1,)
            b = base
            e = exp_val
            while e > 0:
                if e & 1:
                    res = _poly_mul_mod(res, b, mod_poly)
                e >>= 1
                if e:
                    b = _poly_mul_mod(b, b, mod_poly)
            return res
        return base

    def parse_atom():
        t = peek()
        assert t is not None
        if t[0] == "INT":
            consume()
            return (t[1],)
        if t == ("OP", "("):
            consume()
            val = parse_expr()
            consume(("OP", ")"))
            return val
        raise AssertionError(f"Unexpected token {t} in {s!r}")

    res = parse_expr()
    assert idx == ntok
    return res, n_cond


def extract_mot_block(text: str, gid: str) -> str:
    pat = f'MOT("{gid}",'
    idx = text.find(pat)
    assert idx != -1, f"MOT entry for {gid!r} not found"
    i = idx + 3
    assert text[i] == "("
    depth = 0
    in_str = False
    esc = False
    start = i
    while i < len(text):
        c = text[i]
        if in_str:
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        else:
            if c == '"':
                in_str = True
            elif c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0:
                    return text[start : i + 1]
        i += 1
    raise AssertionError(f"Unclosed MOT block for {gid!r}")


def split_top_seq(s: str, keep_empty: bool = False):
    s = s.strip()
    assert s[0] in "([" and s[-1] in ")]"
    items = []
    cur = []
    depth = 0
    in_str = False
    esc = False
    for c in s[1:-1]:
        if in_str:
            cur.append(c)
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        else:
            if c == '"':
                in_str = True
                cur.append(c)
            elif c in "([":
                depth += 1
                cur.append(c)
            elif c in ")]":
                depth -= 1
                cur.append(c)
            elif c == "," and depth == 0:
                items.append("".join(cur).strip())
                cur = []
            else:
                cur.append(c)
    tail = "".join(cur).strip()
    if keep_empty or tail:
        items.append(tail)
    return items


def parse_mot_raw(tbl_text: str, gid: str):
    blk = extract_mot_block(tbl_text, gid)
    args = split_top_seq(blk)
    assert args[0] == f'"{gid}"'
    centralizers = [int(x) for x in split_top_seq(args[2])]
    pm_slots = split_top_seq(args[3], keep_empty=True)
    assert len(pm_slots) >= 2 and pm_slots[1], f"{gid}: missing 2nd power map"
    powermap_2 = [int(x) for x in split_top_seq(pm_slots[1])]
    raw_rows = split_top_seq(args[4])
    return centralizers, powermap_2, raw_rows


def decode_table_binf(centralizers, raw_rows, gid: str):
    order = centralizers[0]
    k = len(centralizers)
    assert len(raw_rows) == k, f"{gid}: {len(raw_rows)} irreps != {k} classes"
    class_sizes = []
    for c in centralizers:
        assert c > 0 and order % c == 0, f"{gid}: bad centralizer {c}"
        class_sizes.append(order // c)
    assert sum(class_sizes) == order, f"{gid}: class sizes sum != order"

    parsed = [None] * k
    pending = []
    for idx, raw in enumerate(raw_rows):
        m = GALOIS_RE.match(raw)
        if m:
            pending.append((idx, int(m.group(1)) - 1, int(m.group(2))))
        else:
            entries = split_top_seq(raw)
            assert len(entries) == k, f"{gid}: row {idx+1} has {len(entries)} != {k}"
            parsed[idx] = [parse_expr_binf(e) for e in entries]

    while pending:
        progressed = False
        nxt = []
        for idx, ref, gexp in pending:
            if parsed[ref] is not None:
                parsed[idx] = [cyc_galois(x, gexp) for x in parsed[ref]]
                progressed = True
            else:
                nxt.append((idx, ref, gexp))
        assert progressed, f"{gid}: cyclic GALOIS refs"
        pending = nxt
    return order, class_sizes, parsed


def decode_table_poly(centralizers, raw_rows, gid: str):
    k = len(centralizers)
    parsed = [None] * k
    pending = []
    for idx, raw in enumerate(raw_rows):
        m = GALOIS_RE.match(raw)
        if m:
            pending.append((idx, int(m.group(1)) - 1, int(m.group(2))))
        else:
            entries = split_top_seq(raw)
            assert len(entries) == k
            parsed[idx] = [parse_expr_poly(e) for e in entries]

    while pending:
        progressed = False
        nxt = []
        for idx, ref, gexp in pending:
            if parsed[ref] is not None:
                parsed[idx] = [
                    (p, 1) if n == 1 else (_poly_galois(p, n, gexp), n)
                    for (p, n) in parsed[ref]
                ]
                progressed = True
            else:
                nxt.append((idx, ref, gexp))
        assert progressed
        pending = nxt
    return parsed


# ===========================================================================
# Verification helpers (all assertions — zero silent passes!)
# ===========================================================================

def verify_tbl_hashes(data_dir: Path):
    for fn, exp_sha in sorted(EXPECTED_TBL_SHA256.items()):
        p = data_dir / fn
        assert p.is_file(), f"Missing CTblLib file: {p}"
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        assert got == exp_sha, f"SHA-256 mismatch for {fn}: got {got}, expected {exp_sha}"


def verify_character_table_axioms(gid: str, centralizers, order: int, csizes, chars, conj_chars, exp_order: int):
    k = len(chars)
    assert order == exp_order, f"{gid}: order {order} != expected {exp_order}"
    assert sum(csizes) == order, f"{gid}: class sizes sum != order"

    # Trivial character must be row 1 (chars[0]), and degree-square sum == order
    assert all(x == 1 for x in chars[0]), f"{gid}: row 1 (chars[0]) is not the trivial character 1_G"
    deg_sq_sum = 0
    triv_count = 0
    for i, r in enumerate(chars):
        d = r[0]
        assert isinstance(d, int) and d >= 1, f"{gid}: bad degree {d} at row {i+1}"
        deg_sq_sum += d * d
        if all(x == 1 for x in r):
            triv_count += 1
        else:
            # Non-abelian simplicity: trivial kernel on every nontrivial irrep
            assert d > 1, f"{gid}: nontrivial linear character at row {i+1}"
            for c in range(1, k):
                assert r[c] != d, f"{gid}: nontrivial kernel at row {i+1}, class {c+1}"
    assert deg_sq_sum == order, f"{gid}: sum(d^2)={deg_sq_sum} != {order}"
    assert triv_count == 1, f"{gid}: expected 1 trivial character, got {triv_count}"

    # Full exact row orthogonality (all k*(k+1)/2 pairs)
    row_pairs = 0
    for i in range(k):
        for j in range(i, k):
            ip = exact_weighted_inner_binf(csizes, chars[i], conj_chars[j])
            expected = order if i == j else 0
            assert ip == expected, f"{gid}: row orth fail ({i+1},{j+1}): {ip} != {expected}"
            row_pairs += 1

    # Full exact column orthogonality (all k*(k+1)/2 pairs)
    ones = [1] * k
    col_pairs = 0
    cols = [[chars[i][c] for i in range(k)] for c in range(k)]
    conj_cols = [[conj_chars[i][c] for i in range(k)] for c in range(k)]
    for c1 in range(k):
        for c2 in range(c1, k):
            ip = exact_weighted_inner_binf(ones, cols[c1], conj_cols[c2])
            expected = centralizers[c1] if c1 == c2 else 0
            assert ip == expected, f"{gid}: col orth fail ({c1+1},{c2+1}): {ip} != {expected}"
            col_pairs += 1

    return row_pairs, col_pairs


def fs_indicator_binf(order: int, csizes, pm2, row) -> int:
    # nu_2(chi) = (1/|G|) sum_c |C_c| * chi(g_c^2)
    s = 0
    for c, w in enumerate(csizes):
        val = row[pm2[c] - 1]
        s = cyc_add(s, cyc_mul(w, val))
    assert isinstance(s, int) and s % order == 0, f"Non-integer FS indicator sum: {s}"
    nu = s // order
    assert nu in (-1, 0, 1), f"Invalid FS indicator {nu}"
    return nu


def check_square_universal_binf(order: int, csizes, chars, conj_chars, char_vec, gid: str, label: str):
    k = len(chars)
    sq = [cyc_mul(x, x) for x in char_vec]
    mults = []
    dim_sum = 0
    for j in range(k):
        ip = exact_weighted_inner_binf(csizes, sq, conj_chars[j])
        assert ip % order == 0, f"{gid} {label}: non-integer mult at {j+1}"
        m = ip // order
        assert m >= 1, f"{gid} {label}: missed irrep chi_{j+1} (deg {chars[j][0]})"
        mults.append(m)
        dim_sum += m * chars[j][0]
    deg = char_vec[0]
    assert isinstance(deg, int) and dim_sum == deg * deg, (
        f"{gid} {label}: dim sum {dim_sum} != {deg}^2"
    )
    return mults


def check_square_universal_poly(order: int, csizes, chars_poly, conj_poly, char_vec_poly, exp_mults, gid: str, label: str):
    k = len(chars_poly)
    sq_poly = [poly_mul_pair(x, x) for x in char_vec_poly]
    for j in range(k):
        ip = exact_weighted_inner_poly(csizes, sq_poly, conj_poly[j])
        assert ip % order == 0
        m = ip // order
        assert m == exp_mults[j], f"{gid} {label} Route B mismatch at chi_{j+1}: {m} != {exp_mults[j]}"


def check_mQ1_elementary(order: int, csizes, chars, conj_chars, pm2, w_idx: int, helper_idx, gid: str):
    """Verify Theorem 2 elementary m_Q(chi) = 1 certificate (ZERO division algebra):
      - chi is rational-valued (all entries ints), nu_2(chi) = +1, universal.
      - If helper_idx is None: chi(1) is ODD -> Brauer-Speiser + m_Q | chi(1) => m_Q(chi) = 1.
      - If helper_idx is not None: chi_h is rational-valued of ODD degree (so m_Q(chi_h) = 1,
        hence chi_h^2 is afforded by a QG-module), and <chi_h^2, chi>_G is ODD
        -> Brauer-Speiser + m_Q | <chi_h^2, chi>_G => m_Q(chi) = 1.
    """
    chi = chars[w_idx]
    assert all(isinstance(x, int) for x in chi), f"{gid}: chi_{w_idx+1} is not rational-valued"
    nu = fs_indicator_binf(order, csizes, pm2, chi)
    assert nu == 1, f"{gid}: chi_{w_idx+1} has nu_2={nu} != +1"
    mults = check_square_universal_binf(order, csizes, chars, conj_chars, chi, gid, f"elem chi_{w_idx+1}")
    deg = chi[0]
    if helper_idx is None:
        assert deg % 2 == 1, f"{gid}: expected odd degree for chi_{w_idx+1}, got {deg}"
        cert = {"method": "odd_degree", "witness_idx": w_idx + 1, "degree": deg}
    else:
        h = chars[helper_idx]
        assert all(isinstance(x, int) for x in h), f"{gid}: helper chi_{helper_idx+1} not rational"
        assert h[0] % 2 == 1, f"{gid}: helper chi_{helper_idx+1} degree {h[0]} not odd"
        ip = sum(csizes[c] * (h[c] * h[c]) * chi[c] for c in range(len(chars)))
        assert ip % order == 0
        m = ip // order
        assert m % 2 == 1, f"{gid}: <chi_{helper_idx+1}^2, chi_{w_idx+1}> = {m} is even"
        cert = {
            "method": "odd_mult_in_odd_deg_rat_square",
            "witness_idx": w_idx + 1,
            "degree": deg,
            "helper_idx": helper_idx + 1,
            "helper_degree": h[0],
            "multiplicity_in_helper_sq": m,
        }
    return mults, cert


def check_mQ1_secondary(order: int, csizes, chars, conj_chars, pm2, w_idx: int, helper_idx, gid: str):
    """Secondary rational m_Q = 1 certificate: uses Lemma 6 when helper_idx is set
    (19 groups: 18 of strictly smaller degree plus 2F4(2)' chi_18) and odd degree
    alone when helper_idx is None (8 groups repeating the elementary witness)."""
    chi = chars[w_idx]
    assert all(isinstance(x, int) for x in chi), f"{gid}: sec witness chi_{w_idx+1} not rational"
    nu = fs_indicator_binf(order, csizes, pm2, chi)
    assert nu == 1, f"{gid}: sec witness chi_{w_idx+1} has nu_2={nu} != +1"
    mults = check_square_universal_binf(order, csizes, chars, conj_chars, chi, gid, f"sec chi_{w_idx+1}")
    deg = chi[0]
    if helper_idx is None:
        assert deg % 2 == 1, f"{gid}: expected odd degree for sec witness chi_{w_idx+1}, got {deg}"
        cert = {"method": "odd_degree", "witness_idx": w_idx + 1, "degree": deg}
    else:
        h = chars[helper_idx]
        assert all(isinstance(x, int) for x in h), f"{gid}: helper chi_{helper_idx+1} not rational"
        ip = sum(csizes[c] * (h[c] * h[c]) * chi[c] for c in range(len(chars)))
        assert ip % order == 0
        m = ip // order
        assert m % 2 == 1, f"{gid}: <chi_{helper_idx+1}^2, chi_{w_idx+1}> = {m} is even"
        cert = {
            "method": "odd_mult_in_rat_square",
            "witness_idx": w_idx + 1,
            "degree": deg,
            "helper_idx": helper_idx + 1,
            "helper_degree": h[0],
            "multiplicity_in_helper_sq": m,
        }
    return mults, cert


def verify_a5_miracle_lemma_and_phi_t():
    """Exact verification of the finite SL_2(4) ~= A_5 character-table identities in Lemma 8:
      1. Full character table of A_5 = SL_2(4) (exact orthogonality).
      2. 3_a * 3_b = 4 + 5 (St_{SL_2(4)} + principal series 5).
      3. All 7 exact induced-character decompositions Ind_K^{A_5}(rho) for K in {A_4, S_3}
         and all rho in Irr(K), confirming every one contains 4 or 5.
      4. Exact Weil-restriction factors Phi_0 = 2*1 + 4 and Phi_1 = Phi_2 = 5 on SL_2(4),
         so <Phi_t, 4 + 5>_{SL_2(4)} = 1 for all t in {0, 1, 2}.
    """
    # A_5 classes: 1A(1), 2A(15), 3A(20), 5A(12), 5B(12)
    cs_a5 = [1, 15, 20, 12, 12]
    assert sum(cs_a5) == 60
    phi_p = parse_expr_binf("-E(5)^2-E(5)^3")   # (1 + sqrt(5))/2
    phi_m = parse_expr_binf("-E(5)-E(5)^4")     # (1 - sqrt(5))/2
    # Verify golden ratio identities: phi_p + phi_m = 1, phi_p * phi_m = -1
    assert cyc_add(phi_p, phi_m) == 1
    assert cyc_mul(phi_p, phi_m) == -1

    a5_chars = {
        "1":  [1,  1,  1, 1, 1],
        "3a": [3, -1,  0, phi_p, phi_m],
        "3b": [3, -1,  0, phi_m, phi_p],
        "4":  [4,  0,  1, -1, -1],
        "5":  [5,  1, -1, 0, 0],
    }
    names = list(a5_chars.keys())
    for n1 in names:
        for n2 in names:
            ip = exact_weighted_inner_binf(cs_a5, a5_chars[n1], [cyc_conj(x) for x in a5_chars[n2]])
            assert ip == (60 if n1 == n2 else 0), f"A5 orth fail {n1},{n2}"

    # 3a * 3b == 4 + 5
    prod_3a3b = [cyc_mul(a5_chars["3a"][c], a5_chars["3b"][c]) for c in range(5)]
    sum_45 = [cyc_add(a5_chars["4"][c], a5_chars["5"][c]) for c in range(5)]
    assert prod_3a3b == sum_45, "3a * 3b != 4 + 5"

    # A_4 <= A_5 (order 12): classes 1A(1)->1A, 2A(3)->2A, 3A(4)->3A, 3B(4)->3A
    cs_a4 = [1, 3, 4, 4]
    a4_to_a5 = [0, 1, 2, 2]
    w3 = cyc_root(1, 3)
    w3b = cyc_root(2, 3)
    a4_chars = {
        "1":  [1,  1, 1, 1],
        "w":  [1,  1, w3, w3b],
        "w2": [1,  1, w3b, w3],
        "3":  [3, -1, 0, 0],
    }
    for n1, r1 in a4_chars.items():
        for n2, r2 in a4_chars.items():
            assert exact_weighted_inner_binf(cs_a4, r1, [cyc_conj(x) for x in r2]) == (12 if n1 == n2 else 0)
    # By Frobenius reciprocity, verify ALL 4 exact decompositions Ind_{A_4}^{A_5}(rho)
    exp_a4 = {
        "1":  {"1": 1, "3a": 0, "3b": 0, "4": 1, "5": 0},
        "w":  {"1": 0, "3a": 0, "3b": 0, "4": 0, "5": 1},
        "w2": {"1": 0, "3a": 0, "3b": 0, "4": 0, "5": 1},
        "3":  {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 1},
    }
    for rho_nm, rho in a4_chars.items():
        rho_c = [cyc_conj(x) for x in rho]
        got = {}
        for chi_nm in names:
            ip = exact_weighted_inner_binf(cs_a4, [a5_chars[chi_nm][i] for i in a4_to_a5], rho_c)
            assert ip % 12 == 0
            got[chi_nm] = ip // 12
        assert got == exp_a4[rho_nm], f"Ind_A4^A5({rho_nm}) mismatch: {got} != {exp_a4[rho_nm]}"
        assert got["4"] + got["5"] >= 1

    # S_3 <= A_5 (order 6): classes 1A(1)->1A, 2A(3)->2A, 3A(2)->3A
    cs_s3 = [1, 3, 2]
    s3_to_a5 = [0, 1, 2]
    s3_chars = {
        "1":   [1,  1,  1],
        "sgn": [1, -1,  1],
        "2":   [2,  0, -1],
    }
    for n1, r1 in s3_chars.items():
        for n2, r2 in s3_chars.items():
            assert exact_weighted_inner_binf(cs_s3, r1, r2) == (6 if n1 == n2 else 0)
    exp_s3 = {
        "1":   {"1": 1, "3a": 0, "3b": 0, "4": 1, "5": 1},
        "sgn": {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 0},
        "2":   {"1": 0, "3a": 1, "3b": 1, "4": 1, "5": 2},
    }
    for rho_nm, rho in s3_chars.items():
        got = {}
        for chi_nm in names:
            ip = exact_weighted_inner_binf(cs_s3, [a5_chars[chi_nm][i] for i in s3_to_a5], rho)
            assert ip % 6 == 0
            got[chi_nm] = ip // 6
        assert got == exp_s3[rho_nm], f"Ind_S3^A5({rho_nm}) mismatch: {got} != {exp_s3[rho_nm]}"
        assert got["4"] + got["5"] >= 1

    # Verify Phi_t(g_0) = (1/3) sum_{u in mu_3} 4^{dim ker(g_0 - u I_2)} * zeta^t(u)
    # Kernel dimensions for (u=1, u=w, u=w^2) on SL_2(4) classes (1A, 2A, 3A, 5A, 5B):
    ker_dims = [
        (2, 0, 0),  # 1A: I_2
        (1, 0, 0),  # 2A: transvection [[1,1],[0,1]]
        (0, 1, 1),  # 3A: diag(w, w^2)
        (0, 0, 0),  # 5A: irreducible
        (0, 0, 0),  # 5B: irreducible
    ]
    z_pows = [[1, 1, 1], [1, w3, w3b], [1, w3b, w3]]
    for t in (0, 1, 2):
        phi_t = []
        for kd in ker_dims:
            s = 0
            for idx_u in range(3):
                s = cyc_add(s, cyc_mul(4 ** kd[idx_u], z_pows[t][idx_u]))
            assert isinstance(s, int) and s % 3 == 0
            phi_t.append(s // 3)
        if t == 0:
            exp = [2 * a5_chars["1"][c] + a5_chars["4"][c] for c in range(5)]
        else:
            exp = a5_chars["5"]
        assert phi_t == exp, f"Phi_{t} mismatch: {phi_t} != {exp}"
        ip_45 = exact_weighted_inner_binf(cs_a5, phi_t, sum_45)
        assert ip_45 == 60, f"<Phi_{t}, 4+5> != 1: {ip_45}/60"


def verify_rank2_a2_eigenspace(gid: str, m: int, pm2, chars):
    """For G = SU_m(2) (m >= 5 odd, gcd(m, 3) = 1), verify that
      16 * <psi|_{A_2}, alpha_{rk2}>_{A_2} = psi(1) + psi(u_{rk1}) - 2*psi(u_{rk2})
    is a non-negative integer for every psi in Irr(G), and vanishes ONLY on 1_G
    and the three Weil characters (degrees (2^m - 2)/3 and (2^m + 1)/3)."""
    k = len(chars)
    d_phi = (2 ** m - 2) // 3
    d_weil_nonunip = (2 ** m + 1) // 3
    phi_idxs = [i for i in range(k) if chars[i][0] == d_phi]
    assert len(phi_idxs) == 1
    phi = chars[phi_idxs[0]]
    v_rk1 = (-(2 ** (m - 1)) - 2) // 3
    v_rk2 = (2 ** (m - 2) - 2) // 3
    c_rk1 = [c for c in range(1, k) if pm2[c] == 1 and phi[c] == v_rk1]
    c_rk2 = [c for c in range(1, k) if pm2[c] == 1 and phi[c] == v_rk2]
    assert len(c_rk1) == 1 and len(c_rk2) == 1, f"{gid}: unexpected rk1/rk2 classes {c_rk1}, {c_rk2}"
    i1, i2 = c_rk1[0], c_rk2[0]
    zeros = []
    for j in range(k):
        val = cyc_sub(cyc_add(chars[j][0], chars[j][i1]), cyc_mul(2, chars[j][i2]))
        assert isinstance(val, int) and val >= 0 and val % 16 == 0, f"{gid} chi_{j+1}: bad A2 mult {val}"
        if val == 0:
            zeros.append((j + 1, chars[j][0]))
    assert len(zeros) == 4, f"{gid}: expected exactly 4 zeros (1 + 3 Weil), got {zeros}"
    zero_degs = sorted(d for _, d in zeros)
    assert zero_degs == [1, d_phi, d_weil_nonunip, d_weil_nonunip], f"{gid}: bad zero degs {zero_degs}"
    return zeros


# ===========================================================================
# Main verification driver
# ===========================================================================

def run_all(data_dir: Path, write_json: Path | None = None, check_json: Path | None = None):
    t_start = time.monotonic()

    # 1. Verbatim CTblLib SHA-256 integrity
    verify_tbl_hashes(data_dir)
    print(f"[1/5] SHA-256 verified for all {len(EXPECTED_TBL_SHA256)} verbatim CTblLib v1.3.11 .tbl files.")

    # 2. Finite A_5 = SL_2(4) lemmas for Theorem 1 (q = 2)
    verify_a5_miracle_lemma_and_phi_t()
    print("[2/5] Verified Lemma 8 A_5 character-table identities (7/7 exact decompositions from A_4, S_3), 3_a*3_b = 4+5, and Phi_t.")

    tbl_cache = {}
    def load_tbl(fn: str) -> str:
        if fn not in tbl_cache:
            tbl_cache[fn] = (data_dir / fn).read_text(encoding="utf-8", errors="replace")
        return tbl_cache[fn]

    report = {
        "ctbllib_version": "1.3.11",
        "tbl_sha256": EXPECTED_TBL_SHA256,
        "unitary_groups": [],
        "sporadic_and_tits_groups": [],
        "totals": {},
    }

    total_row_orth = 0
    total_col_orth = 0
    total_route_b_norms = 0
    total_route_b_mults = 0
    all_conductors = set()

    # 3. Theorem 1: Unitary groups (7 exceptional + 4 non-exceptional controls)
    print(f"[3/5] Verifying {len(UNITARY_SPECS)} unitary simple groups PSU_m(q) (7 exceptional + 4 controls)...")
    for disp, gid, tfile, m, q, is_exc, hc_1, sing_1 in UNITARY_SPECS:
        t0 = time.monotonic()
        txt = load_tbl(tfile)
        cent, pm2, raw = parse_mot_raw(txt, gid)
        order, csizes, chars = decode_table_binf(cent, raw, gid)
        k = len(chars)
        conj_chars = [[cyc_conj(x) for x in r] for r in chars]

        exp_ord = psu_order(m, q)
        assert is_exc == (m >= 3 and math.gcd(m, 2 * (q + 1)) == 1)
        rp, cp = verify_character_table_axioms(gid, cent, order, csizes, chars, conj_chars, exp_ord)
        total_row_orth += rp
        total_col_orth += cp

        # Route B table decode & diagonal norms (unconditional)
        chars_p = decode_table_poly(cent, raw, gid)
        for r_p in chars_p:
            for _, n_c in r_p:
                if n_c > 1:
                    all_conductors.add(n_c)
        conj_p = [
            [(p, 1) if n == 1 else (_poly_galois(p, n, n - 1), n) for (p, n) in r]
            for r in chars_p
        ]
        for i in range(k):
            dn = exact_weighted_inner_poly(csizes, chars_p[i], conj_p[i])
            assert dn == order, f"{gid} Route B diag norm fail at {i+1}: {dn} != {order}"
            total_route_b_norms += 1

        st_deg = q ** (m * (m - 1) // 2)
        st_idxs = [i for i in range(k) if chars[i][0] == st_deg]
        assert len(st_idxs) == 1
        st_idx = st_idxs[0]
        st = chars[st_idx]
        assert all(isinstance(x, int) for x in st)
        assert fs_indicator_binf(order, csizes, pm2, st) == 1

        rec = {
            "group": disp,
            "ctbllib_id": gid,
            "m": m,
            "q": q,
            "order": order,
            "nr_classes": k,
            "is_exceptional": is_exc,
            "steinberg_idx": st_idx + 1,
            "steinberg_deg": st_deg,
        }

        if is_exc:
            d_phi = (q ** m - q) // (q + 1)
            d_weil_nu = (q ** m + 1) // (q + 1)
            phi_idxs = [i for i in range(k) if chars[i][0] == d_phi]
            assert len(phi_idxs) == 1
            phi_idx = phi_idxs[0]
            weil_nu_idxs = [i for i in range(k) if chars[i][0] == d_weil_nu]
            assert len(weil_nu_idxs) == q

            # Verify HSTZ obstruction: EVERY complex irrep fails universality!
            # (Real irreps miss phi_min; non-real irreps miss 1_G; St^2 misses ONLY phi_min.)
            for i in range(k):
                sq_i = [cyc_mul(x, x) for x in chars[i]]
                if chars[i] == conj_chars[i]:
                    assert exact_weighted_inner_binf(csizes, sq_i, conj_chars[phi_idx]) == 0, (
                        f"{gid}: real irrep chi_{i+1} unexpectedly hit phi_min!"
                    )
                else:
                    assert exact_weighted_inner_binf(csizes, sq_i, conj_chars[0]) == 0, (
                        f"{gid}: non-real irrep chi_{i+1} unexpectedly hit 1_G!"
                    )
            st2 = [x * x for x in st]
            for j in range(k):
                ip = exact_weighted_inner_binf(csizes, st2, conj_chars[j])
                if j == phi_idx:
                    assert ip == 0
                else:
                    assert ip > 0

            # Verify Theorem 1 Harish-Chandra witness tau_HC + bar(tau_HC)
            hc_idx = hc_1 - 1
            tau_hc = chars[hc_idx]
            tau_hc_c = conj_chars[hc_idx]
            assert tau_hc[0] == expected_hc_degree(m, q), f"{gid}: HC deg mismatch"
            assert tau_hc != tau_hc_c, f"{gid}: HC witness is real!"
            assert fs_indicator_binf(order, csizes, pm2, tau_hc) == 0
            hc_tb = [cyc_mul(tau_hc[c], tau_hc_c[c]) for c in range(k)]
            hc_t2 = [cyc_mul(tau_hc[c], tau_hc[c]) for c in range(k)]
            assert exact_weighted_inner_binf(csizes, hc_tb, conj_chars[phi_idx]) == 0
            hc_t2_phi_raw = exact_weighted_inner_binf(csizes, hc_t2, conj_chars[phi_idx])
            assert hc_t2_phi_raw % order == 0
            hc_t2_phi = hc_t2_phi_raw // order
            assert hc_t2_phi >= 1, f"{gid}: <tau_HC^2, phi_min> = {hc_t2_phi}"
            vr_hc = [cyc_add(tau_hc[c], tau_hc_c[c]) for c in range(k)]
            mults_hc = check_square_universal_binf(order, csizes, chars, conj_chars, vr_hc, gid, "HC V_R")

            # Galois-orbit character sum for HC witness (chi_{V_Q} = m_Q(tau) * vq_hc)
            hc_cond, hc_orb = galois_orbit_binf(tau_hc)
            vq_hc = [0] * k
            for row_o in hc_orb:
                vq_hc = [cyc_add(vq_hc[c], row_o[c]) for c in range(k)]
            assert all(isinstance(x, int) for x in vq_hc), f"{gid}: HC Q-orbit not rational"
            mults_hc_q = check_square_universal_binf(order, csizes, chars, conj_chars, vq_hc, gid, "HC Q-orbit")

            # Verify Bonus Singer-torus cuspidal witness tau_Sing + bar(tau_Sing)
            s_idx = sing_1 - 1
            tau_s = chars[s_idx]
            tau_s_c = conj_chars[s_idx]
            assert tau_s[0] == expected_singer_degree(m, q), f"{gid}: Singer deg mismatch"
            assert tau_s != tau_s_c
            assert fs_indicator_binf(order, csizes, pm2, tau_s) == 0
            s_tb = [cyc_mul(tau_s[c], tau_s_c[c]) for c in range(k)]
            s_t2 = [cyc_mul(tau_s[c], tau_s[c]) for c in range(k)]
            assert exact_weighted_inner_binf(csizes, s_tb, conj_chars[phi_idx]) == 0
            assert exact_weighted_inner_binf(csizes, s_t2, conj_chars[phi_idx]) == order  # EXACTLY 1!
            for wi in weil_nu_idxs:
                assert exact_weighted_inner_binf(csizes, s_tb, conj_chars[wi]) == order  # EXACTLY 1!
                assert exact_weighted_inner_binf(csizes, s_t2, conj_chars[wi]) == order  # EXACTLY 1!
            vr_s = [cyc_add(tau_s[c], tau_s_c[c]) for c in range(k)]
            mults_s = check_square_universal_binf(order, csizes, chars, conj_chars, vr_s, gid, "Singer V_R")
            s_cond, s_orb = galois_orbit_binf(tau_s)

            # Route B cross-check of HC V_R, HC Q-orbit sum, and Singer V_R multiplicities
            vr_hc_p = [poly_add_pair(chars_p[hc_idx][c], conj_p[hc_idx][c]) for c in range(k)]
            check_square_universal_poly(order, csizes, chars_p, conj_p, vr_hc_p, mults_hc, gid, "HC V_R")
            orb_sz_p, vq_hc_p = galois_orbit_sum_poly(chars_p[hc_idx])
            assert orb_sz_p == len(hc_orb), f"{gid}: Route B Galois orbit size {orb_sz_p} != {len(hc_orb)}"
            check_square_universal_poly(order, csizes, chars_p, conj_p, vq_hc_p, mults_hc_q, gid, "HC Q-orbit")
            vr_s_p = [poly_add_pair(chars_p[s_idx][c], conj_p[s_idx][c]) for c in range(k)]
            check_square_universal_poly(order, csizes, chars_p, conj_p, vr_s_p, mults_s, gid, "Singer V_R")
            total_route_b_mults += 3 * k

            # Extra check for q = 2: rank-2 A_2-eigenspace vanishes ONLY on {1, 3 Weil chars}
            if q == 2:
                a2_zeros = verify_rank2_a2_eigenspace(gid, m, pm2, chars)
                rec["rank2_A2_zeros"] = a2_zeros

            rec.update({
                "phi_min_idx": phi_idx + 1,
                "phi_min_deg": d_phi,
                "complex_obstruction_verified_all_k": True,
                "hc_witness": {
                    "case": "q>=3_P1" if q >= 3 else "q=2_P2",
                    "tau_idx": hc_1,
                    "tau_deg": tau_hc[0],
                    "vr_dim": 2 * tau_hc[0],
                    "t2_phi_min_mult": hc_t2_phi,
                    "vr_min_mult": min(mults_hc),
                    "conductor": hc_cond,
                    "galois_orbit_size": len(hc_orb),
                    "vq_orbit_dim": vq_hc[0],
                    "vq_orbit_min_mult": min(mults_hc_q),
                },
                "singer_witness": {
                    "tau_idx": sing_1,
                    "tau_deg": tau_s[0],
                    "vr_dim": 2 * tau_s[0],
                    "t2_phi_min_mult": 1,
                    "vr_min_mult": min(mults_s),
                    "conductor": s_cond,
                    "galois_orbit_size": len(s_orb),
                },
            })
            print(
                f"  {disp:9s} [EXC] (k={k:3d}, {time.monotonic()-t0:.2f}s): "
                f"HC chi_{hc_1} (dim V_R={2*tau_hc[0]}, |Gal|={len(hc_orb)}, min={min(mults_hc)}), "
                f"Sing chi_{sing_1} (dim V_R={2*tau_s[0]}, min={min(mults_s)}), ALL {k} C-irreps fail OK"
            )
        else:
            mults_st = check_square_universal_binf(order, csizes, chars, conj_chars, st, gid, "St")
            check_square_universal_poly(order, csizes, chars_p, conj_p, chars_p[st_idx], mults_st, gid, "St")
            total_route_b_mults += k
            rec["st_min_mult"] = min(mults_st)
            print(
                f"  {disp:9s} [CTL] (k={k:3d}, {time.monotonic()-t0:.2f}s): "
                f"St chi_{st_idx+1} (deg={st_deg}) rational & universal (min={min(mults_st)}) OK"
            )
        report["unitary_groups"].append(rec)

    # 4. Theorem 2: All 26 sporadic simple groups + Tits group 2F4(2)'
    print("[4/5] Verifying exact m_Q = 1 certificates for all 26 sporadic simple groups and the Tits group 2F4(2)'...")
    for disp, gid, tfile, exp_ord, exp_k, elem_w, elem_h, min_w, min_h, is_sp in SPORADIC_SPECS:
        t0 = time.monotonic()
        txt = load_tbl(tfile)
        cent, pm2, raw = parse_mot_raw(txt, gid)
        order, csizes, chars = decode_table_binf(cent, raw, gid)
        k = len(chars)
        assert k == exp_k, f"{disp}: k={k} != {exp_k}"
        conj_chars = [[cyc_conj(x) for x in r] for r in chars]

        rp, cp = verify_character_table_axioms(gid, cent, order, csizes, chars, conj_chars, exp_ord)
        total_row_orth += rp
        total_col_orth += cp

        # Primary elementary m_Q = 1 certificate
        mults_elem, cert_elem = check_mQ1_elementary(
            order, csizes, chars, conj_chars, pm2, elem_w - 1, (None if elem_h is None else elem_h - 1), disp
        )
        # Secondary rational m_Q = 1 certificate (18 smaller-degree Lemma 6, 1 repeating Lemma 6 for 2F4(2)', 8 repeating odd-degree)
        mults_sec, cert_sec = check_mQ1_secondary(
            order, csizes, chars, conj_chars, pm2, min_w - 1, (None if min_h is None else min_h - 1), disp
        )

        # Route B cross-check of ALL diagonal norms + BOTH witnesses + helper multiplicities (unconditional)
        chars_p = decode_table_poly(cent, raw, gid)
        for r_p in chars_p:
            for _, n_c in r_p:
                if n_c > 1:
                    all_conductors.add(n_c)
        conj_p = [
            [(p, 1) if n == 1 else (_poly_galois(p, n, n - 1), n) for (p, n) in r]
            for r in chars_p
        ]
        for i in range(k):
            dn = exact_weighted_inner_poly(csizes, chars_p[i], conj_p[i])
            assert dn == order, f"{disp} Route B diag norm fail at {i+1}"
            total_route_b_norms += 1
        check_square_universal_poly(order, csizes, chars_p, conj_p, chars_p[elem_w - 1], mults_elem, disp, "elem")
        total_route_b_mults += k
        if elem_h is not None:
            h_sq_p = [poly_mul_pair(x, x) for x in chars_p[elem_h - 1]]
            ip_hp = exact_weighted_inner_poly(csizes, h_sq_p, conj_p[elem_w - 1])
            assert ip_hp == order * cert_elem["multiplicity_in_helper_sq"], (
                f"{disp} Route B elem helper mult mismatch: {ip_hp} != {order * cert_elem['multiplicity_in_helper_sq']}"
            )
            total_route_b_mults += 1
        if min_w != elem_w:
            check_square_universal_poly(order, csizes, chars_p, conj_p, chars_p[min_w - 1], mults_sec, disp, "sec")
            total_route_b_mults += k
        if min_h is not None:
            h_sq_p = [poly_mul_pair(x, x) for x in chars_p[min_h - 1]]
            ip_hp = exact_weighted_inner_poly(csizes, h_sq_p, conj_p[min_w - 1])
            assert ip_hp == order * cert_sec["multiplicity_in_helper_sq"], (
                f"{disp} Route B sec helper mult mismatch: {ip_hp} != {order * cert_sec['multiplicity_in_helper_sq']}"
            )
            total_route_b_mults += 1

        report["sporadic_and_tits_groups"].append({
            "group": disp,
            "ctbllib_id": gid,
            "is_sporadic": is_sp,
            "order": order,
            "nr_classes": k,
            "elementary_mQ1": {**cert_elem, "min_mult": min(mults_elem)},
            "secondary_mQ1": {**cert_sec, "min_mult": min(mults_sec)},
        })
        print(
            f"  {disp:8s} (k={k:3d}, {time.monotonic()-t0:.2f}s): "
            f"elem chi_{elem_w:2d} (deg={chars[elem_w-1][0]}, {cert_elem['method']}), "
            f"sec chi_{min_w:2d} (deg={chars[min_w-1][0]}, {cert_sec['method']}) OK"
        )

    # Cross-check Phi_n(zeta_n) == 0 in B_inf for every cyclotomic conductor encountered
    sorted_conductors = sorted(all_conductors)
    for n_c in sorted_conductors:
        phi_coeffs = cyclotomic_poly(n_c)
        val = 0
        for deg, coeff in enumerate(phi_coeffs):
            if coeff:
                val = cyc_add(val, cyc_mul(coeff, cyc_root(deg, n_c)))
        assert val == 0, f"Phi_{n_c}(zeta_{n_c}) != 0 in B_inf: got {val}"

    elapsed = time.monotonic() - t_start
    n_exc = sum(1 for s in UNITARY_SPECS if s[5])
    n_ctl = sum(1 for s in UNITARY_SPECS if not s[5])
    n_sp = sum(1 for s in SPORADIC_SPECS if s[9])
    n_tits = sum(1 for s in SPORADIC_SPECS if not s[9])
    n_tot = len(UNITARY_SPECS) + len(SPORADIC_SPECS)

    assert len(EXPECTED_TBL_SHA256) == 11
    assert n_exc == 7 and n_ctl == 4 and n_sp == 26 and n_tits == 1 and n_tot == 38
    assert total_row_orth == 120229 and total_col_orth == 120229
    assert total_route_b_norms == 2213 and total_route_b_mults == 4297
    assert len(sorted_conductors) == 43, f"Expected 43 cyclotomic conductors, got {len(sorted_conductors)}"

    report["totals"] = {
        "tbl_files_sha256_checked": len(EXPECTED_TBL_SHA256),
        "unitary_exceptional_checked": n_exc,
        "unitary_controls_checked": n_ctl,
        "sporadics_checked": n_sp,
        "tits_checked": n_tits,
        "total_groups_checked": n_tot,
        "exact_row_orth_pairs": total_row_orth,
        "exact_col_orth_pairs": total_col_orth,
        "route_b_diag_norms": total_route_b_norms,
        "route_b_witness_mults": total_route_b_mults,
        "distinct_cyclotomic_conductors": len(sorted_conductors),
    }

    if write_json is not None:
        write_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    elif check_json is not None:
        assert check_json.is_file(), f"Missing shipped witness JSON: {check_json}"
        shipped = json.loads(check_json.read_text(encoding="utf-8"))
        assert shipped == json.loads(json.dumps(report)), "Shipped witnesses.json does not match recomputed report!"

    print(
        f"[5/5] all verification checks completed: {n_tot} groups, "
        f"{total_row_orth} row/col orth pairs, {total_route_b_norms} Route-B norms, "
        f"{total_route_b_mults} Route-B mults, {len(sorted_conductors)} cyclotomic conductors, 0 failures"
    )
    print(f"Elapsed: {elapsed:.2f} s")
    return report


def main():
    parser = argparse.ArgumentParser(description="Exact cyclotomic verifier for real/rational universal tensor squares.")
    parser.add_argument(
        "--data-dir",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "data" / "ctbllib",
        help="Path to verbatim CTblLib 1.3.11 .tbl files",
    )
    parser.add_argument(
        "--write-json",
        type=Path,
        default=None,
        help="Optional path to write the verified JSON witness certificate",
    )
    args = parser.parse_args()
    default_json = Path(__file__).resolve().parent / "witnesses.json"
    run_all(args.data_dir, write_json=args.write_json, check_json=default_json)


if __name__ == "__main__":
    main()
