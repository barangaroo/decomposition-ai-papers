"""Exact cyclotomic verifier for universal tensor squares of all 26 sporadic
simple groups and the Tits group 2F4(2)'.

Reads verbatim unmodified character table files from the GAP Character Table
Library (CTblLib Version 1.3.11, Thomas Breuer, 2025-05-25, GPL-3.0-or-later)
and verifies, using 100% Python standard library exact integer and rational
arithmetic (zero floating-point arithmetic in any mathematical computation):

  1. Byte-for-byte SHA-256 integrity of the 7 upstream CTblLib .tbl files.
  2. Exact group orders, class-size sums, degree-square sums, non-abelian
     simplicity (trivial kernel on every nontrivial irreducible character),
     full exact row orthogonality, and full exact column orthogonality for all
     27 groups in the canonical global Z-basis B_inf of Z[zeta_inf].
  3. An explicit rational-valued, orthogonal (Frobenius-Schur indicator +1)
     universal irreducible character chi_G for every one of the 26 sporadic
     simple groups and 2F4(2)' (plus the smaller-degree irrational universal
     witnesses for J1, J3, and 2F4(2)'), proving <chi_G^2, psi> >= 1 as an
     exact positive integer for every psi in Irr(G) with exact dimension sum
     sum_psi <chi_G^2, psi> * psi(1) == chi_G(1)^2.
  4. A second independent exact cyclotomic arithmetic implementation (sharing
     raw table block extraction from the verbatim .tbl files) using univariate
     integer polynomials modulo cyclotomic polynomials Phi_n(x) and exact
     rational Galois expectation E(zeta_n^k) = mu(d)/phi(d) (fractions.Fraction),
     cross-checking every witness multiplicity and every diagonal row norm.
  5. Exhaustive negative tests (trivial characters and non-universal nontrivial
     characters) and 9 adversarial mutation tests confirming every check fails
     for its intended reason on corrupted inputs.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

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
# Provenance: verbatim CTblLib 1.3.11 .tbl files (2025-05-25, GPL-3.0-or-later)
# Tarball: ctbllib-1.3.11.tar.gz
# Tarball SHA-256: f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434
# ---------------------------------------------------------------------------

EXPECTED_TBL_SHA256 = {
    "ctomathi.tbl": "8a4c1d706cfca4d58975b056c935d83be305fbabfb05b4f147df26b8df8c9a96",
    "ctoconja.tbl": "949d710a6146064f0c4336cbc61edf70f10ab2ac4cc14df84ce9f2e0e1ea9a7d",
    "ctofisc1.tbl": "60cbbc37c9042af8f9c19b402556ec85ce604d1042f3dab5ece61bf75259086b",
    "ctofisc2.tbl": "db8a850f2870b7ee3a8e40800fc2719aee2761ba8efa63d5a03a7a3887e7b577",
    "ctospora.tbl": "39854ca05e13eecbb1d2c60872d8de4d77b0a1d26c3da5b64767fdd442289a09",
    "ctomonst.tbl": "e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f",
    "ctotwis1.tbl": "c98913edec288dfcc671ea20a1beb48099ed63595fd1cc5e871b447db96fc8c2",
}

# Tuple: (display_name, ctbllib_id, tbl_file, expected_order, expected_nr_classes,
#         expected_rat_witness_idx_1based, expected_min_deg_witness_idx_1based, is_sporadic)
GROUP_SPECS = [
    ("M11",     "M11",     "ctomathi.tbl", 2**4 * 3**2 * 5 * 11,                                                          10,   8,  8, True),
    ("M12",     "M12",     "ctomathi.tbl", 2**6 * 3**3 * 5 * 11,                                                          15,   7,  7, True),
    ("M22",     "M22",     "ctomathi.tbl", 2**7 * 3**2 * 5 * 7 * 11,                                                      12,   6,  6, True),
    ("M23",     "M23",     "ctomathi.tbl", 2**7 * 3**2 * 5 * 7 * 11 * 23,                                                 17,  16, 16, True),
    ("M24",     "M24",     "ctomathi.tbl", 2**10 * 3**3 * 5 * 7 * 11 * 23,                                                26,  18, 18, True),
    ("J1",      "J1",      "ctoconja.tbl", 2**3 * 3 * 5 * 7 * 11 * 19,                                                    15,   4,  2, True),
    ("J2",      "J2",      "ctoconja.tbl", 2**7 * 3**3 * 5**2 * 7,                                                        21,  10, 10, True),
    ("J3",      "J3",      "ctoconja.tbl", 2**7 * 3**5 * 5 * 17 * 19,                                                     21,   9,  7, True),
    ("J4",      "J4",      "ctoconja.tbl", 2**21 * 3**3 * 5 * 7 * 11**3 * 23 * 29 * 31 * 37 * 43,                         62,  21, 21, True),
    ("Co1",     "Co1",     "ctoconja.tbl", 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23,                                    101,  29, 29, True),
    ("Co2",     "Co2",     "ctoconja.tbl", 2**18 * 3**6 * 5**3 * 7 * 11 * 23,                                             60,  25, 25, True),
    ("Co3",     "Co3",     "ctoconja.tbl", 2**10 * 3**7 * 5**3 * 7 * 11 * 23,                                             42,  23, 23, True),
    ("Fi22",    "Fi22",    "ctofisc1.tbl", 2**17 * 3**9 * 5**2 * 7 * 11 * 13,                                             65,  17, 17, True),
    ("Fi23",    "Fi23",    "ctofisc2.tbl", 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23,                                  98,  20, 20, True),
    ("Fi24'",   "F3+",     "ctofisc2.tbl", 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29,                         108,  20, 20, True),
    ("HS",      "HS",      "ctospora.tbl", 2**9 * 3**2 * 5**3 * 7 * 11,                                                   24,  10, 10, True),
    ("McL",     "McL",     "ctospora.tbl", 2**7 * 3**6 * 5**3 * 7 * 11,                                                   24,   9,  9, True),
    ("He",      "He",      "ctospora.tbl", 2**10 * 3**3 * 5**2 * 7**3 * 17,                                               33,  12, 12, True),
    ("Ru",      "Ru",      "ctospora.tbl", 2**14 * 3**3 * 5**3 * 7 * 13 * 29,                                             36,  10, 10, True),
    ("Suz",     "Suz",     "ctospora.tbl", 2**13 * 3**7 * 5**2 * 7 * 11 * 13,                                             43,   9,  9, True),
    ("ON",      "ON",      "ctospora.tbl", 2**9 * 3**4 * 5 * 7**3 * 11 * 19 * 31,                                         30,   2,  2, True),
    ("HN",      "HN",      "ctospora.tbl", 2**14 * 3**6 * 5**6 * 7 * 11 * 19,                                             54,  18, 18, True),
    ("Ly",      "Ly",      "ctospora.tbl", 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67,                                    53,  12, 12, True),
    ("Th",      "Th",      "ctospora.tbl", 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31,                                    48,  20, 20, True),
    ("B",       "B",       "ctomonst.tbl", 2**41 * 3**13 * 5**6 * 7**2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,               184,  27, 27, True),
    ("M",       "M",       "ctomonst.tbl", 2**46 * 3**20 * 5**9 * 7**6 * 11**2 * 13**3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71, 194, 31, 31, True),
    ("2F4(2)'", "2F4(2)'", "ctotwis1.tbl", 2**11 * 3**3 * 5**2 * 13,                                                      22,  18, 12, False),
]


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
    """Reduce exp(2*pi*i * num / den) into the global Z-basis B_inf of Z[zeta_inf].

    For every prime p, B_p^{(e)} = { exp(2*pi*i * a/p^e) : 0 <= a < (p-1)*p^(e-1) }
    forms a nested Z-basis of Z[zeta_{p^e}] (size phi(p^e)) with 1 in B_p^{(0)}.
    Since the fields Q(zeta_{p^e}) have coprime discriminants, the tensor product
    B_N = bigotimes_{p | N} B_p^{(v_p(N))} is a Z-basis of Z[zeta_N] satisfying
    B_N subset B_M whenever N | M, so B_inf = union_N B_N is a global Z-basis of
    Z[zeta_inf] with 1 indexed uniquely by (0, 1).
    """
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
    """Exact sum_c weights[c] * row_a[c] * row_b_conj[c] in B_inf.
    Asserts all non-rational basis coordinates cancel identically to 0."""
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


# ===========================================================================
# ROUTE B: Independent exact univariate polynomial arithmetic mod Phi_n(x)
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
    """Exact integer polynomial division a / b assuming b is monic."""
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
    """Compute exact Phi_n(x) in Z[x] from scratch by exact monic division."""
    assert n >= 1
    # x^n - 1
    num = [0] * (n + 1)
    num[0] = -1
    num[n] = 1
    den = (1,)
    for d in range(1, n):
        if n % d == 0:
            den = _poly_mul(den, cyclotomic_poly(d))
    q, rem = _poly_divmod_monic(tuple(num), den)
    assert rem == (0,), f"Nonzero remainder computing Phi_{n}"
    assert len(q) - 1 == euler_phi(n) and q[-1] == 1
    return q


def _poly_add_mod(a, b, mod_poly):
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
    prod = _poly_mul(a, b)
    _, rem = _poly_divmod_monic(prod, mod_poly)
    return rem


def _poly_x_pow_mod(exp: int, order: int, mod_poly):
    e = exp % order
    p = [0] * (e + 1)
    p[e] = 1
    _, rem = _poly_divmod_monic(tuple(p), mod_poly)
    return rem


def _poly_embed(poly, n_from: int, n_to: int):
    """Embed element of Z[x]/(Phi_{n_from}(x)) into Z[x]/(Phi_{n_to}(x))."""
    assert n_to % n_from == 0
    if n_from == n_to:
        return poly
    step = n_to // n_from
    mod_to = cyclotomic_poly(n_to)
    res = (0,)
    for deg, coeff in enumerate(poly):
        if coeff:
            term = _poly_x_pow_mod(deg * step, n_to, mod_to)
            scaled = tuple(coeff * v for v in term)
            res = _poly_add_mod(res, scaled, mod_to)
    return res


def _poly_galois(poly, n: int, k: int):
    """Apply sigma_k: x -> x^k on Z[x]/(Phi_n(x)) with gcd(k, n) == 1."""
    assert math.gcd(k, n) == 1
    mod_poly = cyclotomic_poly(n)
    res = (0,)
    for deg, coeff in enumerate(poly):
        if coeff:
            term = _poly_x_pow_mod(deg * k, n, mod_poly)
            scaled = tuple(coeff * v for v in term)
            res = _poly_add_mod(res, scaled, mod_poly)
    return res


def _poly_galois_expectation(poly, n: int) -> Fraction:
    """Exact rational average (1/phi(n)) * Tr_{Q(zeta_n)/Q}(poly(zeta_n)).
    Uses E(zeta_n^k) = mu(d)/phi(d) where d = n / gcd(n, k)."""
    total = Fraction(0)
    for deg, coeff in enumerate(poly):
        if coeff:
            d = n // math.gcd(n, deg)
            m = mobius_mu(d)
            if m:
                total += Fraction(coeff * m, euler_phi(d))
    return total


# ===========================================================================
# Shared GAP MOT tokenizer & recursive-descent expression parser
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
    """Independent parser directly into (poly_tuple, conductor_n) in Z[x]/(Phi_n(x))."""
    s = expr_str.strip()
    if s and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())):
        return (int(s),), 1

    # Compute lcm of all E(m) appearing in this expression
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
                val = _poly_add_mod(val, parse_term(), mod_poly)
            elif t == ("OP", "-"):
                consume()
                val = _poly_add_mod(val, _poly_neg(parse_term()), mod_poly)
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


# ---------------------------------------------------------------------------
# GAP MOT block extraction & table loading
# ---------------------------------------------------------------------------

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
    if keep_empty or tail or not items:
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
        assert c > 0 and order % c == 0, f"{gid}: centralizer {c} does not divide {order}"
        class_sizes.append(order // c)
    assert sum(class_sizes) == order, f"{gid}: class size sum mismatch"

    cache = {}
    def parse_cached(tok: str):
        val = cache.get(tok)
        if val is None:
            val = parse_expr_binf(tok)
            cache[tok] = val
        return val

    chars = []
    conductors_seen = set()
    for row_str in raw_rows:
        m = GALOIS_RE.match(row_str)
        if m:
            src_idx = int(m.group(1)) - 1
            gal_k = int(m.group(2))
            assert 0 <= src_idx < len(chars), f"{gid}: invalid GALOIS ref {src_idx + 1}"
            chars.append([cyc_galois(x, gal_k) for x in chars[src_idx]])
        else:
            for e_str in E_ORDER_RE.findall(row_str):
                conductors_seen.add(int(e_str))
            entries = split_top_seq(row_str)
            assert len(entries) == k, f"{gid}: row len {len(entries)} != {k}"
            chars.append([parse_cached(tok) for tok in entries])

    return order, class_sizes, chars, conductors_seen


def decode_table_poly(raw_rows, k: int, gid: str):
    """Independent Route B decoder directly into (poly, conductor_n) per entry."""
    cache = {}
    def parse_cached(tok: str):
        val = cache.get(tok)
        if val is None:
            val = parse_expr_poly(tok)
            cache[tok] = val
        return val

    poly_chars = []
    for row_str in raw_rows:
        m = GALOIS_RE.match(row_str)
        if m:
            src_idx = int(m.group(1)) - 1
            gal_k = int(m.group(2))
            assert 0 <= src_idx < len(poly_chars)
            src_row = poly_chars[src_idx]
            poly_chars.append([
                (p, 1) if n == 1 else (_poly_galois(p, n, gal_k), n)
                for p, n in src_row
            ])
        else:
            entries = split_top_seq(row_str)
            assert len(entries) == k
            poly_chars.append([parse_cached(tok) for tok in entries])
    return poly_chars


# ---------------------------------------------------------------------------
# Table self-checks & witness verification helpers
# ---------------------------------------------------------------------------

def check_table_axioms(gid: str, order: int, centralizers, class_sizes, chars, require_simple: bool = True):
    k = len(chars)
    degs = [row[0] for row in chars]
    assert all(isinstance(d, int) and d > 0 and order % d == 0 for d in degs), f"{gid}: invalid degree"
    assert sum(d * d for d in degs) == order, f"{gid}: sum chi(1)^2 != |G|"

    if require_simple:
        assert all(x == 1 for x in chars[0]), f"{gid}: row 1 is not trivial character"
        for i in range(1, k):
            d = degs[i]
            assert d > 1, f"{gid}: nontrivial linear character at row {i + 1}"
            for c in range(1, k):
                assert chars[i][c] != d, f"{gid}: nontrivial kernel class {c + 1} in row {i + 1}"

    conj_chars = [[cyc_conj(x) for x in row] for row in chars]

    # Full exact row orthogonality (all 1 <= i <= j <= k)
    for i in range(k):
        ri = chars[i]
        for j in range(i, k):
            ip = exact_weighted_inner_binf(class_sizes, ri, conj_chars[j])
            expected = order if i == j else 0
            assert ip == expected, f"{gid}: row orthogonality fail ({i + 1},{j + 1}): {ip} != {expected}"

    # Full exact column orthogonality (all 1 <= c1 <= c2 <= k)
    cols = [[chars[i][c] for i in range(k)] for c in range(k)]
    conj_cols = [[conj_chars[i][c] for i in range(k)] for c in range(k)]
    ones = [1] * k
    for c1 in range(k):
        for c2 in range(c1, k):
            ip = exact_weighted_inner_binf(ones, cols[c1], conj_cols[c2])
            expected = centralizers[c1] if c1 == c2 else 0
            assert ip == expected, f"{gid}: column orthogonality fail ({c1 + 1},{c2 + 1}): {ip} != {expected}"

    return degs, conj_chars


def verify_witness_binf(gid: str, order: int, class_sizes, chars, conj_chars, degs, witness_idx_1based: int):
    """Exact verification of <chi^2, psi> for all psi in Irr(G).
    Asserts all multiplicities are exact positive integers >= 1 and returns exact list."""
    w0 = witness_idx_1based - 1
    k = len(chars)
    chi = chars[w0]
    sq_row = [cyc_mul(x, x) for x in chi]
    mults = []
    dim_sum = 0
    for j in range(k):
        s = exact_weighted_inner_binf(class_sizes, sq_row, conj_chars[j])
        assert s % order == 0, f"{gid}: non-integer multiplicity at psi_{j + 1}"
        m = s // order
        assert m >= 1, f"{gid}: witness chi_{witness_idx_1based} misses psi_{j + 1} (mult={m})"
        mults.append(m)
        dim_sum += m * degs[j]
    assert mults[0] == 1, f"{gid}: <chi^2, 1_G> = {mults[0]} != 1"
    assert dim_sum == degs[w0] * degs[w0], f"{gid}: dimension sum mismatch"
    return mults


def count_missing_constituents_binf(order: int, class_sizes, chars, conj_chars, idx_1based: int):
    w0 = idx_1based - 1
    k = len(chars)
    sq_row = [cyc_mul(x, x) for x in chars[w0]]
    zeros = 0
    min_m = None
    for j in range(k):
        s = exact_weighted_inner_binf(class_sizes, sq_row, conj_chars[j])
        assert s % order == 0
        m = s // order
        assert m >= 0
        if m == 0:
            zeros += 1
        if min_m is None or m < min_m:
            min_m = m
    return min_m, zeros


def verify_route_b_group(gid: str, order: int, class_sizes, poly_chars, witness_indices_1based, expected_mults_map):
    """Independent Route B check via Z[x]/(Phi_{N_c}(x)) + Ramanujan Galois trace."""
    k = len(poly_chars)
    # 1. Recompute all k diagonal row norms <chi_i, chi_i> = 1
    for i in range(k):
        acc = Fraction(0)
        row = poly_chars[i]
        for c in range(k):
            p, n = row[c]
            if p == (0,):
                continue
            if n == 1:
                acc += class_sizes[c] * p[0] * p[0]
            else:
                p_conj = _poly_galois(p, n, n - 1)
                prod = _poly_mul_mod(p, p_conj, cyclotomic_poly(n))
                acc += class_sizes[c] * _poly_galois_expectation(prod, n)
        assert acc == Fraction(order), f"{gid}: Route B norm fail at chi_{i + 1}: {acc} != {order}"

    # 2. Recompute all witness tensor-square multiplicities <chi_G^2, psi_j>
    checked_mults = 0
    for w_idx in witness_indices_1based:
        chi_row = poly_chars[w_idx - 1]
        expected_mults = expected_mults_map[w_idx]
        # Precompute chi^2 in Z[x]/(Phi_{n_c}(x))
        sq_poly = []
        for p, n in chi_row:
            if n == 1:
                sq_poly.append(((p[0] * p[0],), 1))
            else:
                sq_poly.append((_poly_mul_mod(p, p, cyclotomic_poly(n)), n))

        for j in range(k):
            psi_row = poly_chars[j]
            acc = Fraction(0)
            for c in range(k):
                p1, n1 = sq_poly[c]
                p2, n2 = psi_row[c]
                if p1 == (0,) or p2 == (0,):
                    continue
                if n1 == 1 and n2 == 1:
                    acc += class_sizes[c] * p1[0] * p2[0]
                else:
                    n_lcm = n1 * n2 // math.gcd(n1, n2)
                    mod_p = cyclotomic_poly(n_lcm)
                    e1 = _poly_embed(p1, n1, n_lcm)
                    e2 = _poly_embed(p2, n2, n_lcm)
                    e2_conj = _poly_galois(e2, n_lcm, n_lcm - 1) if n_lcm > 1 else e2
                    prod = _poly_mul_mod(e1, e2_conj, mod_p)
                    acc += class_sizes[c] * _poly_galois_expectation(prod, n_lcm)
            assert acc.denominator == 1 and acc.numerator % order == 0, (
                f"{gid}: Route B non-integer multiplicity for chi_{w_idx}^2, psi_{j + 1}: {acc}"
            )
            m_b = acc.numerator // order
            assert m_b == expected_mults[j], (
                f"{gid}: Route B mismatch chi_{w_idx}^2, psi_{j + 1}: {m_b} != {expected_mults[j]}"
            )
            checked_mults += 1
    return checked_mults


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256_all(data_dir: Path, expected_hashes: dict):
    for fname, exp_hex in expected_hashes.items():
        fpath = data_dir / fname
        assert fpath.is_file(), f"Missing CTblLib table file: {fname}"
        got_hex = sha256_file(fpath)
        assert got_hex == exp_hex, f"SHA-256 mismatch for {fname}: {got_hex} != {exp_hex}"


def assert_orthogonal_indicator(gid: str, order: int, class_sizes, chi, pm2):
    """Compute the exact Frobenius-Schur indicator nu_2(chi) from powermap[2] and assert nu_2 == +1."""
    k = len(class_sizes)
    assert len(chi) == k and len(pm2) == k
    fs_num = sum(class_sizes[c] * chi[pm2[c] - 1] for c in range(k))
    assert fs_num % order == 0, f"{gid}: non-integer Frobenius-Schur numerator {fs_num}"
    fs_ind = fs_num // order
    assert fs_ind == 1, f"{gid}: witness character is not orthogonal (nu_2 = {fs_ind} != +1)"
    return fs_ind


# ---------------------------------------------------------------------------
# Adversarial mutation test suite (all 9 mutations MUST fail with AssertionError)
# ---------------------------------------------------------------------------

def expect_assertion_failure(label: str, fn, expected_substr: str = ""):
    try:
        fn()
    except AssertionError as exc:
        if expected_substr:
            assert expected_substr in str(exc), (
                f"Mutation {label} failed with unexpected AssertionError: {exc!r} (expected {expected_substr!r})"
            )
        return label
    raise RuntimeError(f"Mutation test FAILED to reject corrupted input: {label}")


def run_adversarial_mutations(data_dir: Path, tbl_texts: dict, loaded_tables: dict, loaded_pm2: dict):
    rejected = []

    # Mutation 1: perturb a single integer character entry in M11
    def mut1():
        order, cents, csizes, chars = loaded_tables["M11"]
        bad = [list(r) for r in chars]
        bad[7][1] = cyc_add(bad[7][1], 1)
        check_table_axioms("M11_mut1", order, cents, csizes, bad)
    rejected.append(
        expect_assertion_failure(
            "M11 integer entry +1 -> row orthogonality rejects",
            mut1,
            expected_substr="row orthogonality fail",
        )
    )

    # Mutation 2: perturb a single irrational E(11) entry in M11
    def mut2():
        order, cents, csizes, chars = loaded_tables["M11"]
        bad = [list(r) for r in chars]
        bad[5][8] = cyc_add(bad[5][8], cyc_root(1, 11))
        check_table_axioms("M11_mut2", order, cents, csizes, bad)
    rejected.append(
        expect_assertion_failure(
            "M11 irrational entry +E(11) -> non-rational residual rejects",
            mut2,
            expected_substr="Non-rational cyclotomic residual",
        )
    )

    # Mutation 3: perturb a single irrational E(119) entry in Monster M
    def mut3():
        order, cents, csizes, chars = loaded_tables["M"]
        bad = [list(r) for r in chars]
        # Find an entry with E(119) (column 193, 0-based 192)
        bad_row = None
        for r_idx, row in enumerate(bad):
            if not isinstance(row[192], int):
                bad_row = r_idx
                break
        assert bad_row is not None
        bad[bad_row][192] = cyc_add(bad[bad_row][192], cyc_root(1, 119))
        # Check exact inner product of bad[bad_row] with itself
        conj_r = [cyc_conj(x) for x in bad[bad_row]]
        ip = exact_weighted_inner_binf(csizes, bad[bad_row], conj_r)
        assert ip == order, f"M_mut3: norm mismatch {ip} != {order}"
    rejected.append(
        expect_assertion_failure(
            "Monster M irrational col-193 +E(119) -> non-rational residual rejects",
            mut3,
            expected_substr="Non-rational cyclotomic residual",
        )
    )

    # Mutation 4: halve a centralizer order in M24 (still divides |M24|, so divisibility passes
    # and the class-size sum check fails specifically).
    def mut4():
        cents, _, raw_rows = parse_mot_raw(tbl_texts["ctomathi.tbl"], "M24")
        bad_cents = list(cents)
        assert bad_cents[1] % 2 == 0 and bad_cents[0] % (bad_cents[1] // 2) == 0
        bad_cents[1] = bad_cents[1] // 2
        decode_table_binf(bad_cents, raw_rows, "M24_mut4")
    rejected.append(
        expect_assertion_failure(
            "M24 centralizer //2 -> class-size sum rejects",
            mut4,
            expected_substr="class size sum mismatch",
        )
    )

    # Mutation 5: perturb a GALOIS automorphism index in J3
    def mut5():
        cents, _, raw_rows = parse_mot_raw(tbl_texts["ctoconja.tbl"], "J3")
        bad_rows = list(raw_rows)
        replaced = False
        for i, r in enumerate(bad_rows):
            m = GALOIS_RE.match(r)
            if m:
                src = int(m.group(1))
                bad_rows[i] = f"[GALOIS,[{src},1]]"  # identity instead of conjugate
                replaced = True
                break
        assert replaced
        order, csizes, chars, _ = decode_table_binf(cents, bad_rows, "J3_mut5")
        check_table_axioms("J3_mut5", order, cents, csizes, chars)
    rejected.append(
        expect_assertion_failure(
            "J3 corrupted GALOIS index -> row orthogonality rejects",
            mut5,
            expected_substr="row orthogonality fail",
        )
    )

    # Mutation 6: pass non-universal Monster character chi_2 (deg 196883) as witness
    def mut6():
        order, cents, csizes, chars = loaded_tables["M"]
        degs = [r[0] for r in chars]
        conj_chars = [[cyc_conj(x) for x in r] for r in chars]
        verify_witness_binf("M_mut6", order, csizes, chars, conj_chars, degs, 2)
    rejected.append(
        expect_assertion_failure(
            "Monster M non-universal chi_2 (deg 196883) -> witness check rejects",
            mut6,
            expected_substr="misses psi_",
        )
    )

    # Mutation 7: valid non-simple direct-product table M11 x M11 passes all table/orthogonality
    # axioms (require_simple=False) and is rejected specifically by the simplicity kernel check.
    def mut7():
        order1, cents1, csizes1, chars1 = loaded_tables["M11"]
        k1 = len(chars1)
        order2 = order1 * order1
        cents2 = [cents1[a] * cents1[b] for a in range(k1) for b in range(k1)]
        csizes2 = [csizes1[a] * csizes1[b] for a in range(k1) for b in range(k1)]
        chars2 = [
            [cyc_mul(chars1[i][a], chars1[j][b]) for a in range(k1) for b in range(k1)]
            for i in range(k1)
            for j in range(k1)
        ]
        # Confirm every non-simplicity axiom (order, degree sum, full row & col orthogonality) passes!
        check_table_axioms("M11xM11_axioms", order2, cents2, csizes2, chars2, require_simple=False)
        # Now enforce simplicity: must fail specifically on nontrivial kernel class.
        check_table_axioms("M11xM11_simple", order2, cents2, csizes2, chars2, require_simple=True)
    rejected.append(
        expect_assertion_failure(
            "Non-simple M11 x M11 (passes table axioms) -> simplicity kernel check rejects",
            mut7,
            expected_substr="nontrivial kernel class",
        )
    )

    # Mutation 8: corrupted SHA-256 digest for ctomonst.tbl
    def mut8():
        bad_hashes = dict(EXPECTED_TBL_SHA256)
        bad_hashes["ctomonst.tbl"] = "0" * 64
        verify_sha256_all(data_dir, bad_hashes)
    rejected.append(expect_assertion_failure("Corrupted ctomonst.tbl SHA-256 -> integrity check rejects", mut8, expected_substr="SHA-256 mismatch"))

    # Mutation 9: negated rational witness character in M11 gives nu_2 = -1 -> orthogonality check rejects
    def mut9():
        order, _, csizes, chars = loaded_tables["M11"]
        neg_chi = [-x for x in chars[7]]
        assert_orthogonal_indicator("M11_mut9", order, csizes, neg_chi, loaded_pm2["M11"])
    rejected.append(
        expect_assertion_failure(
            "M11 negated witness (nu_2 = -1) -> orthogonal indicator check rejects",
            mut9,
            expected_substr="not orthogonal",
        )
    )

    assert len(rejected) == 9
    return rejected


# ---------------------------------------------------------------------------
# Main verification pipeline
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(
        description="Exact cyclotomic verifier for all 26 sporadic simple groups + 2F4(2)'."
    )
    parser.add_argument(
        "--data-dir",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "data" / "ctbllib",
        help="Directory containing verbatim CTblLib 1.3.11 .tbl files.",
    )
    parser.add_argument(
        "--write-json",
        type=Path,
        default=None,
        help="Optional path to write machine-readable verified witness JSON.",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()

    # Check 0: Mandatory byte-for-byte SHA-256 integrity of all 7 CTblLib 1.3.11 .tbl files
    verify_sha256_all(args.data_dir, EXPECTED_TBL_SHA256)

    tbl_texts = {
        fname: (args.data_dir / fname).read_text(encoding="utf-8")
        for fname in EXPECTED_TBL_SHA256
    }

    all_conductors = set()
    loaded_tables = {}
    loaded_pm2 = {}
    summary_rows = []
    total_orth_pairs = 0
    total_route_b_mults = 0
    total_route_b_norms = 0
    total_trivial_neg = 0
    total_nontriv_neg = 0

    print("Exact Cyclotomic Verification: All 26 Sporadic Simple Groups + Tits Group 2F4(2)'")
    print("Source: GAP CTblLib Version 1.3.11 (2025-05-25, GPL-3.0-or-later), verbatim .tbl SHA-256 verified")
    print("-" * 124)
    print(
        f"{'Group':8s} {'k':>4s} {'#Univ':>5s} {'#RatU':>5s} "
        f"{'RatIdx':>6s} {'FS':>3s} {'WitnessDegree':>21s} "
        f"{'MinM':>4s} {'MinNT':>6s} {'MaxMult':>26s} {'MinAny':>12s}"
    )
    print("-" * 124)

    for (
        disp_name,
        ct_id,
        fname,
        exp_order,
        exp_k,
        exp_rat_idx,
        exp_min_idx,
        is_sporadic,
    ) in GROUP_SPECS:
        cents, pm2, raw_rows = parse_mot_raw(tbl_texts[fname], ct_id)
        order, class_sizes, chars, conductors = decode_table_binf(cents, raw_rows, ct_id)
        all_conductors.update(conductors)

        # Exact group identity assertions
        assert order == exp_order, f"{disp_name}: |G|={order} != expected {exp_order}"
        k = len(chars)
        assert k == exp_k, f"{disp_name}: k={k} != expected {exp_k}"
        assert len(pm2) == k, f"{disp_name}: powermap[2] len mismatch"
        assert all(1 <= p <= k for p in pm2), f"{disp_name}: powermap[2] out of range"

        # Full exact axioms: degree sum, simplicity, row & column orthogonality
        degs, conj_chars = check_table_axioms(disp_name, order, cents, class_sizes, chars, require_simple=True)
        total_orth_pairs += k * (k + 1) // 2
        loaded_tables[disp_name] = (order, cents, csizes := class_sizes, chars)
        loaded_pm2[disp_name] = pm2

        # Exhaustive classification of ALL universal irreps of G
        sum_degs = sum(degs)
        univ_all = []
        univ_rat = []
        nontriv_non_univ_real = []
        nontriv_non_univ_nonreal = []
        for i in range(k):
            if i == 0:
                min_m0, zeros0 = count_missing_constituents_binf(order, class_sizes, chars, conj_chars, 1)
                assert min_m0 == 0 and zeros0 == k - 1, f"{disp_name}: trivial char check failed"
                total_trivial_neg += 1
                continue
            if chars[i] != conj_chars[i]:
                # Non-real character cannot contain trivial character in chi^2
                min_mc, zerosc = count_missing_constituents_binf(order, class_sizes, chars, conj_chars, i + 1)
                assert min_mc == 0 and zerosc >= 1
                nontriv_non_univ_nonreal.append((i + 1, degs[i], zerosc))
                continue
            if degs[i] * degs[i] < sum_degs:
                min_ms, zeross = count_missing_constituents_binf(order, class_sizes, chars, conj_chars, i + 1)
                assert min_ms == 0 and zeross >= 1
                nontriv_non_univ_real.append((i + 1, degs[i], zeross))
                continue
            min_mi, zerosi = count_missing_constituents_binf(order, class_sizes, chars, conj_chars, i + 1)
            if zerosi == 0:
                assert min_mi == 1
                is_rat = all(isinstance(x, int) for x in chars[i])
                univ_all.append((degs[i], i + 1, is_rat))
                if is_rat:
                    univ_rat.append((degs[i], i + 1))
            else:
                nontriv_non_univ_real.append((i + 1, degs[i], zerosi))

        univ_all.sort()
        univ_rat.sort()
        assert len(univ_rat) >= 1, f"{disp_name}: no rational universal character"
        assert univ_rat[0][1] == exp_rat_idx, f"{disp_name}: min rat idx {univ_rat[0][1]} != {exp_rat_idx}"
        assert univ_all[0][1] == exp_min_idx, f"{disp_name}: min any idx {univ_all[0][1]} != {exp_min_idx}"

        # Explicit witness exact verification (Route A: B_inf)
        rat_chi = chars[exp_rat_idx - 1]
        assert all(isinstance(x, int) for x in rat_chi), f"{disp_name}: witness chi_{exp_rat_idx} not rational"
        fs_ind = assert_orthogonal_indicator(disp_name, order, class_sizes, rat_chi, pm2)

        rat_mults = verify_witness_binf(disp_name, order, class_sizes, chars, conj_chars, degs, exp_rat_idx)
        min_mult = min(rat_mults)
        min_nontriv_mult = min(rat_mults[1:])
        max_mult = max(rat_mults)
        assert min_mult == 1

        witness_indices_to_crosscheck = [exp_rat_idx]
        expected_mults_map = {exp_rat_idx: rat_mults}
        min_any_str = "same"
        if exp_min_idx != exp_rat_idx:
            min_mults = verify_witness_binf(disp_name, order, class_sizes, chars, conj_chars, degs, exp_min_idx)
            assert min(min_mults) == 1
            witness_indices_to_crosscheck.append(exp_min_idx)
            expected_mults_map[exp_min_idx] = min_mults
            min_any_str = f"chi_{exp_min_idx}({degs[exp_min_idx - 1]})"

        # Negative nontrivial test assertion (exact per-group structure)
        if disp_name == "J1":
            # All 14 nontrivial irreps of J1 are real and universal; only trivial char fails
            assert len(univ_all) == k - 1 and len(nontriv_non_univ_real) == 0 and len(nontriv_non_univ_nonreal) == 0
            neg_nontriv_desc = "none (all 14 nontrivial irreps are universal)"
        elif disp_name == "ON":
            # chi_2 (deg 10944) is universal; chi_3 (deg 13376, non-real) fails
            assert len(nontriv_non_univ_real) == 0 and len(nontriv_non_univ_nonreal) == 4
            assert nontriv_non_univ_nonreal[0][0] == 3
            neg_nontriv_desc = f"chi_3 (deg {degs[2]}, non-real, {nontriv_non_univ_nonreal[0][2]} missing)"
            total_nontriv_neg += 1
        else:
            # Smallest nontrivial irrep chi_2 fails universality
            min_m2, zeros2 = count_missing_constituents_binf(order, class_sizes, chars, conj_chars, 2)
            assert min_m2 == 0 and zeros2 >= 1, f"{disp_name}: expected chi_2 to fail universality"
            neg_nontriv_desc = f"chi_2 (deg {degs[1]}, {zeros2} missing)"
            total_nontriv_neg += 1

        # Independent Route B cross-check: Z[x]/(Phi_n(x)) + Ramanujan Galois trace
        poly_chars = decode_table_poly(raw_rows, k, ct_id)
        checked_b = verify_route_b_group(
            disp_name, order, class_sizes, poly_chars, witness_indices_to_crosscheck, expected_mults_map
        )
        total_route_b_mults += checked_b
        total_route_b_norms += k

        print(
            f"{disp_name:8s} {k:4d} {len(univ_all):5d} {len(univ_rat):5d} "
            f"{exp_rat_idx:6d} {fs_ind:+3d} {degs[exp_rat_idx - 1]:21d} "
            f"{min_mult:4d} {min_nontriv_mult:6d} {max_mult:26d} {min_any_str:>12s}",
            flush=True,
        )

        summary_rows.append(
            {
                "group": disp_name,
                "ctbllib_id": ct_id,
                "tbl_file": fname,
                "is_sporadic": is_sporadic,
                "order": str(order),
                "nr_classes": k,
                "nr_universal_all": len(univ_all),
                "nr_universal_rational": len(univ_rat),
                "witness_idx_1based": exp_rat_idx,
                "witness_degree": str(degs[exp_rat_idx - 1]),
                "witness_is_rational": True,
                "witness_fs_indicator": fs_ind,
                "min_mult": min_mult,
                "min_nontriv_mult": min_nontriv_mult,
                "max_mult": str(max_mult),
                "smallest_univ_idx_1based": exp_min_idx,
                "smallest_univ_degree": str(degs[exp_min_idx - 1]),
                "smallest_nontriv_neg": neg_nontriv_desc,
            }
        )

    print("-" * 124)

    # Cross-check Phi_n(zeta_n) == 0 in B_inf for all conductors appearing in CTblLib
    sorted_conductors = sorted(all_conductors)
    for n in sorted_conductors:
        phi_coeffs = cyclotomic_poly(n)
        val = 0
        for deg, coeff in enumerate(phi_coeffs):
            if coeff:
                val = cyc_add(val, cyc_mul(coeff, cyc_root(deg, n)))
        assert val == 0, f"Phi_{n}(zeta_{n}) != 0 in B_inf: got {val}"

    # Run all 9 adversarial mutation tests
    rejected_mutations = run_adversarial_mutations(args.data_dir, tbl_texts, loaded_tables, loaded_pm2)

    elapsed = time.perf_counter() - t_start

    sporadic_count = sum(1 for r in summary_rows if r["is_sporadic"])
    tits_count = sum(1 for r in summary_rows if not r["is_sporadic"])
    assert len(summary_rows) == 27 and sporadic_count == 26 and tits_count == 1
    assert len(sorted_conductors) == 34
    assert total_orth_pairs == 67576
    assert total_route_b_norms == 1418 and total_route_b_mults == 1476
    assert total_trivial_neg == 27 and total_nontriv_neg == 26
    assert len(rejected_mutations) == 9

    print(f"Table self-checks: 27/27 exact orders, simplicity kernels, row & column orthogonality ({total_orth_pairs} pairs each)")
    print(f"Route A <-> Route B cross-check: {len(sorted_conductors)} cyclotomic polynomials Phi_n(zeta_n)=0, "
          f"{total_route_b_norms} exact row norms, {total_route_b_mults} exact witness multiplicities matched 100%")
    print(f"Negative tests: {total_trivial_neg}/27 trivial chars rejected; {total_nontriv_neg}/26 groups with non-universal nontrivial irrep rejected (J1 has 14/14 nontrivial irreps universal)")
    print(f"Adversarial mutations rejected: {len(rejected_mutations)}/9")
    for idx_m, desc in enumerate(rejected_mutations, 1):
        print(f"  [mut {idx_m}] rejected as expected: {desc}")
    print(f"VERIFIED_ALL_26_SPORADICS_AND_TITS_EXACT_CYCLOTOMIC (27 groups, {total_orth_pairs} orth pairs, {total_route_b_mults} Route-B mults, {len(rejected_mutations)} mutations rejected)")
    print(f"Elapsed: {elapsed:.2f} s")

    if args.write_json is not None:
        payload = {
            "source": {
                "package": "GAP Character Table Library (CTblLib)",
                "version": "1.3.11",
                "release_date": "2025-05-25",
                "author": "Thomas Breuer",
                "license": "GPL-3.0-or-later",
                "url": "https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz",
                "tarball_sha256": "f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434",
                "tbl_files_sha256": EXPECTED_TBL_SHA256,
            },
            "verification_summary": {
                "sporadic_groups_verified": sporadic_count,
                "tits_group_verified": tits_count,
                "total_groups_verified": len(summary_rows),
                "total_orthogonality_pairs_row": total_orth_pairs,
                "total_orthogonality_pairs_col": total_orth_pairs,
                "distinct_cyclotomic_conductors": sorted_conductors,
                "route_b_norms_matched": total_route_b_norms,
                "route_b_multiplicities_matched": total_route_b_mults,
                "trivial_negative_tests_passed": total_trivial_neg,
                "nontrivial_negative_tests_passed": total_nontriv_neg,
                "adversarial_mutations_rejected": len(rejected_mutations),
                "arithmetic": "exact integer / global Z-basis B_inf + independent Z[x]/(Phi_n(x)) & fractions.Fraction sharing raw table block extraction (zero float in mathematical computations)",
            },
            "groups": summary_rows,
        }
        args.write_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
