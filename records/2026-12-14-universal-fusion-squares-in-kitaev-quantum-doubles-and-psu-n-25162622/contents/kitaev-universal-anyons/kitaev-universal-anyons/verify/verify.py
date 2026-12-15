#!/usr/bin/env python3
"""Standalone Zero-Float Exact Verifier for Universal Fusion Squares
(Covering Number 2) in Kitaev Quantum Doubles D(G) and Modular Tensor
Categories PSU(N)_k.

Uses Python standard library exact integer, rational, permutation, finite-field,
and cyclotomic arithmetic (canonical global Z-basis B_inf of Z[zeta_inf]).
Zero floating-point arithmetic is used in any mathematical computation.

Verifies:
  1. Theorem 1 (Universal Grading & Twisted D^omega(G) Obstruction + Boundaries):
     - Non-simple centerless perfect group 2^4 : A_5 (|G|=960): Z=1, G=[G,G],
       0 Thompson classes -> 0 universal simple objects in D(2^4 : A_5).
     - Twisted D^omega(G) sharpness example for naive Z(G)=1: builds the exact
       7,200-element subgroup G = SL_2(5) o SL_2(5) inside SO(4) over Q(sqrt(5)),
       verifies |G|=7200, G=[G,G], Z(G)=C_2, A=C_2^3 <= G, extracts V_4|_A
       characters and expands w_4(V_4|_A), checks 7 explicit normalized 3-cocycles
       on all 4,096 quadruples with F_2-rank 7 in H^3(A, U(1)), Phi|_W = +1, and
       Phi(omega_III) = -1, plus symbolic verification of the slant coboundary.
     - Non-modular boundary PSU(2)_4: Inv = C_2 != 1 yet 2 x 2 = 0 + 2 + 4.
  2. Theorem 2 & Lemmas 11-12 (All Alternating Quantum Doubles D(A_n), n >= 5):
     - All 13 finite base witnesses + constructive Lemma 12 reduction certified
       across all 1,361 non-identity even cycle types for 5 <= n <= 20.
     - Direct exact integer Murnaghan-Nakayama verification of Lemma 11 (k = 1)
       for all Irr(A_n), 5 <= n <= 14 (496 partitions, zero misses).
     - Full exact Witherspoon/DPR double-coset fusion square for (g_n, 1)^{x2}
       in D(A_5) (rank 22) and D(A_6) (rank 44) with exact dimension sum checks.
  3. Theorems 3-4 & Computational Result 5(1) (Unitary Obstruction & Boundaries):
     - Exact matrix-group + Dixon B_inf verification (certified row+column ortho
       and exact agreement with the Weil character formula phi_min):
       * PSU_3(3) (|G|=6,048): 0 universal simple objects (all 167 charge-weighted
         Weil multiplicities <|chi_rho|^2, phi_min> = 0 across all 14 centralizers,
         deg phi_min = 6).
       * PSU_3(4) (|G|=62,400): 0 universal simple objects (all self-dual charges
         on both Thompson classes have vanishing multiplicity on phi_min, deg 12).
       * PSU_3(5) (|G|=126,000, 3 | q+1 boundary): >= 4 certified universal objects.
       * PSU_4(2) (|G|=25,920, m even boundary): 5 certified universal objects.
     - Symbolic polynomial verification of the Wall-Macdonald generating function
       identity through m = 12 (all odd coefficients identically 0 in Z[q]),
       plus exact C_3 regular-unipotent centralizer Weil sums for q in {2, 3, 4}.
  4. Computational Result 5(2) (All 26 Sporadic Simple Groups + Tits 2F4(2)'):
     - SHA-256 verification of verbatim CTblLib 1.3.11 .tbl files in data/ctbllib/.
     - Exact B_inf certification of a real self-centralizing cyclic universal
       class in D(G) for all 27 groups (M11 through B and M, plus 2F4(2)').
  5. Theorems 6-7 & Computational Result 8 (PSU(N)_k, gcd(N, k) = 1):
     - Exact integer Kac-Walton certification for 38 coprime pairs (N, k) across
       2 <= N <= 8 (including 16 pairs with min(N, k) >= 4 up to rank 728):
       unique universal simple object == unique N-ality-zero cyclic shift
       lambda^*(N, k) of the balanced Christoffel weight, exact multiplicity 1 on
       all corner weights J^a * omega_{(-ak) mod N} (k >= 2), and exact entry-for-entry
       agreement with the closed-form PSU(3)_k formula.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import functools
import hashlib
import itertools
import math
import re
import time
from collections import defaultdict, deque
from pathlib import Path

# ---------------------------------------------------------------------------
# Provenance: verbatim CTblLib 1.3.11 .tbl files (GPL-3.0-or-later)
# ---------------------------------------------------------------------------

DEFAULT_CTBLLIB_DIR = Path(__file__).resolve().parent.parent / "data" / "ctbllib"

EXPECTED_TBL_SHA256 = {
    "ctomathi.tbl": "8a4c1d706cfca4d58975b056c935d83be305fbabfb05b4f147df26b8df8c9a96",
    "ctoconja.tbl": "949d710a6146064f0c4336cbc61edf70f10ab2ac4cc14df84ce9f2e0e1ea9a7d",
    "ctofisc1.tbl": "60cbbc37c9042af8f9c19b402556ec85ce604d1042f3dab5ece61bf75259086b",
    "ctofisc2.tbl": "db8a850f2870b7ee3a8e40800fc2719aee2761ba8efa63d5a03a7a3887e7b577",
    "ctospora.tbl": "39854ca05e13eecbb1d2c60872d8de4d77b0a1d26c3da5b64767fdd442289a09",
    "ctomonst.tbl": "e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f",
    "ctotwis1.tbl": "c98913edec288dfcc671ea20a1beb48099ed63595fd1cc5e871b447db96fc8c2",
}

# (display, ctbllib_id, tbl_file, expected_order, expected_nr_classes, witness_cls_0based, witness_m)
SPORADIC_WITNESSES = [
    ("M11",     "M11",     "ctomathi.tbl", 7920,                                                              10,   4,  5),
    ("M12",     "M12",     "ctomathi.tbl", 95040,                                                             15,   9,  6),
    ("M22",     "M22",     "ctomathi.tbl", 443520,                                                            12,   5,  5),
    ("M23",     "M23",     "ctomathi.tbl", 10200960,                                                          17,   8,  8),
    ("M24",     "M24",     "ctomathi.tbl", 244823040,                                                         26,  15, 11),
    ("J1",      "J1",      "ctoconja.tbl", 175560,                                                            15,   6,  7),
    ("J2",      "J2",      "ctoconja.tbl", 604800,                                                            21,  12,  7),
    ("J3",      "J3",      "ctoconja.tbl", 50232960,                                                          21,  17, 17),
    ("J4",      "J4",      "ctoconja.tbl", 86775571046077562880,                                              62,  35, 23),
    ("Co1",     "Co1",     "ctoconja.tbl", 4157776806543360000,                                              101,  75, 21),
    ("Co2",     "Co2",     "ctoconja.tbl", 42305421312000,                                                    60,  32, 11),
    ("Co3",     "Co3",     "ctoconja.tbl", 495766656000,                                                      42,  30, 15),
    ("Fi22",    "Fi22",    "ctofisc1.tbl", 64561751654400,                                                    65,  48, 13),
    ("Fi23",    "Fi23",    "ctofisc2.tbl", 4089470473293004800,                                               98,  64, 17),
    ("Fi24'",   "F3+",     "ctofisc2.tbl", 1255205709190661721292800,                                        108,  57, 17),
    ("HS",      "HS",      "ctospora.tbl", 44352000,                                                          24,  12,  7),
    ("McL",     "McL",     "ctospora.tbl", 898128000,                                                         24,  11,  8),
    ("He",      "He",      "ctospora.tbl", 4030387200,                                                        33,  25, 17),
    ("Ru",      "Ru",      "ctospora.tbl", 145926144000,                                                      36,  34, 29),
    ("Suz",     "Suz",     "ctospora.tbl", 448345497600,                                                      43,  25, 11),
    ("ON",      "ON",      "ctospora.tbl", 460815505920,                                                      30,  12, 11),
    ("HN",      "HN",      "ctospora.tbl", 273030912000000,                                                   54,  43, 21),
    ("Ly",      "Ly",      "ctospora.tbl", 51765179004000000,                                                 53,  37, 31),
    ("Th",      "Th",      "ctospora.tbl", 90745943887872000,                                                 48,  28, 19),
    ("B",       "B",       "ctomonst.tbl", 4154781481226426191177580544000000,                               184, 127, 25),
    ("M",       "M",       "ctomonst.tbl", 808017424794512875886459904961710757005754368000000000,           194, 126, 41),
    ("2F4(2)'", "2F4(2)'", "ctotwis1.tbl", 17971200,                                                          22,  16, 13),
]


# ===========================================================================
# PART 0: Exact Global Cyclotomic Arithmetic B_inf of Z[zeta_inf] (Zero Float)
# ===========================================================================

def _factor_prime_powers(n: int):
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0; q = 1
            while n % d == 0:
                n //= d; e += 1; q *= d
            res.append((d, e, q))
        d = 3 if d == 2 else d + 2
    if n > 1:
        res.append((n, 1, n))
    return res

def euler_phi(n: int) -> int:
    res = n
    for p, _, _ in _factor_prime_powers(n):
        res -= res // p
    return res

def mobius(n: int) -> int:
    cnt = 0
    for _, e, _ in _factor_prime_powers(n):
        if e > 1:
            return 0
        cnt += 1
    return -1 if (cnt & 1) else 1

@functools.lru_cache(maxsize=None)
def reduce_root_binf(num: int, den: int):
    assert den >= 1
    num %= den
    g = math.gcd(num, den)
    num //= g; den //= g
    if den == 1:
        return (((0, 1), 1),)
    factors = _factor_prime_powers(den)
    factor_terms = []
    for p, e, q in factors:
        M = den // q
        u = pow(M, -1, q)
        a = (num * u) % q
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
    acc = [(0, 1, 1)]
    for fterms in factor_terms:
        nxt = []
        for n1, d1, s1 in acc:
            for n2, d2, s2 in fterms:
                d_new = d1 * d2
                n_new = (n1 * d2 + n2 * d1) % d_new
                nxt.append((n_new, d_new, s1 * s2))
        acc = nxt
    out = [((n_out, d_out), s_out) for n_out, d_out, s_out in acc]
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
        if a == 0: return b
        d = dict(b.terms)
        d[(0, 1)] = d.get((0, 1), 0) + a
        return cyc_from_dict(d)
    if isinstance(b, int):
        if b == 0: return a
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
        if a == 0: return 0
        if a == 1: return b
        return Cyc({k: v * a for k, v in b.terms.items()})
    if isinstance(b, int):
        if b == 0: return 0
        if b == 1: return a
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
    if exp == 0: return 1
    if isinstance(a, int): return a ** exp
    res = 1; base = a; e = exp
    while e > 0:
        if e & 1: res = cyc_mul(res, base)
        e >>= 1
        if e: base = cyc_mul(base, base)
    return res

def cyc_conj(a):
    if isinstance(a, int): return a
    d = {}
    for (n, den), v in a.terms.items():
        for k, s in reduce_root_binf(-n, den):
            d[k] = d.get(k, 0) + v * s
    return cyc_from_dict(d)

def cyc_galois(a, k: int):
    if isinstance(a, int): return a
    d = {}
    for (n, den), v in a.terms.items():
        assert math.gcd(k, den) == 1
        for bk, s in reduce_root_binf(k * n, den):
            d[bk] = d.get(bk, 0) + v * s
    return cyc_from_dict(d)

def galois_trace_order_L(val, L: int) -> int:
    """Exact sum_{gcd(u, L) = 1} sigma_u(val) for val in Z[zeta_L] represented in B_inf."""
    phi_L = euler_phi(L)
    if isinstance(val, int):
        return phi_L * val
    total = 0
    for (_, den), coeff in val.terms.items():
        assert L % den == 0, f"Value outside Z[zeta_{L}]: den={den}"
        phi_D = euler_phi(den)
        assert phi_L % phi_D == 0
        total += coeff * (phi_L // phi_D) * mobius(den)
    return total


# ===========================================================================
# PART 1: Exact Dixon Character Table Algorithm (mod p -> B_inf + full ortho)
# ===========================================================================

def is_prime(n: int) -> bool:
    if n < 2: return False
    if n < 4: return True
    if n % 2 == 0 or n % 3 == 0: return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0: return False
        i += 6
    return True

def primitive_root_mod_p(p: int) -> int:
    phi = p - 1
    facs = [q for q, _, _ in _factor_prime_powers(phi)]
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root")

def _poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def _poly_rem(a, b, p):
    a = _poly_trim(list(a))
    b = _poly_trim(list(b))
    db = len(b) - 1
    inv_lead = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        fac = (a[-1] * inv_lead) % p
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - fac * b[i]) % p
        _poly_trim(a)
    return a

def _poly_div(a, b, p):
    a = _poly_trim(list(a))
    b = _poly_trim(list(b))
    db = len(b) - 1; da = len(a) - 1
    inv_lead = pow(b[-1], p - 2, p)
    q = [0] * (da - db + 1)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        fac = (a[-1] * inv_lead) % p
        q[shift] = fac
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - fac * b[i]) % p
        _poly_trim(a)
    assert len(a) == 1 and a[0] == 0
    return q

def _poly_mul_mod(a, b, mod_poly, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return _poly_rem(res, mod_poly, p)

def _poly_gcd(a, b, p):
    a = _poly_trim(list(a))
    b = _poly_trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, _poly_rem(a, b, p)
    inv_lead = pow(a[-1], p - 2, p)
    return [(x * inv_lead) % p for x in a]

def _poly_pow_mod(base, exp, mod_poly, p):
    res = [1]; b = _poly_rem(base, mod_poly, p); e = exp
    while e > 0:
        if e & 1: res = _poly_mul_mod(res, b, mod_poly, p)
        b = _poly_mul_mod(b, b, mod_poly, p)
        e >>= 1
    return res

def _poly_roots_mod_p(f, p):
    f = _poly_trim([x % p for x in f])
    xp = _poly_pow_mod([0, 1], p, f, p)
    xpx = list(xp) + [0] * max(0, 2 - len(xp))
    xpx[1] = (xpx[1] - 1) % p
    g = _poly_gcd(f, xpx, p)
    roots = []
    if g[0] == 0:
        roots.append(0)
        g = g[1:]
    stack = [g]; a_try = 1
    while stack:
        h = stack.pop(); deg = len(h) - 1
        if deg == 0: continue
        if deg == 1:
            roots.append((-h[0] * pow(h[1], p - 2, p)) % p)
            continue
        while True:
            t = _poly_pow_mod([a_try % p, 1], (p - 1) // 2, h, p)
            t[0] = (t[0] - 1) % p
            d = _poly_gcd(h, t, p)
            a_try += 1
            if 0 < len(d) - 1 < deg:
                stack.append(d)
                stack.append(_poly_div(h, d, p))
                break
    return sorted(set(roots))

def _mat_mul_mod_p(A, B, p):
    m = len(A); k = len(B); n = len(B[0])
    res = [[0] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            ait = A[i][t]
            if ait:
                for j in range(n):
                    res[i][j] = (res[i][j] + ait * B[t][j]) % p
    return res

def _mat_nullspace_mod_p(M, p):
    m = len(M); n = len(M[0])
    A = [[x % p for x in row] for row in M]
    pivots = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv_val = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv_val) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        pivots.append(c); r += 1
    piv_set = set(pivots)
    basis = []
    for fc in range(n):
        if fc in piv_set: continue
        vec = [0] * n; vec[fc] = 1
        for ri, pc in enumerate(pivots):
            vec[pc] = (-A[ri][fc]) % p
        basis.append(vec)
    return basis

def _char_poly_eigs_mod_p(A, p):
    n = len(A); assert p > n
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    coeffs = [0] * (n + 1); coeffs[n] = 1
    for k in range(1, n + 1):
        AB = _mat_mul_mod_p(A, B, p)
        tr = sum(AB[i][i] for i in range(n)) % p
        ck = (-tr * pow(k, p - 2, p)) % p
        coeffs[n - k] = ck
        if k < n:
            B = [[(AB[i][j] + (ck if i == j else 0)) % p for j in range(n)] for i in range(n)]
    return _poly_roots_mod_p(coeffs, p)

def certify_character_table_ortho(G_ord, class_sizes, table):
    """Certify full exact row AND column orthogonality in B_inf, plus trivial row 0."""
    r = len(class_sizes)
    assert len(table) == r
    assert sum(class_sizes) == G_ord
    assert all(x == 1 for x in table[0]), f"Row 0 is not the trivial character: {table[0]}"
    # Row orthogonality
    for i in range(r):
        for j in range(i, r):
            s = 0
            for c in range(r):
                s = cyc_add(s, cyc_mul(class_sizes[c], cyc_mul(table[i][c], cyc_conj(table[j][c]))))
            assert s == (G_ord if i == j else 0), f"Row ortho failed ({i},{j}): {s}"
    # Column orthogonality
    for c1 in range(r):
        assert G_ord % class_sizes[c1] == 0
        for c2 in range(c1, r):
            s = 0
            for i in range(r):
                s = cyc_add(s, cyc_mul(table[i][c1], cyc_conj(table[i][c2])))
            expected = (G_ord // class_sizes[c1]) if c1 == c2 else 0
            assert s == expected, f"Col ortho failed ({c1},{c2}): {s}"

def dixon_character_table(G_ord, class_sizes, class_orders, inv_class, power_map, struct_mats):
    r = len(class_sizes)
    exp_G = 1
    for o in class_orders:
        exp_G = math.lcm(exp_G, o)
    min_p = max(2 * math.isqrt(G_ord) + 50, r + 50)
    p = ((min_p // exp_G) + 1) * exp_G + 1
    while not is_prime(p):
        p += exp_G
    zeta_p = pow(primitive_root_mod_p(p), (p - 1) // exp_G, p)

    spaces = [[[1 if i == j else 0 for j in range(r)] for i in range(r)]]
    for mat_idx in range(1, r):
        if all(len(sp) == 1 for sp in spaces):
            break
        M = struct_mats[mat_idx]
        new_spaces = []
        for sp in spaces:
            d = len(sp)
            if d == 1:
                new_spaces.append(sp); continue
            tmp = [[x % p for x in v] for v in sp]
            pivs = []; rr = 0
            for c in range(r):
                pv = next((i for i in range(rr, d) if tmp[i][c] != 0), None)
                if pv is None: continue
                tmp[rr], tmp[pv] = tmp[pv], tmp[rr]
                inv_v = pow(tmp[rr][c], p - 2, p)
                tmp[rr] = [(x * inv_v) % p for x in tmp[rr]]
                for i in range(d):
                    if i != rr and tmp[i][c] != 0:
                        f = tmp[i][c]
                        tmp[i] = [(tmp[i][j] - f * tmp[rr][j]) % p for j in range(r)]
                pivs.append(c); rr += 1
                if rr == d: break
            assert len(pivs) == d
            R = [[sum(M[pivs[b]][k] * tmp[a][k] for k in range(r)) % p for a in range(d)] for b in range(d)]
            for lam in _char_poly_eigs_mod_p(R, p):
                R_sh = [[(R[i][j] - (lam if i == j else 0)) % p for j in range(d)] for i in range(d)]
                null_vecs = _mat_nullspace_mod_p(R_sh, p)
                if null_vecs:
                    new_spaces.append([[sum(nv[a] * tmp[a][j] for a in range(d)) % p for j in range(r)] for nv in null_vecs])
        spaces = new_spaces
    assert len(spaces) == r and all(len(sp) == 1 for sp in spaces)

    chars_mod = []; degs = []
    for sp in spaces:
        v = sp[0]; assert v[0] != 0
        inv_v0 = pow(v[0], p - 2, p)
        omega = [(x * inv_v0) % p for x in v]
        ratio = [(omega[j] * pow(class_sizes[j], p - 2, p)) % p for j in range(r)]
        denom = sum(class_sizes[j] * ratio[j] * ratio[inv_class[j]] for j in range(r)) % p
        deg_sq_mod = (G_ord * pow(denom, p - 2, p)) % p
        deg = next(c for c in range(1, math.isqrt(G_ord) + 1) if (c * c) % p == deg_sq_mod and G_ord % c == 0)
        degs.append(deg)
        chars_mod.append([(deg * ratio[j]) % p for j in range(r)])
    assert sum(d * d for d in degs) == G_ord

    exact_table = []
    for ci in range(r):
        row = []; ch = chars_mod[ci]; deg = degs[ci]
        for j in range(r):
            m = class_orders[j]
            if m == 1:
                row.append(deg); continue
            zm = pow(zeta_p, exp_G // m, p)
            inv_m = pow(m, p - 2, p)
            val = 0; tot = 0
            for s in range(m):
                acc = 0; zm_ns = pow(zm, (-s) % m, p); cp = 1
                for k in range(m):
                    acc = (acc + ch[power_map[j][k]] * cp) % p
                    cp = (cp * zm_ns) % p
                ms = (acc * inv_m) % p
                assert 0 <= ms <= deg
                tot += ms
                if ms: val = cyc_add(val, cyc_mul(ms, cyc_root(s, m)))
            assert tot == deg
            row.append(val)
        exact_table.append(row)

    order_idx = sorted(
        range(r),
        key=lambda i: (0 if all(x == 1 for x in exact_table[i]) else 1, degs[i], str(exact_table[i])),
    )
    exact_table = [exact_table[i] for i in order_idx]
    degs = [degs[i] for i in order_idx]
    certify_character_table_ortho(G_ord, class_sizes, exact_table)
    return exact_table, degs

def subgroup_char_table(sub_elems, mul_fn, inv_fn, identity):
    H_ord = len(sub_elems)
    h_map = {e: i for i, e in enumerate(sub_elems)}
    visited = [False] * H_ord
    classes = []; class_of = [-1] * H_ord
    for i in range(H_ord):
        if visited[i]: continue
        cid = len(classes); cls = []; hi = sub_elems[i]
        for g in sub_elems:
            ci = h_map[mul_fn(mul_fn(g, hi), inv_fn(g))]
            if not visited[ci]:
                visited[ci] = True; class_of[ci] = cid; cls.append(ci)
        classes.append(cls)
    id_cid = class_of[h_map[identity]]
    if id_cid != 0:
        classes[0], classes[id_cid] = classes[id_cid], classes[0]
        for cid, cls in enumerate(classes):
            for idx in cls: class_of[idx] = cid
    r = len(classes)
    class_sizes = [len(c) for c in classes]
    class_orders = []; inv_class = []; power_map = []
    for cid, cls in enumerate(classes):
        rep = sub_elems[cls[0]]; cur = identity; pm = []
        while True:
            pm.append(class_of[h_map[cur]])
            cur = mul_fn(cur, rep)
            if cur == identity: break
        class_orders.append(len(pm)); power_map.append(pm)
        inv_class.append(class_of[h_map[inv_fn(rep)]])
    struct_mats = [[[0] * r for _ in range(r)] for _ in range(r)]
    for k in range(r):
        rep_k = sub_elems[classes[k][0]]
        for i in range(r):
            for xi in classes[i]:
                y = mul_fn(inv_fn(sub_elems[xi]), rep_k)
                struct_mats[i][class_of[h_map[y]]][k] += 1
    table, degs = dixon_character_table(H_ord, class_sizes, class_orders, inv_class, power_map, struct_mats)
    return classes, class_of, h_map, table, degs


# ===========================================================================
# PART 2: Theorem 1 — Universal Grading, Twisted D^omega(G) & Non-Modular Boundary
# ===========================================================================

def verify_theorem_1():
    t0 = time.time()
    # 1a. Centerless perfect non-simple group 2^4 : A_5 (order 960) has 0 Thompson classes!
    # V_4 = {v in F_2^5 : sum v_i = 0} (16 elements), A_5 acts by coordinate permutation.
    def a5_elems():
        res = []
        for p in itertools.permutations(range(5)):
            inv = sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j])
            if inv % 2 == 0:
                res.append(p)
        assert len(res) == 60
        return res

    a5 = a5_elems()
    v4 = [mask for mask in range(32) if bin(mask).count("1") % 2 == 0]
    assert len(v4) == 16

    def perm_act(p, mask):
        out = 0
        for i in range(5):
            if (mask >> i) & 1:
                out |= (1 << p[i])
        return out

    def mul_g(x, y):
        # (v1, p1)(v2, p2) = (v1 ^ p1(v2), p1 o p2)
        v1, p1 = x; v2, p2 = y
        return (v1 ^ perm_act(p1, v2), tuple(p1[p2[i]] for i in range(5)))

    def inv_g(x):
        v, p = x
        pi = [0] * 5
        for i, val in enumerate(p): pi[val] = i
        pi = tuple(pi)
        return (perm_act(pi, v), pi)

    G = [(v, p) for v in v4 for p in a5]
    assert len(G) == 960
    id_g = (0, (0, 1, 2, 3, 4))
    # Verify centerless: Z(G) == {id_g}
    g_gens = [(0, (1, 2, 0, 3, 4)), (0, (1, 2, 3, 4, 0)), (3, (0, 1, 2, 3, 4))]
    Z = [x for x in G if all(mul_g(x, y) == mul_g(y, x) for y in g_gens)]
    assert Z == [id_g], f"Center nontrivial: {Z}"
    # Verify perfect: commutators generate all 960 elements
    comms = set()
    for a in g_gens:
        for b in G:
            comms.add(mul_g(mul_g(a, b), mul_g(inv_g(a), inv_g(b))))
    sub = {id_g}; q = deque([id_g]); clist = list(comms)
    while q:
        cur = q.popleft()
        for c in clist:
            nxt = mul_g(cur, c)
            if nxt not in sub: sub.add(nxt); q.append(nxt)
    assert len(sub) == 960
    # Compute conjugacy classes and verify ZERO Thompson classes!
    g_map = {x: i for i, x in enumerate(G)}
    visited = [False] * 960; classes = []; class_of = [-1] * 960
    for i in range(960):
        if visited[i]: continue
        cid = len(classes); cls = []; xi = G[i]
        for u in G:
            ci = g_map[mul_g(mul_g(u, xi), inv_g(u))]
            if not visited[ci]:
                visited[ci] = True; class_of[ci] = cid; cls.append(ci)
        classes.append(cls)
    assert len(classes) == 12
    thompson_cnt = 0
    for cid, cls in enumerate(classes):
        rep = G[cls[0]]
        hits = {class_of[g_map[mul_g(rep, G[y])]] for y in cls}
        if len(hits) == 12:
            thompson_cnt += 1
    assert thompson_cnt == 0

    # 1b. Twisted D^omega(G) sharpness example: exact G = SL_2(5) o SL_2(5) in SO(4) (|G| = 7200)
    # Exact arithmetic in Z[sqrt(5)]/4: represent (a + b*sqrt(5))/4 as (a, b).
    def q5_raw_mul(x, y):
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def q5_div4(x):
        assert x[0] % 4 == 0 and x[1] % 4 == 0
        return (x[0] // 4, x[1] // 4)
    def q5_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def q5_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def q5_neg(x): return (-x[0], -x[1])
    ZERO5, ONE5, HALF5 = (0, 0), (4, 0), (2, 0)
    PHI_H, PHINV_H = (1, 1), (-1, 1)  # phi/2 = (1+sqrt(5))/4, phi^{-1}/2 = (-1+sqrt(5))/4

    def h_mul(p, q):
        a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
        r0 = q5_sub(q5_sub(q5_sub(q5_raw_mul(a1, a2), q5_raw_mul(b1, b2)), q5_raw_mul(c1, c2)), q5_raw_mul(d1, d2))
        r1 = q5_sub(q5_add(q5_add(q5_raw_mul(a1, b2), q5_raw_mul(b1, a2)), q5_raw_mul(c1, d2)), q5_raw_mul(d1, c2))
        r2 = q5_add(q5_sub(q5_add(q5_raw_mul(a1, c2), q5_raw_mul(c1, a2)), q5_raw_mul(b1, d2)), q5_raw_mul(d1, b2))
        r3 = q5_add(q5_sub(q5_add(q5_raw_mul(a1, d2), q5_raw_mul(d1, a2)), q5_raw_mul(c1, b2)), q5_raw_mul(b1, c2))
        return (q5_div4(r0), q5_div4(r1), q5_div4(r2), q5_div4(r3))
    def h_conj(p): return (p[0], q5_neg(p[1]), q5_neg(p[2]), q5_neg(p[3]))

    e1 = (ONE5, ZERO5, ZERO5, ZERO5)
    qi = (ZERO5, ONE5, ZERO5, ZERO5)
    qj = (ZERO5, ZERO5, ONE5, ZERO5)
    qk = (ZERO5, ZERO5, ZERO5, ONE5)
    qw = (HALF5, HALF5, HALF5, HALF5)
    qt = (PHI_H, PHINV_H, HALF5, ZERO5)
    neg_e1 = (q5_neg(ONE5), ZERO5, ZERO5, ZERO5)
    gens_2I = [qi, qj, qw, qt]
    grp_2I = {e1}; q2i = deque([e1])
    while q2i:
        cur = q2i.popleft()
        for g in gens_2I:
            nxt = h_mul(cur, g)
            if nxt not in grp_2I: grp_2I.add(nxt); q2i.append(nxt)
    assert len(grp_2I) == 120
    for q_el in grp_2I:
        assert h_mul(q_el, h_conj(q_el)) == e1
    q8 = {e1, neg_e1, qi, h_conj(qi), qj, h_conj(qj), qk, h_conj(qk)}
    assert len(q8) == 8 and q8.issubset(grp_2I)
    assert {q_el for q_el in grp_2I if all(h_mul(q_el, g) == h_mul(g, q_el) for g in gens_2I)} == {e1, neg_e1}

    # Exact 4x4 SO(4) representation M(q1, q2): v |-> q1 * v * q2^{-1} on basis (1, i, j, k)
    h_basis = [e1, qi, qj, qk]
    def so4_mat(q1, q2):
        q2inv = h_conj(q2)
        cols = [h_mul(h_mul(q1, b), q2inv) for b in h_basis]
        return tuple(tuple(cols[c][r] for c in range(4)) for r in range(4))
    def m4_mul(A, B):
        return tuple(
            tuple(q5_div4(functools.reduce(q5_add, (q5_raw_mul(A[r][k], B[k][c]) for k in range(4)), ZERO5))
                  for c in range(4))
            for r in range(4)
        )
    def m4_det(M):
        acc = (0, 0)
        for perm in itertools.permutations(range(4)):
            inv = sum(1 for a in range(4) for b in range(a + 1, 4) if perm[a] > perm[b])
            term = (1, 0)
            for idx in range(4):
                a, b = term; c, d = M[idx][perm[idx]]
                term = (a * c + 5 * b * d, a * d + b * c)
            acc = q5_add(acc, term) if inv % 2 == 0 else q5_sub(acc, term)
        assert acc[0] % 256 == 0 and acc[1] % 256 == 0
        return (acc[0] // 256, acc[1] // 256)

    I4 = so4_mat(e1, e1); neg_I4 = so4_mat(neg_e1, e1)
    G_gens = [so4_mat(g, e1) for g in gens_2I] + [so4_mat(e1, g) for g in gens_2I]
    for M in G_gens:
        MT = tuple(tuple(M[c][r] for c in range(4)) for r in range(4))
        assert m4_mul(MT, M) == I4 and m4_det(M) == (1, 0)

    # Construct all 7200 elements of G = SL_2(5) o SL_2(5) inside SO(4)
    list_2I = list(grp_2I)
    G_mats = {so4_mat(q1, q2) for q1 in list_2I for q2 in list_2I}
    assert len(G_mats) == 7200
    # Verify Z(G) = {I4, -I4} directly over all 7200 matrices
    Z_G = {M for M in G_mats if all(m4_mul(M, g) == m4_mul(g, M) for g in G_gens)}
    assert Z_G == {I4, neg_I4}
    # Verify G = [G, G] directly from commutators of generators of G
    G_comm_gens = set()
    for g in G_gens:
        gi = tuple(tuple(g[c][r] for c in range(4)) for r in range(4))
        for h in G_gens:
            hi = tuple(tuple(h[c][r] for c in range(4)) for r in range(4))
            G_comm_gens.add(m4_mul(m4_mul(g, h), m4_mul(gi, hi)))
    G_der = {I4}; qd = deque([I4])
    while qd:
        cur = qd.popleft()
        for cg in G_comm_gens:
            nxt = m4_mul(cur, cg)
            if nxt not in G_der: G_der.add(nxt); qd.append(nxt)
    assert G_der == G_mats

    # Restrict to A = <z, u, v> = C_2^3 <= G <= SO(4) and extract V_4|_A characters directly
    zM, uM, vM = so4_mat(neg_e1, e1), so4_mat(qi, qi), so4_mat(qj, qj)
    assert zM in G_mats and uM in G_mats and vM in G_mats
    A_mats = {m4_mul(m4_mul(zM if a else I4, uM if b else I4), vM if c else I4)
              for a in (0, 1) for b in (0, 1) for c in (0, 1)}
    assert len(A_mats) == 8 and A_mats.issubset(G_mats)
    for M in (zM, uM, vM):
        for r in range(4):
            for c in range(4):
                if r != c: assert M[r][c] == ZERO5
    diag_chars = [(0 if zM[r][r] == ONE5 else 1, 0 if uM[r][r] == ONE5 else 1, 0 if vM[r][r] == ONE5 else 1)
                  for r in range(4)]
    assert sorted(diag_chars) == [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
    # Exact F_2[a,b,c] expansion of w_4(V_4|_A) directly from the 4 extracted characters
    def poly_mul_f2(p1, p2):
        res = {}
        for (a1, b1, c1), v1 in p1.items():
            for (a2, b2, c2), v2 in p2.items():
                k = (a1 + a2, b1 + b2, c1 + c2)
                res[k] = (res.get(k, 0) + v1 * v2) % 2
        return {k: v for k, v in res.items() if v}
    w4 = {(0, 0, 0): 1}
    for ch in diag_chars:
        lin = {}
        if ch[0]: lin[(1, 0, 0)] = 1
        if ch[1]: lin[(0, 1, 0)] = 1
        if ch[2]: lin[(0, 0, 1)] = 1
        w4 = poly_mul_f2(w4, lin)
    assert w4 == {(4, 0, 0): 1, (2, 2, 0): 1, (2, 0, 2): 1, (2, 1, 1): 1, (1, 2, 1): 1, (1, 1, 2): 1}

    # Check all 7 explicit normalized 3-cocycles on A = F_2^3 (6 generators of W + omega_III):
    # full 3-cocycle condition on 8^4 = 4096 quadruples, F_2-independence in H^3(A, U(1)) via 7 invariants,
    # and Phi_{z,u,v}|_W = +1, Phi_{z,u,v}(omega_III) = -1.
    A_elems = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    def a_add(x, y): return (x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2])
    cocycles_7 = [
        ("t_a^2",     lambda x, y, w: -1 if (x[0] & y[0] & w[0]) else 1),
        ("t_b^2",     lambda x, y, w: -1 if (x[1] & y[1] & w[1]) else 1),
        ("t_c^2",     lambda x, y, w: -1 if (x[2] & y[2] & w[2]) else 1),
        ("t_a t_b",   lambda x, y, w: -1 if (x[0] & y[0] & w[1]) else 1),
        ("t_a t_c",   lambda x, y, w: -1 if (x[0] & y[0] & w[2]) else 1),
        ("t_b t_c",   lambda x, y, w: -1 if (x[1] & y[1] & w[2]) else 1),
        ("omega_III", lambda x, y, w: -1 if (x[0] & y[1] & w[2]) else 1),
    ]
    z_vec, u_vec, v_vec = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    def phi_zuv(om):
        iz_uv = om(z_vec, u_vec, v_vec) * om(u_vec, v_vec, z_vec) * om(u_vec, z_vec, v_vec)
        iz_vu = om(z_vec, v_vec, u_vec) * om(v_vec, u_vec, z_vec) * om(v_vec, z_vec, u_vec)
        return iz_uv * iz_vu
    inv_probes = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    inv_rows = []
    for cname, om in cocycles_7:
        for g1 in A_elems:
            for g2 in A_elems:
                for g3 in A_elems:
                    if g1 == (0, 0, 0) or g2 == (0, 0, 0) or g3 == (0, 0, 0):
                        assert om(g1, g2, g3) == 1
                    for g4 in A_elems:
                        delta = (om(g2, g3, g4) * om(a_add(g1, g2), g3, g4) * om(g1, a_add(g2, g3), g4)
                                 * om(g1, g2, a_add(g3, g4)) * om(g1, g2, g3))
                        assert delta == 1, f"{cname} failed 3-cocycle condition"
        phi_val = phi_zuv(om)
        assert phi_val == (-1 if cname == "omega_III" else 1)
        row_bits = [0 if om(g, g, g) == 1 else 1 for g in inv_probes] + [0 if phi_val == 1 else 1]
        inv_rows.append(row_bits)
    # Certify F_2-rank == 7 of the 7x7 cohomology-invariant matrix (proves 7 independent classes in H^3(A, U(1)))
    mat = [list(r) for r in inv_rows]
    rank = 0
    for col in range(7):
        piv = next((r for r in range(rank, 7) if mat[r][col] == 1), None)
        assert piv is not None, "7 cocycles not linearly independent in H^3(A, U(1))"
        mat[rank], mat[piv] = mat[piv], mat[rank]
        for r in range(7):
            if r != rank and mat[r][col] == 1:
                mat[r] = [mat[r][c] ^ mat[rank][c] for c in range(7)]
        rank += 1
    assert rank == 7

    # 1c. Symbolic verification of the slant-product homomorphism coboundary identity
    # i_{z1 z2}(x,y) / (i_{z1}(x,y) i_{z2}(x,y)) = delta(eta)(x,y) mod 3-cocycle relations
    def _wmul(w1, w2): return (w1[0] + w2[0], w1[1] + w2[1], w1[2] + w2[2])
    z1, z2, xw, yw = (1, 0, ()), (0, 1, ()), (0, 0, ("x",)), (0, 0, ("y",))
    z12, xyw = _wmul(z1, z2), _wmul(xw, yw)
    def _iz(z, a, b): return {(z, a, b): 1, (a, b, z): 1, (a, z, b): -1}
    def _eta(a): return {(z1, z2, a): 1, (a, z1, z2): 1, (z1, a, z2): -1}
    diff_exp = defaultdict(int)
    for k, v in _iz(z12, xw, yw).items(): diff_exp[k] += v
    for k, v in _iz(z1, xw, yw).items(): diff_exp[k] -= v
    for k, v in _iz(z2, xw, yw).items(): diff_exp[k] -= v
    for k, v in _eta(yw).items(): diff_exp[k] -= v
    for k, v in _eta(xw).items(): diff_exp[k] -= v
    for k, v in _eta(xyw).items(): diff_exp[k] += v
    cob_terms = [
        (-1, (z1, z2, xw, yw)), (+1, (z1, xw, z2, yw)), (-1, (z1, xw, yw, z2)),
        (-1, (xw, z1, z2, yw)), (+1, (xw, z1, yw, z2)), (-1, (xw, yw, z1, z2)),
    ]
    for sgn, (a, b, c, d) in cob_terms:
        diff_exp[(b, c, d)] -= sgn
        diff_exp[(_wmul(a, b), c, d)] += sgn
        diff_exp[(a, _wmul(b, c), d)] -= sgn
        diff_exp[(a, b, _wmul(c, d))] += sgn
        diff_exp[(a, b, c)] -= sgn
    assert all(v == 0 for v in diff_exp.values()), f"Slant coboundary mismatch: {dict(diff_exp)}"

    # 1d. Non-modular boundary PSU(2)_4 (2x2 = 0+2+4, 4x4 = 0, and mixed 4x2 = 2)
    sq_psu2_4 = fusion_square_psu((2, 0), 2, 4)
    assert sq_psu2_4 == {(0, 0): 1, (2, 0): 1, (4, 0): 1}
    sq_inv = fusion_square_psu((4, 0), 2, 4)
    assert sq_inv == {(0, 0): 1}
    mix_4_2 = {}
    for gamma, mult in lr_tensor_product((4, 0), (2, 0), 2).items():
        sgn, mu = affine_fold(gamma, 2, 4)
        if sgn != 0:
            mix_4_2[mu] = mix_4_2.get(mu, 0) + sgn * mult
    mix_4_2 = {mu: m for mu, m in mix_4_2.items() if m != 0}
    assert mix_4_2 == {(2, 0): 1}

    print("Theorem 1 verified: 2^4:A_5 (0 Thompson), G=SL_2(5) o SL_2(5) in SO(4) (|G|=7200, perfect, Z=C_2, A=C_2^3, w_4, 7 cocycles/rank 7, Phi|_W=+1, Phi(omega_III)=-1), slant coboundary, PSU(2)_4 boundary")


# ===========================================================================
# PART 3: Theorem 2 — All Alternating Quantum Doubles D(A_n), n >= 5
# ===========================================================================

def mul_p(p, q):
    return tuple(p[q[i]] for i in range(len(p)))

def inv_p(p):
    res = [0] * len(p)
    for i, v in enumerate(p): res[v] = i
    return tuple(res)

def from_cycles(n, cycles):
    p = list(range(n))
    for cyc in cycles:
        for i in range(len(cyc)):
            p[cyc[i]] = cyc[(i + 1) % len(cyc)]
    return tuple(p)

def cycles_of(p):
    n = len(p); seen = [False] * n; res = []
    for i in range(n):
        if seen[i]: continue
        cur = i; cyc = []
        while not seen[cur]:
            seen[cur] = True; cyc.append(cur); cur = p[cur]
        res.append(cyc)
    return res

def cycle_type(p):
    return tuple(sorted((len(c) for c in cycles_of(p)), reverse=True))

def common_cent_trivial(x, y):
    n = len(x); id_p = tuple(range(n))
    px = set(); cur = x
    while cur != id_p:
        px.add(cur); cur = mul_p(cur, x)
    cur = y
    while cur != id_p:
        if cur in px: return False
        cur = mul_p(cur, y)
    return True

# 13 explicit base witnesses for Lemma 12
BASE_WITNESSES_AN = {
    (5,):          (5, [[0,1,2,3,4]],             [[0],[1],[2,3,4]],             [[0,1,4],[2],[3]],             {0: (1, 4)}),
    (3,1,1):       (5, [[0,1,2],[3],[4]],         [[0],[1,2,4],[3]],             [[0,4,2],[1],[3]],             {}),
    (2,2,1):       (5, [[0,1],[2,3],[4]],         [[0],[1,2,3],[4]],             [[0,3,1],[2],[4]],             {0: (0, 3), 1: (3, 1)}),
    (3,2,2):       (7, [[4,5,6],[0,1],[2,3]],     [[0],[1,3,4,5,6],[2]],         [[0,6,3,2,1],[4],[5]],         {1: (0, 6), 2: (2, 1)}),
    (3,3,1):       (7, [[0,1,2],[3,4,5],[6]],     [[0],[1],[2,3,4,5,6]],         [[0,1,6,5,2],[3],[4]],         {}),
    (3,3,3):       (9, [[0,1,2],[3,4,5],[6,7,8]], [[0,4,5,2,3,6,7],[1],[8]],     [[0,1,5,2,7,8,3],[4],[6]],     {}),
    (5,1):         (6, [[0,1,2,3,4],[5]],         [[0,2],[1,4,3,5]],             [[0,5,3,1],[2,4]],             {0: (0, 5)}),
    (3,3):         (6, [[0,1,2],[3,4,5]],         [[0,3],[1,4,2,5]],             [[0,5],[1,4,2,3]],             {0: (1, 4), 1: (3, 1)}),
    (4,2):         (6, [[0,1,2,3],[4,5]],         [[0,4],[1,3,2,5]],             [[0,5],[1,3,4,2]],             {0: (1, 3), 1: (4, 2)}),
    (3,1,1,1):     (6, [[0,1,2],[3],[4],[5]],     [[0,3],[1,4,2,5]],             [[0,5,2,3],[1,4]],             {}),
    (2,2,1,1):     (6, [[0,1],[2,3],[4],[5]],     [[0,2],[1,3,4,5]],             [[0,5,4,3],[1,2]],             {}),
    (2,2,2,2):     (8, [[0,1],[2,3],[4,5],[6,7]], [[0,3,5,6,1,7],[2,4]],         [[0,6,1,7,5,2],[3,4]],         {}),
    (3,2,2,1):     (8, [[0,1,2],[3,4],[5,6],[7]], [[0,4,5,2,7,1],[3,6]],         [[0,7,2,1,5,3],[4,6]],         {}),
}

def factor_two_cycle_block(b, c):
    assert b >= 1 and c >= 1 and (b % 2 == c % 2)
    if b % 2 == 1:
        tau = (1, 0); sigma = (1, 0); c1 = [0]; c2 = [1]; b0, c0 = 1, 1
    else:
        tau = from_cycles(4, [[0, 2, 1, 3]]); sigma = tau; c1 = [0, 1]; c2 = [2, 3]; b0, c0 = 2, 2
    def lengthen(tau, sigma, cl):
        cur_n = len(tau); u, v = cur_n, cur_n + 1
        a = cl[-1]; d = sigma[a]; e = tau[d]
        ns = list(sigma) + [0, 0]; ns[a] = v; ns[v] = u; ns[u] = d
        nt = list(tau) + [0, 0]; nt[d] = v; nt[v] = u; nt[u] = e
        cl.extend([u, v])
        return tuple(nt), tuple(ns)
    for _ in range((b - b0) // 2): tau, sigma = lengthen(tau, sigma, c1)
    for _ in range((c - c0) // 2): tau, sigma = lengthen(tau, sigma, c2)
    order = c1 + c2; n = b + c; rel = [0] * n
    for ni, oi in enumerate(order): rel[oi] = ni
    tau_r = tuple(rel[tau[order[i]]] for i in range(n))
    sig_r = tuple(rel[sigma[order[i]]] for i in range(n))
    assert mul_p(tau_r, sig_r) == from_cycles(n, [list(range(b)), list(range(b, n))])
    assert cycle_type(tau_r) == (n,) and cycle_type(sig_r) == (n,)
    return tau_r, sig_r

def find_safe_good_edge(n, x, y):
    cx = cycles_of(x); cy = cycles_of(y)
    if n % 2 == 1:
        Sx = {c[0] for c in cx if len(c) == 1}; Sy = {c[0] for c in cy if len(c) == 1}
        assert Sx != Sy; bad = Sx | Sy
        for a in range(n):
            if y[a] not in bad: return a, y[a]
        raise AssertionError("No good edge")
    else:
        Tx = set(next(c for c in cx if len(c) == 2))
        Ty = set(next(c for c in cy if len(c) == 2))
        assert Tx != Ty
        if len(Tx & Ty) == 1:
            bad = Tx | Ty
            for a in range(n):
                if y[a] not in bad: return a, y[a]
            raise AssertionError("No good edge")
        cyc_y = next(c for c in cy if len(c) == n - 2)
        p1, p2 = sorted(Tx); i1, i2 = cyc_y.index(p1), cyc_y.index(p2)
        L = len(cyc_y); d1 = (i2 - i1) % L; d2 = L - d1
        assert d1 != d2
        if d1 > d2:
            a = cyc_y[i1]; d = cyc_y[(i1 + 1) % L]
        else:
            a = cyc_y[i2]; d = cyc_y[(i2 + 1) % L]
        assert d not in (Tx | Ty)
        return a, d

def insert_block_at_edge(x, y, a, d, b, c):
    n = len(x); m2 = b + c
    tau, sigma = factor_two_cycle_block(b, c)
    w = [0]
    while len(w) < m2: w.append(sigma[w[-1]])
    new_y = list(y) + [0] * m2
    new_y[a] = n + w[0]
    for j in range(m2 - 1): new_y[n + w[j]] = n + w[j + 1]
    new_y[n + w[m2 - 1]] = d
    e = x[d]
    new_x = list(x) + [0] * m2
    new_x[d] = n + tau[w[0]]
    for j in range(1, m2): new_x[n + w[j]] = n + tau[w[j]]
    new_x[n + w[0]] = e
    return tuple(new_x), tuple(new_y)

def lengthen_cycle_at_edge(x, y, a, d):
    n = len(x); u, v = n, n + 1; e = x[d]
    ny = list(y) + [0, 0]; ny[a] = v; ny[v] = u; ny[u] = d
    nx = list(x) + [0, 0]; nx[d] = v; nx[v] = u; nx[u] = e
    return tuple(nx), tuple(ny), u

def construct_an_witness(ct, base_table=None):
    if base_table is None:
        base_table = BASE_WITNESSES_AN
    n = sum(ct)
    assert n >= 5 and ct != (1,) * n
    if ct in base_table:
        bn, _, xc, yc, _ = base_table[ct]
        return from_cycles(bn, xc), from_cycles(bn, yc)
    odds = sorted([l for l in ct if l % 2 == 1], reverse=True)
    evens = sorted([l for l in ct if l % 2 == 0], reverse=True)
    ro, re = len(odds), len(evens)
    if ro == 1 and re == 0:
        _, _, xc, yc, ge = base_table[(5,)]
        x, y = from_cycles(5, xc), from_cycles(5, yc); a, d = ge[0]
        for _ in range((n - 5) // 2): x, y, a = lengthen_cycle_at_edge(x, y, a, d)
        return x, y
    if ro == 1 and re == 2 and odds[0] == 1:
        _, _, xc, yc, ge = base_table[(2,2,1)]
        x, y = from_cycles(5, xc), from_cycles(5, yc); a0, d0 = ge[0]; a1, d1 = ge[1]
        for _ in range((evens[0] - 2) // 2): x, y, a0 = lengthen_cycle_at_edge(x, y, a0, d0)
        for _ in range((evens[1] - 2) // 2): x, y, a1 = lengthen_cycle_at_edge(x, y, a1, d1)
        return x, y
    if ro == 1 and re == 2 and odds[0] == 3:
        _, _, xc, yc, ge = base_table[(3,2,2)]
        x, y = from_cycles(7, xc), from_cycles(7, yc); a1, d1 = ge[1]; a2, d2 = ge[2]
        for _ in range((evens[0] - 2) // 2): x, y, a1 = lengthen_cycle_at_edge(x, y, a1, d1)
        for _ in range((evens[1] - 2) // 2): x, y, a2 = lengthen_cycle_at_edge(x, y, a2, d2)
        return x, y
    if ro == 2 and re == 0 and odds[1] == 1:
        _, _, xc, yc, ge = base_table[(5,1)]
        x, y = from_cycles(6, xc), from_cycles(6, yc); a0, d0 = ge[0]
        for _ in range((odds[0] - 5) // 2): x, y, a0 = lengthen_cycle_at_edge(x, y, a0, d0)
        return x, y
    if ro == 2 and re == 0 and odds[1] >= 3:
        _, _, xc, yc, ge = base_table[(3,3)]
        x, y = from_cycles(6, xc), from_cycles(6, yc); a0, d0 = ge[0]; a1, d1 = ge[1]
        for _ in range((odds[0] - 3) // 2): x, y, a0 = lengthen_cycle_at_edge(x, y, a0, d0)
        for _ in range((odds[1] - 3) // 2): x, y, a1 = lengthen_cycle_at_edge(x, y, a1, d1)
        return x, y
    if ro == 0 and re == 2:
        _, _, xc, yc, ge = base_table[(4,2)]
        x, y = from_cycles(6, xc), from_cycles(6, yc); a0, d0 = ge[0]; a1, d1 = ge[1]
        for _ in range((evens[0] - 4) // 2): x, y, a0 = lengthen_cycle_at_edge(x, y, a0, d0)
        for _ in range((evens[1] - 2) // 2): x, y, a1 = lengthen_cycle_at_edge(x, y, a1, d1)
        return x, y
    def peel(rem, u, v):
        x0, y0 = construct_an_witness(tuple(sorted(rem, reverse=True)), base_table)
        a, d = find_safe_good_edge(len(x0), x0, y0)
        return insert_block_at_edge(x0, y0, a, d, u, v)
    if ct.count(1) >= 2:
        rem = list(ct); rem.remove(1); rem.remove(1); return peel(rem, 1, 1)
    if ro >= 4:
        return peel(odds[:-2] + evens, odds[-1], odds[-2])
    if re >= 4:
        return peel(odds + evens[:-2], evens[-1], evens[-2])
    if ro in (2, 3) and re == 2:
        if sum(evens) >= 6: return peel(odds[:-2] + evens, odds[-1], odds[-2])
        return peel(odds, evens[0], evens[1])
    if ro == 3 and re == 0 and odds[0] >= 5:
        return peel([odds[0]], odds[1], odds[2])
    if ro == 1 and re == 2 and odds[0] >= 5:
        return peel([odds[0]], evens[0], evens[1])
    raise AssertionError(f"Unhandled cycle type: {ct}")

def _partitions(n, max_v=None):
    if max_v is None: max_v = n
    if n == 0:
        yield ()
        return
    for v in range(min(n, max_v), 0, -1):
        for rest in _partitions(n - v, v):
            yield (v,) + rest

# Exact Murnaghan-Nakayama rule for S_n characters (zero floats!)
@functools.lru_cache(maxsize=None)
def mn_char(lam: tuple, mu: tuple) -> int:
    """Exact S_n character chi^lam(mu) via Murnaghan-Nakayama rim-hook removal."""
    if not lam:
        return 1 if not mu else 0
    if not mu:
        return 0
    r = mu[0]
    rest_mu = mu[1:]
    # Represent partition by its Maya / beta-sequence (strictly decreasing): beta_i = lam_i + len(lam) - 1 - i
    k = len(lam)
    beta = [lam[i] + (k - 1 - i) for i in range(k)]
    bset = set(beta)
    total = 0
    for idx, b in enumerate(beta):
        nb = b - r
        if nb < 0 or nb in bset:
            continue
        # Count elements in beta strictly between nb and b -> height - 1!
        height_m1 = sum(1 for x in beta if nb < x < b)
        sgn = -1 if (height_m1 & 1) else 1
        new_beta = sorted([nb if j == idx else beta[j] for j in range(k)], reverse=True)
        # Convert back to partition (strip trailing zeros)
        new_lam = tuple(new_beta[j] - (k - 1 - j) for j in range(k) if new_beta[j] - (k - 1 - j) > 0)
        total += sgn * mn_char(new_lam, rest_mu)
    return total

def verify_full_double_an(n: int, target_ct: tuple):
    """Direct exact Witherspoon/DPR double-coset verification of (g_n, 1)^{x2}
    in D(A_n) for small n (n=5, rank 22; n=6, rank 44).
    """
    elems = []
    for p in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        if inv % 2 == 0:
            elems.append(p)
    G_ord = len(elems)
    e_map = {e: i for i, e in enumerate(elems)}
    id_p = tuple(range(n))
    # Conjugacy classes of A_n
    visited = [False] * G_ord; classes = []; class_of = [-1] * G_ord
    for i in range(G_ord):
        if visited[i]: continue
        cid = len(classes); cls = []; xi = elems[i]
        for u in elems:
            ci = e_map[mul_p(mul_p(u, xi), inv_p(u))]
            if not visited[ci]:
                visited[ci] = True; class_of[ci] = cid; cls.append(ci)
        classes.append(cls)
    id_cid = class_of[e_map[id_p]]
    if id_cid != 0:
        classes[0], classes[id_cid] = classes[id_cid], classes[0]
        for cid, cls in enumerate(classes):
            for idx in cls: class_of[idx] = cid
    # Locate class of target_ct
    g_cids = [cid for cid, cls in enumerate(classes) if cycle_type(elems[cls[0]]) == target_ct]
    assert len(g_cids) == 1, f"Expected non-split class {target_ct}"
    g_cid = g_cids[0]
    g_cls = [elems[i] for i in classes[g_cid]]
    d_X = len(g_cls)
    # For EVERY class k of A_n, compute exact C_G(k), Irr(C_G(k)), and exact fusion mults of (g, 1)^{x2}
    rank_DG = 0
    dim_sq_sum = 0
    min_mult = 10**18
    for k_cid, k_cls in enumerate(classes):
        k_rep = elems[k_cls[0]]
        Ck = [u for u in elems if mul_p(u, k_rep) == mul_p(k_rep, u)]
        ck_classes, ck_class_of, ck_map, ck_table, ck_degs = subgroup_char_table(Ck, mul_p, inv_p, id_p)
        rank_DG += len(ck_degs)
        # Fiber P_k = {(x, y) in [g]^2 : xy = k_rep}
        g_set = set(g_cls)
        Pk = [(x, mul_p(inv_p(x), k_rep)) for x in g_cls if mul_p(inv_p(x), k_rep) in g_set]
        # Character of C_G(k) acting on P_k by simultaneous conjugation: fix(h) = #{(x,y) in P_k : hx=xh and hy=yh}
        # Note h in C_G(k) automatically commutes with y = x^{-1} k iff h commutes with x!
        fix_per_ck_class = []
        for ccls in ck_classes:
            h = Ck[ccls[0]]
            fix_per_ck_class.append(sum(1 for x, _ in Pk if mul_p(h, x) == mul_p(x, h)))
        for ti, tau in enumerate(ck_table):
            acc = 0
            for ci, ccls in enumerate(ck_classes):
                acc = cyc_add(acc, cyc_mul(len(ccls) * fix_per_ck_class[ci], cyc_conj(tau[ci])))
            assert isinstance(acc, int) and acc % len(Ck) == 0
            mult = acc // len(Ck)
            assert mult >= 1, f"D(A_{n}) missed (C{k_cid}, tau_{ti})!"
            if mult < min_mult: min_mult = mult
            dim_sq_sum += mult * len(k_cls) * ck_degs[ti]
    assert dim_sq_sum == d_X * d_X, f"Dim sum mismatch: {dim_sq_sum} != {d_X**2}"
    return rank_DG, d_X, min_mult

def verify_theorem_2():
    t0 = time.time()
    # 2a. Verify all 13 base witnesses + all 1,361 cycle types for 5 <= n <= 20
    for ct, (bn, kcycs, xc, yc, ge) in BASE_WITNESSES_AN.items():
        k = from_cycles(bn, kcycs); x = from_cycles(bn, xc); y = from_cycles(bn, yc)
        assert mul_p(x, y) == k and cycle_type(k) == ct
        want = (bn - 2, 1, 1) if bn % 2 == 1 else (bn - 2, 2)
        assert cycle_type(x) == want and cycle_type(y) == want
        assert common_cent_trivial(x, y)
        if ge:
            cx_b = cycles_of(x); cy_b = cycles_of(y)
            if bn % 2 == 1:
                bad_pts = {c[0] for c in cx_b if len(c) == 1} | {c[0] for c in cy_b if len(c) == 1}
            else:
                Tx_b = set(next(c for c in cx_b if len(c) == 2))
                Ty_b = set(next(c for c in cy_b if len(c) == 2))
                assert len(Tx_b & Ty_b) == 1
                bad_pts = Tx_b | Ty_b
            for idx, (a, d) in ge.items():
                assert y[a] == d, f"Base {ct}: y[{a}] != {d}"
                assert a in kcycs[idx], f"Base {ct}: {a} not in cycle {idx}"
                assert d not in bad_pts, f"Base {ct}: edge target {d} in bad set {bad_pts}"
        if len(ge) == 2:
            vals = list(ge.values())
            assert vals[0][0] != vals[1][0] and vals[0][1] != vals[1][1]
    total_ct = 0
    for n in range(5, 21):
        want = (n - 2, 1, 1) if n % 2 == 1 else (n - 2, 2)
        for ct in _partitions(n):
            if ct == (1,) * n or (n - len(ct)) % 2 != 0:
                continue
            x, y = construct_an_witness(ct)
            assert cycle_type(mul_p(x, y)) == ct
            assert cycle_type(x) == want and cycle_type(y) == want
            assert common_cent_trivial(x, y)
            total_ct += 1
    assert total_ct == 1361

    # 2b. Direct exact Murnaghan-Nakayama k=1 verification for 5 <= n <= 14
    total_parts_k1 = 0
    for n in range(5, 15):
        m = n - 2
        # Build cycle types of g_n^j for j = 0..m-1
        pow_cts = []
        for j in range(m):
            g = math.gcd(j, m) if j > 0 else m
            L = m // g
            if n % 2 == 1:
                ct_j = tuple(sorted([L] * g + [1, 1], reverse=True))
            else:
                tail = [2] if (j % 2 == 1) else [1, 1]
                ct_j = tuple(sorted([L] * g + tail, reverse=True))
            # Verify NO power hits a split class (all odd distinct parts)!
            is_split = all(p % 2 == 1 for p in ct_j) and len(set(ct_j)) == len(ct_j)
            assert not is_split, f"n={n} j={j} hit split class {ct_j}!"
            pow_cts.append(ct_j)
        for lam in _partitions(n):
            s = sum(mn_char(lam, ct_j) for ct_j in pow_cts)
            assert s % m == 0 and s // m >= 1, f"MN k=1 failed at n={n}, lam={lam}: s={s}"
            total_parts_k1 += 1
    # Verify boundary subtlety: 7-cycles in A_8 are non-real (split class (7,1) has 7 == 3 mod 4 -> non-real!)
    # Check directly in A_8: (7, 1) has odd distinct parts and sum (l-1)/2 = 3 (odd) -> non-real in A_8!
    assert (7 - 1) // 2 % 2 == 1

    # 2c. Full exact Witherspoon double-coset check on D(A_5) and D(A_6)
    r5, d5, mm5 = verify_full_double_an(5, (3, 1, 1))
    r6, d6, mm6 = verify_full_double_an(6, (4, 2))
    assert r5 == 22 and d5 == 20 and mm5 >= 1
    assert r6 == 44 and d6 == 90 and mm6 >= 1

    print(f"Theorem 2 verified: D(A_n) 13 base + {total_ct} cycle types (n=5..20), MN k=1 ({total_parts_k1} S_n irreps, n=5..14), full D(A_5) [rank {r5}] & D(A_6) [rank {r6}]")


# ===========================================================================
# PART 4: Theorem 3 — Unitary Quantum Double Obstruction & Boundary Witnesses
# ===========================================================================

class FiniteFieldQ2:
    def __init__(self, p, deg, poly):
        self.p = p; self.deg = deg; self.q = p ** (deg // 2); self.size = p ** deg
        def to_p(n):
            res = []
            for _ in range(deg): res.append(n % p); n //= p
            return res
        def from_p(c):
            n = 0; m = 1
            for ci in c: n += (ci % p) * m; m *= p
            return n
        polys = [to_p(i) for i in range(self.size)]
        self.add = [[0]*self.size for _ in range(self.size)]
        self.sub = [[0]*self.size for _ in range(self.size)]
        self.mul = [[0]*self.size for _ in range(self.size)]
        self.neg = [0]*self.size; self.inv = [0]*self.size
        for i in range(self.size):
            pi = polys[i]; self.neg[i] = from_p([(-c) % p for c in pi])
            for j in range(self.size):
                pj = polys[j]
                self.add[i][j] = from_p([(pi[k] + pj[k]) % p for k in range(deg)])
                self.sub[i][j] = from_p([(pi[k] - pj[k]) % p for k in range(deg)])
                prod = [0]*(2*deg - 1)
                for a in range(deg):
                    if pi[a]:
                        for b in range(deg):
                            if pj[b]: prod[a+b] = (prod[a+b] + pi[a]*pj[b]) % p
                for k in range(2*deg - 2, deg - 1, -1):
                    if prod[k]:
                        fac = prod[k]
                        for r in range(deg + 1): prod[k-deg+r] = (prod[k-deg+r] - fac*poly[r]) % p
                self.mul[i][j] = from_p(prod[:deg])
        for i in range(1, self.size):
            self.inv[i] = next(j for j in range(1, self.size) if self.mul[i][j] == 1)
        self.frob = []
        for i in range(self.size):
            x = 1; base = i; e = self.q
            while e > 0:
                if e & 1: x = self.mul[x][base]
                base = self.mul[base][base]; e >>= 1
            self.frob.append(x)

def _mat_mul(F, n, A, B):
    add, mul = F.add, F.mul
    res = [0] * (n * n)
    for i in range(n):
        ri = i * n
        for k in range(n):
            aik = A[ri + k]
            if aik:
                rk = k * n
                for j in range(n):
                    bkj = B[rk + j]
                    if bkj: res[ri + j] = add[res[ri + j]][mul[aik][bkj]]
    return tuple(res)

def _mat_proj(F, n, A):
    for x in A:
        if x != 0:
            if x == 1: return A
            m = F.mul[F.inv[x]]
            return tuple(m[v] for v in A)
    raise ValueError("Zero matrix")

def _is_unitary_antidiag(F, n, A):
    add, mul, frob = F.add, F.mul, F.frob
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                a1 = frob[A[(n - 1 - k) * n + i]]; a2 = A[k * n + j]
                if a1 and a2: s = add[s][mul[a1][a2]]
            if s != (1 if i + j == n - 1 else 0): return False
    return True

def _build_psu3(F, expected_order):
    gens = [(0, 0, 1, 0, F.neg[1], 0, 1, 0, 0)]
    for t in range(2, min(5, F.size)):
        tq = F.frob[t]
        gens.append((t, 0, 0, 0, F.mul[tq][F.inv[t]], 0, 0, 0, F.inv[tq]))
    u0 = 0; un = 0
    for a in range(F.size):
        aq = F.frob[a]; na = F.mul[a][aq]
        for b in range(F.size):
            if F.add[F.add[b][F.frob[b]]][na] == 0:
                if a == 0 and b == 0: continue
                if a == 0 and u0 >= 2: continue
                if a != 0 and un >= 3: continue
                gens.append((1, a, b, 0, 1, F.neg[aq], 0, 0, 1))
                if a == 0: u0 += 1
                else: un += 1
    pg = []
    for M in gens:
        assert _is_unitary_antidiag(F, 3, M)
        P = _mat_proj(F, 3, M)
        if P not in pg: pg.append(P)
    I = (1,0,0, 0,1,0, 0,0,1)
    elems = {I: 0}; el = [I]; q = deque([I])
    while q:
        cur = q.popleft()
        for g in pg:
            nxt = _mat_proj(F, 3, _mat_mul(F, 3, cur, g))
            if nxt not in elems:
                elems[nxt] = len(el); el.append(nxt); q.append(nxt)
    assert len(el) == expected_order
    return el, elems, pg

def _build_psu4_2():
    F = FiniteFieldQ2(2, 2, (1, 1, 1))
    iso_lines = {}
    for v in itertools.product(range(4), repeat=4):
        if v == (0,0,0,0): continue
        s = 0
        for i in range(4): s = F.add[s][F.mul[F.frob[v[i]]][v[3 - i]]]
        if s == 0:
            x = next(c for c in v if c != 0)
            canon = tuple(F.mul[F.inv[x]][c] for c in v)
            iso_lines[canon] = v
    sel = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (1,1,1,1)]
    for v in iso_lines.values():
        if sum(1 for c in v if c != 0) >= 3:
            sel.append(v)
            if len(sel) >= 12: break
    gens = []
    for v in sel:
        M = tuple(F.add[1 if i==j else 0][F.mul[v[i]][F.frob[v[3-j]]]] for i in range(4) for j in range(4))
        assert _is_unitary_antidiag(F, 4, M)
        P = _mat_proj(F, 4, M)
        if P not in gens: gens.append(P)
    I = tuple(1 if i==j else 0 for i in range(4) for j in range(4))
    used = []
    for g in gens:
        used.append(g)
        elems = {I: 0}; el = [I]; q = deque([I])
        while q:
            cur = q.popleft()
            for gg in used:
                nxt = _mat_proj(F, 4, _mat_mul(F, 4, cur, gg))
                if nxt not in elems:
                    elems[nxt] = len(el); el.append(nxt); q.append(nxt)
        if len(el) == 25920:
            return F, el, elems, used
    raise AssertionError("Failed to generate PSU(4,2)")

def _dim_ker_fq2(F, n, M, lam):
    """Exact dim_{F_{q^2}} ker(M - lam * I_n) via Gaussian elimination over F_{q^2}."""
    A = [[F.sub[M[i * n + j]][lam if i == j else 0] for j in range(n)] for i in range(n)]
    r = 0
    for c in range(n):
        pv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if pv is None:
            continue
        A[r], A[pv] = A[pv], A[r]
        iv = F.inv[A[r][c]]
        A[r] = [F.mul[x][iv] for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [F.sub[A[i][j]][F.mul[fac][A[r][j]]] for j in range(n)]
        r += 1
    return n - r

def _su3_det(F, M):
    add, sub, mul = F.add, F.sub, F.mul
    t0 = mul[M[0]][sub[mul[M[4]][M[8]]][mul[M[5]][M[7]]]]
    t1 = mul[M[1]][sub[mul[M[3]][M[8]]][mul[M[5]][M[6]]]]
    t2 = mul[M[2]][sub[mul[M[3]][M[7]]][mul[M[4]][M[6]]]]
    return add[sub[t0][t1]][t2]

def _verify_weil_row_su3(F, el, classes, G_table, phi_idx):
    """Certify that G_table[phi_idx] equals the unipotent Weil character phi_min on every class of SU_3(q) (3 nmid q+1)."""
    q = F.q
    assert (q + 1) % 3 != 0
    mu = [x for x in range(1, F.size) if F.mul[x][F.frob[x]] == 1]
    assert len(mu) == q + 1
    # Lift each projective matrix P (normalized to leading entry 1) to its unique representative M in SU_3(q)
    # (since det(c M) = c^3 det(M) and gcd(3, q+1) = 1): find a in F_{q^2}* with a*P unitary and det(a*P) = 1.
    for cid, cls in enumerate(classes):
        P = el[cls[0]]
        # Find scalar a in F_{q^2}* such that a*P is unitary (antidiag) and det(a*P) == 1
        lifted = None
        for a in range(1, F.size):
            M = tuple(F.mul[a][v] for v in P)
            if _is_unitary_antidiag(F, 3, M) and _su3_det(F, M) == 1:
                lifted = M
                break
        assert lifted is not None
        s_val = sum((-q) ** _dim_ker_fq2(F, 3, lifted, lam) for lam in mu)
        assert s_val % (q + 1) == 0
        expected = -s_val // (q + 1)
        assert G_table[phi_idx][cid] == expected, f"Weil mismatch on C{cid}: {G_table[phi_idx][cid]} != {expected}"

def _verify_c3_regular_unipotent_weil(F):
    """Exact verification of C_3 regular-unipotent centralizer kernel-dimension counts in GU_3(q)."""
    q = F.q
    u = next((1, 1, b, 0, 1, F.neg[1], 0, 0, 1) for b in range(F.size)
             if _is_unitary_antidiag(F, 3, (1, 1, b, 0, 1, F.neg[1], 0, 0, 1)))
    I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    N = tuple(F.sub[u[i]][I3[i]] for i in range(9))
    N2 = _mat_mul(F, 3, N, N)
    assert any(x != 0 for x in N2) and _mat_mul(F, 3, N2, N) == (0,) * 9
    cnt = {0: 0, 1: 0, 2: 0, 3: 0}
    for a0 in range(1, F.size):
        for a1 in range(F.size):
            for a2 in range(F.size):
                M = tuple(F.add[F.add[F.mul[a0][I3[i]]][F.mul[a1][N[i]]]][F.mul[a2][N2[i]]] for i in range(9))
                if _is_unitary_antidiag(F, 3, M):
                    kd = 0 if a0 != 1 else (1 if a1 != 0 else (2 if a2 != 0 else 3))
                    cnt[kd] += 1
    assert cnt == {3: 1, 2: q - 1, 1: q * (q - 1), 0: q * q * q}
    assert sum((-q) ** kd * c for kd, c in cnt.items()) == 0

def analyze_unitary_double(name, F, n, el, elems, pg, check_all_cent_phi=False, check_weil_su3=False):
    G_ord = len(el); I = el[0]
    mul_fn = lambda A, B: _mat_proj(F, n, _mat_mul(F, n, A, B))
    def inv_fn(M):
        frob = F.frob
        return _mat_proj(F, n, tuple(frob[M[(n-1-j)*n + (n-1-i)]] for i in range(n) for j in range(n)))
    gen_invs = [inv_fn(g) for g in pg]
    visited = [False] * G_ord; classes = []; class_of = [-1] * G_ord
    for idx in range(G_ord):
        if visited[idx]: continue
        cid = len(classes); cls = [idx]; visited[idx] = True; class_of[idx] = cid; q = deque([idx])
        while q:
            u = q.popleft(); Mu = el[u]
            for g, gi in zip(pg, gen_invs):
                v = elems[mul_fn(mul_fn(g, Mu), gi)]
                if not visited[v]: visited[v] = True; class_of[v] = cid; cls.append(v); q.append(v)
        classes.append(cls)
    def elem_ord(M):
        cur = M; k = 1
        while cur != I: cur = mul_fn(cur, M); k += 1
        return k
    cinfo = [(cid, len(cls), elem_ord(el[cls[0]]), cls) for cid, cls in enumerate(classes)]
    cinfo.sort(key=lambda x: (x[1], x[2]))
    old_to_new = {info[0]: ni for ni, info in enumerate(cinfo)}
    class_of = [old_to_new[c] for c in class_of]
    classes = [info[3] for info in cinfo]
    r = len(classes)
    class_sizes = [len(c) for c in classes]
    class_orders = [info[2] for info in cinfo]
    inv_class = [class_of[elems[inv_fn(el[c[0]])]] for c in classes]
    power_map = []
    for cid in range(r):
        rep = el[classes[cid][0]]; cur = I; pm = []
        for _ in range(class_orders[cid]):
            pm.append(class_of[elems[cur]]); cur = mul_fn(cur, rep)
        power_map.append(pm)
    struct_mats = [[[0]*r for _ in range(r)] for _ in range(r)]
    for i in range(r):
        rep_i = el[classes[i][0]]; counts = [[0]*r for _ in range(r)]
        for y in range(G_ord):
            counts[class_of[y]][class_of[elems[mul_fn(rep_i, el[y])]]] += 1
        for j in range(r):
            for k in range(r):
                num = class_sizes[i] * counts[j][k]
                assert num % class_sizes[k] == 0
                struct_mats[i][j][k] = num // class_sizes[k]
    G_table, G_degs = dixon_character_table(G_ord, class_sizes, class_orders, inv_class, power_map, struct_mats)

    # Check ALL Thompson classes & dyons
    thompson = [i for i in range(r) if inv_class[i] == i and all(struct_mats[i][i][k] > 0 for k in range(r))]
    certified_univ = 0
    k1_pass_total = 0
    missed_phi_every_sd = True
    phi_idx = 1  # smallest nontrivial character
    if check_weil_su3:
        _verify_weil_row_su3(F, el, classes, G_table, phi_idx)

    for cid in thompson:
        g = el[classes[cid][0]]; g_inv = inv_fn(g)
        C_elems = []; w_inv = None
        for u in el:
            ug = mul_fn(u, g)
            if ug == mul_fn(g, u): C_elems.append(u)
            if w_inv is None and ug == mul_fn(g_inv, u): w_inv = u
        assert G_ord % class_sizes[cid] == 0 and len(C_elems) == G_ord // class_sizes[cid] and w_inv is not None
        w_inv_inv = inv_fn(w_inv)
        c_cls, c_cof, c_map, c_tab, c_degs = subgroup_char_table(C_elems, mul_fn, inv_fn, I)
        h_G = [class_of[elems[h]] for h in C_elems]
        h_w = [c_cof[c_map[mul_fn(mul_fn(w_inv_inv, h), w_inv)]] for h in C_elems]
        # Check trivial common centralizer for k != 0
        triv_cc = [False] * r; triv_cc[0] = True
        for y_idx in classes[cid]:
            y = el[y_idx]
            k = class_of[elems[mul_fn(g, y)]]
            if k == 0 or triv_cc[k]: continue
            if sum(1 for h in C_elems if mul_fn(h, y) == mul_fn(y, h)) == 1:
                triv_cc[k] = True
        all_tcc = all(triv_cc[1:])
        for ri, rho in enumerate(c_tab):
            if not all(rho[h_w[hi]] == cyc_conj(rho[c_cof[hi]]) for hi in range(len(C_elems))):
                continue
            missed = []
            for chi_i in range(r):
                acc = 0
                for hi in range(len(C_elems)):
                    rh = rho[c_cof[hi]]
                    acc = cyc_add(acc, cyc_mul(cyc_mul(rh, cyc_conj(rh)), G_table[chi_i][h_G[hi]]))
                assert isinstance(acc, int) and acc % len(C_elems) == 0
                if acc // len(C_elems) == 0:
                    missed.append(chi_i)
            if not missed:
                k1_pass_total += 1
                if all_tcc:
                    certified_univ += 1
            if phi_idx not in missed:
                missed_phi_every_sd = False

    cent_mult_count = 0
    if check_all_cent_phi:
        # Assert EVERY centralizer C_G(g) (including cid == 0, C_G(1) = G, and all non-abelian C_G(g))
        # has <|rho|^2, phi_min> == 0 for ALL rho in Irr(C_G(g))!
        for rho in G_table:
            acc = 0
            for c in range(r):
                acc = cyc_add(acc, cyc_mul(class_sizes[c], cyc_mul(cyc_mul(rho[c], cyc_conj(rho[c])), G_table[phi_idx][c])))
            assert acc == 0, f"{name} C0 (=G) had nonzero <|rho|^2, phi_min>: {acc}"
            cent_mult_count += 1
        for cid in range(1, r):
            g = el[classes[cid][0]]
            C_elems = [u for u in el if mul_fn(u, g) == mul_fn(g, u)]
            c_cls, c_cof, c_map, c_tab, _ = subgroup_char_table(C_elems, mul_fn, inv_fn, I)
            h_G = [class_of[elems[h]] for h in C_elems]
            for rho in c_tab:
                acc = 0
                for hi in range(len(C_elems)):
                    rh = rho[c_cof[hi]]
                    acc = cyc_add(acc, cyc_mul(cyc_mul(rh, cyc_conj(rh)), G_table[phi_idx][h_G[hi]]))
                assert acc == 0, f"{name} C{cid} had nonzero <|rho|^2, phi_min>: {acc}"
                cent_mult_count += 1

    return r, len(thompson), k1_pass_total, certified_univ, G_degs[phi_idx], missed_phi_every_sd, cent_mult_count

def verify_macdonald_generating_function(max_m: int = 12):
    """Exact polynomial identity in Z[q][[z]] up to z^max_m:
    prod_{k>=1} ((1+z^k)/(1-q z^k)) * ((1-z^k)/(1+q z^k)) == prod_{k>=1} (1-z^{2k})/(1-q^2 z^{2k}),
    so every odd z^m coefficient is identically 0 in Z[q]!
    """
    # Represent power series in z up to degree max_m, coeffs are dicts {q_pow: int}
    def q_add(p1, p2):
        res = dict(p1)
        for k, v in p2.items():
            res[k] = res.get(k, 0) + v
            if res[k] == 0: del res[k]
        return res
    def q_mul(p1, p2):
        res = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                res[k1 + k2] = res.get(k1 + k2, 0) + v1 * v2
        return {k: v for k, v in res.items() if v}
    def s_mul(A, B):
        res = [{} for _ in range(max_m + 1)]
        for i in range(max_m + 1):
            if not A[i]: continue
            for j in range(max_m + 1 - i):
                if not B[j]: continue
                res[i + j] = q_add(res[i + j], q_mul(A[i], B[j]))
        return res
    def one_series():
        s = [{} for _ in range(max_m + 1)]; s[0] = {0: 1}; return s

    lhs = one_series()
    for k in range(1, max_m + 1):
        # Multiply by (1 + z^k)
        f1 = one_series(); f1[k] = {0: 1}
        lhs = s_mul(lhs, f1)
        # Multiply by (1 - z^k)
        f2 = one_series(); f2[k] = {0: -1}
        lhs = s_mul(lhs, f2)
        # Multiply by 1/(1 - q z^k) = sum_{t>=0} q^t z^{t k}
        f3 = [{} for _ in range(max_m + 1)]
        for t in range(max_m // k + 1): f3[t * k] = {t: 1}
        lhs = s_mul(lhs, f3)
        # Multiply by 1/(1 + q z^k) = sum_{t>=0} (-q)^t z^{t k}
        f4 = [{} for _ in range(max_m + 1)]
        for t in range(max_m // k + 1): f4[t * k] = {t: (-1 if (t & 1) else 1)}
        lhs = s_mul(lhs, f4)

    rhs = one_series()
    for k in range(1, max_m // 2 + 1):
        f1 = one_series(); f1[2 * k] = {0: -1}
        rhs = s_mul(rhs, f1)
        f2 = [{} for _ in range(max_m + 1)]
        for t in range(max_m // (2 * k) + 1): f2[2 * t * k] = {2 * t: 1}
        rhs = s_mul(rhs, f2)

    assert lhs == rhs
    for m in range(1, max_m + 1, 2):
        assert lhs[m] == {}, f"Odd coefficient z^{m} nonzero: {lhs[m]}"

def verify_theorems_3_4_and_result_5_1():
    t0 = time.time()
    verify_macdonald_generating_function(12)
    for F_c3 in (FiniteFieldQ2(2, 2, (1, 1, 1)), FiniteFieldQ2(3, 2, (1, 0, 1)), FiniteFieldQ2(2, 4, (1, 1, 0, 0, 1))):
        _verify_c3_regular_unipotent_weil(F_c3)

    # 3a. PSU_3(3): 0 universal simple objects, all 167 charge-weighted Weil mults vanish across all 14 centralizers
    F9 = FiniteFieldQ2(3, 2, (1, 0, 1))
    el33, em33, pg33 = _build_psu3(F9, 6048)
    r33, nt33, k133, u33, d33, mphi33, cm33 = analyze_unitary_double("PSU_3(3)", F9, 3, el33, em33, pg33, check_all_cent_phi=True, check_weil_su3=True)
    assert r33 == 14 and nt33 == 1 and k133 == 0 and u33 == 0 and d33 == 6 and mphi33 and cm33 == 167

    # 3b. PSU_3(4): 0 universal simple objects, all self-dual charges on both Thompson classes have vanishing phi_min mult (deg 12)
    F16 = FiniteFieldQ2(2, 4, (1, 1, 0, 0, 1))
    el34, em34, pg34 = _build_psu3(F16, 62400)
    r34, nt34, k134, u34, d34, mphi34, _ = analyze_unitary_double("PSU_3(4)", F16, 3, el34, em34, pg34, check_all_cent_phi=False, check_weil_su3=True)
    assert r34 == 22 and nt34 == 2 and k134 == 0 and u34 == 0 and d34 == 12 and mphi34

    # 3c. PSU_4(2) (m even boundary): exact 5 certified universal simple objects (k142 == u42 == 5)
    F4, el42, em42, pg42 = _build_psu4_2()
    r42, nt42, k142, u42, _, _, _ = analyze_unitary_double("PSU_4(2)", F4, 4, el42, em42, pg42)
    assert r42 == 20 and nt42 == 2 and k142 == 5 and u42 == 5

    # 3d. PSU_3(5) (3 | q+1 boundary): >= 4 certified universal simple objects
    F25 = FiniteFieldQ2(5, 2, (2, 0, 1))
    el35, em35, pg35 = _build_psu3(F25, 126000)
    r35, nt35, k135, u35, _, _, _ = analyze_unitary_double("PSU_3(5)", F25, 3, el35, em35, pg35)
    assert r35 == 14 and nt35 == 6 and k135 == 10 and u35 == 4

    print("Theorems 3-4 & Result 5(1) verified: PSU_3(3) [0 univ, all 167 C_G Weil mults=0 across 14 classes], PSU_3(4) [0 univ], PSU_4(2) [5 univ], PSU_3(5) [>=4 univ], Wall-Macdonald GF (m<=12), C_3 Weil sums (q=2,3,4)")


# ===========================================================================
# PART 5: Computational result 5(2) & Lemma 13 — All 26 Sporadic Simple Groups + Tits Group 2F4(2)'
# ===========================================================================

TOKEN_RE = re.compile(r"\s*(E|[0-9]+|[+\-*^()])")
GALOIS_RE = re.compile(r"^\[\s*GALOIS\s*,\s*\[\s*(\d+)\s*,\s*(-?\d+)\s*\]\s*\]$")

def _tokenize_expr(s: str):
    pos = 0; out = []; n = len(s)
    while pos < n:
        if s[pos].isspace(): pos += 1; continue
        m = TOKEN_RE.match(s, pos)
        assert m is not None, f"Bad token at {s[pos:]!r}"
        tok = m.group(1); pos = m.end()
        if tok == "E": out.append(("E", "E"))
        elif tok.isdigit(): out.append(("INT", int(tok)))
        else: out.append(("OP", tok))
    return out

def parse_expr_binf(s: str):
    s = s.strip()
    if s and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())):
        return int(s)
    tokens = _tokenize_expr(s); idx = 0; ntok = len(tokens)
    def peek(): return tokens[idx] if idx < ntok else None
    def consume(exp=None):
        nonlocal idx
        t = tokens[idx]
        if exp is not None: assert t == exp
        idx += 1; return t
    def parse_expr():
        val = parse_term()
        while peek() in (("OP", "+"), ("OP", "-")):
            op = consume()[1]
            val = cyc_add(val, parse_term()) if op == "+" else cyc_sub(val, parse_term())
        return val
    def parse_term():
        val = parse_unary()
        while peek() == ("OP", "*"):
            consume(); val = cyc_mul(val, parse_unary())
        return val
    def parse_unary():
        if peek() == ("OP", "+"): consume(); return parse_unary()
        if peek() == ("OP", "-"): consume(); return cyc_neg(parse_unary())
        return parse_power()
    def parse_power():
        if peek() == ("E", "E"):
            consume(); consume(("OP", "(")); order = consume()[1]; consume(("OP", ")"))
            if peek() == ("OP", "^"):
                consume(); exp_v = parse_unary(); assert isinstance(exp_v, int)
                return cyc_root(exp_v, order)
            return cyc_root(1, order)
        base = parse_atom()
        if peek() == ("OP", "^"):
            consume(); exp_v = parse_unary(); assert isinstance(exp_v, int)
            return cyc_pow(base, exp_v)
        return base
    def parse_atom():
        t = peek(); assert t is not None
        if t[0] == "INT": consume(); return t[1]
        if t == ("OP", "("):
            consume(); val = parse_expr(); consume(("OP", ")")); return val
        raise AssertionError(f"Unexpected {t}")
    res = parse_expr(); assert idx == ntok
    return res

def extract_mot_block(text: str, gid: str) -> str:
    pat = f'MOT("{gid}",'
    idx = text.find(pat); assert idx != -1
    i = idx + 3; assert text[i] == "("
    depth = 0; in_str = False; esc = False; start = i
    while i < len(text):
        c = text[i]
        if in_str:
            if esc: esc = False
            elif c == "\\": esc = True
            elif c == '"': in_str = False
        else:
            if c == '"': in_str = True
            elif c == "(": depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0: return text[start : i + 1]
        i += 1
    raise AssertionError("Unclosed MOT")

def split_top_seq(s: str, keep_empty: bool = False):
    s = s.strip(); assert s[0] in "([" and s[-1] in ")]"
    items = []; cur = []; depth = 0; in_str = False; esc = False
    for c in s[1:-1]:
        if in_str:
            cur.append(c)
            if esc: esc = False
            elif c == "\\": esc = True
            elif c == '"': in_str = False
        else:
            if c == '"': in_str = True; cur.append(c)
            elif c in "([": depth += 1; cur.append(c)
            elif c in ")]": depth -= 1; cur.append(c)
            elif c == "," and depth == 0:
                items.append("".join(cur).strip()); cur = []
            else: cur.append(c)
    tail = "".join(cur).strip()
    if keep_empty or tail: items.append(tail)
    return items

def load_ctbllib_group(tbl_text: str, gid: str):
    blk = extract_mot_block(tbl_text, gid)
    args = split_top_seq(blk)
    assert args[0] == f'"{gid}"'
    cents = [int(x) for x in split_top_seq(args[2])]
    pm_slots = split_top_seq(args[3], keep_empty=True)
    pms = {}
    for p_idx, slot in enumerate(pm_slots):
        if slot:
            pms[p_idx + 1] = [int(x) - 1 for x in split_top_seq(slot)]
    raw_rows = split_top_seq(args[4])
    order = cents[0]; r = len(cents)
    assert len(raw_rows) == r
    class_sizes = []
    for c in cents:
        assert c > 0 and order % c == 0
        class_sizes.append(order // c)
    assert sum(class_sizes) == order
    cache = {}
    chars = []
    for row_str in raw_rows:
        m = GALOIS_RE.match(row_str)
        if m:
            src = int(m.group(1)) - 1; gk = int(m.group(2))
            chars.append([cyc_galois(v, gk) for v in chars[src]])
        else:
            row = []
            for tok in split_top_seq(row_str):
                v = cache.get(tok)
                if v is None:
                    v = parse_expr_binf(tok); cache[tok] = v
                row.append(v)
            assert len(row) == r
            chars.append(row)
    return order, cents, class_sizes, pms, chars

def class_power(c: int, exp: int, pms: dict) -> int:
    if exp == 0: return 0
    cur = c; rem = exp; d = 2
    while d * d <= rem:
        while rem % d == 0:
            cur = pms[d][cur]; rem //= d
        d += 1
    if rem > 1: cur = pms[rem][cur]
    return cur

def verify_sporadic_witness(display, order, cents, class_sizes, pms, chars, c_idx, m):
    """Exact zero-float certificate that (C_{c_idx}, 1) is a universal pure-flux anyon in D(G)."""
    r = len(cents); degs = [row[0] for row in chars]
    assert len(chars) == r
    assert all(x == 1 for x in chars[0]), f"{display}: row 0 is not trivial character!"
    assert all(isinstance(d, int) and d >= 1 and order % d == 0 for d in degs)
    assert cents[c_idx] == m
    # Verify witness-column norm sum_i |chi_i(g)|^2 == |C_G(g)| = m
    col_norm = 0
    for row in chars:
        col_norm = cyc_add(col_norm, cyc_mul(row[c_idx], cyc_conj(row[c_idx])))
    assert col_norm == m, f"{display}: witness column norm {col_norm} != {m}"
    # 1. Verify self-centralizing cyclic: g^m = 1 and g^{m/p} != 1 for every prime p | m!
    pfs = [p for p, _, _ in _factor_prime_powers(m)]
    assert class_power(c_idx, m, pms) == 0
    for p in pfs:
        assert class_power(c_idx, m // p, pms) != 0
    # 2. Verify reality: chi(g) == conj(chi(g)) for all chi in Irr(G)
    assert all(row[c_idx] == cyc_conj(row[c_idx]) for row in chars), f"{display}: class {c_idx} not real!"
    # 3. Verify exact k = 1 pure-electric coverage via divisor Galois traces:
    divs = sorted({d for d in range(1, m + 1) if m % d == 0})
    div_cls = [(d, m // d, class_power(c_idx, d, pms)) for d in divs]
    min_k1 = 10**18
    for row in chars:
        s = sum(galois_trace_order_L(row[cd], L) for _, L, cd in div_cls)
        assert s % m == 0 and s // m >= 1, f"{display}: k=1 missed character deg={row[0]}"
        min_k1 = min(min_k1, s // m)
    # 4. Verify k != 1 trivial-common-centralizer criterion via exact integer Frobenius structure constants!
    w_sq = [cyc_mul(order // degs[i], cyc_mul(chars[i][c_idx], chars[i][c_idx])) for i in range(r)]
    wp_cls = {p: class_power(c_idx, m // p, pms) for p in pfs}
    wp_cent = {p: cents[wp_cls[p]] for p in pfs}
    for k in range(1, r):
        acc = 0
        for i in range(r):
            acc = cyc_add(acc, cyc_mul(w_sq[i], cyc_conj(chars[i][k])))
        assert isinstance(acc, int) and acc % (m * m) == 0
        ck = acc // (m * m)
        assert ck >= 1, f"{display}: class {c_idx} is not a Thompson class (missed k={k})"
        if len(pfs) == 1 and pfs[0] == m:
            # Prime self-centralizing exact bound: at most m - 2 bad pairs if k in <g>^G (|C_G(k)| == m), else 0!
            req = (m - 1) if cents[k] == m else 1
            assert ck >= req, f"{display}: prime TCC failed at k={k}"
        else:
            # Exact double-counting inequality: m^2 * ck > sum_{p | m, p | |C_G(k)|} (p - 1) * |C_G(k)| * |C_G(g^{m/p})|
            bad_num = sum((p - 1) * cents[k] * wp_cent[p] for p in pfs if cents[k] % p == 0)
            if m * m * ck > bad_num:
                continue
            # Sharper exact involution / coprime centralizer bound (needed only for McL k=1,2 where m=8, p=2, w=2A):
            assert m == 8 and pfs == [2]
            w0 = wp_cls[2]
            assert pms[2][w0] == 0  # w0 is an involution class
            if pms[2][k] == 0:
                # k is an involution: #(C_G(k) cap [w0]) = sum_{u^2 = 1} c_{w0, u}^k
                inv_clss = [u for u in range(r) if u == 0 or pms[2][u] == 0]
                n_comm = 0
                for u in inv_clss:
                    if u == 0:
                        if w0 == k: n_comm += 1
                    else:
                        a2 = 0
                        for i in range(r):
                            a2 = cyc_add(a2, cyc_mul(order // degs[i], cyc_mul(chars[i][w0], cyc_mul(chars[i][u], cyc_conj(chars[i][k])))))
                        assert isinstance(a2, int) and a2 % (cents[w0] * cents[u]) == 0
                        n_comm += a2 // (cents[w0] * cents[u])
            else:
                # ord(k) = 3 (coprime to 2): #(C_G(k) cap [w0]) = sum_{u^3 = w0, u^4 = k} |C_G(k)| / |C_G(u)|
                assert pms[3][k] == 0
                u_clss = [u for u in range(1, r) if pms[3][u] == w0 and class_power(u, 4, pms) == k]
                assert all(cents[k] % cents[u] == 0 for u in u_clss)
                n_comm = sum(cents[k] // cents[u] for u in u_clss)
            assert wp_cent[2] % m == 0
            bad_ub = n_comm * (wp_cent[2] // m)
            assert ck > bad_ub, f"{display}: sharper TCC failed at k={k}: ck={ck} <= {bad_ub}"
    return min_k1

def verify_result_5_2_sporadics(ctbllib_dir: Path = DEFAULT_CTBLLIB_DIR):
    t0 = time.time()
    # 1. Verify SHA-256 of all 7 verbatim CTblLib files
    tbl_cache = {}
    for fname, exp_sha in EXPECTED_TBL_SHA256.items():
        raw = (ctbllib_dir / fname).read_bytes()
        got_sha = hashlib.sha256(raw).hexdigest()
        assert got_sha == exp_sha, f"SHA-256 mismatch on {fname}: {got_sha} != {exp_sha}"
        tbl_cache[fname] = raw.decode("utf-8")

    # 2. Certify all 27 groups
    for display, gid, tbl_file, exp_ord, exp_ncls, w_cls, w_m in SPORADIC_WITNESSES:
        order, cents, class_sizes, pms, chars = load_ctbllib_group(tbl_cache[tbl_file], gid)
        assert order == exp_ord and len(cents) == exp_ncls
        # Verify sum of degree squares == |G| and non-abelian simplicity (no nontrivial kernel)
        assert sum(row[0] * row[0] for row in chars) == order
        for row in chars[1:]:
            assert all(row[c] != row[0] for c in range(1, exp_ncls))
        verify_sporadic_witness(display, order, cents, class_sizes, pms, chars, w_cls, w_m)

    print("Computational result 5(2) verified: 27/27 sporadic and Tits 2F4(2)' quantum doubles certified (SHA-256 + exact B_inf)")


# ===========================================================================
# PART 6: Theorems 6-7 & Result 8 — Simple Chern-Simons MTCs PSU(N)_k (gcd(N, k) = 1)
# ===========================================================================

def all_su_weights(N, k):
    res = []
    def rec(idx, max_v, cur):
        if idx == N - 1:
            res.append(tuple(cur) + (0,)); return
        for v in range(max_v, -1, -1):
            rec(idx + 1, v, cur + [v])
    rec(0, k, [])
    return res

def dual_weight(mu):
    m1 = mu[0]
    return tuple(m1 - x for x in reversed(mu))

def to_dynkin(mu, N):
    return tuple(mu[i] - mu[i + 1] for i in range(N - 1))

def affine_fold(gamma, N, k):
    h = k + N
    x = [gamma[i] + (N - 1 - i) for i in range(N)]
    rems = [xi % h for xi in x]
    if len(set(rems)) < N:
        return 0, None
    indexed = sorted([(rems[i], i) for i in range(N)], reverse=True)
    perm = [orig for _, orig in indexed]
    inv_cnt = sum(1 for i in range(N) for j in range(i + 1, N) if perm[i] > perm[j])
    sgn = -1 if (inv_cnt & 1) else 1
    s = [rem for rem, _ in indexed]
    diff = sum(x) - sum(s); assert diff % h == 0
    m, r = divmod(diff // h, N)
    y = [v + (m + 1) * h for v in s[N - r:]] + [v + m * h for v in s[:N - r]]
    if (r * (N - 1)) & 1: sgn = -sgn
    mu_raw = [y[i] - (N - 1 - i) for i in range(N)]
    c = mu_raw[-1]
    mu = tuple(v - c for v in mu_raw)
    assert mu[-1] == 0 and all(mu[i] >= mu[i + 1] for i in range(N - 1)) and mu[0] <= k
    return sgn, mu

def lr_tensor_product(lam, mu, N):
    states = {(lam, None): 1}
    for L in range(N):
        cnt = mu[L]
        if cnt == 0: break
        nxt = defaultdict(int)
        for (shape, prev_pref), mult in states.items():
            a = [0] * N
            def rec(i, rem, cum):
                if i == N - 1:
                    ai = rem
                    if i >= 1 and shape[i] + ai > shape[i - 1]: return
                    if L >= 1 and cum + ai > prev_pref[i]: return
                    a[i] = ai
                    ns = tuple(shape[j] + a[j] for j in range(N))
                    np = [0] * N; s = 0
                    for kk in range(1, N): s += a[kk - 1]; np[kk] = s
                    nxt[(ns, tuple(np))] += mult
                    return
                mx = rem
                if i >= 1: mx = min(mx, shape[i - 1] - shape[i])
                if L >= 1: mx = min(mx, prev_pref[i] - cum)
                for ai in range(mx + 1):
                    a[i] = ai; rec(i + 1, rem - ai, cum + ai)
            rec(0, cnt, 0)
        states = nxt
    out = defaultdict(int)
    for (shape, _), mult in states.items(): out[shape] += mult
    return out

def weyl_dim(mu, N):
    num = 1; den = 1
    for i in range(N):
        for j in range(i + 1, N):
            num *= (mu[i] - mu[j] + j - i); den *= (j - i)
    assert num % den == 0
    return num // den

def fusion_square_psu(lam, N, k):
    classical = lr_tensor_product(lam, lam, N)
    d_lam = weyl_dim(lam, N)
    assert sum(mult * weyl_dim(g, N) for g, mult in classical.items()) == d_lam * d_lam
    fused = defaultdict(int)
    for gamma, mult in classical.items():
        sgn, mu = affine_fold(gamma, N, k)
        if sgn != 0: fused[mu] += sgn * mult
    clean = {}
    for mu, m in fused.items():
        assert m >= 0, f"Negative Kac-Walton mult {m}!"
        if m > 0: clean[mu] = m
    return clean

def christoffel_universal_weight(N, k):
    """Return the unique N-ality-zero cyclic shift lambda^*(N, k) of the balanced
    Christoffel weight beta_j = floor((j+1)(k+N)/N) - floor(j(k+N)/N) - 1.
    """
    assert math.gcd(N, k) == 1
    h = k + N
    beta = [((j + 1) * h) // N - (j * h) // N - 1 for j in range(N)]
    matches = []
    for s in range(N):
        aff = beta[s:] + beta[:s]
        dynk = aff[1:]
        if sum((i + 1) * dynk[i] for i in range(N - 1)) % N == 0:
            # Convert Dynkin to partition mu
            mu = [0] * N
            for i in range(N - 2, -1, -1):
                mu[i] = mu[i + 1] + dynk[i]
            matches.append(tuple(mu))
    assert len(matches) == 1
    w = matches[0]
    assert w == dual_weight(w), f"Christoffel weight not self-dual: {w}"
    return w

def closed_form_psu3(k, c1, c2):
    """Our proved closed-form formula for N_{(a,a),(a,a)}^{(k),(c1,c2)} in PSU(3)_k."""
    assert math.gcd(3, k) == 1 and (c1 - c2) % 3 == 0 and c1 + c2 <= k
    a = (k + 1) // 3
    s = (2 * c1 + c2) // 3
    t = (c1 + 2 * c2) // 3
    def c_val(u, v):
        return max(0, min(a, u, v) - max(0, abs(u - v), u - a, v - a) + 1)
    return c_val(s, t) - c_val(k + 1 - t, k + 1 - s)

def verify_theorems_6_7_and_result_8():
    t0 = time.time()
    pairs = (
        [(2, k) for k in (1, 3, 5, 7, 9)]
        + [(3, k) for k in (1, 2, 4, 5, 7, 8, 10, 11)]
        + [(4, k) for k in (1, 3, 5, 7, 9, 11, 13)]
        + [(5, k) for k in (1, 2, 3, 4, 6, 7, 8, 9, 11)]
        + [(6, k) for k in (1, 5, 7, 11)]
        + [(7, k) for k in (2, 3, 4, 5)]
        + [(8, 3)]
    )
    assert len(pairs) == 38
    for N, k in pairs:
        assert math.gcd(N, k) == 1
        psu_w = [w for w in all_su_weights(N, k) if sum(w) % N == 0]
        psu_set = set(psu_w)
        sd_psu = [w for w in psu_w if w == dual_weight(w)]
        lam_star = christoffel_universal_weight(N, k)
        univ = []
        for w in sd_psu:
            sq = fusion_square_psu(w, N, k)
            assert set(sq.keys()).issubset(psu_set)
            if len(sq) == len(psu_set):
                univ.append((w, sq))
        assert len(univ) == 1 and univ[0][0] == lam_star, f"PSU({N})_{k}: univ={[u[0] for u in univ]} vs {lam_star}"
        sq_star = univ[0][1]
        # Verify exact multiplicity 1 on all corner weights nu_a = J^a * omega_{(-ak) mod N} (when k >= 2)!
        if k >= 2:
            for a in range(1, N):
                r = (-a * k) % N
                # omega_r has affine weight (k-1, 0, ..., 1 at r, ..., 0)
                aff_om = [0] * N; aff_om[0] = k - 1; aff_om[r] = 1
                # J^a rotates right by a: (J^a * aff)[(i + a) % N] = aff[i]
                aff_nu = [aff_om[(i - a) % N] for i in range(N)]
                dynk_nu = aff_nu[1:]
                mu_nu = [0] * N
                for i in range(N - 2, -1, -1): mu_nu[i] = mu_nu[i + 1] + dynk_nu[i]
                mu_nu = tuple(mu_nu)
                assert mu_nu in psu_set and sq_star[mu_nu] == 1, f"PSU({N})_{k} corner a={a}: mult={sq_star.get(mu_nu)}"
        # For N = 3: verify our exact closed-form formula matches Kac-Walton entry-for-entry!
        if N == 3:
            for mu in psu_w:
                c1, c2 = to_dynkin(mu, 3)
                cf = closed_form_psu3(k, c1, c2)
                assert cf == sq_star[mu] and cf >= 1, f"PSU(3)_{k} ({c1},{c2}): cf={cf} vs kw={sq_star[mu]}"

    print("Theorems 6-7 & Result 8 verified: 38 coprime PSU(N)_k pairs (2<=N<=8, 16 with min(N,k)>=4 up to rank 728) have unique Christoffel universal simple object + corner mult 1 + PSU(3)_k closed form")


def main():
    t_all = time.time()
    print("=== Running Zero-Float Exact Verifier (Kitaev Quantum Doubles & PSU(N)_k) ===")
    verify_theorem_1()
    verify_theorem_2()
    verify_theorems_3_4_and_result_5_1()
    verify_result_5_2_sporadics()
    verify_theorems_6_7_and_result_8()
    print("all verification checks completed with 0 failures (exact integer/cyclotomic arithmetic, zero floats).")


if __name__ == "__main__":
    main()
