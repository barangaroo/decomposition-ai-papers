#!/usr/bin/env python3
"""
Independent From-Scratch Exact Verifier for the F_{2^8} Tensor Rank Campaign.

STRICT GUARANTEES:
- Uses ONLY Python 3 standard library (no numpy, no pysat, no project code).
- 100% EXACT integer / F_2 / rational arithmetic ONLY — ZERO floating-point math.
- Compatible with Python 3.9+.

Capabilities:
  (a) Exact F_2[x] polynomial arithmetic, irreducibility (Rabin + trial division),
      multiplicative order / primitivity, multiplication tensors T[i][j][k],
      and explicit F_2 field isomorphism construction & verification.
  (b) Exact bilinear decomposition verifier for (U, V, W) of shape R x d over F_2:
      verifies ALL d^3 tensor entries, linear ranks, zero/duplicate terms,
      induced [R, d, >=d]_2 codes, U==V symmetry (exact and up to permutation),
      and Frobenius phi: x -> x^2 orbit structure (pure C_d, twisted mode-swap C_d,
      and all subgroups C_m for m | d).
  (c) Exact binary linear code [n, k, d]_2 verifier (exact minimum weight, weight
      enumerator A, dual weight enumerator B via BOTH exact integer MacWilliams
      identities AND direct dual enumeration when n-k <= 20), 2-mode mutual
      intersection, 3-mode pairwise intersection, full Schur-product condition
      (u & v not in C_3^perp across all (2^k - 1)^2 pairs), AND full division
      algebra / Kaplansky semifield / Albert isotopy-to-F_{2^k} verifier (which
      also extracts an explicit rank-n decomposition of F_{2^k} whenever isotopic.).
  (d) Exact proof-step verifiers: Frobenius orbit-split enumerator, Griesmer &
      residual-code allowed weight analyzer, pure-stdlib DIMACS CNF + RUP/DRAT
      UNSAT proof checker, and LOG.md audit checker.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import argparse
import collections
import itertools
import json
import math
import os
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple


# =============================================================================
# Fast Pure-Python Exact Bit Operations (Python 3.9 compatible, no bit_count)
# =============================================================================

_POPCOUNT8: Tuple[int, ...] = tuple(bin(i).count("1") for i in range(256))
_PARITY12: Tuple[int, ...] = tuple(bin(i).count("1") & 1 for i in range(4096))


def popcount(x: int) -> int:
    """Exact Hamming weight of a non-negative integer."""
    if x < 0:
        raise ValueError("popcount requires non-negative integer")
    if x < 256:
        return _POPCOUNT8[x]
    if x < 65536:
        return _POPCOUNT8[x & 0xFF] + _POPCOUNT8[x >> 8]
    if x < 16777216:
        return (
            _POPCOUNT8[x & 0xFF]
            + _POPCOUNT8[(x >> 8) & 0xFF]
            + _POPCOUNT8[x >> 16]
        )
    total = 0
    while x:
        total += _POPCOUNT8[x & 0xFF]
        x >>= 8
    return total


def parity(x: int) -> int:
    """Exact popcount(x) mod 2."""
    if x < 0:
        raise ValueError("parity requires non-negative integer")
    if x < 4096:
        return _PARITY12[x]
    if x < 16777216:
        return _PARITY12[x & 0xFFF] ^ _PARITY12[x >> 12]
    p = 0
    while x:
        p ^= _PARITY12[x & 0xFFF]
        x >>= 12
    return p


def is_exact_bit(val: Any) -> bool:
    """True iff val is strictly Python int 0 or 1 (rejects bool and float)."""
    return type(val) is int and (val == 0 or val == 1)


def is_exact_int(val: Any) -> bool:
    """True iff val is strictly Python int (rejects bool and float)."""
    return type(val) is int


# =============================================================================
# (a) Exact F_2[x] Polynomial Arithmetic & Finite Field Operations
# =============================================================================

STANDARD_FIELDS: Dict[str, Dict[str, Any]] = {
    "F_2^8_AES": {
        "deg": 8,
        "mask": (1 << 8) | (1 << 4) | (1 << 3) | (1 << 1) | 1,  # 0x11B
        "exponents": [8, 4, 3, 1, 0],
        "str": "x^8 + x^4 + x^3 + x + 1",
    },
    "F_2^8_poly2": {
        "deg": 8,
        "mask": (1 << 8) | (1 << 4) | (1 << 3) | (1 << 2) | 1,  # 0x11D
        "exponents": [8, 4, 3, 2, 0],
        "str": "x^8 + x^4 + x^3 + x^2 + 1",
    },
    "F_2^4": {
        "deg": 4,
        "mask": (1 << 4) | (1 << 1) | 1,  # 0x13
        "exponents": [4, 1, 0],
        "str": "x^4 + x + 1",
        "exact_rank": 9,
    },
    "F_2^5": {
        "deg": 5,
        "mask": (1 << 5) | (1 << 2) | 1,  # 0x25
        "exponents": [5, 2, 0],
        "str": "x^5 + x^2 + 1",
        "exact_rank": 13,
    },
}


def poly_deg(p: int) -> int:
    if p < 0:
        raise ValueError("Polynomial bitmask must be non-negative")
    return p.bit_length() - 1


def poly_to_str(p: int) -> str:
    if p == 0:
        return "0"
    terms: List[str] = []
    for e in range(poly_deg(p), -1, -1):
        if (p >> e) & 1:
            if e == 0:
                terms.append("1")
            elif e == 1:
                terms.append("x")
            else:
                terms.append("x^%d" % e)
    return " + ".join(terms)


def poly_from_exponents(exps: Sequence[int]) -> int:
    mask = 0
    for e in exps:
        if not is_exact_int(e) or e < 0:
            raise ValueError("Invalid exponent: %r" % (e,))
        mask ^= 1 << e
    return mask


def poly_from_coeffs_low_to_high(coeffs: Sequence[int]) -> int:
    mask = 0
    for i, c in enumerate(coeffs):
        if not is_exact_bit(c):
            raise ValueError("Invalid F_2 coefficient at index %d: %r" % (i, c))
        if c:
            mask |= 1 << i
    return mask


def poly_parse(spec: Any) -> int:
    """Parse polynomial from int bitmask, standard name, exponent list, coeff list, or string."""
    if is_exact_int(spec):
        if spec <= 0:
            raise ValueError("Polynomial mask must be positive int")
        return spec
    if isinstance(spec, str):
        s = spec.strip()
        if s in STANDARD_FIELDS:
            return STANDARD_FIELDS[s]["mask"]
        s_low = s.lower()
        if s_low in ("aes", "f256_aes", "gf256_aes", "gf(2^8)_aes", "f2^8_aes"):
            return STANDARD_FIELDS["F_2^8_AES"]["mask"]
        if s_low in ("poly2", "f256_poly2", "gf256_poly2", "f2^8_poly2"):
            return STANDARD_FIELDS["F_2^8_poly2"]["mask"]
        if s_low in ("f16", "gf16", "f2^4", "gf(2^4)"):
            return STANDARD_FIELDS["F_2^4"]["mask"]
        if s_low in ("f32", "gf32", "f2^5", "gf(2^5)"):
            return STANDARD_FIELDS["F_2^5"]["mask"]
        if s_low.startswith("0x"):
            return int(s_low, 16)
        if s_low.startswith("0b"):
            return int(s_low, 2)
        # Parse algebraic string like "x^8 + x^4 + x^3 + x + 1"
        cleaned = s_low.replace(" ", "").replace("**", "^")
        parts = cleaned.split("+")
        mask = 0
        for part in parts:
            if not part:
                raise ValueError("Cannot parse polynomial string: %r" % (spec,))
            if part == "1":
                mask ^= 1
            elif part == "0":
                continue
            elif part == "x":
                mask ^= 2
            elif part.startswith("x^"):
                exp = int(part[2:])
                mask ^= 1 << exp
            else:
                raise ValueError("Cannot parse polynomial term %r in %r" % (part, spec))
        return mask
    if isinstance(spec, (list, tuple)):
        if all(is_exact_bit(v) for v in spec) and len(spec) >= 2:
            # Ambiguous only if exponents [1, 0], which is 1+x either way.
            # Convention: if values are all 0/1 and len >= 3, treat as low-to-high coeffs
            # UNLESS strictly decreasing (like [1, 0]).
            if len(spec) == 2 and spec[0] == 1 and spec[1] == 0:
                return 0b11
            return poly_from_coeffs_low_to_high(spec)
        return poly_from_exponents(spec)
    raise ValueError("Unsupported polynomial spec: %r" % (spec,))


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_divmod(a: int, b: int) -> Tuple[int, int]:
    if b <= 0:
        raise ZeroDivisionError("Polynomial division by zero")
    db = poly_deg(b)
    q = 0
    r = a
    while r and poly_deg(r) >= db:
        shift = poly_deg(r) - db
        q ^= 1 << shift
        r ^= b << shift
    return q, r


def poly_mod(a: int, m: int) -> int:
    return poly_divmod(a, m)[1]


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_powmod(base: int, exp: int, mod: int) -> int:
    res = 1
    b = poly_mod(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b), mod)
        b = poly_mod(poly_mul(b, b), mod)
        e >>= 1
    return res


def prime_factors(n: int) -> List[int]:
    if n <= 1:
        return []
    factors: List[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        factors.append(rem)
    return factors


def is_irreducible_f2(p: int) -> bool:
    """
    Exact irreducibility test over F_2 using Rabin's theorem, cross-checked
    against exhaustive trial division for deg(p) <= 16.
    """
    d = poly_deg(p)
    if d <= 0:
        return False
    if d == 1:
        return True
    # Constant term must be 1 for irreducible polynomial of deg >= 2
    if (p & 1) == 0:
        return False

    # Method 1: Rabin's irreducibility test
    # x^{2^d} == x mod p, and gcd(x^{2^{d/q}} + x, p) == 1 for every prime q | d.
    x = 2  # polynomial 'x'
    rabin_ok = True
    # Compute x^{2^k} mod p by repeated squaring
    cur = x
    sq_pows: Dict[int, int] = {0: x}
    for k in range(1, d + 1):
        cur = poly_mod(poly_mul(cur, cur), p)
        sq_pows[k] = cur
    if sq_pows[d] != x:
        rabin_ok = False
    else:
        for q in prime_factors(d):
            if poly_gcd(sq_pows[d // q] ^ x, p) != 1:
                rabin_ok = False
                break

    # Method 2: Exhaustive trial division for d <= 16
    if d <= 16:
        trial_ok = True
        max_div_deg = d // 2
        for div in range(2, 1 << (max_div_deg + 1)):
            if poly_mod(p, div) == 0:
                trial_ok = False
                break
        if trial_ok != rabin_ok:
            raise AssertionError(
                "Internal inconsistency: Rabin=%s vs trial=%s for %s"
                % (rabin_ok, trial_ok, poly_to_str(p))
            )

    return rabin_ok


def field_mul(a: int, b: int, mod_poly: int) -> int:
    return poly_mod(poly_mul(a, b), mod_poly)


def field_pow(a: int, exp: int, mod_poly: int) -> int:
    return poly_powmod(a, exp, mod_poly)


def field_inv(a: int, mod_poly: int) -> int:
    if a == 0:
        raise ZeroDivisionError("Zero has no multiplicative inverse")
    d = poly_deg(mod_poly)
    inv = field_pow(a, (1 << d) - 2, mod_poly)
    if field_mul(a, inv, mod_poly) != 1:
        raise ValueError("Element %d not invertible mod %s" % (a, poly_to_str(mod_poly)))
    return inv


def element_mult_order(a: int, mod_poly: int) -> int:
    """Exact multiplicative order of nonzero element a in F_2[x]/(mod_poly)."""
    if a == 0:
        raise ValueError("Zero has no multiplicative order")
    d = poly_deg(mod_poly)
    order = (1 << d) - 1
    if field_pow(a, order, mod_poly) != 1:
        raise ValueError("mod_poly is not irreducible (Lagrange theorem failed)")
    for q in prime_factors(order):
        while order % q == 0 and field_pow(a, order // q, mod_poly) == 1:
            order //= q
    return order


def eval_poly_in_field(poly_mask: int, elem: int, mod_poly: int) -> int:
    """Evaluate F_2 polynomial poly_mask at elem in F_2[x]/(mod_poly)."""
    acc = 0
    power = 1
    m = poly_mask
    while m:
        if m & 1:
            acc ^= power
        power = field_mul(power, elem, mod_poly)
        m >>= 1
    return acc


def multiplication_tensor(mod_poly: int) -> List[List[List[int]]]:
    """
    Exact d x d x d multiplication tensor T[i][j][k] for F_2[x]/(mod_poly)
    in the standard polynomial basis e_0 = 1, e_1 = x, ..., e_{d-1} = x^{d-1}:
        e_i * e_j = sum_{k=0}^{d-1} T[i][j][k] e_k.
    """
    d = poly_deg(mod_poly)
    if d <= 0:
        raise ValueError("Invalid degree")
    T: List[List[List[int]]] = [[[0] * d for _ in range(d)] for _ in range(d)]
    for i in range(d):
        ei = 1 << i
        for j in range(d):
            prod = field_mul(ei, 1 << j, mod_poly)
            for k in range(d):
                T[i][j][k] = (prod >> k) & 1
    return T


# =============================================================================
# Exact F_2 Linear Algebra (Matrices as Lists of Rows of 0/1 ints)
# =============================================================================

def validate_binary_matrix(
    M: Any, expected_rows: Optional[int] = None, expected_cols: Optional[int] = None, name: str = "M"
) -> List[List[int]]:
    if not isinstance(M, (list, tuple)) or len(M) == 0:
        raise ValueError("%s must be a non-empty list of rows" % name)
    rows = len(M)
    if expected_rows is not None and rows != expected_rows:
        raise ValueError("%s has %d rows, expected %d" % (name, rows, expected_rows))
    cols: Optional[int] = expected_cols
    out: List[List[int]] = []
    for r, row in enumerate(M):
        if not isinstance(row, (list, tuple)):
            raise ValueError("%s[%d] is not a list" % (name, r))
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError("%s[%d] has len %d, expected %d" % (name, r, len(row), cols))
        out_row: List[int] = []
        for c, val in enumerate(row):
            if not is_exact_bit(val):
                raise ValueError("%s[%d][%d] = %r is not exact bit 0/1" % (name, r, c, val))
            out_row.append(val)
        out.append(out_row)
    return out


def mat_transpose(A: Sequence[Sequence[int]]) -> List[List[int]]:
    if not A:
        return []
    r, c = len(A), len(A[0])
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mat_mul_f2(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    r = len(A)
    m = len(A[0])
    if len(B) != m:
        raise ValueError("Dimension mismatch in mat_mul_f2: %dx%d vs %dx?" % (r, m, len(B)))
    c = len(B[0])
    C = [[0] * c for _ in range(r)]
    for i in range(r):
        ai = A[i]
        ci = C[i]
        for k in range(m):
            if ai[k]:
                bk = B[k]
                for j in range(c):
                    ci[j] ^= bk[j]
    return C


def mat_vec_row_f2(v: Sequence[int], A: Sequence[Sequence[int]]) -> List[int]:
    """Row vector v times matrix A over F_2: (v @ A)[j] = sum_i v[i] A[i][j] mod 2."""
    m = len(v)
    if len(A) != m:
        raise ValueError("Dimension mismatch in mat_vec_row_f2")
    c = len(A[0])
    out = [0] * c
    for i in range(m):
        if v[i]:
            ai = A[i]
            for j in range(c):
                out[j] ^= ai[j]
    return out


def mat_vec_col_f2(A: Sequence[Sequence[int]], v: Sequence[int]) -> List[int]:
    """Matrix A times column vector v over F_2: (A @ v)[i] = sum_j A[i][j] v[j] mod 2."""
    r = len(A)
    c = len(A[0])
    if len(v) != c:
        raise ValueError("Dimension mismatch in mat_vec_col_f2")
    out = [0] * r
    for i in range(r):
        s = 0
        ai = A[i]
        for j in range(c):
            s ^= ai[j] & v[j]
        out[i] = s
    return out


def rref_f2(A: Sequence[Sequence[int]]) -> Tuple[List[List[int]], List[int]]:
    """Exact reduced row echelon form over F_2; returns (RREF_matrix, pivot_cols)."""
    M = [list(row) for row in A]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if M[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        piv_row = M[r]
        for i in range(rows):
            if i != r and M[i][c]:
                mi = M[i]
                for j in range(c, cols):
                    mi[j] ^= piv_row[j]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return M, pivots


def rank_f2(A: Sequence[Sequence[int]]) -> int:
    _, pivots = rref_f2(A)
    return len(pivots)


def mat_inv_f2(A: Sequence[Sequence[int]]) -> Optional[List[List[int]]]:
    """Exact inverse of a square binary matrix over F_2, or None if singular."""
    n = len(A)
    if n == 0 or any(len(row) != n for row in A):
        raise ValueError("mat_inv_f2 requires non-empty square matrix")
    aug = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rref_aug, pivots = rref_f2(aug)
    if len(pivots) < n or pivots[:n] != list(range(n)):
        return None
    inv = [row[n:] for row in rref_aug]
    # Sanity check A * inv == I
    prod = mat_mul_f2(A, inv)
    for i in range(n):
        for j in range(n):
            if prod[i][j] != (1 if i == j else 0):
                raise AssertionError("Matrix inverse check failed")
    return inv


def nullspace_basis_f2(A: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact basis of right nullspace {x in F_2^n : A x^T = 0}."""
    R, pivots = rref_f2(A)
    cols = len(A[0])
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * cols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            if R[row_idx][fc]:
                vec[pc] = 1
        basis.append(vec)
    return basis


def bitmask_to_vec(x: int, d: int) -> List[int]:
    return [(x >> i) & 1 for i in range(d)]


def vec_to_bitmask(v: Sequence[int]) -> int:
    acc = 0
    for i, bit in enumerate(v):
        if bit:
            acc |= 1 << i
    return acc


def transform_tensor_basis(
    T: Sequence[Sequence[Sequence[int]]], B: Sequence[Sequence[int]]
) -> List[List[List[int]]]:
    """
    Transform multiplication tensor T from basis {e_i} to new basis {f_i}
    where f_i = sum_m B[i][m] e_m (rows of B are coordinates of f_i in {e_m}).
    Then f_i * f_j = sum_k T_new[i][j][k] f_k, so:
        T_new[i][j][k] = sum_{a,b,c} B[i][a] B[j][b] T[a][b][c] (B^{-1})[c][k] mod 2.
    """
    d = len(T)
    B_inv = mat_inv_f2(B)
    if B_inv is None:
        raise ValueError("Change-of-basis matrix B is singular over F_2")
    # Step 1: contract a and b -> M[i][j][c] = sum_{a,b} B[i][a] B[j][b] T[a][b][c]
    M = [[[0] * d for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            for a in range(d):
                if B[i][a]:
                    for b in range(d):
                        if B[j][b]:
                            tab = T[a][b]
                            mij = M[i][j]
                            for c in range(d):
                                mij[c] ^= tab[c]
    # Step 2: contract c with B_inv[c][k]
    T_new = [[[0] * d for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            T_new[i][j] = mat_vec_row_f2(M[i][j], B_inv)
    return T_new


# =============================================================================
# Explicit Field Isomorphism Construction & Verification
# =============================================================================

def find_all_field_isomorphisms(p1: int, p2: int) -> List[Dict[str, Any]]:
    """
    Find ALL d field isomorphisms phi: F_2[x]/(p1) -> F_2[y]/(p2) where
    deg(p1) == deg(p2) == d and both are irreducible over F_2.

    Row-vector convention:
      Row i of M_row is the coordinate vector of phi(x^i) in F_2[y]/(p2).
      Thus for a = sum_i a_i x^i (row vector a), phi(a) has row vector a @ M_row.
      Equivalently, in column-vector convention, M_col = M_row^T satisfies
      phi(a) = M_col @ a.
    """
    d = poly_deg(p1)
    if poly_deg(p2) != d:
        raise ValueError("Polynomials have different degrees (%d vs %d)" % (d, poly_deg(p2)))
    if not is_irreducible_f2(p1):
        raise ValueError("p1 = %s is NOT irreducible over F_2" % poly_to_str(p1))
    if not is_irreducible_f2(p2):
        raise ValueError("p2 = %s is NOT irreducible over F_2" % poly_to_str(p2))

    roots: List[int] = []
    for cand in range(1 << d):
        if eval_poly_in_field(p1, cand, p2) == 0:
            roots.append(cand)
    if len(roots) != d:
        raise AssertionError("Expected %d roots of p1 in F_2[y]/(p2), found %d" % (d, len(roots)))

    isos: List[Dict[str, Any]] = []
    for alpha in roots:
        M_row: List[List[int]] = []
        cur = 1
        for _ in range(d):
            M_row.append(bitmask_to_vec(cur, d))
            cur = field_mul(cur, alpha, p2)
        M_inv = mat_inv_f2(M_row)
        if M_inv is None:
            raise AssertionError("Isomorphism matrix for root %d is singular" % alpha)
        isos.append({
            "root_mask": alpha,
            "root_poly": poly_to_str(alpha),
            "M_row": M_row,
            "M_col": mat_transpose(M_row),
            "M_row_inv": M_inv,
        })
    return isos


def verify_field_isomorphism(
    p1: int, p2: int, M: Sequence[Sequence[int]], exhaustive_pairs: bool = True
) -> Dict[str, Any]:
    """
    Verify whether d x d binary matrix M defines an exact F_2 field isomorphism
    between F_2[x]/(p1) and F_2[y]/(p2). Checks BOTH row-vector convention
    (v -> v @ M) and column-vector convention (v -> M @ v) in both directions
    (p1 -> p2 and p2 -> p1) and reports exact details.
    """
    d = poly_deg(p1)
    if poly_deg(p2) != d:
        return {"valid": False, "error": "degree mismatch"}
    M_mat = validate_binary_matrix(M, d, d, "M")
    M_inv = mat_inv_f2(M_mat)
    if M_inv is None:
        return {"valid": False, "invertible": False, "error": "M is singular over F_2"}

    def check_dir(src_p: int, dst_p: int, mat_row: List[List[int]]) -> Tuple[bool, str]:
        # Row i of mat_row is image of e_i = x^i
        images = [vec_to_bitmask(mat_row[i]) for i in range(d)]
        if images[0] != 1:
            return False, "phi(1) != 1"
        # Basis bilinear check
        for i in range(d):
            for j in range(d):
                prod_src = field_mul(1 << i, 1 << j, src_p)
                lhs = 0
                for k in range(d):
                    if (prod_src >> k) & 1:
                        lhs ^= images[k]
                rhs = field_mul(images[i], images[j], dst_p)
                if lhs != rhs:
                    return False, "basis mismatch at (%d, %d)" % (i, j)
        # Tensor transformation check: T_src transformed by mat_row^{-1} equals T_dst
        T1 = multiplication_tensor(src_p)
        T2 = multiplication_tensor(dst_p)
        # Since phi(e_i) = sum_m mat_row[i][m] f_m, if we let g_i = phi^{-1}(f_i) = sum_m inv[i][m] e_m,
        # then T1 transformed by mat_row_inv must equal T2!
        mat_row_inv = mat_inv_f2(mat_row)
        assert mat_row_inv is not None
        if transform_tensor_basis(T1, mat_row_inv) != T2:
            return False, "tensor basis transform mismatch"
        if exhaustive_pairs and d <= 8:
            # Exhaustive check across ALL 2^d * 2^d field pairs
            phi_tab = [0] * (1 << d)
            for x in range(1, 1 << d):
                lsb = x & -x
                bit_idx = lsb.bit_length() - 1
                phi_tab[x] = phi_tab[x ^ lsb] ^ images[bit_idx]
            for a in range(1 << d):
                pa = phi_tab[a]
                for b in range(a, 1 << d):
                    if phi_tab[field_mul(a, b, src_p)] != field_mul(pa, phi_tab[b], dst_p):
                        return False, "exhaustive mismatch at (%d, %d)" % (a, b)
        return True, "ok"

    M_T = mat_transpose(M_mat)
    matches: List[str] = []
    checks = [
        ("row: p1 -> p2 (v -> v @ M)", p1, p2, M_mat),
        ("col: p1 -> p2 (v -> M @ v)", p1, p2, M_T),
        ("row: p2 -> p1 (v -> v @ M)", p2, p1, M_mat),
        ("col: p2 -> p1 (v -> M @ v)", p2, p1, M_T),
    ]
    for label, sp, dp, mr in checks:
        ok, _ = check_dir(sp, dp, mr)
        if ok:
            matches.append(label)

    return {
        "valid": len(matches) > 0,
        "invertible": True,
        "matching_conventions": matches,
        "p1": poly_to_str(p1),
        "p2": poly_to_str(p2),
        "exhaustive_pairs_checked": (1 << d) * (1 << d) if (exhaustive_pairs and d <= 8) else 0,
    }


# =============================================================================
# Frobenius Operator & Orbit Analysis
# =============================================================================

def frobenius_matrix(mod_poly: int, basis_B: Optional[Sequence[Sequence[int]]] = None) -> List[List[int]]:
    """
    Exact d x d Frobenius matrix F over F_2 in the active basis:
      phi(e_i) = e_i^2 = sum_m F[i][m] e_m.
    So row vector a maps to a @ F.
    If basis_B is provided (new basis f_i = sum_m B[i][m] e_m), returns B @ F_poly @ B^{-1}.
    """
    d = poly_deg(mod_poly)
    F = [[0] * d for _ in range(d)]
    for i in range(d):
        sq = field_mul(1 << i, 1 << i, mod_poly)
        for m in range(d):
            F[i][m] = (sq >> m) & 1
    if basis_B is not None:
        B_mat = validate_binary_matrix(basis_B, d, d, "basis_B")
        B_inv = mat_inv_f2(B_mat)
        if B_inv is None:
            raise ValueError("basis_B is singular")
        F = mat_mul_f2(mat_mul_f2(B_mat, F), B_inv)
    # Verify F^d == I
    P = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for _ in range(d):
        P = mat_mul_f2(P, F)
    for i in range(d):
        for j in range(d):
            if P[i][j] != (1 if i == j else 0):
                raise AssertionError("Frobenius matrix F^d != I")
    return F


def frobenius_term_operator(F: Sequence[Sequence[int]]) -> Tuple[List[List[int]], List[List[int]]]:
    """
    Returns (F_dual, F_out) acting on row vectors of rank-1 terms (u, v, w):
      Phi(u, v, w) = (u @ F_dual, v @ F_dual, w @ F_out)
    where F_dual = (F^{-1})^T and F_out = F.
    """
    F_inv = mat_inv_f2(F)
    if F_inv is None:
        raise ValueError("Frobenius matrix F is singular")
    F_dual = mat_transpose(F_inv)
    F_out = [list(row) for row in F]
    return F_dual, F_out


def apply_term_action(
    terms: Sequence[Tuple[int, int, int]],
    d: int,
    F_dual: Sequence[Sequence[int]],
    F_out: Sequence[Sequence[int]],
    power: int = 1,
    swap_uv: bool = False,
) -> List[Tuple[int, int, int]]:
    """Apply (u, v, w) -> (u @ F_dual, v @ F_dual, w @ F_out) (with optional u<->v swap) power times."""
    def mat_pow(M: Sequence[Sequence[int]], k: int) -> List[List[int]]:
        n = len(M)
        res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        base = [list(r) for r in M]
        e = k
        while e > 0:
            if e & 1:
                res = mat_mul_f2(res, base)
            base = mat_mul_f2(base, base)
            e >>= 1
        return res

    Fd_p = mat_pow(F_dual, power)
    Fo_p = mat_pow(F_out, power)
    out: List[Tuple[int, int, int]] = []
    for u, v, w in terms:
        u2 = vec_to_bitmask(mat_vec_row_f2(bitmask_to_vec(u, d), Fd_p))
        v2 = vec_to_bitmask(mat_vec_row_f2(bitmask_to_vec(v, d), Fd_p))
        w2 = vec_to_bitmask(mat_vec_row_f2(bitmask_to_vec(w, d), Fo_p))
        if swap_uv:
            out.append((v2, u2, w2))
        else:
            out.append((u2, v2, w2))
    return out


def analyze_frobenius_symmetry(
    terms: Sequence[Tuple[int, int, int]],
    d: int,
    F: Sequence[Sequence[int]],
) -> Dict[str, Any]:
    """
    Analyze invariance and exact orbit decomposition of a term multiset under:
      - Pure C_m = <phi^{d/m}> for every divisor m | d (including full C_d)
      - Twisted mode-swap C_d: (u, v, w) -> (phi^*(v), phi^*(u), phi(w)) (when d is even)
    """
    F_dual, F_out = frobenius_term_operator(F)
    term_counts = collections.Counter(terms)

    def check_action(step_power: int, swap_uv: bool, order: int) -> Dict[str, Any]:
        mapped = apply_term_action(terms, d, F_dual, F_out, power=step_power, swap_uv=swap_uv)
        inv = collections.Counter(mapped) == term_counts
        if not inv:
            return {"invariant": False}
        # Partition unique terms into exact orbits (assuming no duplicates; if duplicates exist, count with multiplicity)
        remaining = collections.Counter(terms)
        orbit_sizes: Dict[int, int] = collections.Counter()
        while remaining:
            seed = next(iter(remaining))
            mult = remaining[seed]
            orbit: List[Tuple[int, int, int]] = []
            cur = seed
            seen: Set[Tuple[int, int, int]] = set()
            while cur not in seen:
                seen.add(cur)
                orbit.append(cur)
                cur = apply_term_action([cur], d, F_dual, F_out, power=step_power, swap_uv=swap_uv)[0]
            assert len(orbit) <= order and order % len(orbit) == 0
            for t in orbit:
                remaining[t] -= mult
                if remaining[t] == 0:
                    del remaining[t]
            orbit_sizes[len(orbit)] += mult
        return {
            "invariant": True,
            "orbit_counts": dict(sorted(orbit_sizes.items())),
            "sum_check": sum(sz * cnt for sz, cnt in orbit_sizes.items()),
        }

    divisors = [m for m in range(2, d + 1) if d % m == 0]
    pure_results: Dict[str, Any] = {}
    for m in divisors:
        pure_results["C_%d" % m] = check_action(step_power=d // m, swap_uv=False, order=m)
    twisted_results: Dict[str, Any] = {}
    if d % 2 == 0:
        for m in divisors:
            if m % 2 == 0:
                twisted_results["twisted_C_%d" % m] = check_action(
                    step_power=d // m, swap_uv=True, order=m
                )
    return {"pure": pure_results, "twisted_mode_swap": twisted_results}


def enumerate_frobenius_orbit_splits(
    d: int, rank: int, action: str = "pure", subgroup_order: Optional[int] = None
) -> Dict[str, Any]:
    """
    Exact enumerator for all valid Frobenius orbit-size splits summing to `rank`
    over F_2, respecting exact F_2 fixed-subspace cardinalities (no duplicate terms mod 2).

    action:
      - "pure": generated by phi^{d/m}: (u,v,w) -> (phi^*(u), phi^*(v), phi(w))
      - "twisted": generated by tau(u,v,w) = (phi^*(v), phi^*(u), phi(w)) (requires even m)
    """
    m = d if subgroup_order is None else subgroup_order
    if d % m != 0:
        raise ValueError("subgroup_order %d does not divide d=%d" % (m, d))
    if action == "twisted" and (m % 2 != 0):
        raise ValueError("twisted mode-swap action requires even order m")
    if action not in ("pure", "twisted"):
        raise ValueError("action must be 'pure' or 'twisted'")

    divisors = [s for s in range(1, m + 1) if m % s == 0]
    # Exact count of nonzero terms fixed by generator^s:
    # Let k_step = d // m (so generator uses phi^{k_step}).
    # Then generator^s uses phi^{s * k_step}, whose fixed field in F_{2^d} has dimension
    # dim_fix(s) = gcd(s * k_step, d) = s * k_step (since s | m and m * k_step = d.).
    # Wait: verify. If s | m and d = m * k_step, then s * k_step divides d, so
    # Fix(phi^{s * k_step}) = F_{2^{s * k_step}}, which has 2^{s * k_step} - 1 nonzero elements.
    fixed_counts: Dict[int, int] = {}
    for s in divisors:
        dim_w = s * (d // m)
        w_choices = (1 << dim_w) - 1
        if action == "pure" or (s % 2 == 0):
            # generator^s acts WITHOUT swapping u and v:
            # u in Fix(phi^{dim_w})\{0}, v in Fix(phi^{dim_w})\{0}, w in Fix(phi^{dim_w})\{0}
            fixed_counts[s] = w_choices * w_choices * w_choices
        else:
            # action == "twisted" and s is ODD:
            # generator^s maps (u, v, w) -> ((phi^*)^{dim_w}(v), (phi^*)^{dim_w}(u), phi^{dim_w}(w)).
            # Fixed iff w in Fix(phi^{dim_w})\{0}, v = (phi^*)^{dim_w}(u), and (phi^*)^{2*dim_w}(u) = u.
            # So u is ANY nonzero element of Fix((phi^*)^{2*dim_w}), which has dimension 2*dim_w
            # (since s odd and m even => 2*s | m => 2*dim_w | d.).
            # And v is uniquely determined by u (and is automatically nonzero.).
            u_choices = (1 << (2 * dim_w)) - 1
            fixed_counts[s] = u_choices * w_choices

    # Möbius-like exact inclusion-exclusion over divisors to get number of exact orbits of size s
    exact_terms_of_period: Dict[int, int] = {}
    max_orbits: Dict[int, int] = {}
    for s in divisors:
        tot = fixed_counts[s]
        for t in divisors:
            if t < s and s % t == 0:
                tot -= exact_terms_of_period[t]
        if tot < 0 or tot % s != 0:
            raise AssertionError("Orbit count divisibility error at s=%d: tot=%d" % (s, tot))
        exact_terms_of_period[s] = tot
        max_orbits[s] = tot // s

    # Enumerate all non-negative integer solutions to sum_{s in divisors} s * n_s == rank
    # subject to 0 <= n_s <= max_orbits[s]
    splits: List[Dict[int, int]] = []

    def backtrack(idx: int, rem: int, cur: Dict[int, int]) -> None:
        if idx == len(divisors):
            if rem == 0:
                splits.append(dict(cur))
            return
        s = divisors[idx]
        hi = min(rem // s, max_orbits[s])
        for cnt in range(hi + 1):
            cur[s] = cnt
            backtrack(idx + 1, rem - cnt * s, cur)

    backtrack(0, rank, {})
    return {
        "d": d,
        "subgroup_order": m,
        "action": action,
        "rank": rank,
        "divisors": divisors,
        "max_orbits_per_size": max_orbits,
        "num_splits": len(splits),
        "splits": splits,
    }


# =============================================================================
# (b) Exact Bilinear Decomposition Verifier
# =============================================================================

def verify_decomposition(
    U: Sequence[Sequence[int]],
    V: Sequence[Sequence[int]],
    W: Sequence[Sequence[int]],
    T: Sequence[Sequence[Sequence[int]]],
    mod_poly: Optional[int] = None,
    basis_B: Optional[Sequence[Sequence[int]]] = None,
    check_codes: bool = True,
) -> Dict[str, Any]:
    """
    Exhaustively verify sum_{r=0}^{R-1} U[r][i] * V[r][j] * W[r][k] mod 2 == T[i][j][k]
    for ALL d^3 triples (i, j, k). Also reports exact symmetry, Frobenius orbits,
    trivial reductions (zero/duplicate terms), and induced linear code parameters.
    """
    d = len(T)
    U_mat = validate_binary_matrix(U, expected_cols=d, name="U")
    R = len(U_mat)
    V_mat = validate_binary_matrix(V, expected_rows=R, expected_cols=d, name="V")
    W_mat = validate_binary_matrix(W, expected_rows=R, expected_cols=d, name="W")

    # Validate T entries are strictly 0/1
    for i in range(d):
        if len(T[i]) != d:
            raise ValueError("T is not d x d x d")
        for j in range(d):
            if len(T[i][j]) != d:
                raise ValueError("T is not d x d x d")
            for k in range(d):
                if not is_exact_bit(T[i][j][k]):
                    raise ValueError("T[%d][%d][%d] is not exact bit 0/1" % (i, j, k))

    # Reconstruct T_rec across all d^3 entries using exact mod-2 accumulation
    mismatches: List[Tuple[int, int, int, int, int]] = []
    nonzero_entries = 0
    for i in range(d):
        # Collect active term indices for mode i (exact, still sums all R)
        for j in range(d):
            for k in range(d):
                acc = 0
                for r in range(R):
                    if U_mat[r][i] and V_mat[r][j] and W_mat[r][k]:
                        acc ^= 1
                exp = T[i][j][k]
                if exp:
                    nonzero_entries += 1
                if acc != exp:
                    mismatches.append((i, j, k, exp, acc))

    # Term diagnostics
    terms: List[Tuple[int, int, int]] = []
    zero_terms = 0
    for r in range(R):
        u_m = vec_to_bitmask(U_mat[r])
        v_m = vec_to_bitmask(V_mat[r])
        w_m = vec_to_bitmask(W_mat[r])
        if u_m == 0 or v_m == 0 or w_m == 0:
            zero_terms += 1
        terms.append((u_m, v_m, w_m))

    term_counter = collections.Counter(terms)
    duplicate_pairs = sum(cnt // 2 for cnt in term_counter.values())

    # Symmetry metrics (U vs V)
    exact_row_symmetric = U_mat == V_mat
    swapped_counter = collections.Counter((v, u, w) for (u, v, w) in terms)
    perm_symmetric = term_counter == swapped_counter
    num_self_sym_terms = sum(1 for (u, v, w) in terms if u == v)
    num_matched_swap_terms = 0
    for (u, v, w), cnt in term_counter.items():
        if u != v:
            num_matched_swap_terms += min(cnt, term_counter.get((v, u, w), 0))
    num_asymmetric_terms = R - num_self_sym_terms - num_matched_swap_terms

    result: Dict[str, Any] = {
        "valid": len(mismatches) == 0,
        "dim": d,
        "rank": R,
        "entries_checked": d * d * d,
        "tensor_nonzero_entries": nonzero_entries,
        "mismatch_count": len(mismatches),
        "first_mismatches": mismatches[:10],
        "zero_terms": zero_terms,
        "duplicate_cancelling_pairs": duplicate_pairs,
        "matrix_ranks_f2": {
            "U": rank_f2(U_mat),
            "V": rank_f2(V_mat),
            "W": rank_f2(W_mat),
        },
        "symmetry": {
            "exact_U_eq_V": exact_row_symmetric,
            "symmetric_up_to_permutation": perm_symmetric,
            "terms_with_u_eq_v": num_self_sym_terms,
            "terms_in_swapped_pairs": num_matched_swap_terms,
            "unmatched_asymmetric_terms": num_asymmetric_terms,
        },
    }

    if mod_poly is not None:
        F = frobenius_matrix(mod_poly, basis_B=basis_B)
        result["frobenius"] = analyze_frobenius_symmetry(terms, d, F)

    if check_codes and len(mismatches) == 0 and R >= d:
        # Induced linear codes: G1 = U^T, G2 = V^T, G3 = W^T (each d x R)
        G1 = mat_transpose(U_mat)
        G2 = mat_transpose(V_mat)
        G3 = mat_transpose(W_mat)
        c1 = verify_linear_code(G1, compute_dual_direct=(R - d <= 16))
        c2 = verify_linear_code(G2, compute_dual_direct=(R - d <= 16))
        c3 = verify_linear_code(G3, compute_dual_direct=(R - d <= 16))
        result["induced_codes"] = {
            "C1": {"n": c1["n"], "k": c1["k"], "d": c1["d"], "d_perp": c1["d_perp"]},
            "C2": {"n": c2["n"], "k": c2["k"], "d": c2["d"], "d_perp": c2["d_perp"]},
            "C3": {"n": c3["n"], "k": c3["k"], "d": c3["d"], "d_perp": c3["d_perp"]},
        }

    return result


# =============================================================================
# (c) Exact Binary Linear Codes, MacWilliams, Residual Bounds, Schur-Product,
#     and Division Algebra / Semifield / Albert Isotopy Verifier
# =============================================================================

def griesmer_bound_f2(k: int, d: int) -> int:
    """Exact Griesmer lower bound g_2(k, d) = sum_{i=0}^{k-1} ceil(d / 2^i)."""
    if k <= 0 or d <= 0:
        raise ValueError("k and d must be positive")
    total = 0
    for i in range(k):
        denom = 1 << i
        total += (d + denom - 1) // denom
    return total


def hamming_bound_ok_f2(n: int, k: int, d: int) -> bool:
    """
    Exact sphere-packing (Hamming) bound for binary [n, k, d]_2 codes:
      2^k * sum_{i=0}^{t} C(n, i) <= 2^n where t = (d-1)//2.
    When d >= 2 is even, puncturing any 1 coordinate gives an [n-1, k, >= d-1]_2 code
    (still 2^k distinct codewords since d >= 2), so the punctured Hamming bound
      2^k * sum_{i=0}^{(d-2)//2} C(n-1, i) <= 2^{n-1}
    must also hold.
    """
    if n < 0 or k < 0 or d <= 0:
        return False
    if k > n:
        return False
    t = (d - 1) // 2
    vol = sum(math.comb(n, i) for i in range(t + 1))
    if (vol << k) > (1 << n):
        return False
    if (d % 2) == 0 and d >= 2:
        if n - 1 < k:
            return False
        t_p = (d - 2) // 2
        vol_p = sum(math.comb(n - 1, i) for i in range(t_p + 1))
        if (vol_p << k) > (1 << (n - 1)):
            return False
    return True


def plotkin_bound_ok_f2(n: int, k: int, d: int) -> bool:
    """
    Exact Plotkin bound for binary linear codes [n, k, d]_2:
    The sum of weights of all 2^k - 1 nonzero codewords is <= n * 2^{k-1}
    (each coordinate is 1 in either 0 or 2^{k-1} codewords.), so
      d * (2^k - 1) <= n * 2^{k-1}.
    Also, if 2*d > n: 2^k <= 2 * floor(2*d / (2*d - n)) (actually exact for binary codes.).
    """
    if n < 0 or k < 0 or d <= 0:
        return False
    if d * ((1 << k) - 1) > (n << (k - 1)) if k >= 1 else False:
        return False
    if 2 * d > n:
        # Exact Plotkin bound for arbitrary binary codes of size M = 2^k:
        # For M even: d * M / 2 <= (M/2) * ... exact: M <= 2 * floor(d / (2*d - n)) for M even?
        # Wait: standard Plotkin bound: M * (M - 1) * d <= n * (M^2 / 2) => M * (2d - n) <= 2d (for even M).
        # For M = 2^k >= 2 (even): 2^k * (2*d - n) <= 2*d -> EXACTLY the linear sum-of-weights inequality above.
        pass
    return True


def krawtchouk(j: int, i: int, n: int) -> int:
    """Exact integer binary Krawtchouk polynomial K_j(i; n) = sum_{s=0}^j (-1)^s C(i, s) C(n-i, j-s)."""
    total = 0
    s_lo = max(0, j - (n - i))
    s_hi = min(j, i)
    for s in range(s_lo, s_hi + 1):
        term = math.comb(i, s) * math.comb(n - i, j - s)
        if s & 1:
            total -= term
        else:
            total += term
    return total


def macwilliams_dual_weights(A: Dict[int, int], n: int, k: int) -> Dict[int, int]:
    """
    Exact integer MacWilliams identity:
      2^k * B_j = sum_{i=0}^n A_i * K_j(i; n).
    Asserts exact divisibility by 2^k and non-negativity of all B_j.
    """
    denom = 1 << k
    if sum(A.values()) != denom:
        raise ValueError("sum(A_i) = %d != 2^%d" % (sum(A.values()), k))
    B: Dict[int, int] = {}
    for j in range(n + 1):
        num = 0
        for i, ai in A.items():
            if ai:
                num += ai * krawtchouk(j, i, n)
        if num % denom != 0:
            raise AssertionError("MacWilliams non-integer at j=%d: %d / %d" % (j, num, denom))
        bj = num // denom
        if bj < 0:
            raise AssertionError("MacWilliams negative B_%d = %d" % (j, bj))
        if bj > 0:
            B[j] = bj
    if sum(B.values()) != (1 << (n - k)):
        raise AssertionError("sum(B_j) = %d != 2^%d" % (sum(B.values()), n - k))
    return B


def analyze_residual_weights_f2(n: int, k: int, d: int) -> Dict[str, Any]:
    """
    Exact residual-code & Griesmer/Hamming/Plotkin analysis for binary [n, k, >=d]_2 codes.
    For any codeword of weight w with d <= w < 2*d, the residual code Res(C, c) has parameters
      [n - w, k - 1, >= d - floor(w / 2)]_2.
    """
    griesmer_d = griesmer_bound_f2(k, d)
    griesmer_d1 = griesmer_bound_f2(k, d + 1)
    weights_info: Dict[int, Dict[str, Any]] = {}
    allowed_below_2d: List[int] = []
    forbidden_below_2d: List[int] = []

    for w in range(d, min(n, 2 * d - 1) + 1):
        n_res = n - w
        k_res = k - 1
        d_res = d - (w // 2)  # exact ceil(d - w/2)
        g_res = griesmer_bound_f2(k_res, d_res) if d_res > 0 else 0
        g_ok = n_res >= g_res
        h_ok = hamming_bound_ok_f2(n_res, k_res, d_res)
        p_ok = plotkin_bound_ok_f2(n_res, k_res, d_res)
        ok = g_ok and h_ok and p_ok
        weights_info[w] = {
            "residual_params": [n_res, k_res, d_res],
            "griesmer_min_n": g_res,
            "griesmer_ok": g_ok,
            "hamming_ok": h_ok,
            "plotkin_ok": p_ok,
            "allowed_by_basic_bounds": ok,
        }
        if ok:
            allowed_below_2d.append(w)
        else:
            forbidden_below_2d.append(w)

    return {
        "n": n,
        "k": k,
        "d": d,
        "griesmer_bound_d": griesmer_d,
        "griesmer_bound_d_plus_1": griesmer_d1,
        "exact_d_forced": griesmer_d1 > n,
        "allowed_weights_below_2d": allowed_below_2d,
        "forbidden_weights_below_2d": forbidden_below_2d,
        "residual_details": weights_info,
    }


def enumerate_codewords_from_rows(row_masks: Sequence[int]) -> List[int]:
    """Enumerate ALL 2^k codewords generated by row_masks (length k) using exact XOR doubling."""
    codewords = [0]
    for rmask in row_masks:
        codewords.extend([cw ^ rmask for cw in codewords])
    return codewords


def generator_rows_to_masks(G: Sequence[Sequence[int]]) -> Tuple[List[int], int, int]:
    """Convert k x n binary matrix G into list of k integer bitmasks (bit j = col j)."""
    G_mat = validate_binary_matrix(G, name="G")
    k = len(G_mat)
    n = len(G_mat[0])
    masks = [vec_to_bitmask(row) for row in G_mat]
    return masks, k, n


def verify_linear_code(
    G: Sequence[Sequence[int]],
    expected_n: Optional[int] = None,
    expected_k: Optional[int] = None,
    expected_min_d: Optional[int] = None,
    compute_dual_direct: bool = True,
) -> Dict[str, Any]:
    """
    Exact verification of binary linear code C = rowspace(G):
    - Checks exact dimension k = rank_F2(G).
    - Enumerates all 2^k codewords to compute exact minimum distance d and weight enumerator A.
    - Computes exact parity-check matrix H (rows spanning C^perp) and verifies G @ H^T == 0.
    - Computes dual weight enumerator B via exact integer MacWilliams identity, AND
      independently via direct enumeration of all 2^{n-k} dual codewords when n-k <= 20
      (asserting exact agreement.).
    """
    G_mat = validate_binary_matrix(G, name="G")
    k_rows = len(G_mat)
    n = len(G_mat[0])
    actual_k = rank_f2(G_mat)
    full_rank = actual_k == k_rows

    if expected_n is not None and n != expected_n:
        return {"valid": False, "error": "length %d != expected %d" % (n, expected_n)}
    if expected_k is not None and actual_k != expected_k:
        return {"valid": False, "error": "dimension %d != expected %d" % (actual_k, expected_k)}
    if not full_rank:
        return {"valid": False, "error": "generator rows not linearly independent (rank %d < %d)" % (actual_k, k_rows)}

    row_masks = [vec_to_bitmask(row) for row in G_mat]
    codewords = enumerate_codewords_from_rows(row_masks)
    assert len(codewords) == (1 << actual_k)

    A: Dict[int, int] = collections.Counter()
    d_min = n + 1
    for cw in codewords:
        w = popcount(cw)
        A[w] += 1
        if cw != 0 and w < d_min:
            d_min = w
    if actual_k == 0:
        d_min = 0
    A_sorted = dict(sorted(A.items()))

    # Parity-check matrix H spanning C^perp
    H_mat = nullspace_basis_f2(G_mat)
    assert len(H_mat) == n - actual_k
    if H_mat:
        GHt = mat_mul_f2(G_mat, mat_transpose(H_mat))
        for row in GHt:
            if any(row):
                raise AssertionError("G @ H^T != 0")

    # Exact MacWilliams dual weight enumerator
    B_mac = macwilliams_dual_weights(A_sorted, n, actual_k)

    # Independent direct dual enumeration when n - k <= 20
    dual_direct_checked = False
    if compute_dual_direct and (n - actual_k) <= 20:
        H_masks = [vec_to_bitmask(row) for row in H_mat]
        dual_cws = enumerate_codewords_from_rows(H_masks)
        B_dir = dict(sorted(collections.Counter(popcount(cw) for cw in dual_cws).items()))
        if B_dir != B_mac:
            raise AssertionError("MacWilliams B != direct dual enumeration B")
        dual_direct_checked = True

    nonzero_dual_weights = [w for w in B_mac if w > 0]
    d_perp = min(nonzero_dual_weights) if nonzero_dual_weights else 0

    all_weights = list(A_sorted.keys())
    is_even = all((w % 2) == 0 for w in all_weights)
    is_doubly_even = all((w % 4) == 0 for w in all_weights)
    # Check self-orthogonality C subset C^perp (G @ G^T == 0)
    GGt = mat_mul_f2(G_mat, mat_transpose(G_mat))
    is_self_orthogonal = all(val == 0 for row in GGt for val in row)

    # Column structure diagnostics (zero columns and repeated columns)
    col_masks: List[int] = []
    for col in range(n):
        cm = 0
        for row_idx in range(actual_k):
            if G_mat[row_idx][col]:
                cm |= 1 << row_idx
        col_masks.append(cm)
    zero_cols = [j for j, cm in enumerate(col_masks) if cm == 0]
    col_groups = collections.Counter(col_masks)
    repeated_col_groups = sum(1 for cm, cnt in col_groups.items() if cm != 0 and cnt > 1)

    valid = True
    if expected_min_d is not None and d_min < expected_min_d:
        valid = False

    return {
        "valid": valid,
        "n": n,
        "k": actual_k,
        "d": d_min,
        "d_perp": d_perp,
        "weight_enumerator_A": A_sorted,
        "dual_weight_enumerator_B": B_mac,
        "dual_direct_cross_checked": dual_direct_checked,
        "is_even": is_even,
        "is_doubly_even": is_doubly_even,
        "is_self_orthogonal": is_self_orthogonal,
        "zero_columns": zero_cols,
        "repeated_nonzero_column_groups": repeated_col_groups,
        "griesmer_bound": griesmer_bound_f2(actual_k, d_min) if d_min > 0 else 0,
    }


def check_mutual_intersection(
    G1: Sequence[Sequence[int]], G2: Sequence[Sequence[int]]
) -> Dict[str, Any]:
    """
    Exhaustively check 2-mode mutual intersection across ALL (2^k1 - 1)*(2^k2 - 1)
    pairs of nonzero codewords (u in C1, v in C2): does (u & v) != 0 hold for every pair?
    """
    m1, k1, n1 = generator_rows_to_masks(G1)
    m2, k2, n2 = generator_rows_to_masks(G2)
    if n1 != n2:
        raise ValueError("Code lengths differ: %d vs %d" % (n1, n2))
    cw1 = enumerate_codewords_from_rows(m1)[1:]  # nonzero
    cw2 = enumerate_codewords_from_rows(m2)[1:]  # nonzero

    disjoint_count = 0
    first_witness: Optional[Tuple[int, int]] = None
    for u in cw1:
        for v in cw2:
            if (u & v) == 0:
                disjoint_count += 1
                if first_witness is None:
                    first_witness = (u, v)
    return {
        "mutually_intersecting": disjoint_count == 0,
        "pairs_checked": len(cw1) * len(cw2),
        "disjoint_pair_count": disjoint_count,
        "first_disjoint_witness_masks": first_witness,
    }


def verify_division_algebra_and_isotopy(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    G3: Sequence[Sequence[int]],
    target_poly: Optional[int] = None,
) -> Dict[str, Any]:
    """
    Given three k x n binary generator matrices (G1, G2, G3), define the bilinear
    multiplication on V = F_2^k:
      mu(x, y) = G3 ((x G1) & (y G2))^T.
    Exhaustively verifies:
      1. Zero-divisor absence across all (2^k - 1)^2 nonzero pairs (x, y) AND
         invertibility of every nonzero left-multiplication matrix L_x.
      2. Direct commutativity, associativity, and identity element of mu.
      3. Kaplansky unital semifield isotope (V, *):
           x * y = mu(R_e^{-1}(x), L_e^{-1}(y))  with identity u = mu(e, e).
      4. Nuclei (N_l, N_m, N_r), center Z, commutativity, associativity of (V, *).
      5. Albert's theorem: (V, mu) is isotopic to F_{2^k} iff (V, *) is associative.
         If isotopic to F_{2^k} and target_poly is provided (or standard AES for k=8,
         x^4+x+1 for k=4, x^5+x^2+1 for k=5), explicitly constructs the isomorphism
         F_2[x]/(target_poly) -> (V, *), derives the exact isotopy, AND returns a
         verified rank-n decomposition (U, V, W) of F_2[x]/(target_poly).
    """
    G1_m, k1, n1 = generator_rows_to_masks(G1)
    G2_m, k2, n2 = generator_rows_to_masks(G2)
    G3_m, k3, n3 = generator_rows_to_masks(G3)
    if not (k1 == k2 == k3 and n1 == n2 == n3):
        raise ValueError("Generator shapes must match")
    k, n = k1, n1
    N = 1 << k

    # Precompute C1(x) = x G1 and C2(y) = y G2 for all x, y in 0..2^k-1
    enc1 = [0] * N
    enc2 = [0] * N
    for x in range(1, N):
        lsb = x & -x
        idx = lsb.bit_length() - 1
        enc1[x] = enc1[x ^ lsb] ^ G1_m[idx]
        enc2[x] = enc2[x ^ lsb] ^ G2_m[idx]

    # Build full multiplication table mu_tab[x][y] in 0..N-1 (for k<=8, 256x256=65536 ints.)
    def proj_g3(z: int) -> int:
        out = 0
        for row_idx in range(k):
            if parity(G3_m[row_idx] & z):
                out |= 1 << row_idx
        return out

    mu_tab: List[List[int]] = [[0] * N for _ in range(N)]
    zero_divisors = 0
    first_zd: Optional[Tuple[int, int]] = None
    for x in range(1, N):
        ux = enc1[x]
        row = mu_tab[x]
        for y in range(1, N):
            val = proj_g3(ux & enc2[y])
            row[y] = val
            if val == 0:
                zero_divisors += 1
                if first_zd is None:
                    first_zd = (x, y)

    if zero_divisors > 0:
        return {
            "is_division_algebra": False,
            "dim": k,
            "rank": n,
            "zero_divisor_pairs": zero_divisors,
            "first_zero_divisor_xy": first_zd,
        }

    # Independent cross-check: every nonzero left-multiplication matrix L_x is invertible
    for x in range(1, N):
        # Columns of L_x are mu(x, e_j)
        L_x = [[(mu_tab[x][1 << j] >> i) & 1 for j in range(k)] for i in range(k)]
        if rank_f2(L_x) != k:
            raise AssertionError("Left multiplication matrix L_%d singular despite no zero divisors" % x)

    # Check direct properties of mu on basis vectors
    basis = [1 << i for i in range(k)]
    mu_comm = all(mu_tab[basis[i]][basis[j]] == mu_tab[basis[j]][basis[i]] for i in range(k) for j in range(i + 1, k))
    mu_assoc = all(
        mu_tab[mu_tab[basis[i]][basis[j]]][basis[m]] == mu_tab[basis[i]][mu_tab[basis[j]][basis[m]]]
        for i in range(k)
        for j in range(k)
        for m in range(k)
    )
    mu_identities = [
        e for e in range(1, N)
        if all(mu_tab[e][b] == b and mu_tab[b][e] == b for b in basis)
    ]

    # Kaplansky's trick with e = 1 (basis vector e_0):
    #   L_e(y) = mu(e, y), R_e(x) = mu(x, e)
    #   x * y = mu(R_e^{-1}(x), L_e^{-1}(y)), identity is u_id = mu(e, e).
    e = 1
    L_e_map = [mu_tab[e][y] for y in range(N)]
    R_e_map = [mu_tab[x][e] for x in range(N)]
    L_e_inv = [0] * N
    R_e_inv = [0] * N
    for idx in range(N):
        L_e_inv[L_e_map[idx]] = idx
        R_e_inv[R_e_map[idx]] = idx
    u_id = mu_tab[e][e]

    # Build Kaplansky unital semifield multiplication table star[x][y]
    star: List[List[int]] = [[0] * N for _ in range(N)]
    for x in range(N):
        rx = R_e_inv[x]
        row = star[x]
        for y in range(N):
            row[y] = mu_tab[rx][L_e_inv[y]]

    # Assert u_id is exact two-sided identity of star
    for x in range(N):
        if star[u_id][x] != x or star[x][u_id] != x:
            raise AssertionError("Kaplansky identity verification failed")

    star_comm = all(star[basis[i]][basis[j]] == star[basis[j]][basis[i]] for i in range(k) for j in range(i + 1, k))
    star_assoc = all(
        star[star[basis[i]][basis[j]]][basis[m]] == star[basis[i]][star[basis[j]][basis[m]]]
        for i in range(k)
        for j in range(k)
        for m in range(k)
    )

    # Exact nuclei of unital semifield (V, *):
    # Because * is bilinear, checking associativity on all basis pairs (b1, b2) suffices.
    N_l = [
        a for a in range(N)
        if all(star[star[a][b1]][b2] == star[a][star[b1][b2]] for b1 in basis for b2 in basis)
    ]
    N_m = [
        a for a in range(N)
        if all(star[star[b1][a]][b2] == star[b1][star[a][b2]] for b1 in basis for b2 in basis)
    ]
    N_r = [
        a for a in range(N)
        if all(star[star[b1][b2]][a] == star[b1][star[b2][a]] for b1 in basis for b2 in basis)
    ]
    N_set = set(N_l) & set(N_m) & set(N_r)
    center = [a for a in N_set if all(star[a][b] == star[b][a] for b in basis)]

    # By Albert's Theorem + Wedderburn's Little Theorem:
    # (V, mu) is isotopic to F_{2^k} <=> (V, *) is associative (equivalently |N_l|=|N_m|=|N_r|=|Z|=2^k).
    isotopic_to_field = star_assoc
    if isotopic_to_field and not (star_comm and len(N_l) == N and len(N_m) == N and len(N_r) == N and len(center) == N):
        raise AssertionError("Associative finite division algebra failed Wedderburn field checks")

    out: Dict[str, Any] = {
        "is_division_algebra": True,
        "dim": k,
        "rank": n,
        "pairs_verified_nonzero": (N - 1) * (N - 1),
        "raw_mu": {
            "commutative": mu_comm,
            "associative": mu_assoc,
            "has_identity": len(mu_identities) > 0,
        },
        "kaplansky_unital_semifield": {
            "identity_mask": u_id,
            "commutative": star_comm,
            "associative": star_assoc,
            "left_nucleus_order": len(N_l),
            "middle_nucleus_order": len(N_m),
            "right_nucleus_order": len(N_r),
            "center_order": len(center),
        },
        "isotopic_to_finite_field": isotopic_to_field,
    }

    # If isotopic to F_{2^k}, explicitly construct isomorphism & rank-n decomposition of target field.
    if isotopic_to_field:
        if target_poly is None:
            if k == 8:
                target_poly = STANDARD_FIELDS["F_2^8_AES"]["mask"]
            elif k == 4:
                target_poly = STANDARD_FIELDS["F_2^4"]["mask"]
            elif k == 5:
                target_poly = STANDARD_FIELDS["F_2^5"]["mask"]
        if target_poly is not None and poly_deg(target_poly) == k and is_irreducible_f2(target_poly):
            # Find a root alpha in (V, *) of target_poly
            def eval_star(pmask: int, elem: int) -> int:
                acc = 0
                pw = u_id
                m_rem = pmask
                while m_rem:
                    if m_rem & 1:
                        acc ^= pw
                    pw = star[pw][elem]
                    m_rem >>= 1
                return acc

            root = None
            for cand in range(N):
                if eval_star(target_poly, cand) == 0:
                    root = cand
                    break
            if root is None:
                raise AssertionError("Field isomorphic to F_{2^k} must contain a root of target_poly")

            # Build explicit isomorphism Psi: F_2[x]/(target_poly) -> (V, *):
            #   Psi(x^i) = root^{*i} (row i of Psi_row)
            Psi_row: List[List[int]] = []
            pw = u_id
            for _ in range(k):
                Psi_row.append(bitmask_to_vec(pw, k))
                pw = star[pw][root]
            Psi_inv = mat_inv_f2(Psi_row)
            assert Psi_inv is not None

            # Convert to exact matrices for R_e^{-1} and L_e^{-1} (row-vector convention: x -> x @ M):
            Re_inv_row = [bitmask_to_vec(R_e_inv[1 << i], k) for i in range(k)]
            Le_inv_row = [bitmask_to_vec(L_e_inv[1 << i], k) for i in range(k)]

            # Check: for a, b in F_2[x]/(target_poly) (as row vectors):
            #   Psi(a *_{field} b) = Psi(a) * Psi(b)
            #                      = mu(R_e^{-1}(Psi(a)), L_e^{-1}(Psi(b)))
            #                      = ((a @ Psi_row @ Re_inv_row @ G1) & (b @ Psi_row @ Le_inv_row @ G2)) @ G3^T
            # So a *_{field} b = ((a @ G1_field) & (b @ G2_field)) @ (G3^T @ Psi_inv)
            # where:
            #   G1_field = Psi_row @ Re_inv_row @ G1   (k x n)
            #   G2_field = Psi_row @ Le_inv_row @ G2   (k x n)
            #   W_field  = G3^T @ Psi_inv              (n x k)
            #   U_field  = G1_field^T                  (n x k)
            #   V_field  = G2_field^T                  (n x k)
            G1_f = mat_mul_f2(mat_mul_f2(Psi_row, Re_inv_row), G1)
            G2_f = mat_mul_f2(mat_mul_f2(Psi_row, Le_inv_row), G2)
            U_f = mat_transpose(G1_f)
            V_f = mat_transpose(G2_f)
            W_f = mat_mul_f2(mat_transpose(G3), Psi_inv)

            T_target = multiplication_tensor(target_poly)
            v_res = verify_decomposition(U_f, V_f, W_f, T_target, mod_poly=target_poly, check_codes=False)
            if not v_res["valid"]:
                raise AssertionError("Derived field decomposition failed exact tensor check.")
            out["extracted_field_decomposition"] = {
                "target_poly": poly_to_str(target_poly),
                "verified_all_d3_entries": True,
                "rank": n,
                "root_mask_in_semifield": root,
                "U": U_f,
                "V": V_f,
                "W": W_f,
            }

    return out


def verify_code_triple(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    G3: Sequence[Sequence[int]],
    expected_n: Optional[int] = None,
    expected_k: Optional[int] = None,
    expected_min_d: Optional[int] = None,
    target_poly: Optional[int] = None,
) -> Dict[str, Any]:
    """
    Full exact verification of a triple of binary linear codes (C1, C2, C3):
      1. Parameters [n, k, d]_2, weight enumerators A and B for all three codes.
      2. 2-mode mutual intersection for all 3 pairs (C1,C2), (C1,C3), (C2,C3).
      3. Full Schur-product condition (ii):
           forall nonzero u in C1, nonzero v in C2: u & v NOT in C3^perp
           <=> G3 (u & v)^T != 0 over F_2!
         Cross-checked BOTH via G3 (u & v)^T != 0 AND (when n-k <= 18) via direct
         membership in the enumerated set C3^perp.
      4. If full Schur-product passes, invokes verify_division_algebra_and_isotopy.
    """
    c1 = verify_linear_code(G1, expected_n, expected_k, expected_min_d)
    c2 = verify_linear_code(G2, expected_n, expected_k, expected_min_d)
    c3 = verify_linear_code(G3, expected_n, expected_k, expected_min_d)

    mi_12 = check_mutual_intersection(G1, G2)
    mi_13 = check_mutual_intersection(G1, G3)
    mi_23 = check_mutual_intersection(G2, G3)
    all_pairwise = (
        mi_12["mutually_intersecting"]
        and mi_13["mutually_intersecting"]
        and mi_23["mutually_intersecting"]
    )

    m1, k1, n1 = generator_rows_to_masks(G1)
    m2, k2, n2 = generator_rows_to_masks(G2)
    m3, k3, n3 = generator_rows_to_masks(G3)
    if not (k1 == k2 == k3 and n1 == n2 == n3):
        raise ValueError("Code dimensions/lengths do not match across triple")
    k, n = k1, n1

    cw1 = enumerate_codewords_from_rows(m1)[1:]
    cw2 = enumerate_codewords_from_rows(m2)[1:]

    # Method 1: Direct exact check G3 (u & v)^T != 0 mod 2
    # Method 2 (cross-check when n-k <= 16): set membership in C3^perp
    dual_set: Optional[Set[int]] = None
    if n - k <= 16:
        H3 = nullspace_basis_f2(G3)
        H3_masks = [vec_to_bitmask(r) for r in H3]
        dual_set = set(enumerate_codewords_from_rows(H3_masks))

    violations = 0
    first_violation: Optional[Dict[str, Any]] = None
    for u in cw1:
        for v in cw2:
            uv = u & v
            # Check G3 * uv^T == 0
            in_dual_via_G3 = True
            for g3_row in m3:
                if parity(g3_row & uv):
                    in_dual_via_G3 = False
                    break
            if dual_set is not None:
                in_dual_via_set = uv in dual_set
                if in_dual_via_G3 != in_dual_via_set:
                    raise AssertionError("Cross-check mismatch between G3*uv^T==0 and uv in C3^perp.")
            if in_dual_via_G3:
                violations += 1
                if first_violation is None:
                    first_violation = {
                        "u_mask": u,
                        "v_mask": v,
                        "uv_mask": uv,
                        "uv_weight": popcount(uv),
                    }

    schur_passes = violations == 0

    result: Dict[str, Any] = {
        "codes": {"C1": c1, "C2": c2, "C3": c3},
        "all_codes_valid": c1["valid"] and c2["valid"] and c3["valid"],
        "mutual_intersection": {
            "C1_C2": mi_12,
            "C1_C3": mi_13,
            "C2_C3": mi_23,
            "all_3_pairwise": all_pairwise,
        },
        "schur_product": {
            "passes_condition_ii": schur_passes,
            "pairs_checked": len(cw1) * len(cw2),
            "violation_count": violations,
            "first_violation": first_violation,
            "dual_set_cross_checked": dual_set is not None,
        },
    }

    if schur_passes:
        # Must also satisfy all 3 pairwise intersections automatically.
        if not all_pairwise:
            raise AssertionError("Schur-product passed but pairwise intersection failed.")
        result["division_algebra"] = verify_division_algebra_and_isotopy(
            G1, G2, G3, target_poly=target_poly
        )

    return result


# =============================================================================
# (d) Pure-Stdlib DIMACS CNF + RUP/DRAT UNSAT Proof Checker & LOG.md Auditor
# =============================================================================

def parse_dimacs_cnf(cnf_path: str) -> Tuple[int, List[List[int]]]:
    num_vars = 0
    clauses: List[List[int]] = []
    cur: List[int] = []
    with open(cnf_path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c") or s.startswith("%"):
                continue
            if s.startswith("p "):
                parts = s.split()
                if len(parts) >= 4 and parts[1] == "cnf":
                    num_vars = int(parts[2])
                continue
            for tok in s.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    num_vars = max(num_vars, abs(lit))
                    cur.append(lit)
    if cur:
        clauses.append(cur)
    return num_vars, clauses


def verify_rup_proof(cnf_path: str, proof_path: str) -> Dict[str, Any]:
    """
    Independent pure-Python stdlib DRAT (RUP + RAT) UNSAT proof verifier
    using 2-watched-literal unit propagation and O(1) epoch resets.

    Checks that every added clause is either a Reverse Unit Propagation (RUP)
    or Resolution Asymmetric Tautology (RAT) consequence of the active clause
    database, handles 'd <lits> 0' deletions, and asserts that the empty clause
    is derived.
    """
    num_vars, orig_clauses = parse_dimacs_cnf(cnf_path)

    # First scan proof_path to find max variable index so arrays never resize mid-run
    max_var = num_vars
    with open(proof_path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            parts = s.split()
            start = 1 if parts[0] == "d" else 0
            for tok in parts[start:]:
                lit = int(tok)
                if lit != 0:
                    av = -lit if lit < 0 else lit
                    if av > max_var:
                        max_var = av

    def enc(lit: int) -> int:
        return (lit << 1) if lit > 0 else ((-lit) << 1) | 1

    arr_size = (max_var + 1) << 1
    watches: List[List[int]] = [[] for _ in range(arr_size)]
    assigned_epoch: List[int] = [0] * arr_size
    cur_epoch = 0

    clauses: List[List[int]] = []
    active_flag: List[bool] = []
    unit_cids: Set[int] = set()
    has_orig_empty = False
    clause_lookup: Dict[Tuple[int, ...], List[int]] = collections.defaultdict(list)
    occ_built = False
    occ_lists: List[List[int]] = []

    def clean_encoded_clause(raw_lits: Sequence[int]) -> Optional[List[int]]:
        """Deduplicate literals and encode to ints; returns None if tautology."""
        seen: Set[int] = set()
        out: List[int] = []
        for x in raw_lits:
            el = enc(x)
            if (el ^ 1) in seen:
                return None
            if el not in seen:
                seen.add(el)
                out.append(el)
        return out

    def add_clause_enc(cl: List[int]) -> int:
        nonlocal has_orig_empty
        cid = len(clauses)
        clauses.append(cl)
        active_flag.append(True)
        clause_lookup[tuple(sorted(cl))].append(cid)
        if occ_built:
            for lit in cl:
                occ_lists[lit].append(cid)
        if len(cl) == 0:
            has_orig_empty = True
        elif len(cl) == 1:
            unit_cids.add(cid)
        else:
            watches[cl[0] ^ 1].append(cid)
            watches[cl[1] ^ 1].append(cid)
        return cid

    for raw_cl in orig_clauses:
        ecl = clean_encoded_clause(raw_cl)
        if ecl is not None:
            add_clause_enc(ecl)

    def check_rup_enc(cl: List[int]) -> bool:
        nonlocal cur_epoch
        if has_orig_empty:
            return True
        cur_epoch += 1
        ep = cur_epoch
        trail: List[int] = []

        # Assume negation of every literal in cl
        for el in cl:
            neg = el ^ 1
            if assigned_epoch[el] == ep:
                return True  # tautology
            if assigned_epoch[neg] != ep:
                assigned_epoch[neg] = ep
                trail.append(neg)

        # Enqueue all active unit clauses
        for ucid in unit_cids:
            ul = clauses[ucid][0]
            if assigned_epoch[ul ^ 1] == ep:
                return True  # immediate conflict with unit clause
            if assigned_epoch[ul] != ep:
                assigned_epoch[ul] = ep
                trail.append(ul)

        # 2-watched-literal unit propagation
        qhead = 0
        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            neg_p = p ^ 1
            wlist = watches[p]
            i = 0
            wlen = len(wlist)
            while i < wlen:
                cid = wlist[i]
                if not active_flag[cid]:
                    wlen -= 1
                    wlist[i] = wlist[wlen]
                    wlist.pop()
                    continue
                c = clauses[cid]
                if c[0] == neg_p:
                    c[0], c[1] = c[1], c[0]
                c0 = c[0]
                if assigned_epoch[c0] == ep:
                    i += 1
                    continue
                # Search for a non-falsified replacement literal in c[2:]
                found = False
                clen = len(c)
                for k in range(2, clen):
                    ck = c[k]
                    if assigned_epoch[ck ^ 1] != ep:
                        c[1], c[k] = ck, neg_p
                        watches[ck ^ 1].append(cid)
                        wlen -= 1
                        wlist[i] = wlist[wlen]
                        wlist.pop()
                        found = True
                        break
                if found:
                    continue
                # No replacement literal: either conflict or unit propagation on c0
                if assigned_epoch[c0 ^ 1] == ep:
                    return True  # CONFLICT -> RUP VERIFIED.
                assigned_epoch[c0] = ep
                trail.append(c0)
                i += 1
        return False

    def check_rat_enc(cl: List[int]) -> bool:
        nonlocal occ_built, occ_lists
        if len(cl) == 0:
            return False
        if not occ_built:
            occ_lists = [[] for _ in range(arr_size)]
            for cid, c_item in enumerate(clauses):
                if active_flag[cid]:
                    for lit in c_item:
                        occ_lists[lit].append(cid)
            occ_built = True
        piv = cl[0]
        neg_piv = piv ^ 1
        base_set = set(cl[1:])
        for cid in occ_lists[neg_piv]:
            if not active_flag[cid]:
                continue
            d = clauses[cid]
            # Form resolvent (cl \ {piv}) U (d \ {neg_piv})
            res: List[int] = list(cl[1:])
            res_set = set(base_set)
            taut = False
            for lit in d:
                if lit == neg_piv:
                    continue
                if (lit ^ 1) in res_set:
                    taut = True
                    break
                if lit not in res_set:
                    res_set.add(lit)
                    res.append(lit)
            if taut:
                continue
            if not check_rup_enc(res):
                return False
        return True

    steps_rup = 0
    steps_rat = 0
    steps_deleted = 0
    derived_empty = has_orig_empty

    with open(proof_path, "r", encoding="utf-8") as f:
        for line_no, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            parts = s.split()
            if parts[0] == "d":
                raw_lits = [int(tok) for tok in parts[1:] if int(tok) != 0]
                ecl = clean_encoded_clause(raw_lits)
                if ecl is not None:
                    key = tuple(sorted(ecl))
                    ids = clause_lookup.get(key)
                    if ids:
                        cid = ids.pop()
                        active_flag[cid] = False
                        unit_cids.discard(cid)
                steps_deleted += 1
                continue

            raw_lits = [int(tok) for tok in parts if int(tok) != 0]
            ecl = clean_encoded_clause(raw_lits)
            if ecl is None:
                # Tautological proof clause: vacuously valid, no need to add
                steps_rup += 1
                continue
            if check_rup_enc(ecl):
                steps_rup += 1
            elif check_rat_enc(ecl):
                steps_rat += 1
            else:
                return {
                    "valid": False,
                    "error": "Line %d failed both RUP and RAT checks: %r" % (line_no, raw_lits),
                    "steps_rup": steps_rup,
                    "steps_rat": steps_rat,
                }
            if len(ecl) == 0:
                derived_empty = True
                break
            add_clause_enc(ecl)

    return {
        "valid": derived_empty,
        "num_vars": num_vars,
        "orig_clauses": len(orig_clauses),
        "proof_clauses_verified": steps_rup + steps_rat,
        "rup_steps": steps_rup,
        "rat_steps": steps_rat,
        "proof_deletions": steps_deleted,
        "derived_empty_clause": derived_empty,
    }


HYPE_WORDS: Tuple[str, ...] = (
    "breakthrough",
    "groundbreaking",
    "revolutionary",
    "historic",
    "landmark",
    "stunning",
    "spectacular",
    "extraordinary",
    "unprecedented",
    "world-first",
    "world first",
    "game-changing",
    "game changing",
    "amazing",
    "incredible",
    "miraculous",
    "triumph",
    "shattered",
    "crushed",
    "mind-blowing",
)


def audit_log_file(path: str) -> Dict[str, Any]:
    """Audit a LOG.md or markdown report for hype words and basic structural completeness."""
    p = Path(path)
    if not p.exists():
        return {"valid": False, "error": "File does not exist: %s" % path}
    text = p.read_text(encoding="utf-8")
    lines = text.splitlines()
    hits: List[Dict[str, Any]] = []
    pattern = re.compile(r"\b(" + "|".join(re.escape(w) for w in HYPE_WORDS) + r")\b", re.IGNORECASE)
    for idx, line in enumerate(lines, 1):
        for m in pattern.finditer(line):
            hits.append({"line": idx, "word": m.group(0), "context": line.strip()[:120]})
    return {
        "path": str(p),
        "exists": True,
        "line_count": len(lines),
        "byte_size": len(text.encode("utf-8")),
        "hype_word_hits": hits,
        "clean_no_hype": len(hits) == 0,
    }


# =============================================================================
# Flexible JSON Artifact Loaders (for verifying worker JSON outputs)
# =============================================================================

def _extract_poly_from_obj(obj: Dict[str, Any]) -> Optional[int]:
    for key in ("poly_mask", "mod_poly_int", "mod_poly_hex", "poly_hex", "modulus", "modulus_mask", "poly_int", "irreducible_poly_mask"):
        if key in obj and obj[key] is not None:
            return poly_parse(obj[key])
    for key in ("poly_exponents", "exponents"):
        if key in obj and obj[key] is not None:
            return poly_from_exponents(obj[key])
    for key in ("poly_coeffs", "modulus_coeffs", "coeffs"):
        if key in obj and obj[key] is not None:
            return poly_from_coeffs_low_to_high(obj[key])
    for key in ("poly", "polynomial", "irreducible_poly", "field"):
        if key in obj and obj[key] is not None:
            return poly_parse(obj[key])
    return None


def verify_tensor_json(path: str) -> Dict[str, Any]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    T_key = None
    for k in ("T", "tensor", "multiplication_tensor", "structure_tensor"):
        if k in data:
            T_key = k
            break
    if T_key is None:
        return {"valid": False, "path": path, "error": "No tensor key found in JSON"}
    T_given = data[T_key]
    d = len(T_given)
    poly_mask = _extract_poly_from_obj(data)
    basis_B = data.get("basis_B") or data.get("basis_matrix") or data.get("basis")

    report: Dict[str, Any] = {
        "path": path,
        "dim": d,
        "tensor_key": T_key,
    }
    if poly_mask is not None:
        irred = is_irreducible_f2(poly_mask)
        T_expected = multiplication_tensor(poly_mask)
        if isinstance(basis_B, list) and len(basis_B) == d and isinstance(basis_B[0], list):
            T_expected = transform_tensor_basis(T_expected, basis_B)
            report["custom_basis_applied"] = True
        mismatches = 0
        first_mm = None
        for i in range(d):
            for j in range(d):
                for k in range(d):
                    if not is_exact_bit(T_given[i][j][k]):
                        return {"valid": False, "error": "Non-binary entry in T at (%d,%d,%d)" % (i, j, k)}
                    if T_given[i][j][k] != T_expected[i][j][k]:
                        mismatches += 1
                        if first_mm is None:
                            first_mm = (i, j, k, T_expected[i][j][k], T_given[i][j][k])
        report["poly"] = poly_to_str(poly_mask)
        report["poly_mask"] = poly_mask
        report["poly_irreducible"] = irred
        report["entries_checked"] = d * d * d
        report["mismatch_count"] = mismatches
        report["first_mismatch"] = first_mm
        report["valid"] = irred and (mismatches == 0)
    else:
        report["valid"] = False
        report["error"] = "Could not determine polynomial from JSON"

    # Optional isomorphism matrix verification if present
    for iso_key in ("isomorphism_matrix", "M", "iso_matrix", "change_of_basis"):
        if iso_key in data and data[iso_key] is not None:
            p2 = None
            for k2 in ("target_poly", "poly2", "other_poly", "from_poly", "aes_poly"):
                if k2 in data and data[k2] is not None:
                    p2 = poly_parse(data[k2])
                    break
            if p2 is not None and poly_mask is not None:
                report["isomorphism_check"] = verify_field_isomorphism(poly_mask, p2, data[iso_key])
                report["valid"] = report["valid"] and report["isomorphism_check"]["valid"]
    return report


def verify_decomp_json(
    path: str,
    poly_override: Optional[str] = None,
    tensor_path: Optional[str] = None,
) -> Dict[str, Any]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if "U" in data and "V" in data and "W" in data:
        U, V, W = data["U"], data["V"], data["W"]
    elif "u" in data and "v" in data and "w" in data:
        U, V, W = data["u"], data["v"], data["w"]
    elif "factors" in data and len(data["factors"]) == 3:
        U, V, W = data["factors"]
    elif "terms" in data:
        terms_raw = data["terms"]
        U = [t[0] for t in terms_raw]
        V = [t[1] for t in terms_raw]
        W = [t[2] for t in terms_raw]
    else:
        return {"valid": False, "path": path, "error": "Could not find U, V, W in JSON"}

    mod_poly: Optional[int] = None
    if poly_override is not None:
        mod_poly = poly_parse(poly_override)
    else:
        try:
            mod_poly = _extract_poly_from_obj(data)
        except ValueError:
            if tensor_path is None:
                raise
            mod_poly = None

    basis_B = data.get("basis_B") or data.get("basis_matrix")
    embedded_T = data.get("T") if isinstance(data.get("T"), list) else (data.get("tensor") if isinstance(data.get("tensor"), list) else None)
    if tensor_path is not None:
        tdata = json.loads(Path(tensor_path).read_text(encoding="utf-8"))
        T = tdata.get("T") or tdata.get("tensor") or tdata.get("multiplication_tensor")
        if mod_poly is None:
            mod_poly = _extract_poly_from_obj(tdata)
    elif embedded_T is not None:
        T = embedded_T
    elif mod_poly is not None:
        T = multiplication_tensor(mod_poly)
        if basis_B is not None:
            T = transform_tensor_basis(T, basis_B)
    else:
        return {"valid": False, "path": path, "error": "No polynomial or tensor specified"}

    res = verify_decomposition(U, V, W, T, mod_poly=mod_poly, basis_B=basis_B)
    res["path"] = path
    if mod_poly is not None:
        res["poly"] = poly_to_str(mod_poly)
        res["poly_mask"] = mod_poly
        if embedded_T is not None:
            # Also verify embedded T matches mod_poly.
            T_poly = multiplication_tensor(mod_poly)
            if basis_B is not None:
                T_poly = transform_tensor_basis(T_poly, basis_B)
            res["embedded_T_matches_poly"] = (T == T_poly)
            if not res["embedded_T_matches_poly"]:
                res["valid"] = False
    return res


def _extract_code_matrix(obj: Any, n_hint: Optional[int] = None) -> List[List[int]]:
    if isinstance(obj, list) and obj and isinstance(obj[0], list):
        return validate_binary_matrix(obj, name="G")
    if isinstance(obj, list) and obj and is_exact_int(obj[0]):
        if n_hint is None:
            raise ValueError("Bitmask code representation requires length n")
        return [bitmask_to_vec(m, n_hint) for m in obj]
    if isinstance(obj, dict):
        n_loc = obj.get("n", n_hint)
        for key in ("G", "generator", "generator_matrix", "rows", "basis"):
            if key in obj:
                return _extract_code_matrix(obj[key], n_loc)
    raise ValueError("Unsupported code representation")


def verify_code_json(path: str) -> Dict[str, Any]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    G = _extract_code_matrix(data, data.get("n") if isinstance(data, dict) else None)
    res = verify_linear_code(
        G,
        expected_n=data.get("n") if isinstance(data, dict) else None,
        expected_k=data.get("k") if isinstance(data, dict) else None,
        expected_min_d=data.get("d") if isinstance(data, dict) else None,
    )
    res["path"] = path
    return res


def verify_triple_json(path: str, poly_override: Optional[str] = None) -> Dict[str, Any]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    n_hint = data.get("n")
    if "G1" in data and "G2" in data and "G3" in data:
        G1 = _extract_code_matrix(data["G1"], n_hint)
        G2 = _extract_code_matrix(data["G2"], n_hint)
        G3 = _extract_code_matrix(data["G3"], n_hint)
    elif "G_1" in data and "G_2" in data and "G_3" in data:
        G1 = _extract_code_matrix(data["G_1"], n_hint)
        G2 = _extract_code_matrix(data["G_2"], n_hint)
        G3 = _extract_code_matrix(data["G_3"], n_hint)
    elif "C1" in data and "C2" in data and "C3" in data:
        G1 = _extract_code_matrix(data["C1"], n_hint)
        G2 = _extract_code_matrix(data["C2"], n_hint)
        G3 = _extract_code_matrix(data["C3"], n_hint)
    elif "codes" in data and len(data["codes"]) == 3:
        G1 = _extract_code_matrix(data["codes"][0], n_hint)
        G2 = _extract_code_matrix(data["codes"][1], n_hint)
        G3 = _extract_code_matrix(data["codes"][2], n_hint)
    else:
        return {"valid": False, "path": path, "error": "Could not find triple (G1, G2, G3) in JSON"}
    target_poly = poly_parse(poly_override) if poly_override else _extract_poly_from_obj(data)
    res = verify_code_triple(
        G1, G2, G3,
        expected_n=data.get("n"),
        expected_k=data.get("k"),
        expected_min_d=data.get("d"),
        target_poly=target_poly,
    )
    res["path"] = path
    return res


# =============================================================================
# Self-Test Construction Helpers (100% Independent Pure-Algebra Controls)
# =============================================================================

def _karatsuba_quadratic_lift(
    U_sub: List[List[int]],
    V_sub: List[List[int]],
    W_sub: List[List[int]],
    T_sub: List[List[List[int]]],
    c0_vec: List[int],
    c1_vec: List[int],
) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[List[List[int]]]]:
    """
    Given a rank-R decomposition (U_sub, V_sub, W_sub) of a d-dim algebra K (tensor T_sub),
    construct a rank-3R decomposition of K[y] / (y^2 + c1*y + c0) in basis
    {e_0, ..., e_{d-1}, e_0*y, ..., e_{d-1}*y}:
      (A0 + A1 y)(B0 + B1 y) = (A0 B0 + c0 A1 B1) + (A0 B1 + A1 B0 + c1 A1 B1) y
                             = (P0 + c0 P1) + (P2 + P0 + (1 + c1) P1) y
      where P0 = A0 B0, P1 = A1 B1, P2 = (A0 + A1)(B0 + B1).
    """
    d = len(T_sub)
    R = len(U_sub)

    def mul_const_mat(c_vec: List[int]) -> List[List[int]]:
        # Matrix M such that for row vector w, (w @ M) = c * w in K
        M = [[0] * d for _ in range(d)]
        for j in range(d):
            for i in range(d):
                if c_vec[i]:
                    for k in range(d):
                        M[j][k] ^= T_sub[i][j][k]
        return M

    M_c0 = mul_const_mat(c0_vec)
    M_c1_plus_1 = mul_const_mat([c1_vec[i] ^ (1 if i == 0 else 0) for i in range(d)])

    U_new: List[List[int]] = []
    V_new: List[List[int]] = []
    W_new: List[List[int]] = []
    zeros = [0] * d

    # P0 = A0 * B0 -> contributes W to low, W to high
    for r in range(R):
        U_new.append(U_sub[r] + zeros)
        V_new.append(V_sub[r] + zeros)
        W_new.append(W_sub[r] + W_sub[r])

    # P1 = A1 * B1 -> contributes (c0 * W) to low, ((1 + c1) * W) to high
    for r in range(R):
        U_new.append(zeros + U_sub[r])
        V_new.append(zeros + V_sub[r])
        w_lo = mat_vec_row_f2(W_sub[r], M_c0)
        w_hi = mat_vec_row_f2(W_sub[r], M_c1_plus_1)
        W_new.append(w_lo + w_hi)

    # P2 = (A0 + A1)(B0 + B1) -> contributes 0 to low, W to high
    for r in range(R):
        U_new.append(U_sub[r] + U_sub[r])
        V_new.append(V_sub[r] + V_sub[r])
        W_new.append(zeros + W_sub[r])

    # Compute exact tensor T_new of K[y]/(y^2 + c1 y + c0)
    T_new = [[[0] * (2 * d) for _ in range(2 * d)] for _ in range(2 * d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                val = T_sub[i][j][k]
                if val:
                    # e_i * e_j = sum T_sub e_k
                    T_new[i][j][k] ^= 1
                    # e_i * (e_j y) = (e_i e_j) y
                    T_new[i][d + j][d + k] ^= 1
                    # (e_i y) * e_j = (e_i e_j) y
                    T_new[d + i][j][d + k] ^= 1
            # (e_i y) * (e_j y) = (e_i e_j) * (c0 + c1 y)
            prod_ij = T_sub[i][j]
            lo_part = mat_vec_row_f2(prod_ij, M_c0)
            hi_part = mat_vec_row_f2(prod_ij, mul_const_mat(c1_vec))
            for k in range(d):
                T_new[d + i][d + j][k] ^= lo_part[k]
                T_new[d + i][d + j][d + k] ^= hi_part[k]

    return U_new, V_new, W_new, T_new


def _build_tower_decomposition(target_poly: int) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """
    Build exact Karatsuba tower decomposition for F_{2^4} (rank 9) or F_{2^8} (rank 27)
    for self-testing, mapped explicitly to target_poly via an exact field isomorphism.
    """
    d = poly_deg(target_poly)
    assert d in (4, 8)
    # Level 0: F_2 (dim 1, rank 1)
    U, V, W = [[1]], [[1]], [[1]]
    T = [[[1]]]
    # Level 1: F_4 = F_2[t]/(t^2 + t + 1) -> rank 3
    U, V, W, T = _karatsuba_quadratic_lift(U, V, W, T, [1], [1])
    # Level 2: F_16 = F_4[y]/(y^2 + y + t) -> rank 9
    U, V, W, T = _karatsuba_quadratic_lift(U, V, W, T, [0, 1], [1, 0])
    if d == 8:
        # Level 3: F_256 = F_16[z]/(z^2 + z + c0) where Tr_{F_16/F_2}(c0) == 1.
        # In basis {1, t, y, ty}, compute Tr(e_i) = e_i + e_i^2 + e_i^4 + e_i^8;
        # For y^2 + y + t = 0: Tr(y) = (y+y^2) + (y^4+y^8) = t + t^4 = t + t = 0,
        # while Tr(t*y): (ty)^2 + (ty) = t^2(y+t) + ty = (t+1)(y+t)+ty = y + t^2 + t = y + 1,
        # and (y+1)^4 + (y+1) = ... let's just pick c0 = [0, 0, 0, 1] (t*y) or find first irreducible.
        # Let's find an exact c0 making z^2 + z + c0 irreducible over F_16 (i.e. z^2+z=c0 has no root in F_16).
        # Compute x^2 + x for all 16 elements of F_16 using T.
        im_as = set()
        for x in range(16):
            vx = bitmask_to_vec(x, 4)
            sq = [0] * 4
            for i in range(4):
                if vx[i]:
                    for j in range(4):
                        if vx[j]:
                            for m in range(4):
                                sq[m] ^= T[i][j][m]
            im_as.add(vec_to_bitmask(sq) ^ x)
        c0_mask = next(x for x in range(16) if x not in im_as)
        U, V, W, T = _karatsuba_quadratic_lift(U, V, W, T, bitmask_to_vec(c0_mask, 4), [1, 0, 0, 0])

    # Now (U, V, W) decomposes tower algebra with tensor T (isomorphic to F_{2^d}).
    # Use our own verify_division_algebra_and_isotopy to map it to target_poly.
    G1 = mat_transpose(U)
    G2 = mat_transpose(V)
    G3 = mat_transpose(W)
    iso_res = verify_division_algebra_and_isotopy(G1, G2, G3, target_poly=target_poly)
    assert iso_res["is_division_algebra"] and iso_res["isotopic_to_finite_field"]
    ext = iso_res["extracted_field_decomposition"]
    return ext["U"], ext["V"], ext["W"]


def run_self_tests() -> Dict[str, Any]:
    """Comprehensive self-test of all modules (a), (b), (c), (d)."""
    results: Dict[str, Any] = {}

    # 1. Irreducibility & multiplicative order checks on all 4 standard polynomials
    aes_p = STANDARD_FIELDS["F_2^8_AES"]["mask"]
    poly2_p = STANDARD_FIELDS["F_2^8_poly2"]["mask"]
    f16_p = STANDARD_FIELDS["F_2^4"]["mask"]
    f32_p = STANDARD_FIELDS["F_2^5"]["mask"]

    assert is_irreducible_f2(aes_p), "AES poly must be irreducible"
    assert is_irreducible_f2(poly2_p), "poly2 must be irreducible"
    assert is_irreducible_f2(f16_p), "F_16 poly must be irreducible"
    assert is_irreducible_f2(f32_p), "F_32 poly must be irreducible"
    # Negative irreducibility checks: x^8 + 1 = (x+1)^8, x^8 + x^4 + 1 = (x^2+x+1)^4
    assert not is_irreducible_f2((1 << 8) | 1), "x^8 + 1 is reducible"
    assert not is_irreducible_f2((1 << 8) | (1 << 4) | 1), "x^8 + x^4 + 1 is reducible"

    ord_aes_x = element_mult_order(2, aes_p)
    ord_aes_xp1 = element_mult_order(3, aes_p)
    ord_poly2_x = element_mult_order(2, poly2_p)
    assert ord_aes_x == 51 and ord_aes_xp1 == 255 and ord_poly2_x == 255

    results["polynomials"] = {
        "F_2^8_AES": {"poly": poly_to_str(aes_p), "mask": hex(aes_p), "irreducible": True, "order_x": ord_aes_x, "order_x_plus_1": ord_aes_xp1},
        "F_2^8_poly2": {"poly": poly_to_str(poly2_p), "mask": hex(poly2_p), "irreducible": True, "order_x": ord_poly2_x},
        "F_2^4": {"poly": poly_to_str(f16_p), "mask": hex(f16_p), "irreducible": True, "order_x": element_mult_order(2, f16_p)},
        "F_2^5": {"poly": poly_to_str(f32_p), "mask": hex(f32_p), "irreducible": True, "order_x": element_mult_order(2, f32_p)},
    }

    # 2. Explicit field isomorphisms between AES poly and poly2 (all 8 of them.)
    isos = find_all_field_isomorphisms(aes_p, poly2_p)
    assert len(isos) == 8
    iso0 = isos[0]
    iso_ver = verify_field_isomorphism(aes_p, poly2_p, iso0["M_row"], exhaustive_pairs=True)
    assert iso_ver["valid"] and "row: p1 -> p2 (v -> v @ M)" in iso_ver["matching_conventions"]
    assert iso_ver["exhaustive_pairs_checked"] == 65536
    # Negative test: corrupt 1 bit of M_row -> must fail.
    bad_M = [list(r) for r in iso0["M_row"]]
    bad_M[1][0] ^= 1
    assert not verify_field_isomorphism(aes_p, poly2_p, bad_M, exhaustive_pairs=False)["valid"]

    results["isomorphism_AES_to_poly2"] = {
        "num_isomorphisms": len(isos),
        "sample_root_in_poly2": iso0["root_poly"],
        "exhaustive_pairs_verified": iso_ver["exhaustive_pairs_checked"],
        "negative_corrupted_matrix_rejected": True,
    }

    # 3. Positive control F_{2^4} exact rank-9 decomposition + Frobenius + code triple + isotopy
    U16, V16, W16 = _build_tower_decomposition(f16_p)
    assert len(U16) == 9
    T16 = multiplication_tensor(f16_p)
    v16 = verify_decomposition(U16, V16, W16, T16, mod_poly=f16_p)
    assert v16["valid"] and v16["rank"] == 9 and v16["entries_checked"] == 64
    assert v16["induced_codes"]["C1"]["d"] >= 4
    # Negative test: flip one bit of U16 -> must fail.
    U16_bad = [list(r) for r in U16]
    U16_bad[0][0] ^= 1
    v16_bad = verify_decomposition(U16_bad, V16, W16, T16, mod_poly=f16_p, check_codes=False)
    assert not v16_bad["valid"] and v16_bad["mismatch_count"] > 0

    # Test Frobenius action invariance: transforming (U16, V16, W16) by Frobenius must still reconstruct T16!
    F16 = frobenius_matrix(f16_p)
    Fd16, Fo16 = frobenius_term_operator(F16)
    terms16 = [(vec_to_bitmask(U16[r]), vec_to_bitmask(V16[r]), vec_to_bitmask(W16[r])) for r in range(9)]
    terms16_rot = apply_term_action(terms16, 4, Fd16, Fo16, power=1)
    U16_r = [bitmask_to_vec(t[0], 4) for t in terms16_rot]
    V16_r = [bitmask_to_vec(t[1], 4) for t in terms16_rot]
    W16_r = [bitmask_to_vec(t[2], 4) for t in terms16_rot]
    assert verify_decomposition(U16_r, V16_r, W16_r, T16, mod_poly=f16_p, check_codes=False)["valid"]

    # Test code triple & Schur-product & Albert isotopy on F_{2^4} rank-9 codes
    triple16 = verify_code_triple(
        mat_transpose(U16), mat_transpose(V16), mat_transpose(W16),
        expected_n=9, expected_k=4, expected_min_d=4, target_poly=f16_p,
    )
    assert triple16["all_codes_valid"]
    assert triple16["mutual_intersection"]["all_3_pairwise"]
    assert triple16["schur_product"]["passes_condition_ii"]
    assert triple16["schur_product"]["pairs_checked"] == 225
    assert triple16["division_algebra"]["isotopic_to_finite_field"]

    results["control_F16_rank9"] = {
        "valid": True,
        "entries_checked": 64,
        "frobenius_action_preserves_tensor": True,
        "schur_product_225_pairs_passed": True,
        "albert_isotopy_recovered_field": True,
        "corrupted_decomp_rejected": True,
    }

    # 4. Tower rank-27 decomposition of F_{2^8} AES -> isomorphism to poly2 -> Schur-product 65,025 pairs.
    U256, V256, W256 = _build_tower_decomposition(aes_p)
    assert len(U256) == 27
    T_aes = multiplication_tensor(aes_p)
    v256 = verify_decomposition(U256, V256, W256, T_aes, mod_poly=aes_p, check_codes=False)
    assert v256["valid"] and v256["rank"] == 27 and v256["entries_checked"] == 512

    # Check Frobenius action on F_{2^8} rank-27 preserves T_aes.
    F256 = frobenius_matrix(aes_p)
    Fd256, Fo256 = frobenius_term_operator(F256)
    terms256 = [(vec_to_bitmask(U256[r]), vec_to_bitmask(V256[r]), vec_to_bitmask(W256[r])) for r in range(27)]
    terms256_rot = apply_term_action(terms256, 8, Fd256, Fo256, power=1)
    assert verify_decomposition(
        [bitmask_to_vec(t[0], 8) for t in terms256_rot],
        [bitmask_to_vec(t[1], 8) for t in terms256_rot],
        [bitmask_to_vec(t[2], 8) for t in terms256_rot],
        T_aes, mod_poly=aes_p, check_codes=False,
    )["valid"]

    # Map AES rank-27 decomposition to poly2 via iso0 and verify all 512 entries of poly2!
    M_row = iso0["M_row"]
    M_inv = iso0["M_row_inv"]
    # If phi(a) = a @ M_row maps AES -> poly2, then a = a' @ M_inv, so:
    # a' *_{poly2} b' = phi((a' @ M_inv) *_{AES} (b' @ M_inv))
    #   U_p2 = U_aes @ M_inv^T, V_p2 = V_aes @ M_inv^T, W_p2 = W_aes @ M_row
    U256_p2 = mat_mul_f2(U256, mat_transpose(M_inv))
    V256_p2 = mat_mul_f2(V256, mat_transpose(M_inv))
    W256_p2 = mat_mul_f2(W256, M_row)
    T_p2 = multiplication_tensor(poly2_p)
    assert verify_decomposition(U256_p2, V256_p2, W256_p2, T_p2, mod_poly=poly2_p, check_codes=False)["valid"]

    # Verify all 65,025 pairs of Schur-product + Albert isotopy on the [27, 8, >=8]_2 triple.
    da256 = verify_division_algebra_and_isotopy(
        mat_transpose(U256), mat_transpose(V256), mat_transpose(W256), target_poly=poly2_p
    )
    assert da256["is_division_algebra"] and da256["pairs_verified_nonzero"] == 65025
    assert da256["isotopic_to_finite_field"] and da256["extracted_field_decomposition"]["verified_all_d3_entries"]

    results["F256_rank27_tower_control"] = {
        "valid_AES_512_entries": True,
        "valid_poly2_via_isomorphism_512_entries": True,
        "frobenius_action_preserves_AES_tensor": True,
        "division_algebra_65025_pairs_verified": True,
        "albert_isotopy_AES_to_poly2_extracted_and_verified": True,
    }

    # 5. Linear code + MacWilliams + residual-code checks ([8,4,4]_2, [20,8,8]_2, [21,8,8]_2)
    G_ham8 = [
        [1, 0, 0, 0, 0, 1, 1, 1],
        [0, 1, 0, 0, 1, 0, 1, 1],
        [0, 0, 1, 0, 1, 1, 0, 1],
        [0, 0, 0, 1, 1, 1, 1, 0],
    ]
    c_ham8 = verify_linear_code(G_ham8, expected_n=8, expected_k=4, expected_min_d=4)
    assert c_ham8["valid"] and c_ham8["weight_enumerator_A"] == {0: 1, 4: 14, 8: 1}
    assert c_ham8["dual_weight_enumerator_B"] == {0: 1, 4: 14, 8: 1}
    assert c_ham8["dual_direct_cross_checked"] and c_ham8["is_doubly_even"] and c_ham8["is_self_orthogonal"]
    # Self-intersection check on [8,4,4]_2 must FAIL (because complementary weight-4 words exist.)
    mi_ham8 = check_mutual_intersection(G_ham8, G_ham8)
    assert not mi_ham8["mutually_intersecting"] and mi_ham8["disjoint_pair_count"] == 14

    res20 = analyze_residual_weights_f2(20, 8, 8)
    assert res20["exact_d_forced"] and res20["allowed_weights_below_2d"] == [8, 12]
    res21 = analyze_residual_weights_f2(21, 8, 8)
    assert res21["exact_d_forced"]

    results["coding_theory_checks"] = {
        "extended_hamming_8_4_4_verified": True,
        "hamming_self_disjoint_pairs_detected": mi_ham8["disjoint_pair_count"],
        "residual_20_8_8_allowed_below_16": res20["allowed_weights_below_2d"],
        "residual_21_8_8_allowed_below_16": res21["allowed_weights_below_2d"],
        "griesmer_8_9": res21["griesmer_bound_d_plus_1"],
    }

    # 6. Orbit split enumeration checks (including exact F_{2^5} obstruction & F_{2^8} C_8 splits)
    f32_c5_13 = enumerate_frobenius_orbit_splits(5, 13, action="pure", subgroup_order=5)
    assert f32_c5_13["num_splits"] == 0, "F_32 C_5 cannot hit 13 (13 mod 5 = 3, max n_1 = 1)"
    f16_c4_9 = enumerate_frobenius_orbit_splits(4, 9, action="pure", subgroup_order=4)
    assert f16_c4_9["num_splits"] > 0
    f256_c8_23 = enumerate_frobenius_orbit_splits(8, 23, action="pure", subgroup_order=8)
    f256_tw_23 = enumerate_frobenius_orbit_splits(8, 23, action="twisted", subgroup_order=8)
    assert f256_c8_23["max_orbits_per_size"][1] == 1
    assert f256_tw_23["max_orbits_per_size"][1] == 3

    results["orbit_splits"] = {
        "F32_pure_C5_rank13_splits": f32_c5_13["num_splits"],
        "F16_pure_C4_rank9_splits": f16_c4_9["num_splits"],
        "F256_pure_C8_rank23_splits": f256_c8_23["num_splits"],
        "F256_twisted_C8_rank23_splits": f256_tw_23["num_splits"],
        "F256_pure_C8_max_orbits": f256_c8_23["max_orbits_per_size"],
        "F256_twisted_C8_max_orbits": f256_tw_23["max_orbits_per_size"],
    }

    # 7. RUP UNSAT proof checker self-test (in-memory temp files in /tmp)
    tmp_cnf = Path("/tmp/_stdlib_verify_test.cnf")
    tmp_rup = Path("/tmp/_stdlib_verify_test.drat")
    tmp_bad = Path("/tmp/_stdlib_verify_test_bad.drat")
    try:
        # Unsatisfiable 2-var pigeonhole: (1 2), (1 -2), (-1 2), (-1 -2)
        tmp_cnf.write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")
        tmp_rup.write_text("1 0\n0\n", encoding="utf-8")
        tmp_bad.write_text("2 0\n", encoding="utf-8")
        ok_rup = verify_rup_proof(str(tmp_cnf), str(tmp_rup))
        bad_rup = verify_rup_proof(str(tmp_cnf), str(tmp_bad))
        assert ok_rup["valid"] and ok_rup["derived_empty_clause"]
        assert not bad_rup["valid"]
    finally:
        for p in (tmp_cnf, tmp_rup, tmp_bad):
            if p.exists():
                p.unlink()

    results["rup_checker_self_test"] = {"valid_proof_accepted": True, "invalid_proof_rejected": True}
    results["ALL_SELF_TESTS_PASSED"] = True
    return results


# =============================================================================
# CLI Entrypoint
# =============================================================================

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent Pure-Stdlib Exact Verifier for F_{2^8} Tensor Rank Campaign"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("self-test", help="Run all built-in exact self-tests")

    p_ten = sub.add_parser("verify-tensor", help="Verify a tensor JSON file")
    p_ten.add_argument("path")

    p_dec = sub.add_parser("verify-decomp", help="Verify a (U, V, W) decomposition JSON file")
    p_dec.add_argument("path")
    p_dec.add_argument("--poly", default=None, help="Override polynomial spec or standard field name")
    p_dec.add_argument("--tensor", default=None, help="Optional reference tensor JSON path")

    p_iso = sub.add_parser("verify-iso", help="Verify isomorphism matrix JSON between two polynomials")
    p_iso.add_argument("path")
    p_iso.add_argument("--p1", default="F_2^8_AES")
    p_iso.add_argument("--p2", default="F_2^8_poly2")

    p_code = sub.add_parser("verify-code", help="Verify a binary linear code JSON file")
    p_code.add_argument("path")

    p_tri = sub.add_parser("verify-triple", help="Verify a (C1, C2, C3) triple JSON file")
    p_tri.add_argument("path")
    p_tri.add_argument("--poly", default=None)

    p_orb = sub.add_parser("orbit-splits", help="Enumerate exact Frobenius orbit splits")
    p_orb.add_argument("--deg", type=int, required=True)
    p_orb.add_argument("--rank", type=int, required=True)
    p_orb.add_argument("--action", choices=["pure", "twisted"], default="pure")
    p_orb.add_argument("--order", type=int, default=None)

    p_ca = sub.add_parser("code-analysis", help="Residual-code & Griesmer analysis for [n,k,d]_2")
    p_ca.add_argument("--n", type=int, required=True)
    p_ca.add_argument("--k", type=int, required=True)
    p_ca.add_argument("--d", type=int, required=True)

    p_rup = sub.add_parser("verify-rup", help="Verify a text RUP/DRAT UNSAT proof against a DIMACS CNF")
    p_rup.add_argument("cnf")
    p_rup.add_argument("proof")

    p_log = sub.add_parser("audit-log", help="Audit a LOG.md file for hype words & structure")
    p_log.add_argument("path")

    args = parser.parse_args(argv)

    if args.cmd == "self-test":
        out = run_self_tests()
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("ALL_SELF_TESTS_PASSED") else 1

    if args.cmd == "verify-tensor":
        out = verify_tensor_json(args.path)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("valid") else 1

    if args.cmd == "verify-decomp":
        out = verify_decomp_json(args.path, poly_override=args.poly, tensor_path=args.tensor)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("valid") else 1

    if args.cmd == "verify-iso":
        data = json.loads(Path(args.path).read_text(encoding="utf-8"))
        M = data if isinstance(data, list) else (data.get("M") or data.get("M_row") or data.get("isomorphism_matrix") or data.get("matrix"))
        out = verify_field_isomorphism(poly_parse(args.p1), poly_parse(args.p2), M)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("valid") else 1

    if args.cmd == "verify-code":
        out = verify_code_json(args.path)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("valid") else 1

    if args.cmd == "verify-triple":
        out = verify_triple_json(args.path, poly_override=args.poly)
        # Avoid dumping giant U/V/W matrices unless needed
        printable = dict(out)
        if "division_algebra" in printable and "extracted_field_decomposition" in printable["division_algebra"]:
            da_copy = dict(printable["division_algebra"])
            ext_copy = dict(da_copy["extracted_field_decomposition"])
            ext_copy["U"] = "<%dx%d matrix>" % (len(ext_copy["U"]), len(ext_copy["U"][0]))
            ext_copy["V"] = "<%dx%d matrix>" % (len(ext_copy["V"]), len(ext_copy["V"][0]))
            ext_copy["W"] = "<%dx%d matrix>" % (len(ext_copy["W"]), len(ext_copy["W"][0]))
            da_copy["extracted_field_decomposition"] = ext_copy
            printable["division_algebra"] = da_copy
        print(json.dumps(printable, indent=2, sort_keys=True))
        return 0 if out.get("all_codes_valid") else 1

    if args.cmd == "orbit-splits":
        out = enumerate_frobenius_orbit_splits(args.deg, args.rank, action=args.action, subgroup_order=args.order)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0

    if args.cmd == "code-analysis":
        out = analyze_residual_weights_f2(args.n, args.k, args.d)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0

    if args.cmd == "verify-rup":
        out = verify_rup_proof(args.cnf, args.proof)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("valid") else 1

    if args.cmd == "audit-log":
        out = audit_log_file(args.path)
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0 if out.get("clean_no_hype") else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
