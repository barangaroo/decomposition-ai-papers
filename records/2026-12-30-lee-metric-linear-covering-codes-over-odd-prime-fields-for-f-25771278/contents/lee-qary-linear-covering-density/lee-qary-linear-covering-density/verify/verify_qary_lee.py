#!/usr/bin/env python3
"""Independent exact Hamming- and Lee-metric linear covering code verifier.

Second program for the witnesses of the paper (Table 3), written separately from construct_qary_lee.py.
   python3 verify_qary_lee.py          base cases, two rebuilt seeds, rigidity checks, then every witness in
                                       ../data/qary_lee_witnesses.json

Stdlib-only, exact integer and rational (`fractions.Fraction`) arithmetic throughout;
zero floating-point comparisons in any assertion, and `python3 -O` is refused at import.

For a parity-check matrix `H in F_q^{s x N}` defining `C = ker(H) <= F_q^N`:
  * Exact `F_q`-rank `r = rank_q(H)` is computed by two independent Gaussian-elimination
    routines (column-echelon and row-echelon over `F_q`) and asserted equal.
  * Exact Hamming ball volume:
      `V_q(N, R) = sum_{k=0}^{min(N, R)} comb(N, k) * (q - 1)^k`.
  * Exact Lee ball volume (for prime `q = p`):
      `V_p^{Lee}(N, R)` computed via exact coordinate-by-coordinate dynamic programming
      with exact symbol Lee weights `min(a, p - a)` for `a in {0, ..., p - 1}` (not
      asymptotic, and cross-checked against `sum_{k=0}^{min(N,R)} 2^k comb(N,k) comb(R,k)`
      whenever `p >= 2*R + 1`).
  * Exact covering densities:
      `mu_q(ker H, R) = |ker H| * V_q(N, R) / q^N = V_q(N, R) / q^{rank_q(H)}`,
      `mu_p^{Lee}(ker H, R) = V_p^{Lee}(N, R) / p^{rank_p(H)}`
    computed as exact `fractions.Fraction` values using `rank(H)` (rather than row count `s`).

Independent covering-radius & multiplicity verification engines:
  1. Exact Cyclotomic DFT / Spectral Polynomial Convolution over `Z[X]/(X^p - 1)`
     (pure `int` arrays, zero `float`/`complex`) computing exact representation counts
     `M_{<=R}(y) = |{e in F_q^N : wt(e) <= R, H e = y}|` for every `y in F_q^s`,
     asserting `sum_y M_{<=R}(y) == V(N, R)`.
  2. Exact Cayley-graph BFS syndrome layer expansion finding exact `R_H(ker H)` or
     `R_{Lee}(ker H)` and asserting `{y : M_{<=R}(y) > 0} == U_R`.
  3. Direct combinatorial weight-`<= R` enumeration for `R <= 2, N <= direct_max_n`.
  4. Literal ambient code-space coset check `ker(H) + B(N, R) == F_q^N` when `q^N <= 60,000`.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import argparse
from dataclasses import dataclass
from fractions import Fraction
import itertools
import json
import math
import os
from pathlib import Path
import random
import sys
from typing import Sequence

HERE = Path(os.path.abspath(__file__)).parent
DEFAULT_JSON = HERE.parent / "data" / "qary_lee_witnesses.json"


def _require_strict_int(val: object, label: str) -> int:
    """Require an exact Python int, rejecting bool (subclass of int), float, str, None."""
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{label} must be an exact int (not bool/float/str), got {val!r}")
    return val


def _factor_prime_power(q: int) -> tuple[int, int]:
    """Return `(p, a)` with `p` prime, `a >= 1`, and `p**a == q`."""
    _require_strict_int(q, "field size q")
    if q < 2:
        raise ValueError(f"q must be >= 2, got {q}")
    p = 2
    while p * p <= q:
        if q % p == 0:
            break
        p += 1
    else:
        p = q
    a = 0
    rem = q
    while rem % p == 0:
        rem //= p
        a += 1
    if rem != 1:
        raise ValueError(f"q={q} is not a prime power")
    return p, a


# Deterministic monic irreducible polynomials `c_0 + c_1 X + ... + X^a` over `F_p` for `a >= 2`
_IRRED_POLYS: dict[tuple[int, int], tuple[int, ...]] = {
    (2, 2): (1, 1, 1),          # X^2 + X + 1
    (2, 3): (1, 1, 0, 1),       # X^3 + X + 1
    (2, 4): (1, 1, 0, 0, 1),    # X^4 + X + 1
    (3, 2): (1, 0, 1),          # X^2 + 1
    (3, 3): (1, 2, 0, 1),       # X^3 + 2X + 1
    (5, 2): (3, 0, 1),          # X^2 - 2 = X^2 + 3
}


class FiniteField:
    """Exact arithmetic tables for `GF(q)` where `q = p^a`.

    Elements `0 <= x < q` represent `sum_{j=0}^{a-1} d_j X^j` via base-`p` digits `d_j`.
    """

    def __init__(self, q: int) -> None:
        p, a = _factor_prime_power(q)
        self.q = q
        self.p = p
        self.a = a
        self.add = [[0] * q for _ in range(q)]
        self.sub = [[0] * q for _ in range(q)]
        self.neg = [0] * q
        self.mul = [[0] * q for _ in range(q)]
        self.inv = [0] * q

        if a == 1:
            for u in range(p):
                self.neg[u] = (-u) % p
                for v in range(p):
                    self.add[u][v] = (u + v) % p
                    self.sub[u][v] = (u - v) % p
                    self.mul[u][v] = (u * v) % p
            for u in range(1, p):
                self.inv[u] = pow(u, p - 2, p)
        else:
            if (p, a) not in _IRRED_POLYS:
                raise ValueError(f"Unsupported prime power q={q}={p}^{a}")
            mod_poly = _IRRED_POLYS[(p, a)]
            assert len(mod_poly) == a + 1 and mod_poly[a] == 1

            def decode(x: int) -> list[int]:
                out = []
                for _ in range(a):
                    out.append(x % p)
                    x //= p
                return out

            def encode(coeffs: Sequence[int]) -> int:
                acc = 0
                pw = 1
                for c in coeffs:
                    acc += (c % p) * pw
                    pw *= p
                return acc

            digits = [decode(u) for u in range(q)]
            for u in range(q):
                du = digits[u]
                self.neg[u] = encode([(-c) % p for c in du])
                for v in range(q):
                    dv = digits[v]
                    self.add[u][v] = encode([(du[j] + dv[j]) % p for j in range(a)])
                    self.sub[u][v] = encode([(du[j] - dv[j]) % p for j in range(a)])
                    prod = [0] * (2 * a - 1)
                    for i in range(a):
                        for j in range(a):
                            prod[i + j] = (prod[i + j] + du[i] * dv[j]) % p
                    for deg in range(2 * a - 2, a - 1, -1):
                        lead = prod[deg]
                        if lead:
                            for k in range(a + 1):
                                prod[deg - a + k] = (prod[deg - a + k] - lead * mod_poly[k]) % p
                    self.mul[u][v] = encode(prod[:a])

            for u in range(1, q):
                found = 0
                for v in range(1, q):
                    if self.mul[u][v] == 1:
                        assert found == 0, f"non-unique inverse in GF({q}) for {u}"
                        found = v
                assert found != 0, f"missing inverse in GF({q}) for {u} (reducible modulus)"
                self.inv[u] = found

        # Quick field sanity assertions
        for u in range(1, q):
            assert self.mul[u][self.inv[u]] == 1
            assert self.add[u][self.neg[u]] == 0


_FIELD_CACHE: dict[int, FiniteField] = {}


def get_field(q: int) -> FiniteField:
    if q not in _FIELD_CACHE:
        _FIELD_CACHE[q] = FiniteField(q)
    return _FIELD_CACHE[q]


@dataclass(frozen=True)
class CoveringReport:
    metric: str
    q: int
    num_rows: int
    length_n: int
    rank: int
    code_dim: int
    num_zero_cols: int
    num_duplicate_cols: int
    target_radius: int
    covers_all_fq_s_at_target: bool
    covers_image_at_target: bool
    exact_covering_radius: int | None
    uncovered_in_fq_s: int
    uncovered_in_image: int
    ball_volume: int
    exact_density: Fraction
    nominal_row_density: Fraction
    min_rep_in_fq_s: int | None
    max_rep_in_fq_s: int | None


def validate_columns(columns: Sequence[Sequence[int]], num_rows: int, q: int) -> list[tuple[int, ...]]:
    """Validate an `s x N` matrix over `GF(q)` supplied as a sequence of `N` column `s`-tuples."""
    _require_strict_int(num_rows, "num_rows")
    _require_strict_int(q, "q")
    if num_rows < 0:
        raise ValueError(f"num_rows must be >= 0, got {num_rows}")
    get_field(q)
    if not isinstance(columns, (list, tuple)):
        raise ValueError("columns must be a list or tuple")
    clean: list[tuple[int, ...]] = []
    for idx, col in enumerate(columns):
        if not isinstance(col, (list, tuple)) or len(col) != num_rows:
            raise ValueError(f"column {idx} must be a sequence of length {num_rows}")
        c_tup = tuple(_require_strict_int(v, f"col[{idx}][{r}]") for r, v in enumerate(col))
        for r, v in enumerate(c_tup):
            if v < 0 or v >= q:
                raise ValueError(f"col[{idx}][{r}]={v} out of range [0, {q})")
        clean.append(c_tup)
    return clean


def rows_to_columns(rows: Sequence[Sequence[int]], q: int) -> tuple[list[tuple[int, ...]], int]:
    """Validate an `s x N` row matrix over `GF(q)` and transpose to `N` column `s`-tuples."""
    _require_strict_int(q, "q")
    get_field(q)
    if not isinstance(rows, (list, tuple)):
        raise ValueError("rows must be a list or tuple")
    s = len(rows)
    if s == 0:
        return [], 0
    n = len(rows[0])
    for r_idx, row in enumerate(rows):
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise ValueError(f"ragged row {r_idx}: expected length {n}")
        for c_idx, val in enumerate(row):
            iv = _require_strict_int(val, f"rows[{r_idx}][{c_idx}]")
            if iv < 0 or iv >= q:
                raise ValueError(f"rows[{r_idx}][{c_idx}]={iv} out of range [0, {q})")
    cols = [tuple(rows[r][j] for r in range(s)) for j in range(n)]
    return cols, s


def _gauss_rank_vectors(vectors: Sequence[Sequence[int]], dim: int, ff: FiniteField) -> int:
    """Exact Gaussian elimination over `GF(q)` on a list of vectors in `GF(q)^dim`."""
    pivots: dict[int, list[int]] = {}
    sub = ff.sub
    mul = ff.mul
    inv = ff.inv
    for vec in vectors:
        v = list(vec)
        for p_idx in sorted(pivots.keys()):
            coeff = v[p_idx]
            if coeff:
                prow = pivots[p_idx]
                for k in range(p_idx, dim):
                    v[k] = sub[v[k]][mul[coeff][prow[k]]]
        lead = -1
        for k in range(dim):
            if v[k] != 0:
                lead = k
                break
        if lead != -1:
            inv_lead = inv[v[lead]]
            for k in range(lead, dim):
                v[k] = mul[v[k]][inv_lead]
            pivots[lead] = v
    return len(pivots)


def gfq_rank(columns: Sequence[Sequence[int]], num_rows: int, q: int) -> int:
    """Exact `GF(q)` rank via independent column-echelon and row-echelon elimination."""
    clean = validate_columns(columns, num_rows, q)
    ff = get_field(q)
    col_rank = _gauss_rank_vectors(clean, num_rows, ff)
    n = len(clean)
    rows = [[clean[j][r] for j in range(n)] for r in range(num_rows)]
    row_rank = _gauss_rank_vectors(rows, n, ff)
    assert col_rank == row_rank, f"GF({q}) rank mismatch: col_rank={col_rank} != row_rank={row_rank}"
    return col_rank


def hamming_ball_volume(n: int, r: int, q: int) -> int:
    """Exact cardinality of `{e in F_q^n : wt_H(e) <= r}`."""
    _require_strict_int(n, "n")
    _require_strict_int(r, "r")
    _require_strict_int(q, "q")
    assert n >= 0 and r >= 0 and q >= 2
    return sum(math.comb(n, k) * ((q - 1) ** k) for k in range(min(n, r) + 1))


def lee_ball_volume_dp(n: int, r: int, p: int) -> int:
    """Exact cardinality of `{e in F_p^n : sum_i min(e_i, p - e_i) <= r}` by coordinate DP."""
    _require_strict_int(n, "n")
    _require_strict_int(r, "r")
    _require_strict_int(p, "p")
    p_base, a = _factor_prime_power(p)
    if a != 1:
        raise ValueError(f"Lee metric requires prime alphabet p, got q={p}")
    assert p_base == p and n >= 0 and r >= 0
    sym_weights = [min(c, p - c) for c in range(p)]
    weight_mult = [0] * (r + 1)
    for w in sym_weights:
        if w <= r:
            weight_mult[w] += 1

    dp = [0] * (r + 1)
    dp[0] = 1
    active_w = [(w, m) for w, m in enumerate(weight_mult) if m > 0]
    for _ in range(n):
        ndp = [0] * (r + 1)
        for w, m in active_w:
            for cur in range(r + 1 - w):
                if dp[cur]:
                    ndp[cur + w] += dp[cur] * m
        dp = ndp
    total = sum(dp)
    if p >= 2 * r + 1:
        cross_poly = sum((2 ** k) * math.comb(n, k) * math.comb(r, k) for k in range(min(n, r) + 1))
        assert total == cross_poly, (
            f"Lee ball DP {total} != cross-polytope {cross_poly} at n={n}, r={r}, p={p}"
        )
    return total


# ---------------------------------------------------------------------------
# Engine 1: Exact Cyclotomic DFT over Z[X]/(X^p - 1) (zero floats / zero complex)
# ---------------------------------------------------------------------------

def _radix_p_transform_zxp(vecs: list[list[int]], p: int, dims: int, inverse: bool) -> list[list[int]]:
    """Exact multidimensional transform on `(Z/pZ)^dims` with values in `Z[X]/(X^p - 1)`.

    `vecs` has `p` parallel lists of length `p**dims`, where `vecs[r][idx]` is the coefficient
    of `X^r`. Forward computes `sum_x vecs(x) X^{<w,x> mod p}`; inverse uses `-<w,y> mod p`.
    """
    n = p ** dims
    assert len(vecs) == p and all(len(v) == n for v in vecs)
    if dims == 0:
        return [list(v) for v in vecs]

    if p == 2:
        c0, c1 = list(vecs[0]), list(vecs[1])
        stride = 1
        for _ in range(dims):
            step = stride * 2
            for base in range(0, n, step):
                for j in range(base, base + stride):
                    j1 = j + stride
                    a0, a1 = c0[j], c1[j]
                    b0, b1 = c0[j1], c1[j1]
                    c0[j] = a0 + b0
                    c1[j] = a1 + b1
                    c0[j1] = a0 + b1
                    c1[j1] = a1 + b0
            stride = step
        return [c0, c1]

    if p == 3:
        c0, c1, c2 = list(vecs[0]), list(vecs[1]), list(vecs[2])
        stride = 1
        for _ in range(dims):
            step = stride * 3
            n0, n1, n2 = [0] * n, [0] * n, [0] * n
            for base in range(0, n, step):
                for i0 in range(base, base + stride):
                    i1 = i0 + stride
                    i2 = i1 + stride
                    a0, a1, a2 = c0[i0], c1[i0], c2[i0]
                    b0, b1, b2 = c0[i1], c1[i1], c2[i1]
                    d0, d1, d2 = c0[i2], c1[i2], c2[i2]

                    n0[i0] = a0 + b0 + d0
                    n1[i0] = a1 + b1 + d1
                    n2[i0] = a2 + b2 + d2

                    o1, o2 = (i2, i1) if inverse else (i1, i2)
                    n0[o1] = a0 + b2 + d1
                    n1[o1] = a1 + b0 + d2
                    n2[o1] = a2 + b1 + d0

                    n0[o2] = a0 + b1 + d2
                    n1[o2] = a1 + b2 + d0
                    n2[o2] = a2 + b0 + d1
            c0, c1, c2 = n0, n1, n2
            stride = step
        return [c0, c1, c2]

    if p == 5:
        c0, c1, c2, c3, c4 = [list(v) for v in vecs]
        stride = 1
        for _ in range(dims):
            step = stride * 5
            n0, n1, n2, n3, n4 = [0] * n, [0] * n, [0] * n, [0] * n, [0] * n
            for base in range(0, n, step):
                for i0 in range(base, base + stride):
                    i1 = i0 + stride
                    i2 = i1 + stride
                    i3 = i2 + stride
                    i4 = i3 + stride

                    a0, a1, a2, a3, a4 = c0[i0], c1[i0], c2[i0], c3[i0], c4[i0]
                    b0, b1, b2, b3, b4 = c0[i1], c1[i1], c2[i1], c3[i1], c4[i1]
                    d0, d1, d2, d3, d4 = c0[i2], c1[i2], c2[i2], c3[i2], c4[i2]
                    e0, e1, e2, e3, e4 = c0[i3], c1[i3], c2[i3], c3[i3], c4[i3]
                    f0, f1, f2, f3, f4 = c0[i4], c1[i4], c2[i4], c3[i4], c4[i4]

                    n0[i0] = a0 + b0 + d0 + e0 + f0
                    n1[i0] = a1 + b1 + d1 + e1 + f1
                    n2[i0] = a2 + b2 + d2 + e2 + f2
                    n3[i0] = a3 + b3 + d3 + e3 + f3
                    n4[i0] = a4 + b4 + d4 + e4 + f4

                    o1, o2, o3, o4 = (i4, i3, i2, i1) if inverse else (i1, i2, i3, i4)
                    n0[o1] = a0 + b4 + d3 + e2 + f1
                    n1[o1] = a1 + b0 + d4 + e3 + f2
                    n2[o1] = a2 + b1 + d0 + e4 + f3
                    n3[o1] = a3 + b2 + d1 + e0 + f4
                    n4[o1] = a4 + b3 + d2 + e1 + f0

                    n0[o2] = a0 + b3 + d1 + e4 + f2
                    n1[o2] = a1 + b4 + d2 + e0 + f3
                    n2[o2] = a2 + b0 + d3 + e1 + f4
                    n3[o2] = a3 + b1 + d4 + e2 + f0
                    n4[o2] = a4 + b2 + d0 + e3 + f1

                    n0[o3] = a0 + b2 + d4 + e1 + f3
                    n1[o3] = a1 + b3 + d0 + e2 + f4
                    n2[o3] = a2 + b4 + d1 + e3 + f0
                    n3[o3] = a3 + b0 + d2 + e4 + f1
                    n4[o3] = a4 + b1 + d3 + e0 + f2

                    n0[o4] = a0 + b1 + d2 + e3 + f4
                    n1[o4] = a1 + b2 + d3 + e4 + f0
                    n2[o4] = a2 + b3 + d4 + e0 + f1
                    n3[o4] = a3 + b4 + d0 + e1 + f2
                    n4[o4] = a4 + b0 + d1 + e2 + f3
            c0, c1, c2, c3, c4 = n0, n1, n2, n3, n4
            stride = step
        return [c0, c1, c2, c3, c4]

    # General prime p fallback
    cur = [list(v) for v in vecs]
    stride = 1
    for _ in range(dims):
        step = stride * p
        nxt = [[0] * n for _ in range(p)]
        for base in range(0, n, step):
            for j in range(base, base + stride):
                idxs = [j + x * stride for x in range(p)]
                for k in range(p):
                    out_idx = idxs[k]
                    for r in range(p):
                        acc = 0
                        for x in range(p):
                            shift = (-k * x) % p if inverse else (k * x) % p
                            acc += cur[(r - shift) % p][idxs[x]]
                        nxt[r][out_idx] = acc
        cur = nxt
        stride = step
    return cur


def _int_poly_mul_trunc(a: Sequence[int], b: Sequence[int], max_deg: int) -> list[int]:
    deg = min(max_deg, len(a) + len(b) - 2)
    out = [0] * (deg + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(min(len(b) - 1, max_deg - i) + 1):
                out[i + j] += ai * b[j]
    return out


def _int_poly_pow_trunc(base: Sequence[int], exp: int, max_deg: int) -> list[int]:
    res = [1]
    b = list(base[: max_deg + 1])
    e = exp
    while e > 0:
        if e & 1:
            res = _int_poly_mul_trunc(res, b, max_deg)
        e >>= 1
        if e > 0:
            b = _int_poly_mul_trunc(b, b, max_deg)
    return res


def _zxp_poly_mul_trunc(
    a: Sequence[Sequence[int]], b: Sequence[Sequence[int]], p: int, max_deg: int
) -> list[list[int]]:
    deg = min(max_deg, len(a) + len(b) - 2)
    out = [[0] * p for _ in range(deg + 1)]
    for i, ai in enumerate(a):
        for j in range(min(len(b) - 1, max_deg - i) + 1):
            bj = b[j]
            cij = out[i + j]
            for r in range(p):
                ar = ai[r]
                if ar:
                    for s in range(p):
                        cij[(r + s) % p] += ar * bj[s]
    return out


def _zxp_poly_pow_trunc(
    base: Sequence[Sequence[int]], exp: int, p: int, max_deg: int
) -> list[list[int]]:
    res = [[1] + [0] * (p - 1)]
    b = [list(coeff) for coeff in base[: max_deg + 1]]
    e = exp
    while e > 0:
        if e & 1:
            res = _zxp_poly_mul_trunc(res, b, p, max_deg)
        e >>= 1
        if e > 0:
            b = _zxp_poly_mul_trunc(b, b, p, max_deg)
    return res


def _pack_col_fq(col: Sequence[int], q: int) -> int:
    acc = 0
    pw = 1
    for v in col:
        acc += v * pw
        pw *= q
    return acc


def exact_hamming_multiplicities_dft(
    columns: Sequence[Sequence[int]], num_rows: int, q: int, target_radius: int
) -> list[int]:
    """Exact multiplicity `M_{<=R}^{Ham}(y)` for all `y in F_q^s` via cyclotomic DFT."""
    ff = get_field(q)
    p, a = ff.p, ff.a
    dims = a * num_rows
    total = q ** num_rows
    assert total == p ** dims
    n = len(columns)

    mult = [[0] * total for _ in range(p)]
    for col in columns:
        mult[0][_pack_col_fq(col, q)] += 1

    slices = _radix_p_transform_zxp(mult, p, dims, inverse=False)
    c0_slice = slices[0]

    # Recover C_line(psi) = |{j : psi(lambda * h_j) == 0 for all lambda in F_q^*}|
    if a == 1:
        c_line = c0_slice
    else:
        # Precompute dual action lambda^* on a single F_q coordinate (encoded in 0..q-1)
        dual_coord = [[0] * q for _ in range(q)]
        for lam in range(1, q):
            for psi_c in range(q):
                # psi_c represents functional x -> sum_{u=0}^{a-1} psi_u * x_u mod p
                psi_digits = [(psi_c // (p ** u)) % p for u in range(a)]
                # Evaluate (lambda^* psi_c)(e_v) = psi_c(lambda * p^v)
                dual_digits = []
                for v in range(a):
                    prod = ff.mul[lam][p ** v]
                    val = sum(psi_digits[u] * ((prod // (p ** u)) % p) for u in range(a)) % p
                    dual_digits.append(val)
                dual_coord[lam][psi_c] = sum(dual_digits[v] * (p ** v) for v in range(a))

        c_line = [0] * total
        denom = (q * (p - 1)) // p
        offset = (q // p - 1) * n
        for psi in range(total):
            # Decode psi into num_rows base-q coordinates
            coords = []
            tmp = psi
            for _ in range(num_rows):
                coords.append(tmp % q)
                tmp //= q
            orb_sum = 0
            for lam in range(1, q):
                mapped = 0
                pw = 1
                for c_val in coords:
                    mapped += dual_coord[lam][c_val] * pw
                    pw *= q
                orb_sum += c0_slice[mapped]
            num_val = orb_sum - offset
            assert num_val >= 0 and num_val % denom == 0
            c_line[psi] = num_val // denom

    # Krawchouk spectral evaluation (cached by c_line value in 0..N)
    kraw_cache: dict[int, int] = {}
    p_zero = [1, q - 1]
    p_non = [1, -1]
    spec = [[0] * total for _ in range(p)]
    spec0 = spec[0]
    for w in range(total):
        cl = c_line[w]
        val = kraw_cache.get(cl)
        if val is None:
            poly_a = _int_poly_pow_trunc(p_zero, cl, target_radius)
            poly_b = _int_poly_pow_trunc(p_non, n - cl, target_radius)
            prod = _int_poly_mul_trunc(poly_a, poly_b, target_radius)
            val = sum(prod)
            kraw_cache[cl] = val
        spec0[w] = val

    inv = _radix_p_transform_zxp(spec, p, dims, inverse=True)
    counts = [0] * total
    inv0 = inv[0]
    inv1 = inv[1]
    for y in range(total):
        u1 = inv1[y]
        for slot in range(2, p):
            assert inv[slot][y] == u1, f"Non-integer cyclotomic residue in Hamming DFT at y={y}"
        diff = inv0[y] - u1
        assert diff % total == 0, f"Hamming DFT divisibility failure at y={y}: {diff} % {total}"
        cnt = diff // total
        assert cnt >= 0, f"Negative multiplicity {cnt} at y={y}"
        counts[y] = cnt

    expected_vol = hamming_ball_volume(n, target_radius, q)
    assert sum(counts) == expected_vol, (
        f"Hamming DFT sum {sum(counts)} != V_{q}({n}, {target_radius}) = {expected_vol}"
    )
    return counts


def exact_lee_multiplicities_dft(
    columns: Sequence[Sequence[int]], num_rows: int, p: int, target_radius: int
) -> list[int]:
    """Exact multiplicity `M_{<=R}^{Lee}(y)` for all `y in F_p^s` via cyclotomic DFT."""
    p_base, a = _factor_prime_power(p)
    if a != 1:
        raise ValueError(f"Lee metric requires prime p, got q={p}")
    assert p_base == p
    total = p ** num_rows
    n = len(columns)

    mult = [[0] * total for _ in range(p)]
    for col in columns:
        mult[0][_pack_col_fq(col, p)] += 1

    slices = _radix_p_transform_zxp(mult, p, num_rows, inverse=False)

    # Local Lee generating polynomials L_r(T) for r = 0..(p-1)//2 (note L_{p-r}(T) == L_r(T)!)
    half = (p - 1) // 2
    local_factors: list[list[list[int]]] = []
    for r in range(half + 1):
        poly = [[0] * p for _ in range(target_radius + 1)]
        poly[0][0] = 1
        for c in range(1, p):
            w = min(c, p - c)
            if w <= target_radius:
                poly[w][(c * r) % p] += 1
        local_factors.append(poly)

    # Cache symmetric slice keys `(c0, c1 + c_{p-1}, ..., c_half + c_{p-half})`
    spec = [[0] * total for _ in range(p)]
    lee_cache: dict[tuple[int, ...], tuple[int, ...]] = {}
    for w in range(total):
        c0_val = slices[0][w]
        if p == 2:
            sym_key: tuple[int, ...] = (c0_val, slices[1][w])
        else:
            sym_key = (c0_val,) + tuple(slices[r][w] + slices[p - r][w] for r in range(1, half + 1))
        assert sum(sym_key) == n

        summed_tuple = lee_cache.get(sym_key)
        if summed_tuple is None:
            if p == 2:
                # Over F_2, Lee weight == Hamming weight
                pa = _int_poly_pow_trunc([1, 1], sym_key[0], target_radius)
                pb = _int_poly_pow_trunc([1, -1], sym_key[1], target_radius)
                summed_tuple = (sum(_int_poly_mul_trunc(pa, pb, target_radius)), 0)
            else:
                prod_poly: list[list[int]] = [[1] + [0] * (p - 1)]
                for idx_r, exp_val in enumerate(sym_key):
                    if exp_val:
                        pw_poly = _zxp_poly_pow_trunc(local_factors[idx_r], exp_val, p, target_radius)
                        prod_poly = _zxp_poly_mul_trunc(prod_poly, pw_poly, p, target_radius)
                acc = [0] * p
                for coeff in prod_poly:
                    for slot in range(p):
                        acc[slot] += coeff[slot]
                summed_tuple = tuple(acc)
            lee_cache[sym_key] = summed_tuple

        for slot in range(p):
            spec[slot][w] = summed_tuple[slot]

    inv = _radix_p_transform_zxp(spec, p, num_rows, inverse=True)
    counts = [0] * total
    inv0 = inv[0]
    inv1 = inv[1]
    for y in range(total):
        u1 = inv1[y]
        for slot in range(2, p):
            assert inv[slot][y] == u1, f"Non-integer cyclotomic residue in Lee DFT at y={y}"
        diff = inv0[y] - u1
        assert diff % total == 0, f"Lee DFT divisibility failure at y={y}: {diff} % {total}"
        cnt = diff // total
        assert cnt >= 0, f"Negative Lee multiplicity {cnt} at y={y}"
        counts[y] = cnt

    expected_vol = lee_ball_volume_dp(n, target_radius, p)
    assert sum(counts) == expected_vol, (
        f"Lee DFT sum {sum(counts)} != V_{p}^Lee({n}, {target_radius}) = {expected_vol}"
    )
    return counts


# ---------------------------------------------------------------------------
# Engine 2: Exact Cayley-Graph BFS Syndrome Layer Expansion
# ---------------------------------------------------------------------------

def bfs_syndrome_layers(
    columns: Sequence[Sequence[int]],
    num_rows: int,
    q: int,
    metric: str,
    target_radius: int,
    target_size: int | None,
    compute_exact_radius: bool = True,
) -> tuple[bytearray, int | None]:
    """Exact BFS over `F_q^s` using weight-1 syndrome steps."""
    ff = get_field(q)
    total = q ** num_rows
    add_tab = ff.add
    mul_tab = ff.mul

    # Precompute packed coordinatewise addition table on single digits vs base-q powers
    powers = [q ** r for r in range(num_rows)]

    def add_packed(u: int, v_tup: tuple[int, ...]) -> int:
        res = 0
        tmp = u
        for r in range(num_rows):
            d = tmp % q
            tmp //= q
            res += add_tab[d][v_tup[r]] * powers[r]
        return res

    step1_vecs: set[tuple[int, ...]] = set()
    if metric == "hamming":
        for col in columns:
            for c in range(1, q):
                scaled = tuple(mul_tab[c][col[r]] for r in range(num_rows))
                if any(scaled):
                    step1_vecs.add(scaled)
    elif metric == "lee":
        if ff.a != 1:
            raise ValueError(f"Lee metric requires prime q, got {q}")
        scalars = (1,) if q == 2 else (1, q - 1)
        for col in columns:
            for c in scalars:
                scaled = tuple((c * col[r]) % q for r in range(num_rows))
                if any(scaled):
                    step1_vecs.add(scaled)
    else:
        raise ValueError(f"Unknown metric {metric!r}")

    generators = sorted(step1_vecs)
    visited = bytearray(total)
    visited[0] = 1
    vis_count = 1
    frontier = [0]

    covered_at_target = bytearray(visited) if target_radius == 0 else None
    exact_r: int | None = 0 if (target_size is not None and vis_count == target_size) else None

    step = 0
    while frontier:
        if not compute_exact_radius and step >= target_radius:
            break
        if compute_exact_radius and step >= target_radius and (target_size is None or exact_r is not None):
            break
        next_frontier: list[int] = []
        if ff.a == 1 and q == 3:
            # Fast base-3 packed add
            for u in frontier:
                for g in generators:
                    res = 0
                    tmp = u
                    for r in range(num_rows):
                        res += ((tmp % 3 + g[r]) % 3) * powers[r]
                        tmp //= 3
                    if not visited[res]:
                        visited[res] = 1
                        vis_count += 1
                        next_frontier.append(res)
        elif ff.a == 1 and q == 5:
            for u in frontier:
                for g in generators:
                    res = 0
                    tmp = u
                    for r in range(num_rows):
                        res += ((tmp % 5 + g[r]) % 5) * powers[r]
                        tmp //= 5
                    if not visited[res]:
                        visited[res] = 1
                        vis_count += 1
                        next_frontier.append(res)
        else:
            for u in frontier:
                for g in generators:
                    v = add_packed(u, g)
                    if not visited[v]:
                        visited[v] = 1
                        vis_count += 1
                        next_frontier.append(v)
        step += 1
        frontier = next_frontier
        if step == target_radius:
            covered_at_target = bytearray(visited)
        if exact_r is None and target_size is not None and vis_count == target_size:
            exact_r = step

    if covered_at_target is None:
        covered_at_target = bytearray(visited)
    return covered_at_target, exact_r


# ---------------------------------------------------------------------------
# Engine 3: Direct Combinatorial Weight-<=2 Multiplicity Counter
# ---------------------------------------------------------------------------

def direct_multiplicities_le2(
    columns: Sequence[Sequence[int]], num_rows: int, q: int, metric: str, target_radius: int
) -> list[int]:
    """Direct combinatorial enumeration of all error vectors `e in F_q^N` with `wt(e) <= R <= 2`."""
    assert 0 <= target_radius <= 2
    ff = get_field(q)
    total = q ** num_rows
    n = len(columns)
    counts = [0] * total
    counts[0] += 1  # weight 0
    if target_radius == 0:
        return counts

    powers = [q ** r for r in range(num_rows)]
    add_tab = ff.add
    mul_tab = ff.mul

    if metric == "hamming":
        # Precompute c * col_i as tuples and packed ints
        scaled_tups = [
            [tuple(mul_tab[c][columns[i][r]] for r in range(num_rows)) for c in range(1, q)]
            for i in range(n)
        ]
        for i in range(n):
            for st in scaled_tups[i]:
                counts[_pack_col_fq(st, q)] += 1
        if target_radius >= 2:
            if ff.a == 1:
                p = q
                for i in range(n):
                    si = scaled_tups[i]
                    for j in range(i + 1, n):
                        sj = scaled_tups[j]
                        for u in si:
                            for v in sj:
                                idx = 0
                                for r in range(num_rows):
                                    idx += ((u[r] + v[r]) % p) * powers[r]
                                counts[idx] += 1
            else:
                for i in range(n):
                    si = scaled_tups[i]
                    for j in range(i + 1, n):
                        sj = scaled_tups[j]
                        for u in si:
                            for v in sj:
                                idx = 0
                                for r in range(num_rows):
                                    idx += add_tab[u[r]][v[r]] * powers[r]
                                counts[idx] += 1
    elif metric == "lee":
        assert ff.a == 1
        p = q
        w1_scalars = [c for c in range(1, p) if min(c, p - c) == 1]
        w2_scalars = [c for c in range(1, p) if min(c, p - c) == 2]
        w1_tups = [
            [tuple((c * columns[i][r]) % p for r in range(num_rows)) for c in w1_scalars]
            for i in range(n)
        ]
        for i in range(n):
            for st in w1_tups[i]:
                counts[_pack_col_fq(st, p)] += 1
        if target_radius >= 2:
            # Single-coordinate Lee weight 2 (e.g. +-2 mod p when p >= 5)
            for i in range(n):
                for c in w2_scalars:
                    st = tuple((c * columns[i][r]) % p for r in range(num_rows))
                    counts[_pack_col_fq(st, p)] += 1
            # Two-coordinate Lee weight 1 + 1 = 2
            for i in range(n):
                si = w1_tups[i]
                for j in range(i + 1, n):
                    sj = w1_tups[j]
                    for u in si:
                        for v in sj:
                            idx = 0
                            for r in range(num_rows):
                                idx += ((u[r] + v[r]) % p) * powers[r]
                            counts[idx] += 1
    else:
        raise ValueError(f"Unknown metric {metric!r}")
    return counts


# ---------------------------------------------------------------------------
# Engine 4: Literal Ambient Code-Space Coset Check C + B(N, R) == F_q^N
# ---------------------------------------------------------------------------

def brute_force_codespace_check(
    columns: Sequence[Sequence[int]], num_rows: int, q: int, metric: str, target_radius: int
) -> tuple[int, int, bool]:
    """Literal definition check in `F_q^N`: constructs `C = ker(H)` and `B(N, R)` explicitly."""
    ff = get_field(q)
    n = len(columns)
    ambient = q ** n
    assert ambient <= 60000, f"ambient q^N = {ambient} exceeds brute-force limit"
    add_tab = ff.add
    mul_tab = ff.mul

    def syndrome_of(vec: tuple[int, ...]) -> tuple[int, ...]:
        syn = [0] * num_rows
        for j, xj in enumerate(vec):
            if xj:
                col = columns[j]
                for r in range(num_rows):
                    syn[r] = add_tab[syn[r]][mul_tab[xj][col[r]]]
        return tuple(syn)

    def weight_of(vec: tuple[int, ...]) -> int:
        if metric == "hamming":
            return sum(1 for xj in vec if xj != 0)
        assert metric == "lee" and ff.a == 1
        return sum(min(xj, q - xj) for xj in vec)

    zero_syn = (0,) * num_rows
    all_vecs = list(itertools.product(range(q), repeat=n))
    codewords = [v for v in all_vecs if syndrome_of(v) == zero_syn]
    ball = [v for v in all_vecs if weight_of(v) <= target_radius]

    covered: set[tuple[int, ...]] = set()
    for c_vec in codewords:
        for e_vec in ball:
            covered.add(tuple(add_tab[c_vec[j]][e_vec[j]] for j in range(n)))
    return len(codewords), len(ball), (len(covered) == ambient)


# ---------------------------------------------------------------------------
# Unified Parity-Check Matrix Verifier
# ---------------------------------------------------------------------------

def verify_parity_check_matrix(
    columns: Sequence[Sequence[int]],
    num_rows: int,
    q: int,
    metric: str,
    target_radius: int,
    compute_exact_radius: bool = True,
    direct_le2_max_n: int = 400,
    codespace_max_ambient: int = 20000,
) -> CoveringReport:
    """Run all applicable independent exact engines on `H in F_q^{s x N}` and assert agreement."""
    _require_strict_int(target_radius, "target_radius")
    if target_radius < 0:
        raise ValueError(f"target_radius must be >= 0, got {target_radius}")
    if metric not in ("hamming", "lee"):
        raise ValueError(f"metric must be 'hamming' or 'lee', got {metric!r}")

    clean = validate_columns(columns, num_rows, q)
    ff = get_field(q)
    if metric == "lee" and ff.a != 1:
        raise ValueError(f"Lee metric requires prime q, got {q}")

    n = len(clean)
    rank = gfq_rank(clean, num_rows, q)
    code_dim = n - rank

    zero_col = (0,) * num_rows
    num_zero = sum(1 for c in clean if c == zero_col)
    nonzero_cols = [c for c in clean if c != zero_col]
    num_dup = len(nonzero_cols) - len(set(nonzero_cols))

    ball_vol = (
        hamming_ball_volume(n, target_radius, q)
        if metric == "hamming"
        else lee_ball_volume_dp(n, target_radius, q)
    )
    exact_density = Fraction(ball_vol, q ** rank)
    nominal_row_density = Fraction(ball_vol, q ** num_rows)

    total_syns = q ** num_rows
    image_size = q ** rank

    # Engine 2: Exact BFS
    bfs_cov, exact_r = bfs_syndrome_layers(
        clean,
        num_rows,
        q,
        metric,
        target_radius=target_radius,
        target_size=image_size if compute_exact_radius else None,
        compute_exact_radius=compute_exact_radius,
    )
    bfs_cov_count = sum(bfs_cov)
    assert bfs_cov_count <= image_size
    uncovered_in_fq_s = total_syns - bfs_cov_count
    uncovered_in_image = image_size - bfs_cov_count
    covers_all = uncovered_in_fq_s == 0
    covers_image = uncovered_in_image == 0
    assert covers_all == (rank == num_rows and covers_image)
    if covers_image:
        assert exact_density >= 1, f"Sphere-covering bound violated: density={exact_density} < 1"
    if compute_exact_radius and exact_r is not None:
        assert (exact_r <= target_radius) == covers_image

    # Engine 1: Exact Cyclotomic DFT Multiplicities
    dft_counts = (
        exact_hamming_multiplicities_dft(clean, num_rows, q, target_radius)
        if metric == "hamming"
        else exact_lee_multiplicities_dft(clean, num_rows, q, target_radius)
    )
    for y in range(total_syns):
        assert (dft_counts[y] > 0) == bool(bfs_cov[y]), (
            f"DFT vs BFS mismatch at y={y}: dft={dft_counts[y]}, bfs={bfs_cov[y]}"
        )
    min_rep = min(dft_counts)
    max_rep = max(dft_counts)
    assert (min_rep >= 1) == covers_all

    # Engine 3: Direct Combinatorial Weight-<=2 Enumeration
    if target_radius <= 2 and n <= direct_le2_max_n:
        dir_counts = direct_multiplicities_le2(clean, num_rows, q, metric, target_radius)
        assert dir_counts == dft_counts, "Direct combinatorial multiplicity mismatch vs Cyclotomic DFT!"

    # Engine 4: Literal Ambient Code-Space Coset Check
    if (q ** n) <= codespace_max_ambient:
        c_card, b_card, cs_covers = brute_force_codespace_check(clean, num_rows, q, metric, target_radius)
        assert c_card == q ** (n - rank), f"|ker H|={c_card} != q^(N-rank)={q ** (n - rank)}"
        assert b_card == ball_vol, f"|B(N,R)|={b_card} != ball_vol={ball_vol}"
        assert cs_covers == covers_image, f"Ambient coset cover {cs_covers} != syndrome cover {covers_image}"
        assert Fraction(c_card * b_card, q ** n) == exact_density

    return CoveringReport(
        metric=metric,
        q=q,
        num_rows=num_rows,
        length_n=n,
        rank=rank,
        code_dim=code_dim,
        num_zero_cols=num_zero,
        num_duplicate_cols=num_dup,
        target_radius=target_radius,
        covers_all_fq_s_at_target=covers_all,
        covers_image_at_target=covers_image,
        exact_covering_radius=exact_r,
        uncovered_in_fq_s=uncovered_in_fq_s,
        uncovered_in_image=uncovered_in_image,
        ball_volume=ball_vol,
        exact_density=exact_density,
        nominal_row_density=nominal_row_density,
        min_rep_in_fq_s=min_rep,
        max_rep_in_fq_s=max_rep,
    )


# ---------------------------------------------------------------------------
# Independent Reference Constructions & Curved-Fiber Rigidity Exact Check
# ---------------------------------------------------------------------------

def ternary_golay_11_6_columns() -> list[tuple[int, ...]]:
    """Independent construction of ternary Golay `[11, 6, 5]_3` `5 x 11` parity-check matrix."""
    # H = [I_5 | P] over F_3 where rows of P in F_3^{5 x 6} give the classical [11, 6, 5]_3 Golay code
    p_rows = [
        (1, 1, 1, 1, 1, 0),
        (0, 1, 2, 2, 1, 1),
        (1, 0, 1, 2, 2, 1),
        (2, 1, 0, 1, 2, 1),
        (2, 2, 1, 0, 1, 1),
    ]
    cols: list[tuple[int, ...]] = []
    for i in range(5):
        cols.append(tuple(1 if r == i else 0 for r in range(5)))
    for j in range(6):
        cols.append(tuple(p_rows[r][j] for r in range(5)))
    return cols


def Lee_1perfect_f5_columns(num_rows: int) -> list[tuple[int, ...]]:
    """`1`-perfect linear Lee code over `F_5` of redundancy `s`: one column per `{+v, -v}` pair."""
    seen: set[tuple[int, ...]] = set()
    cols: list[tuple[int, ...]] = []
    for v in itertools.product(range(5), repeat=num_rows):
        if any(v) and v not in seen:
            neg_v = tuple((-c) % 5 for c in v)
            seen.add(v)
            seen.add(neg_v)
            cols.append(v)
    assert len(cols) == (5 ** num_rows - 1) // 2
    return cols


# Verified 24-column exact Lee-weight-2 ({+1, -1}^2 on distinct indices) seed in F_5^4 (even s_0 = 4)
EVEN_F5_4_EXACT_LEE2_SEED_24: tuple[tuple[int, int, int, int], ...] = (
    (1, 2, 3, 0), (3, 0, 0, 0), (1, 3, 2, 2), (1, 1, 0, 0),
    (0, 4, 1, 1), (1, 1, 0, 3), (2, 0, 1, 2), (4, 1, 4, 4),
    (2, 1, 4, 4), (2, 3, 4, 1), (1, 2, 1, 3), (1, 4, 1, 2),
    (1, 0, 0, 0), (2, 4, 1, 1), (4, 3, 2, 2), (2, 3, 2, 2),
    (0, 2, 4, 3), (4, 4, 4, 4), (0, 4, 0, 3), (3, 4, 0, 2),
    (4, 2, 1, 2), (3, 1, 4, 4), (0, 2, 1, 0), (0, 3, 2, 2),
)


def verify_exact_weight2_template(
    template: Sequence[Sequence[int]], num_rows: int, q: int, metric: str
) -> None:
    """Assert `template` covers all `q^s` vectors of `F_q^s` using 2 distinct columns (`i < j`)."""
    clean = validate_columns(template, num_rows, q)
    ff = get_field(q)
    n0 = len(clean)
    covered: set[tuple[int, ...]] = set()
    scalars = list(range(1, q)) if metric == "hamming" else [1, q - 1]
    for i in range(n0):
        ci = clean[i]
        for j in range(i + 1, n0):
            cj = clean[j]
            for a1 in scalars:
                for a2 in scalars:
                    syn = tuple(
                        ff.add[ff.mul[a1][ci[r]]][ff.mul[a2][cj[r]]]
                        for r in range(num_rows)
                    )
                    covered.add(syn)
    assert len(covered) == q ** num_rows, (
        f"Exact-weight-2 ({metric}) template covered only {len(covered)}/{q ** num_rows}"
    )


def build_vandermonde_lift_r2(
    template: Sequence[Sequence[int]], num_rows: int, q: int, ext_degree: int
) -> list[tuple[int, ...]]:
    """Independent `F_{q^e}`-Vandermonde lift (`QM_3`, `R=2`): `N_0` blocks of `q^e` columns in `F_q^{s + 2e}`."""
    q_ext = q ** ext_degree
    ff_ext = get_field(q_ext)
    n0 = len(template)
    assert n0 <= q_ext, f"Need N_0={n0} <= q^e={q_ext} distinct indicators"

    def unpack_ext(x: int) -> tuple[int, ...]:
        out = []
        for _ in range(ext_degree):
            out.append(x % q)
            x //= q
        return tuple(out)

    cols: list[tuple[int, ...]] = []
    for i, gi in enumerate(template):
        beta_i = i  # pairwise distinct indicator in GF(q^e)
        for x in range(q_ext):
            bx = ff_ext.mul[beta_i][x]
            cols.append(tuple(gi) + unpack_ext(x) + unpack_ext(bx))
    return cols


def verify_curved_fiber_rigidity_exact(corrupt_drop_sqrt_term: bool = False) -> None:
    """Verify Cauchy-Schwarz curved-fiber rigidity across `q = 3, 4, 5` in exact `Fraction` arithmetic.

    Inequalities verified without floats:
      * Pair bound (`R = 2, alpha in F_q^* \\ {1}`):
          `theta_1 + theta_alpha <= kappa + sqrt(kappa / Q)`
        checked exactly as:
          `lhs <= kappa  OR  (lhs - kappa)^2 <= kappa / Q` in `Q`.
      * Multi-ray bound (`M` rays):
          `sum_{m=1}^M theta_m <= kappa + comb(M, 2) * sqrt(kappa / Q)`
        checked exactly as:
          `sum_lhs <= kappa  OR  (sum_lhs - kappa)^2 <= comb(M, 2)^2 * kappa / Q` in `Q`.
    """
    rng = random.Random(20261229)

    for q in (3, 4, 5):
        ff = get_field(q)
        # Ambient space V = GF(q)^3 (|V| = q^3, Q = q, hyperplane |H| = q^2)
        q_big = q
        h_size = q * q
        pts = list(itertools.product(range(q), repeat=3))
        alphas = list(range(1, q))  # all q-1 monic rays (1, alpha)

        for trial in range(45):
            if q == 4 and trial == 0:
                # Explicit curved non-subspace counterexample exceeding `kappa` (theta_1 + theta_2 = 9/8 > 1)
                t1 = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
                t2 = [(0, 0, 0), (0, 0, 2), (0, 3, 0), (1, 0, 0)]
            else:
                s_card = q if trial % 2 == 0 else max(2, q - 1)
                t1 = rng.sample(pts, s_card)
                t2 = rng.sample(pts, s_card)

            kappa = Fraction(len(t1) * len(t2), h_size)
            # Test up to min(3, q-1) independent coordinate functionals
            num_rays = min(3, len(alphas))
            thetas: list[Fraction] = []
            for m_idx in range(num_rays):
                alpha = alphas[m_idx]
                sums_m = {
                    (
                        ff.add[x[0]][ff.mul[alpha][y[0]]],
                        ff.add[x[1]][ff.mul[alpha][y[1]]],
                        ff.add[x[2]][ff.mul[alpha][y[2]]],
                    )
                    for x in t1
                    for y in t2
                }
                best_hits = max(sum(1 for z in sums_m if z[m_idx] == c_val) for c_val in range(q))
                thetas.append(Fraction(best_hits, h_size))

            # Pairwise checks for every distinct pair of tested rays
            for i in range(num_rays):
                for j in range(i + 1, num_rays):
                    lhs_pair = thetas[i] + thetas[j]
                    if corrupt_drop_sqrt_term:
                        assert lhs_pair <= kappa, (
                            f"Mutated sqrt-free bound violated at q={q}: {lhs_pair} > {kappa}"
                        )
                    else:
                        assert lhs_pair <= kappa or (lhs_pair - kappa) ** 2 <= kappa / q_big, (
                            f"Exact Cauchy-Schwarz pair bound violated at q={q}: lhs={lhs_pair}, kappa={kappa}"
                        )

            # Multi-ray sum check
            sum_thetas = sum(thetas, Fraction(0, 1))
            pairs_m = math.comb(num_rays, 2)
            if corrupt_drop_sqrt_term:
                assert sum_thetas <= kappa
            else:
                assert (
                    sum_thetas <= kappa
                    or (sum_thetas - kappa) ** 2 <= (pairs_m * pairs_m) * kappa / q_big
                ), f"Exact multi-ray bound violated at q={q}"

    # Also test q = 3, R = 3 across all 2^{3-1} = 4 monic sign rays in F_3^5 (|V|=243, Q=3, |H|=81)
    pts_f3_5 = list(itertools.product(range(3), repeat=5))
    rays_r3 = [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]
    h3 = 81
    for _ in range(25):
        t1 = rng.sample(pts_f3_5, 4)
        t2 = rng.sample(pts_f3_5, 4)
        t3 = rng.sample(pts_f3_5, 4)
        kappa3 = Fraction(64, h3)
        thetas3: list[Fraction] = []
        for coord_idx, (_, a2, a3) in enumerate(rays_r3):
            sums_ray = {
                tuple((x[k] + a2 * y[k] + a3 * z[k]) % 3 for k in range(5))
                for x in t1
                for y in t2
                for z in t3
            }
            best_hits = max(sum(1 for w in sums_ray if w[coord_idx] == c_val) for c_val in range(3))
            thetas3.append(Fraction(best_hits, h3))
        tot4 = sum(thetas3, Fraction(0, 1))
        if corrupt_drop_sqrt_term:
            assert tot4 <= kappa3
        else:
            assert tot4 <= kappa3 or (tot4 - kappa3) ** 2 <= (math.comb(4, 2) ** 2) * kappa3 / 3


# ---------------------------------------------------------------------------
# JSON Witness File Verification (Strict Schema Validation)
# ---------------------------------------------------------------------------

def _parse_fraction_strict(val: object, label: str) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    raise ValueError(f"{label} must be an exact int or rational string 'a/b', got {val!r}")


def verify_json_file(path: Path) -> list[CoveringReport]:
    """Verify every witness in a JSON file with strict integer/schema validation."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and "witnesses" in data:
        items = data["witnesses"]
    elif isinstance(data, list):
        items = data
    elif isinstance(data, dict):
        items = [data]
    else:
        raise ValueError(f"Unsupported JSON witness root in {path}")
    if not isinstance(items, list) or not items:
        raise ValueError(f"Empty or invalid witnesses list in {path}")

    reports: list[CoveringReport] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"witness[{idx}] must be a JSON object")
        name = item.get("name", f"witness_{idx}")
        if not isinstance(name, str):
            raise ValueError(f"witness[{idx}].name must be a string")

        metric = item.get("metric", "hamming")
        if not isinstance(metric, str) or metric not in ("hamming", "lee"):
            raise ValueError(f"witness[{idx}] ({name}): invalid metric {metric!r}")

        if "q" in item:
            q = _require_strict_int(item["q"], f"{name}.q")
        elif "p" in item:
            q = _require_strict_int(item["p"], f"{name}.p")
        else:
            raise ValueError(f"witness[{idx}] ({name}): missing 'q' or 'p'")

        target_r = _require_strict_int(
            item["R"] if "R" in item else item.get("target_radius", 2),
            f"{name}.R",
        )

        if "columns" in item:
            s_key = "s" if "s" in item else ("m" if "m" in item else "num_rows")
            if s_key not in item:
                raise ValueError(f"witness[{idx}] ({name}): missing row count 's'")
            num_rows = _require_strict_int(item[s_key], f"{name}.{s_key}")
            cols = validate_columns(item["columns"], num_rows, q)
        elif "rows" in item:
            cols, num_rows = rows_to_columns(item["rows"], q)
            if "s" in item:
                s_decl = _require_strict_int(item["s"], f"{name}.s")
                if s_decl != num_rows:
                    raise ValueError(f"{name}: declared s={s_decl} != len(rows)={num_rows}")
        else:
            raise ValueError(f"witness[{idx}] ({name}): must contain 'columns' or 'rows'")

        for n_key in ("N", "n", "length_n", "num_cols"):
            if n_key in item:
                n_decl = _require_strict_int(item[n_key], f"{name}.{n_key}")
                if n_decl != len(cols):
                    raise ValueError(
                        f"{name}: declared {n_key}={n_decl} != actual column count {len(cols)}"
                    )

        rep = verify_parity_check_matrix(cols, num_rows, q=q, metric=metric, target_radius=target_r)
        assert rep.rank == num_rows, (
            f"{name}: rank-deficient H (rank={rep.rank} < s={num_rows})"
        )
        assert rep.covers_all_fq_s_at_target, (
            f"{name}: fails to cover F_{q}^{num_rows} at {metric} radius {target_r} "
            f"(uncovered={rep.uncovered_in_fq_s})"
        )

        if "expected_exact_radius" in item:
            exp_r = _require_strict_int(item["expected_exact_radius"], f"{name}.expected_exact_radius")
            assert rep.exact_covering_radius == exp_r, (
                f"{name}: exact radius {rep.exact_covering_radius} != expected {exp_r}"
            )
        if "expected_density_le" in item:
            bound = _parse_fraction_strict(item["expected_density_le"], f"{name}.expected_density_le")
            assert rep.exact_density <= bound, (
                f"{name}: exact density {rep.exact_density} > expected_density_le {bound}"
            )
        if "template_F5_3" in item:
            verify_exact_weight2_template(item["template_F5_3"], 3, 5, "lee")
        if "template_F5_4" in item:
            verify_exact_weight2_template(item["template_F5_4"], 4, 5, "lee")

        print(
            f"VERIFIED[{idx}] {name}: metric={metric} q={q} H={num_rows}x{rep.length_n} "
            f"rank={rep.rank} exact_R={rep.exact_covering_radius} "
            f"covered={q ** num_rows}/{q ** num_rows} min_rep={rep.min_rep_in_fq_s} "
            f"density={rep.exact_density} (~{float(rep.exact_density):.6f})"
        )
        reports.append(rep)
    return reports


# ---------------------------------------------------------------------------
# Base Cases, Standalone Independent Rebuilds, and Negative Mutation Control
# ---------------------------------------------------------------------------

def run_base_cases() -> None:
    """Known perfect base-case controls (`--base`): ternary Golay, ternary Hamming, and F_5 Lee codes."""
    # 1. Ternary Golay [11, 6, 5]_3: s=5, N=11, R_H=2, V_3(11,2)=243=3^5, exact density = 1
    golay_cols = ternary_golay_11_6_columns()
    rep_g = verify_parity_check_matrix(golay_cols, 5, q=3, metric="hamming", target_radius=2)
    assert rep_g.rank == 5 and rep_g.covers_all_fq_s_at_target
    assert rep_g.exact_covering_radius == 2
    assert rep_g.exact_density == Fraction(1, 1)
    assert rep_g.min_rep_in_fq_s == 1 and rep_g.max_rep_in_fq_s == 1

    # 2. Ternary Hamming [4, 2, 3]_3: s=2, N=4, R_H=1, 3^4=81 triggers literal ambient code-space check!
    ham4_cols = [(1, 0), (0, 1), (1, 1), (1, 2)]
    rep_h = verify_parity_check_matrix(ham4_cols, 2, q=3, metric="hamming", target_radius=1)
    assert rep_h.rank == 2 and rep_h.exact_covering_radius == 1 and rep_h.exact_density == Fraction(1, 1)
    assert rep_h.min_rep_in_fq_s == 1 and rep_h.max_rep_in_fq_s == 1

    # 3. 1-perfect Golomb-Welch Lee [12, 10]_5 (s=2, N=12, 1 + 2*12 = 25 = 5^2) and [2, 1]_5 (s=1, N=2)
    lee2_cols = Lee_1perfect_f5_columns(1)  # [(1,), (2,)] -> 5^2 = 25 ambient coset check!
    rep_l1 = verify_parity_check_matrix(lee2_cols, 1, q=5, metric="lee", target_radius=1)
    assert rep_l1.rank == 1 and rep_l1.exact_covering_radius == 1 and rep_l1.exact_density == Fraction(1, 1)

    lee12_cols = Lee_1perfect_f5_columns(2)
    rep_l2 = verify_parity_check_matrix(lee12_cols, 2, q=5, metric="lee", target_radius=1)
    assert rep_l2.rank == 2 and rep_l2.exact_covering_radius == 1 and rep_l2.exact_density == Fraction(1, 1)
    assert rep_l2.min_rep_in_fq_s == 1 and rep_l2.max_rep_in_fq_s == 1

    print(
        "BASE_OK: ternary Golay [11,6,5]_3 (R_H=2, density=1), Hamming [4,2,3]_3 (R_H=1, density=1), "
        "and 1-perfect F_5 Lee [12,10]_5 (R_Lee=1, density=1) verified across all exact engines."
    )


def run_mutation_control() -> None:
    """Negative control (`--mutate`): corrupt ternary Golay column & drop sqrt(kappa/Q) rigidity term."""
    bad_cols = list(ternary_golay_11_6_columns())
    bad_cols[-1] = bad_cols[0]  # duplicate column -> loses coverage of F_3^5 at R_H=2!
    rep_bad = verify_parity_check_matrix(bad_cols, 5, q=3, metric="hamming", target_radius=2)
    assert rep_bad.covers_all_fq_s_at_target, "Corrupted Golay code failed to cover F_3^5 as expected"
    verify_curved_fiber_rigidity_exact(corrupt_drop_sqrt_term=True)


def run_standalone_full_suite() -> None:
    """Run base controls, independent GF(27) & F_5^4 exact template checks, rigidity, and JSON witnesses."""
    run_base_cases()

    # Independent rebuild 1: Golay + 2 zero columns (13-col exact Hamming-weight-2 seed in F_3^5)
    # lifted over GF(27) to 11 x 351 (all 3^11 = 177,147 syndromes covered at R_H = 2)
    golay_pad2 = ternary_golay_11_6_columns() + [(0, 0, 0, 0, 0), (0, 0, 0, 0, 0)]
    verify_exact_weight2_template(golay_pad2, 5, 3, "hamming")
    cols_11x351 = build_vandermonde_lift_r2(golay_pad2, 5, q=3, ext_degree=3)
    rep_351 = verify_parity_check_matrix(cols_11x351, 11, q=3, metric="hamming", target_radius=2)
    assert rep_351.rank == 11 and rep_351.covers_all_fq_s_at_target and rep_351.exact_covering_radius == 2
    assert Fraction(2 * (13 ** 2), 3 ** 5) == Fraction(338, 243)

    # Independent rebuild 2: 24-col exact Lee-weight-2 even-codimension seed in F_5^4 (625/625 covered,
    # closing even s = 4 + 2e >= 8 with asymptotic density 1152/625 = 1.8432 < 242/125 = 1.936 < 2!)
    verify_exact_weight2_template(EVEN_F5_4_EXACT_LEE2_SEED_24, 4, 5, "lee")
    rep_f5_4 = verify_parity_check_matrix(EVEN_F5_4_EXACT_LEE2_SEED_24, 4, q=5, metric="lee", target_radius=2)
    assert rep_f5_4.rank == 4 and rep_f5_4.covers_all_fq_s_at_target and rep_f5_4.exact_covering_radius == 2
    assert Fraction(2 * (24 ** 2), 5 ** 4) == Fraction(1152, 625)

    # Independent exact Fraction curved-fiber Cauchy-Schwarz rigidity check across q = 3, 4, 5
    verify_curved_fiber_rigidity_exact(corrupt_drop_sqrt_term=False)

    # Verify exported JSON witnesses if present
    assert DEFAULT_JSON.exists(), f"witness file missing: {DEFAULT_JSON}"
    verify_json_file(DEFAULT_JSON)

    print(
        "VERIFY_QARY_LEE_OK: independent 11x351 ternary GF(27) lift (177,147/177,147), "
        "even-s F_5^4 exact Lee-2 seed (625/625, asymp 1152/625 < 2), and exact-Fraction "
        "Cauchy-Schwarz rigidity (q=3,4,5) verified."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent exact q-ary & Lee covering code verifier.")
    parser.add_argument("--base", action="store_true", help="Run known perfect base-case controls.")
    parser.add_argument("--mutate", action="store_true", help="Run negative mutation control (must fail).")
    parser.add_argument("--json", type=Path, default=None, help="Verify a JSON witness file.")
    args = parser.parse_args()

    if args.mutate:
        run_mutation_control()
        return 0
    if args.base:
        run_base_cases()
        return 0
    if args.json is not None:
        verify_json_file(args.json)
        return 0
    run_standalone_full_suite()
    return 0


if __name__ == "__main__":
    sys.exit(main())
