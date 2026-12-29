#!/usr/bin/env python3
"""Independent exact additive-basis and restricted-basis verifier for finite abelian groups G^n.

Verifies subsets A subseteq G^n (where G^n = Z_{m_1} x ... x Z_{m_D}) using pure exact stdlib integer
and `fractions.Fraction` arithmetic (zero floating-point operations in transforms or assertions):

  1. Strict set-deduplication & JSON schema enforcement:
     - Rejects `bool`, `float`, and `str` where exact `int` is required (`_require_strict_int`).
     - Enforces `len(set(A)) == len(A)` by default (`strict_unique=True`) so multiset duplicates
       cannot inflate `r_{hA}(x)` or `r_{h^A}(x)`; optionally supports `deduplicate=True` to test
       list-to-set collapse directly.
  2. Engine 1 — Exact Prime-Modulus Multidimensional Separable NTT + Newton-Girard Power Sums:
     - Picks a prime P === 1 (mod lcm(m_1, ..., m_D)) with P > max(|A|^h, h!, |G^n|) * 2 + 100.
     - Computes exact ordered h-fold representation counts
         r_{hA}(x) = |{(a_1, ..., a_h) in A^h : a_1 + ... + a_h = x}|
       and exact restricted (pairwise distinct) h-subset representation counts
         r_{h^A}(x) = |{{a_1, ..., a_h} subseteq A : |{a_1, ..., a_h}| = h, a_1 + ... + a_h = x}|
       via elementary symmetric polynomials e_h of the exact NTT power sums p_r(k) = hat{1_A}(r k mod m).
  3. Engine 2 — Direct Combinatorial Enumeration & Pointwise Algebraic Identities:
     - Cross-checks r_{hA}(x) and r_{h^A}(x) element-by-element via direct h-tuple / h-subset enumeration
       whenever |A|^h <= direct_tuple_cap, and unconditionally verifies pointwise diagonal-splitting
       identities (e.g. r_{2A}(x) == 2 * r_{2^A}(x) + |{a in A : 2a = x}| at h = 2).
  4. Independent structural & constructive checks:
     - Intra-block zero-sum splitting lemma (e >= 2 vs e = 0 duplicate collapse and deleted x = 0 failure);
     - Characteristic-2 restricted 2-basis obstruction (r_{2^A}(0) == 0 on F_2^r);
     - Characteristic-3 Simultaneous Hyperplane Lift in F_3^10 (|A| = 1,041 deduplicated set);
     - Exponent-reversed Asymmetric Sequential Cascade on G = F_3^1 x F_2^2 ~= Z_2 x Z_6 (q_1 = 3 < q_2 = 4)
       across both nontrivial Vandermonde stages (n = 5: |G^5| = 248,832, |A| = 864, A_2 = 3/2), plus (Z/6Z)^4.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
import json
import math
from pathlib import Path
import random
import sys
from typing import Sequence


@dataclass(frozen=True)
class BasisReport:
    name: str
    moduli: tuple[int, ...]
    group_order: int
    order_h: int
    raw_input_count: int
    set_size: int
    num_duplicates_removed: int
    min_ordered_reps: int
    max_ordered_reps: int
    uncovered_ordered: int
    min_restricted_reps: int
    max_restricted_reps: int
    uncovered_restricted: int
    ordered_basis_density: Fraction
    restricted_basis_density: Fraction
    li_yip_norm_sq_g1: Fraction
    li_yip_norm_sq_g2: Fraction


def _require_strict_int(val: object, label: str) -> int:
    """Require an exact Python int, explicitly rejecting bool, float, and str."""
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{label} must be an exact int (not bool/float/str), got {val!r}")
    return val


def _require_strict_bool(val: object, label: str) -> bool:
    """Require an exact Python bool."""
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be an exact bool, got {val!r}")
    return val


def _is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        s += 1
        d >>= 1
    # Deterministic bases valid for all 64-bit integers (and far beyond our NTT moduli)
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _find_ntt_prime_and_root(lcm_m: int, min_val: int) -> tuple[int, int]:
    """Find prime P === 1 (mod lcm_m) with P > min_val and primitive lcm_m-th root of unity mod P."""
    assert lcm_m >= 1 and min_val >= 2
    tmp = lcm_m
    prime_factors: list[int] = []
    f = 2
    while f * f <= tmp:
        if tmp % f == 0:
            prime_factors.append(f)
            while tmp % f == 0:
                tmp //= f
        f += 1
    if tmp > 1:
        prime_factors.append(tmp)

    k = (min_val // lcm_m) + 1
    while True:
        P = k * lcm_m + 1
        if _is_prime_exact(P):
            for g in range(2, P):
                w = pow(g, (P - 1) // lcm_m, P)
                if all(pow(w, lcm_m // q, P) != 1 for q in prime_factors):
                    assert pow(w, lcm_m, P) == 1
                    return P, w
        k += 1


def _separable_dft_mod_p(
    arr: list[int],
    moduli: tuple[int, ...],
    P: int,
    axis_roots: Sequence[int],
) -> list[int]:
    """Exact integer multidimensional separable DFT over (Z/PZ) along axes `moduli`."""
    M = len(arr)
    cur = list(arr)
    stride = 1
    for axis, m in enumerate(moduli):
        if m == 1:
            continue
        w = axis_roots[axis]
        w_pows = [1] * m
        for t in range(1, m):
            w_pows[t] = (w_pows[t - 1] * w) % P
        nxt = [0] * M
        block = stride * m
        if m == 2:
            for base in range(0, M, 2 * stride):
                for off in range(stride):
                    i0 = base + off
                    i1 = i0 + stride
                    u0, u1 = cur[i0], cur[i1]
                    s0 = u0 + u1
                    s1 = u0 - u1
                    nxt[i0] = s0 - P if s0 >= P else s0
                    nxt[i1] = s1 + P if s1 < 0 else s1
        elif m == 3:
            w1, w2 = w_pows[1], w_pows[2]
            for base in range(0, M, 3 * stride):
                for off in range(stride):
                    i0 = base + off
                    i1 = i0 + stride
                    i2 = i1 + stride
                    u0, u1, u2 = cur[i0], cur[i1], cur[i2]
                    nxt[i0] = (u0 + u1 + u2) % P
                    nxt[i1] = (u0 + u1 * w1 + u2 * w2) % P
                    nxt[i2] = (u0 + u1 * w2 + u2 * w1) % P
        else:
            mat_w = [[w_pows[(j * k) % m] for j in range(m)] for k in range(m)]
            for base in range(0, M, block):
                for off in range(stride):
                    idx0 = base + off
                    vec = [cur[idx0 + j * stride] for j in range(m)]
                    for k in range(m):
                        row_w = mat_w[k]
                        acc = 0
                        for j in range(m):
                            acc += vec[j] * row_w[j]
                        nxt[idx0 + k * stride] = acc % P
        cur = nxt
        stride = block
    return cur


def _compute_strides(moduli: tuple[int, ...]) -> list[int]:
    strides = [1] * len(moduli)
    for idx in range(1, len(moduli)):
        strides[idx] = strides[idx - 1] * moduli[idx - 1]
    return strides


def ntt_representation_counts(
    unique_elements: Sequence[tuple[int, ...]],
    moduli: tuple[int, ...],
    h: int,
) -> tuple[list[int], list[int]]:
    """Exact ordered r_{hA}(x) and restricted r_{h^A}(x) counts via prime-modulus NTT + Newton-Girard."""
    assert h >= 1
    M = math.prod(moduli) if moduli else 1
    lcm_m = 1
    for m in moduli:
        lcm_m = math.lcm(lcm_m, m)
    n_el = len(unique_elements)
    min_P = max(n_el**h, math.factorial(h), M, 10) * 2 + 100
    P, omega = _find_ntt_prime_and_root(lcm_m, min_P)

    roots_fwd = [pow(omega, lcm_m // m, P) for m in moduli]
    roots_inv = [pow(r, P - 2, P) for r in roots_fwd]
    inv_M = pow(M, P - 2, P)
    strides = _compute_strides(moduli)

    f = [0] * M
    for el in unique_elements:
        flat = sum(el[c] * strides[c] for c in range(len(moduli)))
        assert f[flat] == 0, "duplicate element passed to ntt_representation_counts"
        f[flat] = 1

    hat = _separable_dft_mod_p(f, moduli, P, roots_fwd)

    # 1. Ordered h-tuples in A^h
    hat_ord = [pow(v, h, P) for v in hat]
    ord_raw = _separable_dft_mod_p(hat_ord, moduli, P, roots_inv)
    r_ord = [(v * inv_M) % P for v in ord_raw]
    assert sum(r_ord) == n_el**h, f"NTT ordered sum {sum(r_ord)} != |A|^h = {n_el**h}"

    # 2. Restricted h-subsets in comb(A, h) via Newton-Girard identities over Z/PZ
    p_hats: list[list[int]] = [[] for _ in range(h + 1)]
    p_hats[1] = hat
    for r in range(2, h + 1):
        mapped = [0] * M
        for k_flat in range(M):
            rem = k_flat
            rk_flat = 0
            for c, m in enumerate(moduli):
                kc = rem % m
                rem //= m
                rk_flat += ((r * kc) % m) * strides[c]
            mapped[k_flat] = hat[rk_flat]
        p_hats[r] = mapped

    inv_j = [0] + [pow(j, P - 2, P) for j in range(1, h + 1)]
    e_poly: list[list[int]] = [[1] * M]
    for j in range(1, h + 1):
        ej = [0] * M
        ij = inv_j[j]
        for r in range(1, j + 1):
            pr = p_hats[r]
            ej_prev = e_poly[j - r]
            if (r - 1) % 2 == 0:
                for idx in range(M):
                    ej[idx] = (ej[idx] + ej_prev[idx] * pr[idx]) % P
            else:
                for idx in range(M):
                    ej[idx] = (ej[idx] - ej_prev[idx] * pr[idx]) % P
        for idx in range(M):
            ej[idx] = (ej[idx] * ij) % P
        e_poly.append(ej)

    restr_raw = _separable_dft_mod_p(e_poly[h], moduli, P, roots_inv)
    r_restr = [(v * inv_M) % P for v in restr_raw]
    assert sum(r_restr) == math.comb(n_el, h), (
        f"NTT restricted sum {sum(r_restr)} != comb(|A|, h) = {math.comb(n_el, h)}"
    )
    return r_ord, r_restr


def direct_representation_counts(
    unique_elements: Sequence[tuple[int, ...]],
    moduli: tuple[int, ...],
    h: int,
) -> tuple[list[int], list[int]]:
    """Independent Engine 2: direct combinatorial enumeration over A^h and comb(A, h)."""
    M = math.prod(moduli) if moduli else 1
    D = len(moduli)
    strides = _compute_strides(moduli)
    r_ord = [0] * M
    r_restr = [0] * M
    n_el = len(unique_elements)

    if h == 1:
        for a in unique_elements:
            flat = sum(a[c] * strides[c] for c in range(D))
            r_ord[flat] += 1
            r_restr[flat] += 1
        return r_ord, r_restr

    if h == 2:
        for i in range(n_el):
            a = unique_elements[i]
            s_aa = sum(((a[c] + a[c]) % moduli[c]) * strides[c] for c in range(D))
            r_ord[s_aa] += 1
            for j in range(i + 1, n_el):
                b = unique_elements[j]
                s_ab = sum(((a[c] + b[c]) % moduli[c]) * strides[c] for c in range(D))
                r_ord[s_ab] += 2
                r_restr[s_ab] += 1
        return r_ord, r_restr

    for tup in product(unique_elements, repeat=h):
        flat = 0
        for c in range(D):
            acc = 0
            for el in tup:
                acc += el[c]
            flat += (acc % moduli[c]) * strides[c]
        r_ord[flat] += 1

    for comb in combinations(unique_elements, h):
        flat = 0
        for c in range(D):
            acc = 0
            for el in comb:
                acc += el[c]
            flat += (acc % moduli[c]) * strides[c]
        r_restr[flat] += 1

    return r_ord, r_restr


def normalize_elements(
    raw_elements: Sequence[object],
    moduli: tuple[int, ...],
    *,
    strict_unique: bool = True,
    deduplicate: bool = False,
) -> tuple[list[tuple[int, ...]], int]:
    """Validate element coordinates (or uniform base-m packed ints) and enforce/perform set deduplication."""
    if not isinstance(raw_elements, (list, tuple)):
        raise ValueError("elements must be a list or tuple")
    D = len(moduli)
    M = math.prod(moduli) if moduli else 1
    uniform_m = moduli[0] if (D > 0 and all(m == moduli[0] for m in moduli)) else None

    parsed: list[tuple[int, ...]] = []
    for idx, item in enumerate(raw_elements):
        if isinstance(item, (list, tuple)):
            if len(item) != D:
                raise ValueError(f"element[{idx}] length {len(item)} != len(moduli) = {D}")
            coords = []
            for c_i, val in enumerate(item):
                v = _require_strict_int(val, f"element[{idx}][{c_i}]")
                if not (0 <= v < moduli[c_i]):
                    raise ValueError(f"element[{idx}][{c_i}] = {v} out of range [0, {moduli[c_i]})")
                coords.append(v)
            parsed.append(tuple(coords))
        else:
            # Allow packed integer encoding ONLY when moduli are uniform or mixed_radix_le is unambiguous
            v = _require_strict_int(item, f"element[{idx}]")
            if not (0 <= v < M):
                raise ValueError(f"packed element[{idx}] = {v} out of range [0, {M})")
            rem = v
            coords = []
            for m in moduli:
                coords.append(rem % m)
                rem //= m
            if uniform_m is None and D > 1:
                raise ValueError(
                    f"element[{idx}] is an integer on non-uniform moduli {moduli}; use coordinate lists"
                )
            parsed.append(tuple(coords))

    seen: set[tuple[int, ...]] = set()
    unique: list[tuple[int, ...]] = []
    for el in parsed:
        if el not in seen:
            seen.add(el)
            unique.append(el)

    num_dups = len(parsed) - len(unique)
    if strict_unique and not deduplicate and num_dups > 0:
        raise ValueError(
            f"subset witness contains {num_dups} duplicate element(s) (raw={len(parsed)}, distinct={len(unique)})"
        )
    return unique, num_dups


def verify_additive_basis(
    elements: Sequence[object],
    moduli: Sequence[int],
    *,
    h: int = 2,
    name: str = "witness",
    strict_unique: bool = True,
    deduplicate: bool = False,
    direct_tuple_cap: int = 1_500_000,
    ntt_group_cap: int = 2_000_000,
) -> BasisReport:
    """Verify a candidate subset A subseteq prod_c Z_{moduli[c]} across orthogonal exact engines."""
    _require_strict_int(h, "h")
    assert h >= 1, f"order h must be >= 1, got {h}"
    if not isinstance(moduli, (list, tuple)):
        raise ValueError("moduli must be a list or tuple of exact ints >= 1")
    mod_tup = tuple(_require_strict_int(m, f"moduli[{i}]") for i, m in enumerate(moduli))
    for i, m in enumerate(mod_tup):
        if m < 1:
            raise ValueError(f"moduli[{i}] must be >= 1, got {m}")

    raw_count = len(elements) if isinstance(elements, (list, tuple)) else -1
    unique, num_dups = normalize_elements(
        elements, mod_tup, strict_unique=strict_unique, deduplicate=deduplicate
    )
    M = math.prod(mod_tup) if mod_tup else 1
    n_el = len(unique)
    strides = _compute_strides(mod_tup)
    D = len(mod_tup)

    r_ord: list[int] | None = None
    r_restr: list[int] | None = None

    if M <= ntt_group_cap:
        r_ord, r_restr = ntt_representation_counts(unique, mod_tup, h)

    if n_el**h <= direct_tuple_cap:
        bf_ord, bf_restr = direct_representation_counts(unique, mod_tup, h)
        if r_ord is not None and r_restr is not None:
            assert r_ord == bf_ord, f"{name}: Engine mismatch on ordered counts r_{{hA}}"
            assert r_restr == bf_restr, f"{name}: Engine mismatch on restricted counts r_{{h^A}}"
        else:
            r_ord, r_restr = bf_ord, bf_restr

    assert r_ord is not None and r_restr is not None, (
        f"{name}: group order {M} and |A|^h = {n_el**h} exceed configured exact caps"
    )

    # Unconditional pointwise diagonal-splitting cross-check at h = 2
    if h == 2:
        diag2 = [0] * M
        for a in unique:
            flat_2a = sum(((2 * a[c]) % mod_tup[c]) * strides[c] for c in range(D))
            diag2[flat_2a] += 1
        for idx in range(M):
            assert r_ord[idx] == 2 * r_restr[idx] + diag2[idx], (
                f"{name}: h=2 diagonal identity failed at flat index {idx}"
            )

    ord_dens = Fraction(n_el**h, math.factorial(h) * M)
    restr_dens = Fraction(math.comb(n_el, h), M)
    norm_sq_g1 = Fraction(n_el * n_el, M)
    norm_sq_g2 = Fraction(n_el * n_el, 2 * M)

    return BasisReport(
        name=name,
        moduli=mod_tup,
        group_order=M,
        order_h=h,
        raw_input_count=raw_count,
        set_size=n_el,
        num_duplicates_removed=num_dups,
        min_ordered_reps=min(r_ord),
        max_ordered_reps=max(r_ord),
        uncovered_ordered=r_ord.count(0),
        min_restricted_reps=min(r_restr),
        max_restricted_reps=max(r_restr),
        uncovered_restricted=r_restr.count(0),
        ordered_basis_density=ord_dens,
        restricted_basis_density=restr_dens,
        li_yip_norm_sq_g1=norm_sq_g1,
        li_yip_norm_sq_g2=norm_sq_g2,
    )


# ============================================================================
# Independent Exact Finite-Field Arithmetic & Constructive Replays
# ============================================================================
class PrimeExtField:
    """Exact arithmetic in F_{p^k} = F_p[X] / (coeffs_low_to_high), monic degree k."""

    def __init__(self, p: int, mod_coeffs: Sequence[int]) -> None:
        assert _is_prime_exact(p)
        k = len(mod_coeffs) - 1
        assert k >= 1 and mod_coeffs[-1] == 1
        self.p = p
        self.k = k
        self.size = p**k
        self.mod = [c % p for c in mod_coeffs]
        # Little-endian base-p ordering so 0 -> (0,...,0), 1 -> (1,0,...,0), and F_p = {0,...,p-1}
        self.elems = [tuple((idx // (p**t)) % p for t in range(k)) for idx in range(self.size)]
        assert self.elems[0] == (0,) * k and self.elems[1] == (1,) + (0,) * (k - 1)
        self.idx_of = {el: idx for idx, el in enumerate(self.elems)}
        self.add_tab = [[0] * self.size for _ in range(self.size)]
        self.sub_tab = [[0] * self.size for _ in range(self.size)]
        self.mul_tab = [[0] * self.size for _ in range(self.size)]
        self.inv_tab = [0] * self.size
        for i, a in enumerate(self.elems):
            for j, b in enumerate(self.elems):
                self.add_tab[i][j] = self.idx_of[tuple((a[t] + b[t]) % p for t in range(k))]
                self.sub_tab[i][j] = self.idx_of[tuple((a[t] - b[t]) % p for t in range(k))]
                self.mul_tab[i][j] = self.idx_of[self._poly_mul_mod(a, b)]
        for i in range(1, self.size):
            inv_i = next((j for j in range(1, self.size) if self.mul_tab[i][j] == 1), 0)
            assert inv_i != 0, f"Polynomial {self.mod} is reducible over F_{p} (no inverse for {i})"
            self.inv_tab[i] = inv_i

    def _poly_mul_mod(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p, k = self.p, self.k
        prod_p = [0] * (2 * k - 1)
        for i in range(k):
            if a[i]:
                for j in range(k):
                    prod_p[i + j] = (prod_p[i + j] + a[i] * b[j]) % p
        for deg in range(2 * k - 2, k - 1, -1):
            lead = prod_p[deg]
            if lead:
                shift = deg - k
                for t in range(k + 1):
                    prod_p[shift + t] = (prod_p[shift + t] - lead * self.mod[t]) % p
        return tuple(prod_p[:k])


def _field_rank(rows: Sequence[Sequence[int]], F: PrimeExtField) -> int:
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = F.inv_tab[mat[rk][c]]
        mat[rk] = [F.mul_tab[v][inv_p] for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [F.sub_tab[mat[r][j]][F.mul_tab[fac][mat[rk][j]]] for j in range(ncols)]
        rk += 1
    return rk


def _field_nullspace(eqs: Sequence[Sequence[int]], dim_d: int, F: PrimeExtField) -> list[list[int]]:
    mat = [list(r) for r in eqs]
    pivs: list[int] = []
    rk = 0
    for c in range(dim_d):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = F.inv_tab[mat[rk][c]]
        mat[rk] = [F.mul_tab[v][inv_p] for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [F.sub_tab[mat[r][j]][F.mul_tab[fac][mat[rk][j]]] for j in range(dim_d)]
        pivs.append(c)
        rk += 1
    basis: list[list[int]] = []
    for fc in range(dim_d):
        if fc in pivs:
            continue
        vec = [0] * dim_d
        vec[fc] = 1
        for r_i, pc in enumerate(pivs):
            vec[pc] = 0 if mat[r_i][fc] == 0 else F.sub_tab[0][mat[r_i][fc]]
        basis.append(vec)
    return basis


def vandermonde_lift_list(
    seed_list: Sequence[tuple[int, ...]],
    F: PrimeExtField,
    h: int,
    *,
    betas: Sequence[int] | None = None,
    include_zero_scalar: bool = True,
) -> list[tuple[int, ...]]:
    """Append F^h Vandermonde tail x * (1, beta_j, ..., beta_j^{h-1}) (unpacked to F_p^{k*h} coords)."""
    L = len(seed_list)
    if betas is None:
        assert F.size >= L, f"|F|={F.size} < L={L}"
        betas = list(range(L))
    else:
        assert len(betas) == L
    scalars = range(F.size) if include_zero_scalar else range(1, F.size)
    out: list[tuple[int, ...]] = []
    for j, prefix in enumerate(seed_list):
        b = betas[j]
        b_pows = [1]
        for _ in range(1, h):
            b_pows.append(F.mul_tab[b_pows[-1]][b])
        for x in scalars:
            tail: list[int] = []
            for bp in b_pows:
                xb = F.mul_tab[x][bp]
                tail.extend(F.elems[xb])
            out.append(tuple(prefix) + tuple(tail))
    return out


def build_char3_hyperplane_lift_set() -> tuple[list[tuple[int, ...]], tuple[int, ...]]:
    """Independent uncompressed (D = 7 = 2M + 1) char-3 Simultaneous Hyperplane Lift in F_3^{22}?
    No: use M = 1 (d = 0, D = 3, h = 2, Q = 3, E = F_27, L = 8 -> F_3^9 = 19,683 elements, |A| <= 648)
    AND M = 3 compressed D = 3 in F_3^{10} (59,049 elements, |A| = 1,041 deduplicated set)!
    """
    # Build M = 3 (G = F_3^1), Q = 3 (K = F_3 subset E = F_27 = F_3[X]/(X^3 + 2X + 1)), D = 3, L = 13:
    E = PrimeExtField(3, [1, 2, 0, 1])  # 1 + 2X + X^3
    g = [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]
    L = len(g)
    supports = {
        (0, 0): (0, 1), (0, 1): (4, 8), (0, 2): (5, 9), (0, None): (6, 10),
        (1, 0): (2, 4), (1, 1): (3, 7), (1, 2): (8, 12), (1, None): (10, 11),
        (2, 0): (0, 11), (2, 1): (1, 12), (2, 2): (5, 6), (2, None): (2, 9),
    }
    D = 3
    rng = random.Random(20261229)
    # In E.elems, (c0, 0, 0) has index c0 in {0,1,2} = K! And (0,1,0) is idx 3, (0,0,1) is idx 9.
    assert E.elems[0] == (0, 0, 0) and E.elems[1] == (1, 0, 0) and E.elems[2] == (2, 0, 0)
    idx_w1 = E.idx_of[(0, 1, 0)]
    idx_w2 = E.idx_of[(0, 0, 1)]
    b_basis = (idx_w1, idx_w2)

    for _trial in range(1, 100):
        s_rows = [[rng.randrange(27) for _ in range(D)] for _ in range(3)]
        t_rows = [[rng.randrange(27) for _ in range(D)] for _ in range(3)]

        def ell_row(y: int, lam: int | None) -> list[int]:
            if lam is None:
                return list(t_rows[y])
            return [E.sub_tab[s_rows[y][c]][E.mul_tab[lam][t_rows[y][c]]] for c in range(D)]

        v_bases: list[list[list[int]]] = []
        c_vecs: list[list[int]] = []
        ok = True
        for i in range(L):
            inc = [(y, lam, sp.index(i)) for (y, lam), sp in supports.items() if i in sp]
            eqs = [ell_row(y, lam) for (y, lam, _) in inc]
            if _field_rank(eqs, E) != len(eqs):
                ok = False
                break
            v_bases.append(_field_nullspace(eqs, D, E))
            # Right-inverse Gauss-Jordan elimination for C_i(1) in E^D
            aug = [list(eqs[r]) + [b_basis[inc[r][2]]] for r in range(len(eqs))]
            for unit_c in range(D):
                if len(aug) == D:
                    break
                e_r = [1 if j == unit_c else 0 for j in range(D)]
                if _field_rank([r[:D] for r in aug] + [e_r], E) > len(aug):
                    aug.append(e_r + [0])
            # Gauss-Jordan on D x (D+1)
            for col in range(D):
                piv = next(r for r in range(col, D) if aug[r][col] != 0)
                aug[col], aug[piv] = aug[piv], aug[col]
                inv_p = E.inv_tab[aug[col][col]]
                aug[col] = [E.mul_tab[v][inv_p] for v in aug[col]]
                for r in range(D):
                    if r != col and aug[r][col] != 0:
                        fac = aug[r][col]
                        aug[r] = [E.sub_tab[aug[r][j]][E.mul_tab[fac][aug[col][j]]] for j in range(D + 1)]
            c_vecs.append([aug[r][D] for r in range(D)])
        if not ok:
            continue
        if any(_field_rank(v_bases[sp[0]] + v_bases[sp[1]], E) != 2 for sp in supports.values()):
            continue
        a_vecs = None
        for _ in range(50):
            cand = []
            for i in range(L):
                v = [0] * D
                for bv in v_bases[i]:
                    cf = rng.randrange(27)
                    v = [E.add_tab[v[c]][E.mul_tab[cf][bv[c]]] for c in range(D)]
                cand.append(v)
            if all(_field_rank([cand[sp[0]], cand[sp[1]]], E) == 2 for sp in supports.values()):
                a_vecs = cand
                break
        if a_vecs is not None:
            dedup_set: set[tuple[int, ...]] = set()
            for i in range(L):
                for x in range(27):
                    for w in range(3):
                        coords = [g[i]]
                        for c in range(D):
                            z_c = E.add_tab[E.mul_tab[x][a_vecs[i][c]]][E.mul_tab[w][c_vecs[i][c]]]
                            coords.extend(E.elems[z_c])
                        dedup_set.add(tuple(coords))
            return sorted(dedup_set), (3,) * 10
    raise AssertionError("Failed to build char-3 hyperplane lift set")


def run_base_cases(*, quiet: bool = False) -> None:
    """Known exact small-parameter base cases across F_3^2, F_2^3, and Z_6."""
    # 1. Small exact values on Z_3^2 (9 elements): nu_1(Z_3^2) = 4 ({0,1}^2), nu_2(Z_3^2) = 5
    a_nu1 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    rep_nu1 = verify_additive_basis(a_nu1, (3, 3), h=2, name="Z3^2_nu1_4")
    assert rep_nu1.min_ordered_reps == 1 and rep_nu1.uncovered_ordered == 0

    a_nu2 = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
    rep_nu2 = verify_additive_basis(a_nu2, (3, 3), h=2, name="Z3^2_nu2_5")
    assert rep_nu2.min_ordered_reps == 2 and rep_nu2.uncovered_ordered == 0

    # 2. (p, h) = (2, 2) obstruction on full group A = F_2^3 (|A| = 8):
    #    r_{2A}(x) == 8 >= 2 everywhere, while restricted r_{2^A}(0) == 0 and r_{2^A}(x) == 4 for x != 0.
    f2_3 = list(product(range(2), repeat=3))
    rep_f2_h2 = verify_additive_basis(f2_3, (2, 2, 2), h=2, name="F2^3_h2_obstruction")
    assert rep_f2_h2.min_ordered_reps == 8 and rep_f2_h2.min_restricted_reps == 0
    assert rep_f2_h2.uncovered_restricted == 1

    # 3. Exact zero-collision 2-seed in Z_6: {0, 1, 2, 4} (size 4, comb(4,2) = 6 = |Z_6|, A_2 = 4/3)
    rep_z6 = verify_additive_basis([(0,), (1,), (2,), (4,)], (6,), h=2, name="Z6_exact_4")
    assert rep_z6.min_restricted_reps == 1 and rep_z6.max_restricted_reps == 1
    assert rep_z6.min_ordered_reps == 2 and rep_z6.ordered_basis_density == Fraction(4, 3)

    if not quiet:
        print(
            "BASE_OK: Z_3^2 (nu_1=4, nu_2=5), F_2^3 (h=2 restricted zero-obstruction r_{2^A}(0)=0, r_{2A}=8), "
            "and Z_6 ({0,1,2,4} exact restricted 2-basis, density=4/3) verified."
        )


def run_independent_suite() -> None:
    """Full independent verification of all algebraic mechanisms on deduplicated sets."""
    # 1. Intra-block zero-sum splitting lemma on u = [(0,), (0,), (1,), (1,)] in F_3^1 (h = 2):
    u_dup = [(0,), (0,), (1,), (1,)]
    # (a) e = 0 (no Vandermonde lift): deduplicated set {(0,), (1,)} fails g = 2 AND restricted 2-basis
    rep_e0 = verify_additive_basis(u_dup, (3,), h=2, name="split_e0", strict_unique=False, deduplicate=True)
    assert rep_e0.set_size == 2 and rep_e0.min_ordered_reps == 1 and rep_e0.min_restricted_reps == 0
    # (b) e = 2 (F_9 = F_3[X]/(X^2 + 1)): deduplicates 36 -> 34 in F_3^5 and achieves min r_{2A}=2, min r_{2^A}=1!
    F9 = PrimeExtField(3, [1, 0, 1])
    lifted_e2 = vandermonde_lift_list(u_dup, F9, h=2)
    rep_e2 = verify_additive_basis(
        lifted_e2, (3,) * 5, h=2, name="split_F9_e2", strict_unique=False, deduplicate=True
    )
    assert rep_e2.raw_input_count == 36 and rep_e2.set_size == 34
    assert rep_e2.min_ordered_reps == 2 and rep_e2.min_restricted_reps == 1
    # (c) Characteristic 2, h = 3: u = [(0,), (0,), (0,), (1,)] lifted at e = 2 (F_4 = F_2[X]/(X^2 + X + 1)):
    #     deduplicates 16 -> 14 in F_2^7 and covers all 128/128 elements by restricted 3-sums!
    F4 = PrimeExtField(2, [1, 1, 1])
    lifted_f2_h3 = vandermonde_lift_list([(0,), (0,), (0,), (1,)], F4, h=3)
    rep_f2_h3 = verify_additive_basis(
        lifted_f2_h3, (2,) * 7, h=3, name="split_F4_h3_e2", strict_unique=False, deduplicate=True
    )
    assert rep_f2_h3.set_size == 14 and rep_f2_h3.min_restricted_reps >= 1

    # 2. Characteristic-3 Simultaneous Hyperplane Lift in F_3^10 (|A| = 1,041 deduplicated set, 59,049 elements)
    set_f3_10, mod_f3_10 = build_char3_hyperplane_lift_set()
    rep_f3_10 = verify_additive_basis(set_f3_10, mod_f3_10, h=2, name="F3_10_hyperplane_lift")
    assert rep_f3_10.set_size == 1041
    assert rep_f3_10.min_ordered_reps >= 2 and rep_f3_10.min_restricted_reps >= 1

    # 3. Composite (Z/6Z)^4 ~= F_2^4 x F_3^4 (q_1 = 2 < q_2 = 3):
    #    8-element exact 2-seed in F_2^4 lifted over F_9 -> 72 list -> 71 deduplicated set covering 1,296/1,296!
    seed_f2_4 = [
        (0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
        (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1),
    ]
    z6_4_list = vandermonde_lift_list(seed_f2_4, F9, h=2)
    rep_z6_4 = verify_additive_basis(
        z6_4_list, (2,) * 4 + (3,) * 4, h=2, name="Z6^4_cascade", strict_unique=False, deduplicate=True
    )
    assert rep_z6_4.set_size == 71 and rep_z6_4.group_order == 1296
    assert rep_z6_4.min_ordered_reps >= 2 and rep_z6_4.min_restricted_reps >= 1

    # 4. Exponent-reversed two-prime cascade G = F_3^1 x F_2^2 ~= Z_2 x Z_6 (q_1 = 3^1 = 3 < q_2 = 2^2 = 4!)
    #    at n = 5 (G^5 = F_3^5 x F_2^10, |G^5| = 12^5 = 248,832, asymmetric parities r_1*n = 5 odd, r_2*n = 10 even):
    #    Base [(0,), (1,), (2,)] in F_3^1 (N_1=3, A_2=3/2) -> F_9 lift (N_2=27 in F_3^5) -> F_32 lift (N_3=864 in F_3^5 x F_2^10)!
    F32 = PrimeExtField(2, [1, 0, 1, 0, 0, 1])  # 1 + X^2 + X^5 irreducible over F_2
    stage_f3_5 = vandermonde_lift_list([(0,), (1,), (2,)], F9, h=2)
    assert len(stage_f3_5) == 27
    stage_z2z6_5 = vandermonde_lift_list(stage_f3_5, F32, h=2)
    rep_rev = verify_additive_basis(
        stage_z2z6_5,
        (3,) * 5 + (2,) * 10,
        h=2,
        name="Z2xZ6_pow5_reversed_cascade",
        strict_unique=True,
    )
    assert rep_rev.set_size == 864 and rep_rev.group_order == 248_832
    assert rep_rev.min_ordered_reps >= 2 and rep_rev.min_restricted_reps >= 1
    assert rep_rev.ordered_basis_density == Fraction(3, 2)

    # 5. Dyadic g = 2^t (t = 2 => g = 4) direct-product step & naive CRT 2! penalty check:
    #    Direct product of Z_6 exact 2-basis {0,1,2,4} with itself in Z_6^2 (|A| = 16, |G| = 36) achieves min r_{2A} = 4!
    z6_base = [(0,), (1,), (2,), (4,)]
    z6_sq = [a + b for a in z6_base for b in z6_base]
    rep_g4 = verify_additive_basis(z6_sq, (6, 6), h=2, name="Z6^2_dyadic_g4")
    assert rep_g4.min_ordered_reps == 4

    print(
        f"ABELIAN_BASES_VERIFIED: "
        f"split_F9=[|A|={rep_e2.set_size}/243 min_ord={rep_e2.min_ordered_reps} min_restr={rep_e2.min_restricted_reps}] "
        f"split_F4_h3=[|A|={rep_f2_h3.set_size}/128 min_restr={rep_f2_h3.min_restricted_reps}] "
        f"F3_10_lift=[|A|={rep_f3_10.set_size}/59049 min_ord={rep_f3_10.min_ordered_reps} min_restr={rep_f3_10.min_restricted_reps}] "
        f"Z6^4=[|A|={rep_z6_4.set_size}/1296 min_ord={rep_z6_4.min_ordered_reps} min_restr={rep_z6_4.min_restricted_reps}] "
        f"Z2xZ6^5_q3_lt_q4=[|A|={rep_rev.set_size}/248832 min_ord={rep_rev.min_ordered_reps} min_restr={rep_rev.min_restricted_reps} density={rep_rev.ordered_basis_density}] "
        f"dyadic_g4=[min_ord={rep_g4.min_ordered_reps}]"
    )


def run_mutation_control() -> None:
    """Negative control (--mutate): drop 1 element from Z_6 exact 2-basis {0,1,2,4} and assert g=2 coverage."""
    corrupted = [(0,), (1,), (2,)]  # missing (4,) -> sums only {0,1,2,3,4}, misses 5 and drops min_ord to 0!
    rep = verify_additive_basis(corrupted, (6,), h=2, name="mutated_Z6")
    assert rep.min_ordered_reps >= 2, (
        f"MUTATION_CAUGHT: corrupted Z_6 basis had min_ordered_reps={rep.min_ordered_reps} < 2 "
        f"(uncovered={rep.uncovered_ordered})"
    )


def _extract_moduli(item: dict, idx: int) -> tuple[int, ...]:
    if "moduli" in item:
        raw_mod = item["moduli"]
        if not isinstance(raw_mod, list) or not raw_mod:
            raise ValueError(f"entry {idx} 'moduli' must be a non-empty list")
        mod = tuple(_require_strict_int(m, f"entry {idx} moduli[{j}]") for j, m in enumerate(raw_mod))
        if "n" in item and "base_moduli" in item:
            n_val = _require_strict_int(item["n"], f"entry {idx} n")
            bm = [_require_strict_int(m, f"entry {idx} base_moduli") for m in item["base_moduli"]]
            assert math.prod(mod) == (math.prod(bm) ** n_val), f"entry {idx}: moduli product mismatch"
        return mod
    for key in ("base_moduli", "group_moduli", "G_moduli"):
        if key in item:
            bm_raw = item[key]
            if not isinstance(bm_raw, list) or not bm_raw:
                raise ValueError(f"entry {idx} '{key}' must be a non-empty list")
            bm = tuple(_require_strict_int(m, f"entry {idx} {key}[{j}]") for j, m in enumerate(bm_raw))
            n_val = _require_strict_int(item.get("n", item.get("power", 1)), f"entry {idx} n")
            assert n_val >= 1
            return bm * n_val
    if "modulus" in item or "m" in item:
        m_val = _require_strict_int(item.get("modulus", item.get("m")), f"entry {idx} modulus")
        n_val = _require_strict_int(item.get("n", item.get("dim", 1)), f"entry {idx} n")
        assert n_val >= 1
        return (m_val,) * n_val
    raise ValueError(f"entry {idx} missing 'moduli' (or 'base_moduli'/'modulus' + 'n')")


def verify_json_file(path: Path) -> list[BasisReport]:
    """Strictly validate and verify every additive-basis witness in a JSON file."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and "witnesses" in data:
        items = data["witnesses"]
        for _i, _it in enumerate(items if isinstance(items, list) else []):
            if not isinstance(_it, dict) or "deduplicate" in _it or any(
                    _k not in _it for _k in ("expected_size", "expected_min_ordered_r_AA",
                                             "expected_min_restricted_pairs", "expected_normalized_density")):
                raise ValueError(f"archived witness {_i}: needs every expected_* key and no deduplicate flag")
    elif isinstance(data, list):
        items = data
    else:
        items = [data]

    if not isinstance(items, list) or not items:
        raise ValueError("JSON witness collection must be a non-empty list or object")

    reports: list[BasisReport] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"entry {idx} must be a JSON object")
        if "name" in item and not isinstance(item["name"], str):
            raise ValueError(f"entry {idx} 'name' must be a str")
        name = str(item.get("name", f"witness_{idx}"))
        moduli = _extract_moduli(item, idx)
        h = _require_strict_int(item.get("h", item.get("order", 2)), f"entry {idx} h")
        if h < 2:
            raise ValueError(f"entry {idx} ({name}) order h must be >= 2, got {h}")

        el_keys = [k for k in ("elements", "set", "A", "basis", "vectors") if k in item]
        if not el_keys:
            raise ValueError(f"entry {idx} ({name}) missing 'elements'/'set'/'A'/'basis'")
        if len(el_keys) > 1:
            raise ValueError(f"entry {idx} ({name}) has multiple element keys {el_keys}")
        el_key = el_keys[0]
        raw_els = item[el_key]
        if not isinstance(raw_els, list) or not raw_els:
            raise ValueError(f"entry {idx} ({name}) '{el_key}' must be a non-empty list")

        dedup_flag = False
        if "deduplicate" in item:
            dedup_flag = _require_strict_bool(item["deduplicate"], f"entry {idx} deduplicate")

        rep = verify_additive_basis(
            raw_els,
            moduli,
            h=h,
            name=name,
            strict_unique=not dedup_flag,
            deduplicate=dedup_flag,
        )
        assert rep.group_order >= 2, f"entry {idx} ({name}): group_order must be >= 2, got {rep.group_order}"

        for sz_key in ("size", "set_size", "cardinality", "N", "expected_size"):
            if sz_key in item:
                expected_sz = _require_strict_int(item[sz_key], f"entry {idx} {sz_key}")
                assert expected_sz == rep.set_size, (
                    f"entry {idx} ({name}): metadata {sz_key}={expected_sz} != actual distinct set size {rep.set_size}"
                )
        if "group_order" in item:
            expected_go = _require_strict_int(item["group_order"], f"entry {idx} group_order")
            assert expected_go == rep.group_order, (
                f"entry {idx} ({name}): group_order={expected_go} != {rep.group_order}"
            )

        if "expected_min_ordered_r_AA" in item:
            exp_ord = _require_strict_int(
                item["expected_min_ordered_r_AA"], f"entry {idx} expected_min_ordered_r_AA"
            )
            if exp_ord < 1:
                raise ValueError(
                    f"entry {idx} ({name}): expected_min_ordered_r_AA must be >= 1, got {exp_ord}"
                )
            assert rep.min_ordered_reps == exp_ord, (
                f"entry {idx} ({name}): min_ordered_reps={rep.min_ordered_reps} != expected {exp_ord}"
            )

        for g_key in ("g", "min_ordered_reps"):
            if g_key in item:
                min_g = _require_strict_int(item[g_key], f"entry {idx} {g_key}")
                if min_g < 1:
                    raise ValueError(
                        f"entry {idx} ({name}): {g_key} must be >= 1 for an additive basis, got {min_g}"
                    )
                assert rep.min_ordered_reps >= min_g, (
                    f"entry {idx} ({name}): min r_{{{h}A}}(x) = {rep.min_ordered_reps} < required {g_key} = {min_g}"
                )

        assert rep.min_ordered_reps >= 1, (
            f"entry {idx} ({name}): witness is not an order-{h} additive basis "
            f"(min_ordered_reps={rep.min_ordered_reps}, uncovered={rep.uncovered_ordered})"
        )

        if "expected_min_restricted_pairs" in item:
            exp_restr = _require_strict_int(
                item["expected_min_restricted_pairs"], f"entry {idx} expected_min_restricted_pairs"
            )
            if exp_restr < 0:
                raise ValueError(
                    f"entry {idx} ({name}): expected_min_restricted_pairs must be >= 0, got {exp_restr}"
                )
            assert rep.min_restricted_reps == exp_restr, (
                f"entry {idx} ({name}): min_restricted_reps={rep.min_restricted_reps} != expected {exp_restr}"
            )

        req_restr = False
        if "require_restricted" in item:
            req_restr = _require_strict_bool(item["require_restricted"], f"entry {idx} require_restricted")
        if "restricted" in item:
            restr_val = _require_strict_bool(item["restricted"], f"entry {idx} restricted")
            if "require_restricted" in item and restr_val != req_restr:
                raise ValueError(
                    f"entry {idx} ({name}): conflicting 'require_restricted'={req_restr} and 'restricted'={restr_val}"
                )
            req_restr = restr_val
        if req_restr:
            assert rep.min_restricted_reps >= 1, (
                f"entry {idx} ({name}): restricted {h}-basis failed (uncovered_restricted={rep.uncovered_restricted})"
            )

        if "expected_normalized_density" in item:
            raw_d = item["expected_normalized_density"]
            if isinstance(raw_d, (bool, float)) or not isinstance(raw_d, (int, str)):
                raise ValueError(
                    f"entry {idx} expected_normalized_density must be exact int or str, got {raw_d!r}"
                )
            exp_dens = Fraction(raw_d)
            if exp_dens <= 0:
                raise ValueError(f"entry {idx} ({name}): expected_normalized_density must be > 0, got {exp_dens}")
            assert rep.ordered_basis_density == exp_dens, (
                f"entry {idx} ({name}): ordered basis density {rep.ordered_basis_density} != expected {exp_dens}"
            )

        if "expected_density_le" in item:
            raw_b = item["expected_density_le"]
            if isinstance(raw_b, (bool, float)) or not isinstance(raw_b, (int, str)):
                raise ValueError(f"entry {idx} expected_density_le must be exact int or str, got {raw_b!r}")
            bound = Fraction(raw_b)
            if bound <= 0:
                raise ValueError(f"entry {idx} ({name}): expected_density_le must be > 0, got {bound}")
            assert rep.ordered_basis_density <= bound, (
                f"entry {idx} ({name}): ordered basis density {rep.ordered_basis_density} > {bound}"
            )

        reports.append(rep)
        print(
            f"VERIFIED[{idx}] {name}: |G|={rep.group_order} h={rep.order_h} |A|={rep.set_size} "
            f"min_ord={rep.min_ordered_reps} min_restr={rep.min_restricted_reps} "
            f"density={rep.ordered_basis_density.numerator}/{rep.ordered_basis_density.denominator} "
            f"(~{float(rep.ordered_basis_density):.6f})"
        )
    return reports


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", action="store_true", help="Run known exact small-parameter base cases")
    ap.add_argument("--mutate", action="store_true", help="Run negative mutation control (must fail)")
    ap.add_argument("--json", type=Path, help="Verify additive-basis JSON witness file")
    args = ap.parse_args(argv)

    if args.mutate:
        run_mutation_control()
        return 0
    if args.base:
        run_base_cases()
        return 0
    if args.json is not None:
        verify_json_file(args.json)
        run_base_cases()
        return 0

    run_base_cases()
    run_independent_suite()
    return 0


if __name__ == "__main__":
    sys.exit(main())
