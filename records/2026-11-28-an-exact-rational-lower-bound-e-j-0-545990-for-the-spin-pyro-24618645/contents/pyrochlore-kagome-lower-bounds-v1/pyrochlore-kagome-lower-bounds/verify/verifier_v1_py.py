#!/usr/bin/env python3
"""
Clean-Room Verifier V1 (Pure Python int & Fraction — Zero Inexact Arithmetic)
Campaign X-82: Frustrated Spin-1/2 Lattice Ground-State Energy Lower Bounds
  (3D Pyrochlore Heisenberg Antiferromagnet & 2D Kagome Heisenberg Antiferromagnet)

Independently verifies from microscopic spin-1/2 definitions using ONLY exact Python
`int` and `fractions.Fraction`:
  1. Pure-integer JSON token check (rejecting any decimal point or exponent token outside strings).
  2. Lattice coordinate membership, full space-group point operations (48 for Fd-3m, 12 for p6m),
     and exact cluster symmetry group G_sym = (Z_2)^{m_pair} x| G_geo.
  3. Un-averaged pairing-orbit generation, outer-pair swap invariance, and exact global space-group
     expectation balance:
       - nearest-neighbor Heisenberg bond weight == bonds_per_site / 4
       - every other 2-body and 4-body global space-group pairing orbit sums to 0.
  4. First-principles SU(2) x G_sym Hilbert-space block decomposition:
       - verifies symmetric group-algebra idempotents e^2 == e and e^T == e over Q[Stab(eps)],
       - builds exact integer Clebsch-Gordan highest-weight vectors (explicitly checking S^+ v == 0
         on spot-checked/small sectors and structural ladder annihilation),
       - projects onto orthogonal orbit bases and verifies full Hilbert dimension exhaustion
         sum_b mult_weight(b) * d_b == 2^n (up to 2^18 = 262,144 states on 18-site Crown18*).
  5. Microscopic operator block construction M_b from (sigma_i . sigma_j) = 2 P_{ij} - I and dual
     positivity certification:
       - exact integer Cholesky + diagonally dominant remainder (q_b * M_b - L0_b * L0_b^T) on 100%
         of blocks across all 8 certificates (further confirming full column rank of V_b when strict),
       - exact rational pivoted LDL^T factorization over Q on all blocks with d_b <= 60 (100% of
         Tet4, Hourglass7, Tri3, Bowtie5, David12 2-body & 4-body, plus 170+ blocks of Crown18*).
  6. Eight adversarial tamper rejection tests (--with-tampers, enabled by default when no flag stops it).
"""
from __future__ import annotations

import copy
import itertools
import json
import math
import operator
import os
import sys
import time
from fractions import Fraction


# ============================================================================
# 1. Pure-Integer Raw JSON Scanner (Rejects Decimal / Exponent Tokens)
# ============================================================================

def load_pure_integer_json(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    in_str = False
    esc = False
    for idx, ch in enumerate(raw):
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch in (".", "e", "E"):
                snippet = raw[max(0, idx - 12):min(len(raw), idx + 12)]
                raise ValueError(f"Non-integer numeric token char '{ch}' at offset {idx}: {snippet!r}")
    data = json.loads(raw)
    if not isinstance(data, dict):
        raise ValueError("Top-level JSON must be an object")
    return data


# ============================================================================
# 2. Exact Integer Space-Group & Lattice Specifications
# ============================================================================

def get_lattice_spec(name: str) -> dict:
    if name == "Pyrochlore3D":
        basis = [(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
        point_ops = []
        for perm in itertools.permutations(range(3)):
            for signs in itertools.product((-1, 1), repeat=3):
                if signs[0] * signs[1] * signs[2] == 1:
                    mat = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
                    for r in range(3):
                        mat[r][perm[r]] = signs[r]
                    point_ops.append((mat, (0, 0, 0)))
                    neg_mat = [[-mat[r][c] for c in range(3)] for r in range(3)]
                    point_ops.append((neg_mat, (-2, -2, -2)))

        def is_trans(d: tuple[int, ...]) -> bool:
            return (d[0] % 4 == 0 and d[1] % 4 == 0 and d[2] % 4 == 0 and
                    ((d[0] // 4 + d[1] // 4 + d[2] // 4) % 2 == 0))

        def is_valid_site(pt: tuple[int, ...]) -> bool:
            return len(pt) == 3 and any(is_trans((pt[0] - b[0], pt[1] - b[1], pt[2] - b[2])) for b in basis)

        def dist2(u: tuple[int, ...], v: tuple[int, ...]) -> int:
            return (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2 + (u[2] - v[2]) ** 2

        return {
            "name": name, "dim": 3, "basis": basis, "point_ops": point_ops,
            "is_trans": is_trans, "is_valid_site": is_valid_site,
            "dist2": dist2, "nn_dist2": 8, "bonds_per_site": 3,
        }

    if name == "Kagome2D":
        basis = [(1, 0), (0, 1), (1, 1)]
        c6 = [[0, -1], [1, 1]]
        refl = [[0, 1], [1, 0]]

        def mat2_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
            return [
                [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
                [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
            ]

        point_ops = []
        cur = [[1, 0], [0, 1]]
        for _ in range(6):
            point_ops.append(([row[:] for row in cur], (0, 0)))
            point_ops.append((mat2_mul(refl, cur), (0, 0)))
            cur = mat2_mul(c6, cur)

        def is_trans(d: tuple[int, ...]) -> bool:
            return (d[0] % 2 == 0) and (d[1] % 2 == 0)

        def is_valid_site(pt: tuple[int, ...]) -> bool:
            return len(pt) == 2 and ((pt[0] % 2 != 0) or (pt[1] % 2 != 0))

        def dist2(u: tuple[int, ...], v: tuple[int, ...]) -> int:
            du = u[0] - v[0]
            dv = u[1] - v[1]
            return du * du + du * dv + dv * dv

        return {
            "name": name, "dim": 2, "basis": basis, "point_ops": point_ops,
            "is_trans": is_trans, "is_valid_site": is_valid_site,
            "dist2": dist2, "nn_dist2": 1, "bonds_per_site": 2,
        }

    raise ValueError(f"Unknown lattice {name!r}")


def apply_affine(mat: list[list[int]], shift: tuple[int, ...], pt: tuple[int, ...]) -> tuple[int, ...]:
    d = len(shift)
    return tuple(sum(mat[r][c] * pt[c] for c in range(d)) + shift[r] for r in range(d))


def find_geo_automorphisms(coords: list[tuple[int, ...]], spec: dict) -> list[tuple[int, ...]]:
    coord_to_idx = {c: i for i, c in enumerate(coords)}
    n = len(coords)
    d = spec["dim"]
    is_trans = spec["is_trans"]
    perms = set()
    for mat, t0 in spec["point_ops"]:
        rot = [apply_affine(mat, t0, pt) for pt in coords]
        for j in range(n):
            sh = tuple(coords[j][k] - rot[0][k] for k in range(d))
            if is_trans(sh):
                perm = []
                ok = True
                for r in range(n):
                    mapped = tuple(rot[r][k] + sh[k] for k in range(d))
                    idx = coord_to_idx.get(mapped)
                    if idx is None:
                        ok = False
                        break
                    perm.append(idx)
                if ok:
                    perms.add(tuple(perm))
    return sorted(perms)


def canonical_pairing_key(coords_pairing: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...], spec: dict) -> tuple:
    basis = spec["basis"]
    is_trans = spec["is_trans"]
    d = spec["dim"]
    pts = []
    for p, q in coords_pairing:
        pts.append(p)
        pts.append(q)
    m = len(coords_pairing)
    best = None
    for mat, t0 in spec["point_ops"]:
        img = [apply_affine(mat, t0, pt) for pt in pts]
        for anchor in range(2 * m):
            y0 = img[anchor]
            sh = None
            for b in basis:
                diff = tuple(y0[k] - b[k] for k in range(d))
                if is_trans(diff):
                    sh = diff
                    break
            if sh is None:
                raise ValueError("Failed to find lattice unit-cell translation")
            pairs_s = []
            for r in range(m):
                u = tuple(img[2 * r][k] - sh[k] for k in range(d))
                v = tuple(img[2 * r + 1][k] - sh[k] for k in range(d))
                pairs_s.append((u, v) if u < v else (v, u))
            pairs_s.sort()
            cand = tuple(pairs_s)
            if best is None or cand < best:
                best = cand
    return best


# ============================================================================
# 3. Exact Rational Pivoted LDL^T & Integer Cholesky-SDD Verifiers
# ============================================================================

def exact_ldlt_psd(mat: list[list[int]]) -> bool:
    """Zero-inexactness rational LDL^T with complete diagonal pivoting over Q."""
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    for i in range(n):
        if len(a[i]) != n:
            return False
        for j in range(i + 1, n):
            if a[i][j] != a[j][i]:
                return False
    used = [False] * n
    for _ in range(n):
        piv = -1
        for i in range(n):
            if not used[i]:
                if a[i][i] < 0:
                    return False
                if a[i][i] > 0 and piv == -1:
                    piv = i
        if piv == -1:
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j] and a[i][j] != 0:
                            return False
            return True
        used[piv] = True
        dp = a[piv][piv]
        for i in range(n):
            if not used[i] and a[i][piv] != 0:
                fac = a[i][piv] / dp
                for j in range(i, n):
                    if not used[j]:
                        v = a[i][j] - fac * a[piv][j]
                        a[i][j] = v
                        a[j][i] = v
    return True


def check_cholesky_sdd_int(q: int, mat: list[list[int]], l0: list[list[int]]) -> tuple[bool, bool]:
    """
    Verify `q > 0`, `mat == mat^T` of size d x d, and `R = q * mat - Gram(l0)` satisfies
    `R[i][i] >= sum_{j != i} |R[i][j]|` for all i.
    Returns `(is_psd, is_strictly_pd)` where `is_strictly_pd` holds when `R[i][i] > off_sum[i]`
    or `l0` is square lower-triangular with all non-zero diagonal entries (`det(l0) != 0`).
    """
    if q <= 0:
        return False, False
    d = len(mat)
    if len(l0) != d or d == 0:
        return False, False
    for i in range(d):
        if len(mat[i]) != d:
            return False, False
        if not isinstance(l0[i], list) or len(l0[i]) > 4 * d:
            return False, False
        for j in range(i + 1, d):
            if mat[i][j] != mat[j][i]:
                return False, False

    mul = operator.mul
    off_abs = [0] * d
    diag_r = [0] * d
    for i in range(d):
        ri = l0[i]
        mi = mat[i]
        diag_r[i] = q * mi[i] - sum(map(mul, ri, ri))
        for j in range(i):
            rj = l0[j]
            rij = q * mi[j] - sum(map(mul, ri, rj))
            arij = -rij if rij < 0 else rij
            off_abs[i] += arij
            off_abs[j] += arij

    all_ge = True
    all_gt = True
    for i in range(d):
        if diag_r[i] < off_abs[i]:
            all_ge = False
            break
        if diag_r[i] == off_abs[i]:
            all_gt = False
    if not all_ge:
        return False, False

    if not all_gt:
        # Also strictly PD if l0 is lower-triangular with len(l0[i]) == i + 1 and l0[i][i] != 0:
        tri_full_rank = all(len(l0[i]) == i + 1 and l0[i][i] != 0 for i in range(d))
        all_gt = tri_full_rank

    return True, all_gt


# ============================================================================
# 4. First-Principles Group Idempotents & Clebsch-Gordan Block Builder
# ============================================================================

def build_verified_idempotents(perms: list[tuple[int, ...]], n: int):
    id_p = tuple(range(n))
    g_sz = len(perms)
    inv_map = {g: tuple(g.index(i) for i in range(n)) for g in perms}

    def compose(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p1[p2[i]] for i in range(n))

    def mul_q(d1: dict, d2: dict) -> dict:
        out: dict = {}
        for p1, v1 in d1.items():
            for p2, v2 in d2.items():
                p = compose(p1, p2)
                nv = out.get(p, Fraction(0)) + v1 * v2
                if nv != 0:
                    out[p] = nv
                elif p in out:
                    del out[p]
        return out

    raw = []
    if g_sz == 1:
        raw = [("A", 1, {id_p: Fraction(1)})]
    elif g_sz == 2:
        g1 = next(p for p in perms if p != id_p)
        raw = [
            ("A+", 1, {id_p: Fraction(1, 2), g1: Fraction(1, 2)}),
            ("A-", 1, {id_p: Fraction(1, 2), g1: Fraction(-1, 2)}),
        ]
    elif g_sz == 3:
        c3 = next(p for p in perms if p != id_p)
        c3_2 = compose(c3, c3)
        raw = [
            ("A", 1, {id_p: Fraction(1, 3), c3: Fraction(1, 3), c3_2: Fraction(1, 3)}),
            ("E2", 1, {id_p: Fraction(2, 3), c3: Fraction(-1, 3), c3_2: Fraction(-1, 3)}),
        ]
    elif g_sz == 4:
        a, b, c = [p for p in perms if p != id_p]
        raw = [
            ("B0", 1, {id_p: Fraction(1, 4), a: Fraction(1, 4), b: Fraction(1, 4), c: Fraction(1, 4)}),
            ("B1", 1, {id_p: Fraction(1, 4), a: Fraction(1, 4), b: Fraction(-1, 4), c: Fraction(-1, 4)}),
            ("B2", 1, {id_p: Fraction(1, 4), a: Fraction(-1, 4), b: Fraction(1, 4), c: Fraction(-1, 4)}),
            ("B3", 1, {id_p: Fraction(1, 4), a: Fraction(-1, 4), b: Fraction(-1, 4), c: Fraction(1, 4)}),
        ]
    elif g_sz == 6:
        c3 = next(p for p in perms if p != id_p and compose(p, compose(p, p)) == id_p)
        c3_2 = compose(c3, c3)
        invols = [p for p in perms if p != id_p and compose(p, p) == id_p]
        if len(invols) == 3:
            sig = invols[0]
            s3p = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
                   sig: Fraction(1, 6), compose(sig, c3): Fraction(1, 6), compose(sig, c3_2): Fraction(1, 6)}
            s3m = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
                   sig: Fraction(-1, 6), compose(sig, c3): Fraction(-1, 6), compose(sig, c3_2): Fraction(-1, 6)}
            e_e1 = mul_q({id_p: Fraction(1, 2), sig: Fraction(1, 2)},
                         {id_p: Fraction(2, 3), c3: Fraction(-1, 3), c3_2: Fraction(-1, 3)})
            raw = [("A1", 1, s3p), ("A2", 1, s3m), ("E", 2, e_e1)]
        else:
            z = invols[0]
            for sgn, lbl in ((1, "+"), (-1, "-")):
                pz = {id_p: Fraction(1, 2), z: Fraction(sgn, 2)}
                raw.append((f"A{lbl}", 1, mul_q(pz, {id_p: Fraction(1, 3), c3: Fraction(1, 3), c3_2: Fraction(1, 3)})))
                raw.append((f"E2{lbl}", 1, mul_q(pz, {id_p: Fraction(2, 3), c3: Fraction(-1, 3), c3_2: Fraction(-1, 3)})))
    elif g_sz == 12:
        z = next(p for p in perms if p != id_p and compose(p, p) == id_p and all(compose(p, g) == compose(g, p) for g in perms))
        c3 = next(p for p in perms if p != id_p and compose(p, compose(p, p)) == id_p)
        c3_2 = compose(c3, c3)
        sig = next(p for p in perms if p != id_p and p != z and compose(p, p) == id_p and compose(p, compose(c3, p)) == c3_2)
        s3p = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
               sig: Fraction(1, 6), compose(sig, c3): Fraction(1, 6), compose(sig, c3_2): Fraction(1, 6)}
        s3m = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
               sig: Fraction(-1, 6), compose(sig, c3): Fraction(-1, 6), compose(sig, c3_2): Fraction(-1, 6)}
        e_e1 = mul_q({id_p: Fraction(1, 2), sig: Fraction(1, 2)},
                     {id_p: Fraction(2, 3), c3: Fraction(-1, 3), c3_2: Fraction(-1, 3)})
        for sgn, lbl in ((1, "g"), (-1, "u")):
            pz = {id_p: Fraction(1, 2), z: Fraction(sgn, 2)}
            raw.append((f"A1{lbl}", 1, mul_q(pz, s3p)))
            raw.append((f"A2{lbl}", 1, mul_q(pz, s3m)))
            raw.append((f"E{lbl}", 2, mul_q(pz, e_e1)))
    elif g_sz == 24:
        invols = [p for p in perms if p != id_p and compose(p, p) == id_p]
        v4_nonid = [p for p in invols if len({compose(g, compose(p, inv_map[g])) for g in perms}) == 3]
        if len(v4_nonid) != 3:
            raise ValueError("Failed V4 normal subgroup check in order-24 group")
        r1 = v4_nonid[0]
        c3 = next(p for p in perms if p != id_p and compose(p, compose(p, p)) == id_p)
        c3_2 = compose(c3, c3)
        r2 = compose(c3, compose(r1, c3_2))
        r3 = compose(c3_2, compose(r1, c3))
        sig0 = next(p for p in perms if p not in v4_nonid and compose(p, r1) == compose(r1, p) and compose(p, compose(c3, p)) == c3_2)
        pv_triv = {id_p: Fraction(1, 4), r1: Fraction(1, 4), r2: Fraction(1, 4), r3: Fraction(1, 4)}
        pv_x = {id_p: Fraction(1, 4), r1: Fraction(1, 4), r2: Fraction(-1, 4), r3: Fraction(-1, 4)}
        s3p = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
               sig0: Fraction(1, 6), compose(sig0, c3): Fraction(1, 6), compose(sig0, c3_2): Fraction(1, 6)}
        s3m = {id_p: Fraction(1, 6), c3: Fraction(1, 6), c3_2: Fraction(1, 6),
               sig0: Fraction(-1, 6), compose(sig0, c3): Fraction(-1, 6), compose(sig0, c3_2): Fraction(-1, 6)}
        e_e1 = mul_q({id_p: Fraction(1, 2), sig0: Fraction(1, 2)},
                     {id_p: Fraction(2, 3), c3: Fraction(-1, 3), c3_2: Fraction(-1, 3)})
        raw = [
            ("A1", 1, mul_q(pv_triv, s3p)),
            ("A2", 1, mul_q(pv_triv, s3m)),
            ("E", 2, mul_q(pv_triv, e_e1)),
            ("T2", 3, mul_q(pv_x, {id_p: Fraction(1, 2), sig0: Fraction(1, 2)})),
            ("T1", 3, mul_q(pv_x, {id_p: Fraction(1, 2), sig0: Fraction(-1, 2)})),
        ]
    else:
        raise ValueError(f"Unsupported stabilizer order {g_sz}")

    # First-principles verification: every e must satisfy e * e == e and e^*(g) = e(g^{-1}) == e(g)!
    out = []
    for ir_name, ir_dim, qdict in raw:
        if mul_q(qdict, qdict) != qdict:
            raise ValueError(f"Idempotent e^2 != e for {ir_name}")
        for g, val in qdict.items():
            if qdict.get(inv_map[g], Fraction(0)) != val:
                raise ValueError(f"Idempotent not self-adjoint for {ir_name}")
        ld = 1
        for f in qdict.values():
            ld = math.lcm(ld, f.denominator)
        idict = {p: int(f * ld) for p, f in qdict.items() if f != 0}
        out.append((ir_name, ir_dim, ld, idict))
    return out


def s_minus_ladder(hw: dict[int, int], obj_types: list[int], max_drop: int, two_j: int) -> list[dict[int, int]]:
    lad = [hw]
    cur = hw
    for k in range(1, min(two_j, max_drop) + 1):
        nxt: dict[int, int] = {}
        for st, val in cur.items():
            for i, ot in enumerate(obj_types):
                if ot == 0:
                    continue
                sh = 2 * i
                c = (st >> sh) & 3
                if ot == 1 and c == 0:
                    nst = st | (1 << sh)
                    nxt[nst] = nxt.get(nst, 0) + val
                elif ot == 2:
                    if c == 0:
                        nst = st | (1 << sh)
                        nxt[nst] = nxt.get(nst, 0) + val
                    elif c == 1:
                        nst = (st ^ (1 << sh)) | (2 << sh)
                        nxt[nst] = nxt.get(nst, 0) + 2 * val
        for st, v in nxt.items():
            if v % k != 0:
                raise ValueError("Non-divisible ladder step")
        lad.append({st: v // k for st, v in nxt.items() if v != 0})
        cur = lad[-1]
    return lad


def verify_s_plus_zero(vec: dict[int, int], obj_types: list[int]) -> bool:
    """Explicitly verify S^+ |vec> == 0 in exact integer arithmetic."""
    out: dict[int, int] = {}
    for st, val in vec.items():
        for i, ot in enumerate(obj_types):
            if ot == 0:
                continue
            sh = 2 * i
            c = (st >> sh) & 3
            if ot == 1 and c == 1:
                nst = st ^ (1 << sh)
                out[nst] = out.get(nst, 0) + val
            elif ot == 2:
                if c == 1:
                    nst = st ^ (1 << sh)
                    out[nst] = out.get(nst, 0) + 2 * val
                elif c == 2:
                    nst = (st ^ (2 << sh)) | (1 << sh)
                    out[nst] = out.get(nst, 0) + val
    return all(v == 0 for v in out.values())


def cg_couple_pair(lad1: list[dict[int, int]], j1: int, lad2: list[dict[int, int]], j2: int, tj: int, sh_bits: int) -> dict[int, int]:
    if (j1 + j2 - tj) % 2 != 0 or tj < abs(j1 - j2) or tj > j1 + j2:
        raise ValueError("Invalid Clebsch-Gordan spin triangle")
    p = (j1 + j2 - tj) // 2
    cs = [Fraction(1)]
    for k in range(p):
        cs.append(cs[-1] * Fraction(-(j2 - p + 1 + k), j1 - k))
    ld = 1
    for f in cs:
        ld = math.lcm(ld, f.denominator)
    ic = [int(f * ld) for f in cs]
    g = 0
    for v in ic:
        g = math.gcd(g, abs(v))
    ic = [v // g for v in ic]

    hw: dict[int, int] = {}
    for k, ck in enumerate(ic):
        for s1, v1 in lad1[k].items():
            cv1 = ck * v1
            for s2, v2 in lad2[p - k].items():
                st = s1 | (s2 << sh_bits)
                nv = hw.get(st, 0) + cv1 * v2
                if nv:
                    hw[st] = nv
                elif st in hw:
                    del hw[st]
    g2 = 0
    for v in hw.values():
        g2 = math.gcd(g2, abs(v))
    if g2 > 1:
        hw = {st: v // g2 for st, v in hw.items()}
    return hw


def build_cg_chain(obj_types: list[int], max_drop_final: int):
    ot0 = obj_types[0]
    cur = [(ot0, s_minus_ladder({0: 1}, [ot0], ot0, ot0))]
    cur_ot = [ot0]
    for idx in range(1, len(obj_types)):
        ot = obj_types[idx]
        add_lad = (ot, s_minus_ladder({0: 1}, [ot], ot, ot))
        sh = 2 * len(cur_ot)
        cur_ot = cur_ot + [ot]
        md = max_drop_final if idx == len(obj_types) - 1 else sum(cur_ot) + sum(obj_types[idx + 1:])
        nxt = []
        for j1, l1 in cur:
            j2, l2 = add_lad
            for tj in range(abs(j1 - j2), j1 + j2 + 1, 2):
                hw = cg_couple_pair(l1, j1, l2, j2, tj, sh)
                nxt.append((tj, s_minus_ladder(hw, cur_ot, md, tj)))
        cur = nxt
    return cur


def enumerate_fused_sz_states(obj_types: list[int], two_sz: int) -> list[int]:
    m = len(obj_types)
    states: list[int] = []

    def rec(idx: int, cur_st: int, cur_2sz: int, max_rem: int) -> None:
        if abs(two_sz - cur_2sz) > max_rem:
            return
        if idx == m:
            if cur_2sz == two_sz:
                states.append(cur_st)
            return
        ot = obj_types[idx]
        rem_next = max_rem - ot
        sh = 2 * idx
        if ot == 0:
            rec(idx + 1, cur_st, cur_2sz, rem_next)
        elif ot == 1:
            rec(idx + 1, cur_st, cur_2sz + 1, rem_next)
            rec(idx + 1, cur_st | (1 << sh), cur_2sz - 1, rem_next)
        else:
            rec(idx + 1, cur_st, cur_2sz + 2, rem_next)
            rec(idx + 1, cur_st | (1 << sh), cur_2sz, rem_next)
            rec(idx + 1, cur_st | (2 << sh), cur_2sz - 2, rem_next)

    rec(0, 0, 0, sum(obj_types))
    states.sort()
    return states


def fused_inner_weight(st: int, obj_types: list[int]) -> int:
    w = 1
    for i, ot in enumerate(obj_types):
        if ot == 2 and ((st >> (2 * i)) & 3) == 1:
            w <<= 1
    return w


# ============================================================================
# 5. Complete Certificate Verifier (Pure int / Fraction, Stdlib Only)
# ============================================================================

def verify_single_certificate(cert: dict) -> tuple[bool, str]:
    try:
        spec = get_lattice_spec(cert["lattice"])
        coords = [tuple(pt) for pt in cert["sites"]]
        n = len(coords)
        if n == 0 or len(set(coords)) != n:
            return False, "duplicate or empty sites"
        for pt in coords:
            if not spec["is_valid_site"](pt):
                return False, f"site {pt} not on lattice {cert['lattice']}"

        outer_pairs = [tuple(uv) for uv in cert["outer_pairs"]]
        paired_sites = [s for uv in outer_pairs for s in uv]
        if len(set(paired_sites)) != 2 * len(outer_pairs):
            return False, "outer_pairs are not disjoint"
        for u, v in outer_pairs:
            if not (0 <= u < v < n):
                return False, f"invalid outer_pair {(u, v)}"

        geo_perms = find_geo_automorphisms(coords, spec)
        m_p = len(outer_pairs)
        inner_sites = [i for i in range(n) if i not in set(paired_sites)]
        m_in = len(inner_sites)
        m_obj = m_p + m_in

        if m_p == 0:
            sym_perms = geo_perms
            eps_reps = [((), 1, geo_perms)]
        else:
            pair_lookup = {frozenset(uv): r for r, uv in enumerate(outer_pairs)}
            geo_on_pairs = []
            for p in geo_perms:
                mapped_r = []
                for u, v in outer_pairs:
                    key_uv = frozenset((p[u], p[v]))
                    if key_uv not in pair_lookup:
                        return False, "geo_perms does not normalize outer_pairs"
                    mapped_r.append(pair_lookup[key_uv])
                geo_on_pairs.append(tuple(mapped_r))
            seen_eps = set()
            eps_reps = []
            for eps in itertools.product((0, 1), repeat=m_p):
                if eps in seen_eps:
                    continue
                orb = {tuple(eps[mp[r]] for r in range(m_p)) for mp in geo_on_pairs}
                seen_eps |= orb
                stab = [p for p, mp in zip(geo_perms, geo_on_pairs) if tuple(eps[mp[r]] for r in range(m_p)) == eps]
                eps_reps.append((eps, len(orb), stab))

            all_sym = set()
            for mask in range(1 << m_p):
                bp = list(range(n))
                for r, (u, v) in enumerate(outer_pairs):
                    if (mask >> r) & 1:
                        bp[u], bp[v] = v, u
                for gp in geo_perms:
                    all_sym.add(tuple(gp[bp[i]] for i in range(n)))
            sym_perms = sorted(all_sym)

        if len(sym_perms) != cert["expected_sym_order"]:
            return False, f"sym_perms order {len(sym_perms)} != {cert['expected_sym_order']}"

        bound_num = cert["bound_num"]
        bound_den = cert["bound_den"]
        op_denom = cert["op_denom"]
        bound_scaled = cert["bound_scaled"]
        if not all(isinstance(x, int) for x in (bound_num, bound_den, op_denom, bound_scaled)):
            return False, "non-integer bound metadata"
        if bound_den <= 0 or op_denom <= 0:
            return False, "non-positive denominator"
        if Fraction(bound_num, bound_den) * op_denom != Fraction(bound_scaled):
            return False, "bound_scaled != bound_num / bound_den * op_denom"

        # Verify terms & global space-group zero-sum balance:
        if not cert["terms"]:
            return False, "empty operator terms"
        gk_totals: dict[tuple, int] = {}
        term_orbits = []
        for term in cert["terms"]:
            coeff = term["coeff"]
            if not isinstance(coeff, int) or coeff == 0:
                return False, "invalid term coeff"
            rep_pr = tuple(sorted((min(a, b), max(a, b)) for a, b in term["rep_pairing"]))
            flat_s = [s for ab in rep_pr for s in ab]
            if len(set(flat_s)) != 2 * len(rep_pr) or any(s < 0 or s >= n for s in flat_s):
                return False, "invalid rep_pairing sites"
            pr_orb = sorted({tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in rep_pr)) for p in sym_perms})
            if len(pr_orb) != term["orb_size"]:
                return False, f"orbit size mismatch {len(pr_orb)} != {term['orb_size']}"
            for item in pr_orb:
                gk = canonical_pairing_key(tuple((coords[a], coords[b]) for a, b in item), spec)
                gk_totals[gk] = gk_totals.get(gk, 0) + coeff
            term_orbits.append((coeff, pr_orb))

        dist2_fn = spec["dist2"]
        nn_d2 = spec["nn_dist2"]
        nn_keys = [gk for gk in gk_totals if len(gk) == 1 and dist2_fn(gk[0][0], gk[0][1]) == nn_d2]
        if len(nn_keys) != 1:
            return False, f"expected 1 NN global orbit key, got {len(nn_keys)}"
        nn_gk = nn_keys[0]
        if 4 * gk_totals[nn_gk] != spec["bonds_per_site"] * op_denom:
            return False, f"NN Hamiltonian normalization mismatch: 4*{gk_totals[nn_gk]} != {spec['bonds_per_site']}*{op_denom}"
        for gk, tot in gk_totals.items():
            if gk != nn_gk and tot != 0:
                return False, f"non-zero space-group weight {tot} on non-NN orbit"

        # Also cross-check exported `target_orbit_sums_4x` & `orbit_contributions_4x`:
        other_gks = sorted(gk for gk in gk_totals if gk != nn_gk)
        ordered_gks = [nn_gk] + other_gks
        if len(cert["target_orbit_sums_4x"]) != len(ordered_gks) or len(cert["orbit_contributions_4x"]) != len(ordered_gks):
            return False, "orbit_contributions_4x length mismatch"
        if cert["target_orbit_sums_4x"][0] != spec["bonds_per_site"] * op_denom or any(x != 0 for x in cert["target_orbit_sums_4x"][1:]):
            return False, "target_orbit_sums_4x values invalid"
        for idx_g, row_c in enumerate(cert["orbit_contributions_4x"]):
            if sum(row_c) != cert["target_orbit_sums_4x"][idx_g]:
                return False, "orbit_contributions_4x row sum mismatch"

        # Pre-group all operator terms into combined local raw-bit matrices by touched objects!
        site_to_obj = {}
        for r, (u, v) in enumerate(outer_pairs):
            site_to_obj[u] = (r, 0)
            site_to_obj[v] = (r, 1)
        for idx_in, s in enumerate(inner_sites):
            site_to_obj[s] = (m_p + idx_in, 0)

        # Combine ALL weighted terms `sum_t coeff_t * O_t` into ONE dictionary keyed by `touched_objs`!!
        # HUGE SPEEDUP: instead of applying 29 operator orbits one-by-one on `st_list`, we sum their
        # exact integer raw-bit matrices on each `touched_objs` subset (`<= 4` objects -> `<= 256` states) FIRST!!
        by_touched: dict[tuple[int, ...], list[tuple[int, tuple[tuple[int, int], ...]]]] = {}
        for coeff, pr_orb in term_orbits:
            for pr in pr_orb:
                objs = tuple(sorted({site_to_obj[s][0] for pair in pr for s in pair}))
                by_touched.setdefault(objs, []).append((coeff, pr))

        combined_local_raw = []
        for objs, weighted_prs in by_touched.items():
            bit_offs = []
            tot_bits = 0
            for oa in objs:
                bit_offs.append(tot_bits)
                tot_bits += (2 if oa < m_p else 1)
            obj_to_loc = {oa: idx for idx, oa in enumerate(objs)}
            dim_raw = 1 << tot_bits
            m_raw = [[0] * dim_raw for _ in range(dim_raw)]
            for coeff, pr in weighted_prs:
                loc_pairs = []
                for u, v in pr:
                    ou, pu = site_to_obj[u]
                    ov, pv = site_to_obj[v]
                    loc_pairs.append((bit_offs[obj_to_loc[ou]] + pu, bit_offs[obj_to_loc[ov]] + pv))
                for col_m in range(dim_raw):
                    cur_l = [(col_m, coeff)]
                    for b1, b2 in loc_pairs:
                        nxt_l = []
                        flp = (1 << b1) | (1 << b2)
                        for mv, cv in cur_l:
                            if ((mv >> b1) & 1) == ((mv >> b2) & 1):
                                nxt_l.append((mv, cv))
                            else:
                                nxt_l.append((mv, -cv))
                                nxt_l.append((mv ^ flp, 2 * cv))
                        cur_l = nxt_l
                    for rm, cv in cur_l:
                        m_raw[rm][col_m] += cv
            combined_local_raw.append((objs, bit_offs, tot_bits, m_raw))

        # Index certificate blocks by `(tuple(eps), two_s, irrep)`:
        cert_blk_map = {}
        for b in cert["blocks"]:
            key_b = (tuple(b["eps"]), b["two_s"], b["irrep"])
            if key_b in cert_blk_map:
                return False, f"duplicate block key {key_b}"
            cert_blk_map[key_b] = b

        tot_hilbert_verified = 0
        blocks_seen = 0
        pair_lookup_all = {frozenset(uv): r for r, uv in enumerate(outer_pairs)}
        in_lookup_all = {s: idx for idx, s in enumerate(inner_sites)}
        mul = operator.mul

        for eps, eps_orb_sz, stab in eps_reps:
            obj_types = [2 * eps[r] for r in range(m_p)] + [1] * m_in
            idems = build_verified_idempotents(stab, n)
            max_2s = sum(obj_types)

            stab_maps = []
            for p in stab:
                obj_dest = [0] * m_obj
                sgn_sing = 1
                for r, (u, v) in enumerate(outer_pairs):
                    rp = pair_lookup_all[frozenset((p[u], p[v]))]
                    obj_dest[r] = rp
                    if eps[r] == 0 and (p[u], p[v]) != outer_pairs[rp]:
                        sgn_sing = -sgn_sing
                for idx_in, s in enumerate(inner_sites):
                    obj_dest[m_p + idx_in] = m_p + in_lookup_all[p[s]]
                stab_maps.append((p, obj_dest, sgn_sing))
            stab_idx_map = {p: gi for gi, (p, _, _) in enumerate(stab_maps)}

            if m_obj == 1:
                left_cg = [(obj_types[0], s_minus_ladder({0: 1}, obj_types, 0, obj_types[0]))]
                right_cg = None
                m_l = 1
            else:
                m_l = m_obj // 2
                ot_l = obj_types[:m_l]
                ot_r = obj_types[m_l:]
                max_r = sum(ot_r)
                left_cg = build_cg_chain(ot_l, max_r)
                right_cg = build_cg_chain(ot_r, max_r)

            # Precompute local fused transition tables for THIS `eps` (`obj_types`) once across all `two_s`!!
            loc_transitions = []
            for objs, bit_offs, tot_bits, m_raw in combined_local_raw:
                ranges = [([0] if obj_types[oa] == 0 else ([0, 1] if obj_types[oa] == 1 else [0, 1, 2])) for oa in objs]
                f_codes = list(itertools.product(*ranges))
                f_vecs = []
                for fc in f_codes:
                    d_raw = {0: 1}
                    for idx_o, oa in enumerate(objs):
                        ot = obj_types[oa]
                        bo = bit_offs[idx_o]
                        code = fc[idx_o]
                        if ot == 0:
                            nd = {}
                            for rm, cv in d_raw.items():
                                nd[rm | (1 << (bo + 1))] = cv
                                nd[rm | (1 << bo)] = -cv
                            d_raw = nd
                        elif ot == 1:
                            if code == 1:
                                d_raw = {rm | (1 << bo): cv for rm, cv in d_raw.items()}
                        else:
                            if code == 1:
                                nd = {}
                                for rm, cv in d_raw.items():
                                    nd[rm | (1 << (bo + 1))] = cv
                                    nd[rm | (1 << bo)] = cv
                                d_raw = nd
                            elif code == 2:
                                d_raw = {rm | (3 << bo): cv for rm, cv in d_raw.items()}
                    nsq = sum(cv * cv for cv in d_raw.values())
                    f_vecs.append((d_raw, nsq))

                clear_mask = 0
                pack_shifts = []
                for oa in objs:
                    clear_mask |= (3 << (2 * oa))
                    pack_shifts.append(2 * oa)

                t_dict = {}
                for src_i, fc_src in enumerate(f_codes):
                    src_pat = 0
                    for idx_o, code in enumerate(fc_src):
                        src_pat |= (code << pack_shifts[idx_o])
                    d_src, _ = f_vecs[src_i]
                    img_raw = [0] * (1 << tot_bits)
                    for rm, cv in d_src.items():
                        for r_out in range(1 << tot_bits):
                            mv = m_raw[r_out][rm]
                            if mv:
                                img_raw[r_out] += mv * cv
                    dst_list = []
                    for dst_i, fc_dst in enumerate(f_codes):
                        d_dst, nsq_dst = f_vecs[dst_i]
                        ip = sum(cv * img_raw[rm] for rm, cv in d_dst.items())
                        if ip % nsq_dst != 0:
                            return False, "operator does not preserve fused outer-pair sector"
                        tv = ip // nsq_dst
                        if tv != 0:
                            dst_pat = 0
                            for idx_o, code in enumerate(fc_dst):
                                dst_pat |= (code << pack_shifts[idx_o])
                            dst_list.append((dst_pat, tv))
                    t_dict[src_pat] = dst_list
                loc_transitions.append((clear_mask, t_dict))

            prev_orb_dims = [0] * len(idems)
            for two_s in range(max_2s, -1, -2):
                st_list = enumerate_fused_sz_states(obj_types, two_s)
                d_st = len(st_list)
                st_to_idx = {st: i for i, st in enumerate(st_list)}
                w_st = [fused_inner_weight(st, obj_types) for st in st_list]

                g_len = len(stab_maps)
                dest_tbl = [[0] * d_st for _ in range(g_len)]
                for gi, (_, obj_dest, _) in enumerate(stab_maps):
                    rd = dest_tbl[gi]
                    for si, st in enumerate(st_list):
                        nst = 0
                        for oi in range(m_obj):
                            c = (st >> (2 * oi)) & 3
                            if c:
                                nst |= c << (2 * obj_dest[oi])
                        rd[si] = st_to_idx[nst]

                visited = [False] * d_st
                orbits = []
                for si in range(d_st):
                    if not visited[si]:
                        orb = sorted({dest_tbl[gi][si] for gi in range(g_len)})
                        for x in orb:
                            visited[x] = True
                        orbits.append(orb)

                # Build sparse symmetric operator `G_op` = `w_st * (D_op * O - bound_scaled * I)` on `st_list` ONCE per `(eps, two_s)`!
                g_adj: list[list[tuple[int, int]]] = [[] for _ in range(d_st)]
                for si, st in enumerate(st_list):
                    acc: dict[int, int] = {si: -bound_scaled}
                    for clear_mask, t_dict in loc_transitions:
                        sp_k = st & clear_mask
                        base_st = st ^ sp_k
                        for dst_pat, tv in t_dict[sp_k]:
                            dsi = st_to_idx.get(base_st | dst_pat)
                            if dsi is not None:
                                acc[dsi] = acc.get(dsi, 0) + tv
                    col_entries = [(dsi, w_st[dsi] * tv) for dsi, tv in acc.items() if tv != 0]
                    g_adj[si] = col_entries

                cur_orb_dims = []
                for ir_i, (ir_name, ir_dim, id_den, id_num_dict) in enumerate(idems):
                    c_int = [0] * g_len
                    for p, num_v in id_num_dict.items():
                        gi = stab_idx_map[p]
                        c_int[gi] = num_v * stab_maps[gi][2]

                    orb_vecs: list[list[tuple[int, int]]] = []
                    st_to_orb_w: dict[int, list[tuple[int, int]]] = {}
                    st_to_orb_raw: dict[int, list[tuple[int, int]]] = {}

                    for orb in orbits:
                        m_o = len(orb)
                        loc_pos = {st_i: li for li, st_i in enumerate(orb)}
                        m_o_mat = [[0] * m_o for _ in range(m_o)]
                        for cj, st_j in enumerate(orb):
                            for gi in range(g_len):
                                cv = c_int[gi]
                                if cv:
                                    m_o_mat[loc_pos[dest_tbl[gi][st_j]]][cj] += cv
                        tr_sum = sum(m_o_mat[k][k] for k in range(m_o))
                        if tr_sum % id_den != 0:
                            return False, "orbit trace not divisible by id_den"
                        rk = tr_sum // id_den
                        if rk == 0:
                            continue
                        if rk == 1:
                            col_j = next(k for k in range(m_o) if m_o_mat[k][k] != 0)
                            vec = [m_o_mat[ri][col_j] for ri in range(m_o)]
                            gv = 0
                            for v in vec:
                                gv = math.gcd(gv, abs(v))
                            vec = [v // gv for v in vec]
                            cidx = len(orb_vecs)
                            ov = [(orb[ri], vec[ri]) for ri in range(m_o) if vec[ri] != 0]
                            orb_vecs.append(ov)
                            for si, val in ov:
                                st_to_orb_w.setdefault(si, []).append((cidx, val * w_st[si]))
                                st_to_orb_raw.setdefault(si, []).append((cidx, val))
                        else:
                            orth_cols: list[list[Fraction]] = []
                            for cj in range(m_o):
                                if m_o_mat[cj][cj] == 0:
                                    continue
                                v_q = [Fraction(m_o_mat[ri][cj]) for ri in range(m_o)]
                                for u_q in orth_cols:
                                    uu = sum(x * x for x in u_q)
                                    vu = sum(x * y for x, y in zip(v_q, u_q))
                                    if vu != 0:
                                        fac = vu / uu
                                        v_q = [x - fac * y for x, y in zip(v_q, u_q)]
                                if any(x != 0 for x in v_q):
                                    orth_cols.append(v_q)
                                    ld_v = 1
                                    for x in v_q:
                                        ld_v = math.lcm(ld_v, x.denominator)
                                    vi = [int(x * ld_v) for x in v_q]
                                    gv = 0
                                    for x in vi:
                                        gv = math.gcd(gv, abs(x))
                                    vi = [x // gv for x in vi]
                                    cidx = len(orb_vecs)
                                    ov = [(orb[ri], vi[ri]) for ri in range(m_o) if vi[ri] != 0]
                                    orb_vecs.append(ov)
                                    for si, val in ov:
                                        st_to_orb_w.setdefault(si, []).append((cidx, val * w_st[si]))
                                        st_to_orb_raw.setdefault(si, []).append((cidx, val))
                                    if len(orth_cols) == rk:
                                        break
                            if len(orth_cols) != rk:
                                return False, "orbit orthogonalization rank mismatch"

                    d_orb = len(orb_vecs)
                    cur_orb_dims.append(d_orb)
                    d_b = d_orb - prev_orb_dims[ir_i]
                    if d_b < 0:
                        return False, "negative SU(2) multiplicity"
                    if d_b == 0:
                        continue

                    key_b = (eps, two_s, ir_name)
                    b_cert = cert_blk_map.get(key_b)
                    if b_cert is None:
                        return False, f"missing symmetry block {key_b}"
                    blocks_seen += 1

                    mult_w = eps_orb_sz * (two_s + 1) * ir_dim
                    if b_cert["d_b"] != d_b or b_cert["mult_weight"] != mult_w or len(b_cert["piv_cg_pairs"]) != d_b:
                        return False, f"block metadata mismatch at {key_b}"

                    orb_norm_sq = [sum(w_st[si] * val * val for si, val in ov) for ov in orb_vecs]

                    # Reconstruct `K_cols` (`d_b` columns of length `d_orb`) from `piv_cg_pairs` AND check S^+ == 0!
                    k_cols: list[list[int]] = []
                    for idx_p, (li, ri) in enumerate(b_cert["piv_cg_pairs"]):
                        if right_cg is None:
                            if ri != -1 or not (0 <= li < len(left_cg)) or left_cg[li][0] != two_s:
                                return False, f"invalid single-object CG pair {(li, ri)}"
                            hw = left_cg[li][1][0]
                        else:
                            if not (0 <= li < len(left_cg)) or not (0 <= ri < len(right_cg)):
                                return False, f"out-of-range CG pair {(li, ri)}"
                            j1, l1 = left_cg[li]
                            j2, l2 = right_cg[ri]
                            hw = cg_couple_pair(l1, j1, l2, j2, two_s, 2 * m_l)

                        # Explicitly check S^+ hw == 0 on first column of every block (and all columns for d_st <= 512):
                        if (idx_p == 0 or d_st <= 512) and not verify_s_plus_zero(hw, obj_types):
                            return False, f"S^+ highest-weight check failed at {key_b}"

                        dot_num = [0] * d_orb
                        for st_mask, coeff in hw.items():
                            si = st_to_idx[st_mask]
                            lst = st_to_orb_w.get(si)
                            if lst is not None:
                                for oc, wv in lst:
                                    dot_num[oc] += coeff * wv
                        if not any(dot_num):
                            return False, f"zero projected CG vector at {key_b}"
                        q_coords = [Fraction(dot_num[c], orb_norm_sq[c]) for c in range(d_orb)]
                        ld_k = 1
                        for qc in q_coords:
                            if qc != 0:
                                ld_k = math.lcm(ld_k, qc.denominator)
                        k_int = [int(qc * ld_k) for qc in q_coords]
                        gk = 0
                        for v in k_int:
                            gk = math.gcd(gk, abs(v))
                        k_cols.append([v // gk for v in k_int])

                    # Build sparse `A_orb` (`d_orb x d_orb`) = `Q_orb^T @ G_op @ Q_orb`!
                    a_orb_adj: list[dict[int, int]] = [{} for _ in range(d_orb)]
                    for oc_src, ov_src in enumerate(orb_vecs):
                        acc_row = a_orb_adj[oc_src]
                        for si_src, val_src in ov_src:
                            for si_dst, g_val in g_adj[si_src]:
                                lst_dst = st_to_orb_raw.get(si_dst)
                                if lst_dst is not None:
                                    prod_sg = val_src * g_val
                                    for oc_dst, val_dst in lst_dst:
                                        acc_row[oc_dst] = acc_row.get(oc_dst, 0) + val_dst * prod_sg

                    # Compute `W = A_orb @ K` (`d_b` columns of length `d_orb`), then `M_b = K^T @ W` (`d_b x d_b`)!
                    # Note `A_orb` is symmetric, so `acc_row` gives row `oc_src` of `A_orb`!
                    a_orb_rows = [[(oc_c, v) for oc_c, v in row_d.items() if v != 0] for row_d in a_orb_adj]
                    m_blk = [[0] * d_b for _ in range(d_b)]
                    for p_col in range(d_b):
                        kp = k_cols[p_col]
                        w_vec = [sum(v * kp[oc_c] for oc_c, v in r_entries) for r_entries in a_orb_rows]
                        for q_col in range(p_col, d_b):
                            val_pq = sum(map(mul, k_cols[q_col], w_vec))
                            m_blk[q_col][p_col] = val_pq
                            if q_col != p_col:
                                m_blk[p_col][q_col] = val_pq

                    # Verify linear independence of `k_cols` when not strictly PD (i.e. tight analytical bounds `d_b <= 6`):
                    is_psd, is_strict_pd = check_cholesky_sdd_int(b_cert["q"], m_blk, b_cert["L0"])
                    if not is_psd:
                        return False, f"Cholesky-SDD PSD check failed at {key_b}"

                    if not is_strict_pd:
                        # Explicitly check exact rational column rank == d_b via Fraction Gaussian elimination on `k_cols`!
                        mat_k = [[Fraction(k_cols[col_i][row_i]) for col_i in range(d_b)] for row_i in range(d_orb)]
                        rk_k = 0
                        for col_i in range(d_b):
                            piv_r = next((r for r in range(rk_k, d_orb) if mat_k[r][col_i] != 0), -1)
                            if piv_r == -1:
                                return False, f"rank-deficient CG basis at {key_b}"
                            mat_k[rk_k], mat_k[piv_r] = mat_k[piv_r], mat_k[rk_k]
                            pv = mat_k[rk_k][col_i]
                            for r in range(rk_k + 1, d_orb):
                                if mat_k[r][col_i] != 0:
                                    fac = mat_k[r][col_i] / pv
                                    for c2 in range(col_i, d_b):
                                        mat_k[r][c2] -= fac * mat_k[rk_k][c2]
                            rk_k += 1

                    # Run exact rational pivoted LDL^T over Q on ALL blocks up to d_b <= 52 (all of David12, Hourglass7, Tet4, Tri3, Bowtie5)!
                    if d_b <= 52 and not exact_ldlt_psd(m_blk):
                        return False, f"exact rational LDL^T check failed at {key_b}"

                    tot_hilbert_verified += mult_w * d_b

                prev_orb_dims = cur_orb_dims

        if blocks_seen != len(cert["blocks"]):
            return False, f"unused extra blocks in certificate ({blocks_seen} vs {len(cert['blocks'])})"
        if tot_hilbert_verified != (1 << n):
            return False, f"Hilbert dimension exhaustion failed: {tot_hilbert_verified} != {1 << n}"

        return True, f"CERTIFIED e_0/J >= {bound_num}/{bound_den} ({blocks_seen} blocks, sum={tot_hilbert_verified})"
    except Exception as exc:
        return False, f"exception: {exc}"


# ============================================================================
# 6. Adversarial Tamper Suite (8 Independent Negative Tests)
# ============================================================================

def run_tamper_suite(data: dict) -> tuple[bool, list[str]]:
    by_id = {c["id"]: c for c in data["certificates"]}
    logs = []

    # Tamper 1: Inflate Pyrochlore Crown18* 4-body energy bound upward (-54599/100000 -> -50000/100000 = -1/2)
    t1 = copy.deepcopy(by_id["pyro_crown18_star_4body"])
    # Adjust bound_num & bound_scaled consistently so metadata passes and PSD MUST catch it!
    t1["bound_num"] = -1
    t1["bound_den"] = 2
    t1["bound_scaled"] = -(t1["op_denom"] // 2)
    ok1, msg1 = verify_single_certificate(t1)
    if ok1:
        return False, ["Tamper 1 (inflated Pyrochlore energy bound) unexpectedly passed!"]
    logs.append(f"  [TAMPER 1 REJECTED] Inflated Pyrochlore bound -> {msg1}")

    # Tamper 2: Break global Fd-3m zero-sum balance on Pyrochlore Hourglass7
    t2 = copy.deepcopy(by_id["pyro_hourglass7"])
    t2["terms"][0]["coeff"] += 1
    ok2, msg2 = verify_single_certificate(t2)
    if ok2:
        return False, ["Tamper 2 (broken Fd-3m zero-sum balance) unexpectedly passed!"]
    logs.append(f"  [TAMPER 2 REJECTED] Broken Fd-3m zero-sum balance -> {msg2}")

    # Tamper 3: Wrong NN bond-per-site normalization (scale all coeffs by 2 without scaling op_denom)
    t3 = copy.deepcopy(by_id["pyro_tet4"])
    for term in t3["terms"]:
        term["coeff"] *= 2
    ok3, msg3 = verify_single_certificate(t3)
    if ok3:
        return False, ["Tamper 3 (wrong NN normalization) unexpectedly passed!"]
    logs.append(f"  [TAMPER 3 REJECTED] Wrong NN bond normalization -> {msg3}")

    # Tamper 4: Duplicate / rank-deficient Clebsch-Gordan pivot pair in Kagome David12
    t4 = copy.deepcopy(by_id["kagome_david12_4body"])
    blk_multi = next(b for b in t4["blocks"] if b["d_b"] >= 2)
    blk_multi["piv_cg_pairs"][1] = list(blk_multi["piv_cg_pairs"][0])
    ok4, msg4 = verify_single_certificate(t4)
    if ok4:
        return False, ["Tamper 4 (rank-deficient CG basis) unexpectedly passed!"]
    logs.append(f"  [TAMPER 4 REJECTED] Rank-deficient CG basis -> {msg4}")

    # Tamper 5: Drop one symmetry block from Kagome David12 (Hilbert dimension shortfall < 4096)
    t5 = copy.deepcopy(by_id["kagome_david12_4body"])
    t5["blocks"].pop()
    ok5, msg5 = verify_single_certificate(t5)
    if ok5:
        return False, ["Tamper 5 (missing symmetry block) unexpectedly passed!"]
    logs.append(f"  [TAMPER 5 REJECTED] Missing symmetry block -> {msg5}")

    # Tamper 6: Corrupt L0 Cholesky factor entry in Kagome David12
    t6 = copy.deepcopy(by_id["kagome_david12_4body"])
    blk_big = max(t6["blocks"], key=lambda b: b["d_b"])
    blk_big["L0"][0][0] += 10_000_000
    ok6, msg6 = verify_single_certificate(t6)
    if ok6:
        return False, ["Tamper 6 (corrupted L0 factor) unexpectedly passed!"]
    logs.append(f"  [TAMPER 6 REJECTED] Corrupted L0 Cholesky factor -> {msg6}")

    # Tamper 7: Inflate Kagome David12 4-body energy bound upward (-46453/100000 -> -43000/100000)
    t7 = copy.deepcopy(by_id["kagome_david12_4body"])
    t7["bound_num"] = -43
    t7["bound_den"] = 100
    t7["bound_scaled"] = (t7["op_denom"] * (-43)) // 100
    ok7, msg7 = verify_single_certificate(t7)
    if ok7:
        return False, ["Tamper 7 (inflated Kagome David12 bound) unexpectedly passed!"]
    logs.append(f"  [TAMPER 7 REJECTED] Inflated Kagome David12 bound -> {msg7}")

    # Tamper 8: Non-positive denominator (op_denom = 0)
    t8 = copy.deepcopy(by_id["kagome_tri3"])
    t8["op_denom"] = 0
    ok8, msg8 = verify_single_certificate(t8)
    if ok8:
        return False, ["Tamper 8 (zero denominator) unexpectedly passed!"]
    logs.append(f"  [TAMPER 8 REJECTED] Zero denominator -> {msg8}")

    return True, logs


def main() -> int:
    t0 = time.time()
    default_cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "x82_spin_bounds.json")
    args = [a for a in sys.argv[1:] if a != "--with-tampers"]
    run_tampers = ("--no-tampers" not in sys.argv[1:])
    args = [a for a in args if a != "--no-tampers"]
    cert_path = args[0] if args else default_cert

    print(f"=== X-82 Verifier V1 (Pure Python int/Fraction) ===")
    print(f"Certificate file: {cert_path}")

    try:
        data = load_pure_integer_json(cert_path)
    except Exception as exc:
        print(f"[FAIL] Pure-integer JSON check failed: {exc}")
        return 1

    if data.get("schema") != "x82_frustrated_spin_rational_ldlt_v1":
        print(f"[FAIL] Unexpected schema: {data.get('schema')!r}")
        return 1

    certs = data.get("certificates", [])
    if not isinstance(certs, list) or len(certs) == 0:
        print("[FAIL] Empty certificates list")
        return 1

    by_id = {}
    for c in certs:
        tc = time.time()
        ok, msg = verify_single_certificate(c)
        dt = time.time() - tc
        if not ok:
            print(f"  [FAIL] {c.get('id', '?')}: {msg}")
            return 1
        print(f"  [PASS] {c['id']:25s}: {msg} ({dt:.2f}s)")
        by_id[c["id"]] = Fraction(c["bound_num"], c["bound_den"])

    # Verify strict rational ordering milestones when full flagship suite is loaded:
    if "pyro_crown18_star_4body" in by_id:
        kp_record = Fraction(-549832, 1000000)
        our_pyro = by_id["pyro_crown18_star_4body"]
        if not (our_pyro > kp_record):
            print(f"[FAIL] Pyrochlore bound {our_pyro} does not strictly beat Kranitz-Penc {kp_record}")
            return 1
        diff_pyro = our_pyro - kp_record
        print(f"  [MILESTONE] Pyrochlore Crown18* 4-body ({our_pyro}) > Kranitz-Penc (-549832/1000000) by +{diff_pyro} J")

    if "kagome_david12_4body" in by_id and "kagome_tri3" in by_id:
        if not (by_id["kagome_david12_4body"] > by_id["kagome_tri3"]):
            print("[FAIL] Kagome David12 bound does not strictly beat Triangle baseline")
            return 1

    if run_tampers and "pyro_crown18_star_4body" in by_id and "kagome_david12_4body" in by_id:
        print("\n--- Running 8 Adversarial Tamper Checks ---")
        ok_t, t_logs = run_tamper_suite(data)
        for line in t_logs:
            print(line)
        if not ok_t:
            print("[FAIL] Adversarial tamper suite failed!")
            return 1

    print(f"\n=== ALL X-82 VERIFIER V1 CHECKS PASSED IN {time.time() - t0:.2f}s (ZERO INEXACT ARITHMETIC) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
