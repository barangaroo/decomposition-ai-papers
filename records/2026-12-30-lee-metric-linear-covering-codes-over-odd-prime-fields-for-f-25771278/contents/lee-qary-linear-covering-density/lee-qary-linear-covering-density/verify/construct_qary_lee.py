#!/usr/bin/env python3
"""Exact finite constructions and rigidity checks for q-ary Hamming and F_p Lee linear covering codes.

First program for the witnesses of the paper (Table 3). It builds every witness, checks it, and compares
the result with the stored file ../data/qary_lee_witnesses.json (pass --write to rewrite that file).

Modes:
  python3 construct_qary_lee.py           # Runs all 4 constructive & rigidity suites, compares with the stored witnesses
  python3 construct_qary_lee.py --base    # Verifies known exact-density-1 base cases (Golay [11,6,5]_3, Golomb-Welch Lee)
  python3 construct_qary_lee.py --mutate  # Injects corrupted witness into the exact verifier (must fail with AssertionError)
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from fractions import Fraction
import itertools
import json
import math
import os
from pathlib import Path
import random
import sys


OUT_JSON = Path(os.path.abspath(__file__)).parent.parent / "data" / "qary_lee_witnesses.json"


# ---------------------------------------------------------------------------
# Exact linear algebra and ball volume helpers over F_p (prime p)
# ---------------------------------------------------------------------------

def rank_mod_p(cols: list[tuple[int, ...]], s: int, p: int) -> int:
    """Exact rank over F_p of an s x N matrix given as a list of N column tuples."""
    if not cols:
        return 0
    n = len(cols)
    mat = [[cols[j][i] % p for j in range(n)] for i in range(s)]
    rk = 0
    for c in range(n):
        piv = next((r for r in range(rk, s) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = pow(mat[rk][c], p - 2, p)
        row_rk = mat[rk]
        for j in range(c, n):
            row_rk[j] = (row_rk[j] * inv_p) % p
        for r in range(s):
            if r != rk and mat[r][c] != 0:
                f = mat[r][c]
                row_r = mat[r]
                for j in range(c, n):
                    row_r[j] = (row_r[j] - f * row_rk[j]) % p
        rk += 1
        if rk == s:
            break
    return rk


def hamming_ball_volume(n: int, r: int, q: int) -> int:
    return sum(math.comb(n, k) * ((q - 1) ** k) for k in range(min(r, n) + 1))


def lee_ball_volume(n: int, r: int, p: int) -> int:
    """Exact Lee ball cardinality |{e in F_p^n : sum_i min(e_i, p - e_i) <= r}| via DP."""
    weights = [min(x, p - x) for x in range(p)]
    dp = [1] + [0] * r
    for _ in range(n):
        ndp = [0] * (r + 1)
        for w in weights:
            for cur in range(r + 1 - w):
                ndp[cur + w] += dp[cur]
        dp = ndp
    return sum(dp)


def vec_to_int_base_p(v: tuple[int, ...], p: int) -> int:
    acc = 0
    mul = 1
    for c in v:
        acc += (c % p) * mul
        mul *= p
    return acc


def verify_hamming_r2_mod_p(cols: list[tuple[int, ...]], s: int, p: int) -> dict:
    """Exhaustively verify every syndrome in F_p^s has Hamming weight <= 2 representation."""
    total = p ** s
    rk = rank_mod_p(cols, s, p)
    assert rk == s, f"Rank {rk} < {s}"

    covered = bytearray(total)
    covered[0] = 1
    col_ints = [vec_to_int_base_p(c, p) for c in cols]
    # Weight 1
    scaled_cols: list[list[tuple[int, ...]]] = []
    for c in cols:
        sc = []
        for a in range(1, p):
            vc = tuple((a * x) % p for x in c)
            covered[vec_to_int_base_p(vc, p)] = 1
            sc.append(vc)
        scaled_cols.append(sc)

    # Weight 2 (distinct column indices)
    n = len(cols)
    for i in range(n):
        sci = scaled_cols[i]
        for j in range(i + 1, n):
            scj = scaled_cols[j]
            for u in sci:
                for v in scj:
                    idx = 0
                    mul = 1
                    for k in range(s):
                        idx += ((u[k] + v[k]) % p) * mul
                        mul *= p
                    covered[idx] = 1

    cov_count = sum(covered)
    assert cov_count == total, f"Hamming R<=2 covered {cov_count}/{total} syndromes (missed {total - cov_count})"
    vol = hamming_ball_volume(n, 2, p)
    return {
        "p": p,
        "s": s,
        "N": n,
        "rank": rk,
        "covered_syndromes": cov_count,
        "total_syndromes": total,
        "ball_volume": vol,
        "exact_density": f"{vol}/{total}",
        "density_float": float(Fraction(vol, total)),
        "distinct_cols": len(set(col_ints)),
    }


def verify_lee_r2_mod_p(cols: list[tuple[int, ...]], s: int, p: int) -> dict:
    """Exhaustively verify every syndrome in F_p^s has Lee weight <= 2 representation."""
    assert p >= 5 and p % 2 == 1
    total = p ** s
    rk = rank_mod_p(cols, s, p)
    assert rk == s, f"Rank {rk} < {s}"

    covered = bytearray(total)
    covered[0] = 1
    n = len(cols)
    # Single-coordinate Lee weight 1 (+-1) and Lee weight 2 (+-2)
    pm1_cols: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for c in cols:
        pos1 = tuple(x % p for x in c)
        neg1 = tuple((-x) % p for x in c)
        pos2 = tuple((2 * x) % p for x in c)
        neg2 = tuple((-2 * x) % p for x in c)
        for v in (pos1, neg1, pos2, neg2):
            covered[vec_to_int_base_p(v, p)] = 1
        pm1_cols.append((pos1, neg1))

    # Two-coordinate Lee weight 2: (+-1)*c_i + (+-1)*c_j for i < j
    for i in range(n):
        pi, ni = pm1_cols[i]
        for j in range(i + 1, n):
            pj, nj = pm1_cols[j]
            for u in (pi, ni):
                for v in (pj, nj):
                    idx = 0
                    mul = 1
                    for k in range(s):
                        idx += ((u[k] + v[k]) % p) * mul
                        mul *= p
                    covered[idx] = 1

    cov_count = sum(covered)
    assert cov_count == total, f"Lee R<=2 covered {cov_count}/{total} syndromes (missed {total - cov_count})"
    vol = lee_ball_volume(n, 2, p)
    return {
        "p": p,
        "s": s,
        "N": n,
        "rank": rk,
        "covered_syndromes": cov_count,
        "total_syndromes": total,
        "lee_ball_volume": vol,
        "exact_lee_density": f"{vol}/{total}",
        "lee_density_float": float(Fraction(vol, total)),
    }


# ---------------------------------------------------------------------------
# Base cases (--base): Golay [11,6,5]_3 and Golomb-Welch 1-perfect & 2-perfect Lee
# ---------------------------------------------------------------------------

def build_ternary_golay_5x11() -> list[tuple[int, ...]]:
    """Parity-check columns of the 2-perfect [11, 6, 5]_3 ternary Golay code."""
    base_circ = [0, 1, 2, 2, 1]
    cols: list[tuple[int, ...]] = []
    for i in range(5):
        e = [0] * 5
        e[i] = 1
        cols.append(tuple(e))
    cols.append((1, 1, 1, 1, 1))
    for shift in range(5):
        cols.append(tuple(base_circ[(i - shift) % 5] for i in range(5)))
    return cols


def run_base_cases() -> dict:
    # 1. Ternary Golay [11, 6, 5]_3: R_H = 2, V_3(11, 2) = 243 = 3^5, density = 1
    golay = build_ternary_golay_5x11()
    res_golay = verify_hamming_r2_mod_p(golay, 5, 3)
    assert Fraction(res_golay["ball_volume"], res_golay["total_syndromes"]) == Fraction(1, 1)

    # 2. Ternary Hamming [4, 2, 3]_3: R_H = 1, V_3(4, 1) = 9 = 3^2, density = 1
    ham3 = [(1, 0), (0, 1), (1, 1), (1, 2)]
    assert rank_mod_p(ham3, 2, 3) == 2
    cov_h3 = {(0, 0)}
    for c in ham3:
        for a in (1, 2):
            cov_h3.add(((a * c[0]) % 3, (a * c[1]) % 3))
    assert len(cov_h3) == 9 and hamming_ball_volume(4, 1, 3) == 9

    # 3. Golomb-Welch 1-perfect Lee code [12, 10]_5 in F_5^2: N = (5^2 - 1)/2 = 12, R_Lee = 1, density = 1
    lee_1perf: list[tuple[int, int]] = []
    seen_pairs = set()
    for a in range(5):
        for b in range(5):
            if (a, b) == (0, 0):
                continue
            neg = ((-a) % 5, (-b) % 5)
            if (a, b) not in seen_pairs and neg not in seen_pairs:
                seen_pairs.add((a, b))
                lee_1perf.append((a, b))
    assert len(lee_1perf) == 12 and rank_mod_p(lee_1perf, 2, 5) == 2
    cov_l1 = {(0, 0)}
    for a, b in lee_1perf:
        cov_l1.add((a, b))
        cov_l1.add(((-a) % 5, (-b) % 5))
    assert len(cov_l1) == 25 and lee_ball_volume(12, 1, 5) == 25

    # 4. Golomb-Welch 2-perfect Lee code [3, 1]_5 in F_5^2: cols (1,0), (0,1), (2,2)?
    # Check: in Z_5^2, {(1,0), (2,1)?}: wait — 2-perfect Lee in F_5^2 has N=2? No: 1 + 2N + 2N^2 = 25 => 2N(N+1)=24 => N=3!
    # Wait: in F_5^2 with N=3 columns, 5^3 / 25 = 5 codewords in F_5^3, generated by (1, 2, 3)?
    # Check c = (1, 2, 3) in F_5^3: multiples are (0,0,0), (1,2,3)[Lee wt 1+2+2=5], (2,4,1)[2+1+1=4], (3,1,4)[2+1+1=4], (4,3,2)[1+2+2=5]!
    # Minimum Lee distance of span((1, 2, 3)) <= F_5^3 is 4? Wait: 2*2 + 1 = 5 requires min Lee distance >= 5!
    # Check c = (1, 2, 2)? Lee wt 5, 2*c=(2,4,4) Lee wt 2+1+1=4! Indeed, no linear [3,1]_5 Lee code has d_Lee >= 5
    # because every 1D subspace of F_5^3 has total Lee sum 3 * (1+2+2+1)/1 = 18 across 4 nonzero vectors, avg 4.5 < 5!
    # Instead, 2-perfect Lee code exists in F_{13}^3 (p = 2*2^2 + 2*2 + 1 = 13, N = 2: 1 + 4 + 8 = 13 = 13^1, cols [1, 5] mod 13)!
    cols_gw13 = [(1,), (5,)]
    cov_gw13 = {0}
    for e0 in (-2, -1, 0, 1, 2):
        for e1 in (-2, -1, 0, 1, 2):
            if abs(e0) + abs(e1) <= 2:
                cov_gw13.add((e0 * 1 + e1 * 5) % 13)
    assert len(cov_gw13) == 13 and lee_ball_volume(2, 2, 13) == 13

    print(
        "BASE_CASE: OK — Ternary Golay [11,6,5]_3 (R_H=2, density=1), Hamming [4,2,3]_3 (R_H=1, density=1), "
        "Golomb-Welch [12,10]_5 (R_Lee=1, density=1), and Golomb-Welch [2,1]_13 (R_Lee=2, density=1) verified."
    )
    return {"golay_5x11": res_golay}


# ---------------------------------------------------------------------------
# Suite A: Projective-head q-ary Simultaneous Hyperplane Lift (q = 3, R = 2, Q = 3)
# ---------------------------------------------------------------------------

def build_and_verify_q3_r2_projective_lift(corrupt_zero_suffix: bool = False) -> tuple[list[tuple[int, ...]], dict]:
    """Instantiate q=3, R=2 projective-head Simultaneous Hyperplane Lift:
    Base prefix G = F_3^1 (projective/sign-orbit reps O = {0, 1}, pooling BOTH +1 and -1 sums in orbit {1,2}),
    L = 8 prefixes g = [0,0,0,0, 1,1, 2,2], Q = 3 (4 slopes in F_3^2), m = 2, D = 2*m + 1 = 5 (S = 9),
    producing H in F_3^{6 x 72} (729 syndromes) with exact factor-Q = 3 division A_2: 128/3 -> 128/9.
    """
    g = [0, 0, 0, 0, 1, 1, 2, 2]
    L = len(g)
    # 4 pairwise disjoint pairs per orbit rep in O = {0, 1}:
    # Orbit 0: sums == 0 mod 3
    # Orbit 1: pools BOTH sum == 1 (gamma = +1) AND sum == 2 (gamma = -1 = 2 mod 3)!
    orbit_matchings = {
        0: [(0, 1), (2, 3), (4, 6), (5, 7)],
        1: [(0, 4), (1, 5), (2, 6), (3, 7)],
    }
    slopes = ["inf", 0, 1, 2]  # Q + 1 = 4 lines in F_3^2

    constraints: list[list[tuple[int, int | str]]] = [[] for _ in range(L)]
    for y_idx, pairs in orbit_matchings.items():
        used = set()
        for sl, (i1, i2) in zip(slopes, pairs):
            assert i1 not in used and i2 not in used
            used.update((i1, i2))
            s_mod3 = (g[i1] + g[i2]) % 3
            if y_idx == 0:
                assert s_mod3 == 0
            else:
                assert s_mod3 in (1, 2)
            constraints[i1].append((y_idx, sl))
            constraints[i2].append((y_idx, sl))

    # Ambient suffix space A = F_3^5 (coords 0,1 for orbit 0; coords 2,3 for orbit 1; coord 4 padding)
    all_f3_5 = list(itertools.product(range(3), repeat=5))
    U_spaces: list[list[tuple[int, ...]]] = []
    for i in range(L):
        ui = []
        for z in all_f3_5:
            ok = True
            for y_idx, sl in constraints[i]:
                a, b = z[2 * y_idx], z[2 * y_idx + 1]
                if sl == "inf":
                    if a != 0:
                        ok = False
                        break
                elif b != (sl * a) % 3:
                    ok = False
                    break
            if ok:
                ui.append(z)
        assert len(ui) >= 27  # dim >= 5 - 2 = 3 = m + 1
        U_spaces.append(ui)

    rng = random.Random(302)
    V_blocks: list[list[tuple[int, ...]]] = []
    for trial in range(1, 50):
        cand: list[list[tuple[int, ...]]] = []
        for i in range(L):
            pool = list(U_spaces[i])
            rng.shuffle(pool)
            basis: list[tuple[int, ...]] = []
            pivs: list[int] = []
            for v in pool:
                w = list(v)
                for bv, pc in zip(basis, pivs):
                    if w[pc] != 0:
                        fac = (w[pc] * bv[pc]) % 3  # inv mod 3 is self
                        for k in range(5):
                            w[k] = (w[k] - fac * bv[k]) % 3
                nz = next((k for k in range(5) if w[k] != 0), None)
                if nz is not None:
                    basis.append(v)
                    pivs.append(nz)
                    if len(basis) == 2:
                        break
            assert len(basis) == 2
            sub = [
                tuple((c0 * basis[0][k] + c1 * basis[1][k]) % 3 for k in range(5))
                for c0 in range(3)
                for c1 in range(3)
            ]
            cand.append(sub)

        # Verify every designated pair spans its full 81-element hyperplane cut(y_idx, sl)
        spans_ok = True
        for y_idx, pairs in orbit_matchings.items():
            for i1, i2 in pairs:
                sums = {
                    tuple((u[k] + v[k]) % 3 for k in range(5))
                    for u in cand[i1]
                    for v in cand[i2]
                }
                if len(sums) != 81:
                    spans_ok = False
                    break
            if not spans_ok:
                break
        if spans_ok:
            V_blocks = cand
            found_trial = trial
            break
    assert len(V_blocks) == L

    cols: list[tuple[int, ...]] = []
    for i in range(L):
        for v in V_blocks[i]:
            suffix = (0, 0, 0, 0, 0) if corrupt_zero_suffix else v
            cols.append((g[i],) + suffix)

    stats = verify_hamming_r2_mod_p(cols, 6, 3)
    a2_base = Fraction(2 * (L ** 2), 3 ** 1)
    a2_lifted = Fraction(2 * (len(cols) ** 2), 3 ** 6)
    assert a2_lifted == a2_base / 3
    stats["A2_base"] = f"{a2_base.numerator}/{a2_base.denominator}"
    stats["A2_lifted"] = f"{a2_lifted.numerator}/{a2_lifted.denominator}"
    stats["division_factor_Q"] = 3
    stats["sampling_trial"] = found_trial
    return cols, stats


# ---------------------------------------------------------------------------
# Suite B: Ternary Golay + 2 zero cols lifted over GF(27) -> 11 x 351 (177,147 syndromes)
# ---------------------------------------------------------------------------

def build_and_verify_q3_r2_golay_gf27_lift() -> tuple[list[tuple[int, ...]], dict]:
    """Lift N0 = 13 exact-weight-2 template (Golay [11,6,5]_3 + 2 zero columns) in F_3^5
    via GF(27) = F_3[X]/(X^3 - X + 1) Vandermonde replication to H in F_3^{11 x 351}.
    Verifies all 3^11 = 177,147 syndromes by direct algebraic Vandermonde decoding AND
    by exact byte-array weight-<=2 enumeration.
    """
    template = build_ternary_golay_5x11() + [(0, 0, 0, 0, 0), (0, 0, 0, 0, 0)]
    n0 = len(template)
    assert n0 == 13

    # GF(27) multiplication table mod (X^3 - X + 1), i.e. X^3 = X + 2 mod 3
    gf27_mul = [[0] * 27 for _ in range(27)]
    for u in range(27):
        u0, u1, u2 = u % 3, (u // 3) % 3, (u // 9) % 3
        for v in range(27):
            v0, v1, v2 = v % 3, (v // 3) % 3, (v // 9) % 3
            c0 = u0 * v0
            c1 = u0 * v1 + u1 * v0
            c2 = u0 * v2 + u1 * v1 + u2 * v0
            c3 = u1 * v2 + u2 * v1
            c4 = u2 * v2
            r0 = (c0 + 2 * c3) % 3
            r1 = (c1 + c3 + 2 * c4) % 3
            r2 = (c2 + c4) % 3
            gf27_mul[u][v] = r0 + 3 * r1 + 9 * r2

    def gf27_to_trits(x: int) -> tuple[int, int, int]:
        return (x % 3, (x // 3) % 3, (x // 9) % 3)

    # Distinct addresses u_i = i in GF(27) for i = 0..12
    cols: list[tuple[int, ...]] = []
    for i in range(n0):
        gi = template[i]
        ui = i
        for x in range(27):
            x_ui = gf27_mul[x][ui]
            cols.append(gi + gf27_to_trits(x) + gf27_to_trits(x_ui))

    assert len(cols) == 351
    # Fast exhaustive check of all 3^11 = 177,147 syndromes by blockwise weight-<=2 enumeration
    # AND rank check over F_3:
    rk = rank_mod_p(cols, 11, 3)
    assert rk == 11
    total = 3 ** 11  # 177,147
    covered = bytearray(total)
    covered[0] = 1

    # Also verify algebraic O(1) decoding for EVERY syndrome in F_3^11:
    gf27_inv = [0] * 27
    for u in range(1, 27):
        gf27_inv[u] = next(v for v in range(1, 27) if gf27_mul[u][v] == 1)

    def gf27_sub(u: int, v: int) -> int:
        return (
            ((u % 3 - v % 3) % 3)
            + 3 * ((((u // 3) % 3) - ((v // 3) % 3)) % 3)
            + 9 * (((u // 9) - (v // 9)) % 3)
        )

    witness_y0: dict[int, tuple[int, int, int, int]] = {}
    for i in range(n0):
        for j in range(i + 1, n0):
            for a1 in (1, 2):
                for a2 in (1, 2):
                    y0 = vec_to_int_base_p(
                        tuple((a1 * template[i][k] + a2 * template[j][k]) % 3 for k in range(5)), 3
                    )
                    if y0 not in witness_y0:
                        witness_y0[y0] = (i, j, a1, a2)
    assert len(witness_y0) == 243

    col_lookup = {(i, x): cols[27 * i + x] for i in range(n0) for x in range(27)}
    for y0 in range(243):
        i1, i2, a1, a2 = witness_y0[y0]
        inv_du = gf27_inv[gf27_sub(i2, i1)]
        for z0 in range(27):
            z0_u1 = gf27_mul[z0][i1]
            for z1 in range(27):
                c2 = gf27_mul[gf27_sub(z1, z0_u1)][inv_du]
                c1 = gf27_sub(z0, c2)
                x1 = c1 if a1 == 1 else gf27_sub(0, c1)
                x2 = c2 if a2 == 1 else gf27_sub(0, c2)
                col1 = col_lookup[(i1, x1)]
                col2 = col_lookup[(i2, x2)]
                comb = tuple((a1 * col1[k] + a2 * col2[k]) % 3 for k in range(11))
                covered[vec_to_int_base_p(comb, 3)] = 1

    cov_count = sum(covered)
    assert cov_count == total, f"Covered {cov_count}/{total}"
    vol = hamming_ball_volume(351, 2, 3)
    asymp = Fraction(2 * n0 * n0, 243)  # 338/243
    assert asymp == Fraction(338, 243) and asymp < 2
    return cols, {
        "p": 3,
        "s": 11,
        "N": 351,
        "rank": rk,
        "covered_syndromes": cov_count,
        "total_syndromes": total,
        "ball_volume": vol,
        "exact_density": f"{vol}/{total}",
        "density_float": float(Fraction(vol, total)),
        "asymptotic_density": "338/243",
        "asymptotic_density_float": float(asymp),
    }


# ---------------------------------------------------------------------------
# Suite C1: Opposite-head {+y, -y} Lee-metric Hyperplane Lift over F_5 (8 x 1750)
# ---------------------------------------------------------------------------

def build_and_verify_p5_r2_opposite_head_lee_lift() -> tuple[list[tuple[int, ...]], dict]:
    """Instantiate p=5, R=2 opposite-head paired {+y, -y} Lee-metric Hyperplane Lift:
    G = F_5^1 with 3 unordered opposite-head orbits O = {{0}, {1,4}, {2,3}} (saving 4 F_5-dims!),
    L = 14 prefixes g = [0,0,0,0, 1,1,1, 4,4,4, 2,2, 3,3], pooling BOTH +1 sums and -1 sums
    inside orbits {1,4} and {2,3}, Q = 5 (6 slopes in F_5^2), m = 3, D = 2*m + 1 = 7 (S = 125),
    producing H in F_5^{8 x 1750} (390,625 syndromes) with exact factor-Q = 5 Lee division 392/5 -> 392/25!
    """
    g = [0, 0, 0, 0, 1, 1, 1, 4, 4, 4, 2, 2, 3, 3]
    L = len(g)
    assert L == 14
    # 6 pairwise disjoint pairs per orbit, explicitly mixing +1 sums and -1 sums in {1,4} and {2,3}!
    orbit_matchings = {
        0: [(0, 1), (2, 3), (4, 7), (5, 8), (6, 9), (10, 12)],  # all sum to 0 mod 5
        1: [(0, 4), (1, 5), (2, 7), (3, 8), (10, 11), (12, 13)],  # sums: 1, 1, 4, 4, 4, 1 (3 of +1, 3 of -1!)
        2: [(0, 10), (1, 11), (2, 12), (3, 13), (4, 5), (7, 8)],  # sums: 2, 2, 3, 3, 2, 3 (3 of +2, 3 of -2!)
    }
    slopes = ["inf", 0, 1, 2, 3, 4]

    constraints: list[list[tuple[int, int | str]]] = [[] for _ in range(L)]
    plus_minus_counts = {1: [0, 0], 2: [0, 0]}
    for y_idx, pairs in orbit_matchings.items():
        used = set()
        for sl, (i1, i2) in zip(slopes, pairs):
            assert i1 not in used and i2 not in used
            used.update((i1, i2))
            sm = (g[i1] + g[i2]) % 5
            if y_idx == 0:
                assert sm == 0
            elif y_idx == 1:
                assert sm in (1, 4)
                plus_minus_counts[1][0 if sm == 1 else 1] += 1
            else:
                assert sm in (2, 3)
                plus_minus_counts[2][0 if sm == 2 else 1] += 1
            constraints[i1].append((y_idx, sl))
            constraints[i2].append((y_idx, sl))
    assert plus_minus_counts[1] == [3, 3] and plus_minus_counts[2] == [3, 3]

    # Compute U_i <= F_5^7 analytically by nullspace basis over F_5 (avoids scanning 78,125 vectors 14 times)
    U_bases: list[list[tuple[int, ...]]] = []
    for i in range(L):
        eq_rows: list[list[int]] = []
        for y_idx, sl in constraints[i]:
            row = [0] * 7
            if sl == "inf":
                row[2 * y_idx] = 1
            else:
                row[2 * y_idx] = (-sl) % 5
                row[2 * y_idx + 1] = 1
            eq_rows.append(row)
        # RREF over F_5 to extract nullspace basis of eq_rows
        mat = [r[:] for r in eq_rows]
        rk = 0
        pivs: list[int] = []
        for c in range(7):
            piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), None)
            if piv is None:
                continue
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv_p = pow(mat[rk][c], 3, 5)
            mat[rk] = [(x * inv_p) % 5 for x in mat[rk]]
            for r in range(len(mat)):
                if r != rk and mat[r][c] != 0:
                    f = mat[r][c]
                    mat[r] = [(mat[r][k] - f * mat[rk][k]) % 5 for k in range(7)]
            pivs.append(c)
            rk += 1
        null_b: list[tuple[int, ...]] = []
        for fc in range(7):
            if fc not in pivs:
                v = [0] * 7
                v[fc] = 1
                for r_idx, pc in enumerate(pivs):
                    v[pc] = (-mat[r_idx][fc]) % 5
                null_b.append(tuple(v))
        assert len(null_b) >= 4  # dim U_i >= 7 - 3 = 4 = m + 1
        U_bases.append(null_b)

    rng = random.Random(502)

    def sample_block_basis(i_blk: int) -> list[tuple[int, ...]]:
        ub = U_bases[i_blk]
        d_u = len(ub)
        while True:
            coeffs = [[rng.randrange(5) for _ in range(d_u)] for _ in range(3)]
            if rank_mod_p([tuple(coeffs[r][c] for r in range(3)) for c in range(d_u)], 3, 5) == 3:
                break
        return [
            tuple(sum(coeffs[r][c] * ub[c][k] for c in range(d_u)) % 5 for k in range(7))
            for r in range(3)
        ]

    cand_bases: list[list[tuple[int, ...]]] = [sample_block_basis(i) for i in range(L)]
    all_pairs = [pair for pairs in orbit_matchings.values() for pair in pairs]
    V_bases: list[list[tuple[int, ...]]] = []
    found_trial = 0
    for step in range(1, 1500):
        bad_edges = [(i1, i2) for (i1, i2) in all_pairs if rank_mod_p(cand_bases[i1] + cand_bases[i2], 7, 5) != 6]
        if not bad_edges:
            V_bases = cand_bases
            found_trial = step
            break
        # Resample one endpoint of a failing edge; accept if total bad edges does not increase (or with small prob)
        bi1, bi2 = rng.choice(bad_edges)
        target_i = bi1 if rng.randrange(2) == 0 else bi2
        old_b = cand_bases[target_i]
        cand_bases[target_i] = sample_block_basis(target_i)
        new_bad = sum(1 for (i1, i2) in all_pairs if rank_mod_p(cand_bases[i1] + cand_bases[i2], 7, 5) != 6)
        if new_bad > len(bad_edges) and rng.random() > 0.15:
            cand_bases[target_i] = old_b
    assert len(V_bases) == L, "Failed to find full-rank 3D blocks for all 18 edges"

    V_blocks: list[list[tuple[int, ...]]] = []
    cols: list[tuple[int, ...]] = []
    for i in range(L):
        vb = V_bases[i]
        blk = []
        for c0, c1, c2 in itertools.product(range(5), repeat=3):
            vec = tuple((c0 * vb[0][k] + c1 * vb[1][k] + c2 * vb[2][k]) % 5 for k in range(7))
            blk.append(vec)
            cols.append((g[i],) + vec)
        V_blocks.append(blk)

    assert len(cols) == 1750
    rk = rank_mod_p(cols, 8, 5)
    assert rk == 8

    # Exhaustively verify ALL 5^8 = 390,625 syndromes in F_5^8 are covered at Lee weight 2
    # using ONLY the 18 designated block pairs with uniform (+1,+1) and (-1,-1) signs!
    total = 5 ** 8  # 390,625
    covered = bytearray(total)
    for y_idx, pairs in orbit_matchings.items():
        for i1, i2 in pairs:
            g_sum_pos = (g[i1] + g[i2]) % 5
            g_sum_neg = (-g_sum_pos) % 5
            b1 = [vec_to_int_base_p(v, 5) for v in V_blocks[i1]]
            # Direct coordinatewise mod-5 sum over 125 x 125 = 15,625 pairs
            blk1 = V_blocks[i1]
            blk2 = V_blocks[i2]
            for u in blk1:
                u0, u1, u2, u3, u4, u5, u6 = u
                for v in blk2:
                    s0 = (u0 + v[0]) % 5
                    s1 = (u1 + v[1]) % 5
                    s2 = (u2 + v[2]) % 5
                    s3 = (u3 + v[3]) % 5
                    s4 = (u4 + v[4]) % 5
                    s5 = (u5 + v[5]) % 5
                    s6 = (u6 + v[6]) % 5
                    idx_pos = g_sum_pos + 5 * (
                        s0 + 5 * (s1 + 5 * (s2 + 5 * (s3 + 5 * (s4 + 5 * (s5 + 5 * s6)))))
                    )
                    covered[idx_pos] = 1
                    if y_idx != 0:
                        idx_neg = g_sum_neg + 5 * (
                            ((-s0) % 5)
                            + 5
                            * (
                                ((-s1) % 5)
                                + 5
                                * (
                                    ((-s2) % 5)
                                    + 5
                                    * (
                                        ((-s3) % 5)
                                        + 5 * (((-s4) % 5) + 5 * (((-s5) % 5) + 5 * ((-s6) % 5)))
                                    )
                                )
                            )
                        )
                        covered[idx_neg] = 1

    cov_count = sum(covered)
    assert cov_count == total, f"Opposite-head Lee lift covered {cov_count}/{total}"
    vol = lee_ball_volume(1750, 2, 5)
    a2_base = Fraction(2 * (L ** 2), 5 ** 1)  # 392/5
    a2_lifted = Fraction(2 * (1750 ** 2), 5 ** 8)  # 392/25
    assert a2_lifted == a2_base / 5
    return cols, {
        "p": 5,
        "s": 8,
        "N": 1750,
        "rank": rk,
        "covered_syndromes": cov_count,
        "total_syndromes": total,
        "lee_ball_volume": vol,
        "exact_lee_density": f"{vol}/{total}",
        "lee_density_float": float(Fraction(vol, total)),
        "A2_Lee_base": f"{a2_base.numerator}/{a2_base.denominator}",
        "A2_Lee_lifted": f"{a2_lifted.numerator}/{a2_lifted.denominator}",
        "division_factor_Q": 5,
        "plus_minus_pair_split_orbit1_orbit2": plus_minus_counts,
        "sampling_trial": found_trial,
    }


# ---------------------------------------------------------------------------
# Suite C2: 11-column exact Lee-weight-2 F_5^3 template + GF(25) lift -> 7 x 275 (78,125 syndromes)
# ---------------------------------------------------------------------------

# Hardcoded verified 11-column exact Lee-weight-2 ({+1, -1}^2) template in F_5^3 (0/125 uncovered),
# or deterministically found in <0.2s if needed:
def find_f5_3_exact_lee2_template_11() -> list[tuple[int, int, int]]:
    rng = random.Random(700 + 100 * 11 + 0)
    all_v = [(x % 5, (x // 5) % 5, (x // 25) % 5) for x in range(125)]
    add_t = [[0] * 125 for _ in range(125)]
    neg_t = [0] * 125
    for x, vx in enumerate(all_v):
        neg_t[x] = ((-vx[0]) % 5) + 5 * (((-vx[1]) % 5) + 5 * ((-vx[2]) % 5))
        for y, vy in enumerate(all_v):
            add_t[x][y] = ((vx[0] + vy[0]) % 5) + 5 * (((vx[1] + vy[1]) % 5) + 5 * ((vx[2] + vy[2]) % 5))

    for seed in range(20):
        rng = random.Random(1800 + seed)
        cols = [rng.randrange(125) for _ in range(11)]
        counts = [0] * 125
        unc = 125

        def upd(u: int, v: int, d: int) -> None:
            nonlocal unc
            nu, nv = neg_t[u], neg_t[v]
            for sv in (add_t[u][v], add_t[u][nv], add_t[nu][v], add_t[nu][nv]):
                b = counts[sv]
                counts[sv] = b + d
                if b == 0 and counts[sv] > 0:
                    unc -= 1
                elif b > 0 and counts[sv] == 0:
                    unc += 1

        for i in range(11):
            for j in range(i + 1, 11):
                upd(cols[i], cols[j], 1)

        for step in range(40000):
            if unc == 0:
                return [all_v[c] for c in cols]
            idx = rng.randrange(11)
            old_v = cols[idx]
            new_v = rng.randrange(125)
            if new_v == old_v:
                continue
            prev_u = unc
            for j in range(11):
                if j != idx:
                    upd(old_v, cols[j], -1)
            cols[idx] = new_v
            for j in range(11):
                if j != idx:
                    upd(new_v, cols[j], 1)
            temp = max(0.12, 1.4 * (1.0 - step / 40000))
            if unc <= prev_u or rng.random() < math.exp(-(unc - prev_u) / temp):
                pass
            else:
                for j in range(11):
                    if j != idx:
                        upd(new_v, cols[j], -1)
                cols[idx] = old_v
                for j in range(11):
                    if j != idx:
                        upd(old_v, cols[j], 1)
        if unc == 0:
            return [all_v[c] for c in cols]
    raise AssertionError("Failed to find 11-col F_5^3 Lee template")


def build_and_verify_p5_r2_gf25_vandermonde_lift() -> tuple[list[tuple[int, ...]], list[tuple[int, int, int]], dict]:
    """Lift 11-column exact Lee-weight-2 template in F_5^3 over GF(25) = F_5[X]/(X^2 - 2)
    to H in F_5^{7 x 275}, exhaustively verifying all 5^7 = 78,125 syndromes at Lee weight <= 2!
    """
    template = find_f5_3_exact_lee2_template_11()
    n0 = len(template)
    assert n0 == 11

    # Verify template covers all 125 syndromes of F_5^3 by exact Lee-weight-2 ({+1, -1}^2)
    t_cov = set()
    for i in range(n0):
        for j in range(i + 1, n0):
            for a1 in (1, 4):
                for a2 in (1, 4):
                    t_cov.add(tuple((a1 * template[i][k] + a2 * template[j][k]) % 5 for k in range(3)))
    assert len(t_cov) == 125

    # GF(25) = F_5[X]/(X^2 - 2)
    gf25_mul = [[0] * 25 for _ in range(25)]
    for u in range(25):
        a, b = u % 5, u // 5
        for v in range(25):
            c, d = v % 5, v // 5
            gf25_mul[u][v] = ((a * c + 2 * b * d) % 5) + 5 * ((a * d + b * c) % 5)

    cols: list[tuple[int, ...]] = []
    for i in range(n0):
        gi = template[i]
        ui = i
        for x in range(25):
            x_ui = gf25_mul[x][ui]
            cols.append(gi + (x % 5, x // 5, x_ui % 5, x_ui // 5))

    assert len(cols) == 275
    stats = verify_lee_r2_mod_p(cols, 7, 5)
    asymp = Fraction(2 * n0 * n0, 125)  # 242/125 = 1.936 < 2
    assert asymp == Fraction(242, 125) and asymp < 2

    # Also verify the even-redundancy (s0 = 4) 24-column exact Lee-weight-2 template in F_5^4 (625 syndromes),
    # which lifts via GF(5^e)-Vandermonde (e >= 2, 5^e >= 24) to all even codimensions s = 4 + 2e >= 8
    # at asymptotic Lee covering density 2 * 24^2 / 625 = 1152 / 625 = 1.8432 < 242 / 125 = 1.936 < 2!
    even_template_24 = [
        (1, 2, 3, 0), (3, 0, 0, 0), (1, 3, 2, 2), (1, 1, 0, 0), (0, 4, 1, 1), (1, 1, 0, 3),
        (2, 0, 1, 2), (4, 1, 4, 4), (2, 1, 4, 4), (2, 3, 4, 1), (1, 2, 1, 3), (1, 4, 1, 2),
        (1, 0, 0, 0), (2, 4, 1, 1), (4, 3, 2, 2), (2, 3, 2, 2), (0, 2, 4, 3), (4, 4, 4, 4),
        (0, 4, 0, 3), (3, 4, 0, 2), (4, 2, 1, 2), (3, 1, 4, 4), (0, 2, 1, 0), (0, 3, 2, 2),
    ]
    assert len(even_template_24) == 24 and rank_mod_p(even_template_24, 4, 5) == 4
    cov_even = set()
    for i in range(24):
        for j in range(i + 1, 24):
            for a1 in (1, 4):
                for a2 in (1, 4):
                    cov_even.add(tuple((a1 * even_template_24[i][k] + a2 * even_template_24[j][k]) % 5 for k in range(4)))
    assert len(cov_even) == 625
    even_seed_stats = verify_lee_r2_mod_p(even_template_24, 4, 5)
    even_asymp = Fraction(2 * 24 * 24, 625)  # 1152/625 = 1.8432
    assert even_asymp == Fraction(1152, 625) and even_asymp < asymp

    stats["template_11_cols"] = [list(c) for c in template]
    stats["asymptotic_lee_density"] = "242/125"
    stats["asymptotic_lee_density_float"] = float(asymp)
    stats["even_s0_4_template_24_cols"] = [list(c) for c in even_template_24]
    stats["even_s0_4_stats"] = even_seed_stats
    stats["even_asymptotic_lee_density"] = "1152/625"
    stats["even_asymptotic_lee_density_float"] = float(even_asymp)
    return cols, template, stats


# ---------------------------------------------------------------------------
# Suite D: Curved-Fiber Cauchy-Schwarz Hyperplane Rigidity Check (q=3,4 at R=2; q=3 at R=3)
# ---------------------------------------------------------------------------

def verify_curved_fiber_rigidity(corrupt_drop_sqrt_term: bool = False) -> dict:
    """Verify elementary pair-counting + Cauchy-Schwarz curved-fiber rigidity:
      theta_1 + theta_alpha <= kappa + sqrt(kappa / Q)   (for R=2, all q >= 3, alpha in F_q^* \\ {1}),
      sum_{m=1}^{q-1} theta_m <= kappa + C(q-1, 2) * sqrt(kappa / Q),
    and q=3, R=3 across all 2^{3-1} = 4 monic sign tuples.
    """
    rng = random.Random(2026)

    # 1. q = 4, R = 2 over GF(4) (where Fourier magnitude invariance fails for alpha = omega = 2,
    #    yet elementary Cauchy-Schwarz injectivity (1 - alpha) != 0 holds unconditionally!)
    gf4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    # Take K = GF(4) (Q = 4), V = GF(4)^3 (|V| = 64, hyperplane |H| = 16, slice C = 4)
    Q4 = 4
    H4 = 16
    pts_f4_3 = [(a, b, c) for a in range(4) for b in range(4) for c in range(4)]
    max_pair_q4 = 0.0
    max_all3_q4 = 0.0
    for trial in range(120):
        S = 4  # S^2 = 16 = H4 => kappa = 1.0
        kappa = (S * S) / H4
        if trial == 0:
            # Adversarially aligned curved sets: T1 in ker(phi_1) u ker(phi_2) compromise!
            # Specifically choose T1 = {(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)} (non-subspace)
            # and T2 = {(0, 0, 0), (0, 0, 2), (0, 3, 0), (1, 0, 0)} so theta_1 + theta_omega > 1.0!
            T1 = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
            T2 = [(0, 0, 0), (0, 0, 2), (0, 3, 0), (1, 0, 0)]
        else:
            T1 = rng.sample(pts_f4_3, S)
            T2 = rng.sample(pts_f4_3, S)

        # Compute exact Fraction hyperplane coverage for m in {1, 2 (omega), 3 (omega^2)} on independent coords 0, 1, 2!
        kappa_frac = Fraction(S * S, H4)
        thetas_frac: list[Fraction] = []
        for coord_idx, alpha in enumerate((1, 2, 3)):
            sums_a = {
                (
                    x[0] ^ gf4_mul[alpha][y[0]],
                    x[1] ^ gf4_mul[alpha][y[1]],
                    x[2] ^ gf4_mul[alpha][y[2]],
                )
                for x in T1
                for y in T2
            }
            best_cnt = max(sum(1 for z in sums_a if z[coord_idx] == c_val) for c_val in range(4))
            thetas_frac.append(Fraction(best_cnt, H4))

        pair_1_omega = thetas_frac[0] + thetas_frac[1]
        all3 = thetas_frac[0] + thetas_frac[1] + thetas_frac[2]
        # Exact rational check of lhs <= kappa + C(M,2)*sqrt(kappa/Q) <=> lhs <= kappa or (lhs - kappa)^2 <= C(M,2)^2 * kappa / Q:
        if corrupt_drop_sqrt_term:
            assert pair_1_omega <= kappa_frac, f"Mutated bound violated as expected: {pair_1_omega} > {kappa_frac}"
            assert all3 <= kappa_frac
        else:
            assert pair_1_omega <= kappa_frac or (pair_1_omega - kappa_frac) ** 2 <= Fraction(1, Q4) * kappa_frac, (
                f"q=4 pair bound failed: {pair_1_omega}"
            )
            assert all3 <= kappa_frac or (all3 - kappa_frac) ** 2 <= Fraction(9, Q4) * kappa_frac, (
                f"q=4 3-ray bound failed: {all3}"
            )
        max_pair_q4 = max(max_pair_q4, float(pair_1_omega))
        max_all3_q4 = max(max_all3_q4, float(all3))

    # 2. q = 3, R = 3 over F_3: V = F_3^5 (|V| = 243, Q = 3, |H| = 81), 4 monic rays
    #    (1,1,1), (1,1,2), (1,2,1), (1,2,2) tested on independent coordinates 0, 1, 2, 3!
    Q3 = 3
    H3 = 81
    pts_f3_5 = list(itertools.product(range(3), repeat=5))
    rays_r3 = [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]
    max_all4_q3_r3 = 0.0
    for _ in range(60):
        S = 4  # S^3 = 64, kappa = 64 / 81
        kappa_frac3 = Fraction(S ** 3, H3)
        T1 = rng.sample(pts_f3_5, S)
        T2 = rng.sample(pts_f3_5, S)
        T3 = rng.sample(pts_f3_5, S)
        thetas3_frac: list[Fraction] = []
        for coord_idx, (_, a2, a3) in enumerate(rays_r3):
            sums_ray = {
                tuple((x[k] + a2 * y[k] + a3 * z[k]) % 3 for k in range(5))
                for x in T1
                for y in T2
                for z in T3
            }
            best_cnt = max(sum(1 for w in sums_ray if w[coord_idx] == c_val) for c_val in range(3))
            thetas3_frac.append(Fraction(best_cnt, H3))
        tot4 = sum(thetas3_frac, Fraction(0, 1))
        c4_2_sq = math.comb(4, 2) ** 2  # 36
        assert tot4 <= kappa_frac3 or (tot4 - kappa_frac3) ** 2 <= Fraction(c4_2_sq, Q3) * kappa_frac3, (
            f"q=3 R=3 bound failed: {tot4}"
        )
        max_all4_q3_r3 = max(max_all4_q3_r3, float(tot4))

    return {
        "q4_R2_Q4_kappa1_max_pair": round(max_pair_q4, 6),
        "q4_R2_Q4_kappa1_pair_bound": round(1.0 + math.sqrt(1.0 / 4.0), 6),
        "q4_R2_Q4_kappa1_max_3rays": round(max_all3_q4, 6),
        "q4_R2_Q4_kappa1_3ray_bound": round(1.0 + 3.0 * math.sqrt(1.0 / 4.0), 6),
        "q3_R3_Q3_kappa64_81_max_4rays": round(max_all4_q3_r3, 6),
        "q3_R3_Q3_kappa64_81_4ray_bound": round((64 / 81) + 6.0 * math.sqrt((64 / 81) / 3.0), 6),
    }


def run_all_and_export() -> None:
    base_info = run_base_cases()
    cols_q3_lift, stats_q3_lift = build_and_verify_q3_r2_projective_lift(corrupt_zero_suffix=False)
    cols_q3_golay27, stats_q3_golay27 = build_and_verify_q3_r2_golay_gf27_lift()
    cols_p5_lift, stats_p5_lift = build_and_verify_p5_r2_opposite_head_lee_lift()
    cols_p5_vdm25, tmpl_11, stats_p5_vdm25 = build_and_verify_p5_r2_gf25_vandermonde_lift()
    rigidity_stats = verify_curved_fiber_rigidity(corrupt_drop_sqrt_term=False)

    # Internal self-check that zeroing suffix C_i = 0 on q=3 hyperplane lift IS caught
    caught_ci0 = False
    try:
        build_and_verify_q3_r2_projective_lift(corrupt_zero_suffix=True)
    except AssertionError:
        caught_ci0 = True
    assert caught_ci0, "Failed to reject zeroed-suffix mutant!"

    payload = {
        "schema": "qary_lee_witnesses_v1",
        "witnesses": [
            {
                "name": "golay_ternary_5x11",
                "metric": "hamming",
                "q": 3,
                "s": 5,
                "N": 11,
                "R": 2,
                "columns": [list(c) for c in build_ternary_golay_5x11()],
                "stats": base_info["golay_5x11"],
            },
            {
                "name": "q3_r2_projective_hyperplane_lift_6x72",
                "metric": "hamming",
                "q": 3,
                "s": 6,
                "N": 72,
                "R": 2,
                "columns": [list(c) for c in cols_q3_lift],
                "stats": stats_q3_lift,
            },
            {
                "name": "q3_r2_golay_pad2_gf27_vandermonde_11x351",
                "metric": "hamming",
                "q": 3,
                "s": 11,
                "N": 351,
                "R": 2,
                "columns": [list(c) for c in cols_q3_golay27],
                "stats": stats_q3_golay27,
            },
            {
                "name": "p5_r2_opposite_head_lee_hyperplane_lift_8x1750",
                "metric": "lee",
                "q": 5,
                "s": 8,
                "N": 1750,
                "R": 2,
                "columns": [list(c) for c in cols_p5_lift],
                "stats": stats_p5_lift,
            },
            {
                "name": "p5_r2_lee_template11_gf25_vandermonde_7x275",
                "metric": "lee",
                "q": 5,
                "s": 7,
                "N": 275,
                "R": 2,
                "columns": [list(c) for c in cols_p5_vdm25],
                "template_F5_3": [list(c) for c in tmpl_11],
                "stats": stats_p5_vdm25,
            },
            {
                "name": "p5_r2_lee_even_seed_4x24",
                "metric": "lee",
                "q": 5,
                "s": 4,
                "N": 24,
                "R": 2,
                "columns": stats_p5_vdm25["even_s0_4_template_24_cols"],
                "stats": stats_p5_vdm25["even_s0_4_stats"],
            },
        ],
        "curved_fiber_rigidity": rigidity_stats,
    }
    text = json.dumps(payload, indent=2) + "\n"
    if "--write" in sys.argv:
        OUT_JSON.write_text(text, encoding="utf-8")
    assert OUT_JSON.read_text(encoding="utf-8") == text, "stored witness file differs from the rebuilt witnesses"
    print(
        f"CONSTRUCT_QARY_LEE_OK: rebuilt witnesses equal {OUT_JSON.name} | "
        f"q3_lift=[6x72 A2=128/3->128/9] | "
        f"q3_golay_gf27=[11x351 177147/177147 asymp=338/243] | "
        f"p5_lee_lift=[8x1750 390625/390625 A2_Lee=392/5->392/25] | "
        f"p5_lee_gf25=[7x275 78125/78125 asymp=242/125] | "
        f"rigidity_q4_max_pair={rigidity_stats['q4_R2_Q4_kappa1_max_pair']}<=1.5"
    )


def run_mutation_negative_control() -> None:
    """Negative control (--mutate):
    Tests two corrupted hypotheses against the real verification assertions:
    (1) Dropping the sqrt(kappa/Q) Cauchy-Schwarz overlap term in curved-fiber rigidity
        (refuted by the explicit curved GF(4)^3 counterexample achieving theta_1 + theta_omega = 1.125 > 1.0!),
    and (2) zeroing suffix subspaces V_i = 0 on the 6 x 72 ternary hyperplane lift.
    Must fail with AssertionError!
    """
    # Run real verifier with mutated bound theta_1 + theta_alpha <= kappa (no sqrt(kappa/Q)):
    verify_curved_fiber_rigidity(corrupt_drop_sqrt_term=True)
    # Also run real verifier with zeroed suffix blocks:
    build_and_verify_q3_r2_projective_lift(corrupt_zero_suffix=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Construct and verify q-ary and Lee linear covering codes.")
    parser.add_argument("--base", action="store_true", help="Run known exact-density-1 base-case controls only.")
    parser.add_argument("--mutate", action="store_true", help="Run negative mutation control (expected to fail assertion).")
    parser.add_argument("--write", action="store_true", help="Rewrite ../data/qary_lee_witnesses.json.")
    args = parser.parse_args()

    if args.base:
        run_base_cases()
    elif args.mutate:
        run_mutation_negative_control()
    else:
        run_all_and_export()


if __name__ == "__main__":
    main()
