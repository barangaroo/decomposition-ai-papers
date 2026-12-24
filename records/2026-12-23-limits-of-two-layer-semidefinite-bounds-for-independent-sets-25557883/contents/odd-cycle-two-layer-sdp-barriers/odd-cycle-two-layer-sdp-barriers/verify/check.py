#!/usr/bin/env python3
"""
Exact verifier #1 (Python 3 standard library only: int and Fraction; no floating point). check_cpp.cpp is a C++ port of this file.
Verifies ALL FOUR certificates in certs/ from scratch with ZERO floating-point operations:
  1. Static AST audit asserting zero float literals, zero float() calls, zero math.cos/sqrt,
     and zero numpy/scipy imports anywhere in this verifier.
  2. Minimal-polynomial algebraic certification of all cos(2*pi*k/p) and cos(pi/p) brackets
     for p in {7, 9} via exact integer sign changes of P_7(x) = x^3+x^2-2x-1 and P_9(x) = x^3-3x+1.
  3. Theorem 3 (cert_theorem3_c7_3_h5_dual.json):
       - From-scratch exhaustive enumeration of ALL 1,796,859 independent sets (4,821 Aut-orbits,
         980 size-10 sets) and ALL 325,948 canonical colored 2-layer boxes (244,643,043 labeled
         colored boxes) of C_7^2 (zero external caches loaded!).
       - From-scratch construction of H_5(C_7^2) (60,760 vertices, 123,480 edges, 24 components:
         18 bipartite + 6 non-bipartite), exact BFS verification of ODD GIRTH = 21 on all 6
         non-bipartite components, and pure-integer verification of Z_7^2-Fourier embeddings.
       - Exhaustive exact-Fraction dual check of two-layer SDP + H_5 on C_7^3 (T=34) over all 16 global
         orbits, all 1D colored boxes, and all 325,948 canonical 2D colored boxes -> U <= 34.642.
       - Exact-Fraction primal check of uncolored planar LP on C_7^3 (T=34) -> LB >= 34.997 > U.
  4. Theorem 4 (cert_theorem4_c7_barriers.json) & Theorem 5 (cert_theorem5_c9_barriers.json):
       - For all 6 instances (C_7^{3,4,5}, C_9^{4,5,6}): verifies every 1D and 2D box directly
         from vertex coordinates, recomputes canonical Aut-orbits and Pascal profiles from scratch,
         verifies exact 1D/2D Pascal equalities (== 0), box-count caps, global Fourier PSD with
         exact cosine lower bounds, exact rational LDL^T (all pivots > 0) for BOTH 1D and 2D PSD
         matrices at r_p^{lo} < cos(pi/p), and exact objective > target_cap.
  5. Theorem 6 (cert_theorem6_c7_4_3d_slices.json):
       - Verifies every 3D vertex set R_i is an actual independent set in C_7^3, recomputes its
         17-entry 3D profile, verifies exact 3D-slice equalities (== 0), 3D cap <= 7/230, global
         Fourier PSD on C_7^4, explicit induced 1D & 2D Pascal equalities and caps at T=115, and
         exact objective > 115.

Usage:
  python3 check.py [cert_dir] [all|theorem3|theorem4|theorem5|theorem6]
Exit code 0 ONLY if every single assertion passes; non-zero on any failure.
"""
import sys as _sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import ast
import json
import sys
import time
from collections import deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path


# =========================================================================
# 0. Static Zero-Float Self-Audit & Exact Rational Helpers
# =========================================================================

def run_zero_float_self_audit():
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    banned_modules = {"numpy", "scipy", "mpmath", "decimal", "cmath"}
    banned_calls = {"float", "cos", "sin", "sqrt", "exp", "log"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Zero-float audit failed: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    raise AssertionError(f"Zero-float audit failed: banned import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                raise AssertionError(f"Zero-float audit failed: banned import from {node.module}")
        if isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
            if name in banned_calls:
                raise AssertionError(f"Zero-float audit failed: banned call {name}() at line {node.lineno}")


def _reject_json_float(s):
    raise AssertionError(f"Zero-float JSON audit failed: floating-point literal {s!r} encountered!")


def load_json_no_floats(path):
    return json.loads(path.read_text(), parse_float=_reject_json_float, parse_constant=_reject_json_float)


def pair_to_frac(pair):
    if not (isinstance(pair, list) and len(pair) == 2 and type(pair[0]) is int and type(pair[1]) is int):
        raise AssertionError(f"Malformed rational pair: {pair}")
    if pair[1] <= 0:
        raise AssertionError(f"Non-positive denominator in {pair}")
    return Fraction(pair[0], pair[1])


def frac_str(f, digits=8):
    """Exact decimal truncation string of Fraction f WITHOUT using float!"""
    neg = f < 0
    if neg:
        f = -f
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    whole, frac = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def orbit_size(profile):
    n = len(profile)
    nz = sum(1 for x in profile if x != 0)
    return factorial(n) * (2 ** nz) // prod(factorial(profile.count(v)) for v in set(profile))


def eval_poly(coeffs, x):
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def verify_cosine_brackets(p, bdict):
    """Verify minimal-polynomial sign changes certifying every cosine bracket in bdict."""
    if p == 7:
        # P_7(x) = x^3 + x^2 - 2x - 1 has unique simple roots in (-2,-1), (-1,0), (1,2)
        P7 = [-1, -2, 1, 1]
        assert eval_poly(P7, Fraction(-2)) < 0 and eval_poly(P7, Fraction(-1)) > 0
        assert eval_poly(P7, Fraction(0)) < 0 and eval_poly(P7, Fraction(2)) > 0
        raw_2pi = bdict["cos_2pi_k_over_7"]
        assert len(raw_2pi) == 4
        cos_2pi = [(pair_to_frac(lo), pair_to_frac(hi)) for lo, hi in raw_2pi]
        assert cos_2pi[0] == (Fraction(1), Fraction(1))
        # k=1 -> (1, 2), k=2 -> (-1, 0), k=3 -> (-2, -1)
        bounds = [(Fraction(1), Fraction(2)), (Fraction(-1), Fraction(0)), (Fraction(-2), Fraction(-1))]
        for k in (1, 2, 3):
            lo, hi = cos_2pi[k]
            assert lo <= hi
            a, b = 2 * lo, 2 * hi
            ilo, ihi = bounds[k - 1]
            assert ilo < a and b < ihi, f"p=7 k={k} bracket outside isolating interval"
            assert eval_poly(P7, a) * eval_poly(P7, b) < 0, f"p=7 k={k} no sign change"
        r_lo, r_hi = pair_to_frac(bdict["cos_pi_over_7"][0]), pair_to_frac(bdict["cos_pi_over_7"][1])
        assert r_lo <= r_hi
        # cos(pi/7) = -cos(6pi/7) -> -2*r_hi < 2*cos(6pi/7) < -2*r_lo inside (-2, -1)
        assert Fraction(-2) < -2 * r_hi and -2 * r_lo < Fraction(-1)
        assert eval_poly(P7, -2 * r_hi) * eval_poly(P7, -2 * r_lo) < 0, "p=7 cos(pi/7) bracket invalid"
        return cos_2pi, (r_lo, r_hi)
    elif p == 9:
        # P_9(x) = x^3 - 3x + 1 has unique simple roots in (-2,-1), (0,1), (1,2); cos(6pi/9) = -1/2
        P9 = [1, -3, 0, 1]
        assert eval_poly(P9, Fraction(-2)) < 0 and eval_poly(P9, Fraction(-1)) > 0
        assert eval_poly(P9, Fraction(0)) > 0 and eval_poly(P9, Fraction(1)) < 0 and eval_poly(P9, Fraction(2)) > 0
        raw_2pi = bdict["cos_2pi_k_over_9"]
        assert len(raw_2pi) == 5
        cos_2pi = [(pair_to_frac(lo), pair_to_frac(hi)) for lo, hi in raw_2pi]
        assert cos_2pi[0] == (Fraction(1), Fraction(1))
        assert cos_2pi[3] == (Fraction(-1, 2), Fraction(-1, 2))
        bounds = {1: (Fraction(1), Fraction(2)), 2: (Fraction(0), Fraction(1)), 4: (Fraction(-2), Fraction(-1))}
        for k, (ilo, ihi) in bounds.items():
            lo, hi = cos_2pi[k]
            assert lo <= hi
            a, b = 2 * lo, 2 * hi
            assert ilo < a and b < ihi, f"p=9 k={k} bracket outside isolating interval"
            assert eval_poly(P9, a) * eval_poly(P9, b) < 0, f"p=9 k={k} no sign change"
        r_lo, r_hi = pair_to_frac(bdict["cos_pi_over_9"][0]), pair_to_frac(bdict["cos_pi_over_9"][1])
        assert r_lo <= r_hi
        assert Fraction(-2) < -2 * r_hi and -2 * r_lo < Fraction(-1)
        assert eval_poly(P9, -2 * r_hi) * eval_poly(P9, -2 * r_lo) < 0, "p=9 cos(pi/9) bracket invalid"
        return cos_2pi, (r_lo, r_hi)
    else:
        raise AssertionError(f"Unsupported p={p}")


def build_fourier_mult(p, n):
    """Exact pure-integer DP for Fourier phase multiplicities in C_p^n."""
    rmax = (p - 1) // 2
    profiles = list(combinations_with_replacement(range(rmax + 1), n))
    allowed = [pr for pr in profiles if pr[-1] >= 2]
    nonzeros = profiles[1:]
    mult = []
    for q in nonzeros:
        states = {(): [1] + [0] * (p - 1)}
        for coord in q:
            nxt = {}
            for pref, cnts in states.items():
                for dist in range(rmax + 1):
                    key = tuple(sorted(pref + (dist,)))
                    bucket = nxt.get(key)
                    if bucket is None:
                        bucket = [0] * p
                        nxt[key] = bucket
                    steps = (0,) if dist == 0 else (dist, p - dist)
                    for step in steps:
                        shift = (coord * step) % p
                        for r in range(p):
                            if cnts[r]:
                                bucket[(r + shift) % p] += cnts[r]
            states = nxt
        row = []
        for pr in allowed:
            cnts = states[pr]
            row.append([cnts[0]] + [cnts[k] + cnts[p - k] for k in range(1, rmax + 1)])
        mult.append(row)
    return profiles, allowed, nonzeros, mult


def min_degree_order(M):
    d = len(M)
    adj = [set(j for j in range(d) if j != i and M[i][j] != 0) for i in range(d)]
    alive = set(range(d))
    order = []
    for _ in range(d):
        u = min(alive, key=lambda x: len(adj[x]))
        order.append(u)
        alive.remove(u)
        nbrs = list(adj[u] & alive)
        for v in nbrs:
            adj[v].discard(u)
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                adj[nbrs[i]].add(nbrs[j])
                adj[nbrs[j]].add(nbrs[i])
    return order


def verify_ldlt_strictly_pd(M, label):
    """Exact rational LDL^T check (with minimum-degree symmetric permutation)."""
    d = len(M)
    assert d > 0, f"{label}: empty matrix"
    for i in range(d):
        for j in range(i + 1, d):
            assert M[i][j] == M[j][i], f"{label}: asymmetric at ({i},{j})"
    ord_ = min_degree_order(M)
    A = [[M[ord_[i]][ord_[j]] for j in range(d)] for i in range(d)]
    min_piv = None
    for k in range(d):
        piv = A[k][k]
        if piv <= 0:
            raise AssertionError(f"{label}: LDL^T failed at step {k}, pivot={frac_str(piv, 12)} <= 0")
        if min_piv is None or piv < min_piv:
            min_piv = piv
        for i in range(k + 1, d):
            if A[i][k] == 0:
                continue
            fac = A[i][k] / piv
            for j in range(i, d):
                if A[k][j] != 0:
                    A[i][j] -= fac * A[k][j]
                    A[j][i] = A[i][j]
    return min_piv


# =========================================================================
# 1. Canonicalization & From-Scratch C_7^2 Enumeration
# =========================================================================

def canonical_1d(pts, p):
    if not pts:
        return 0
    mask = 0
    for x in pts:
        assert isinstance(x, int) and 0 <= x < p
        assert not ((mask >> x) & 1), "Duplicate vertex in 1D layer"
        mask |= 1 << x
    full = (1 << p) - 1
    assert not (mask & (((mask << 1) | (mask >> (p - 1))) & full)), "Non-independent 1D layer"
    def rot(v, s): return ((v << s) | (v >> (p - s))) & full
    def refl(v):
        out = 0
        for i in range(p):
            if (v >> i) & 1: out |= 1 << ((p - i) % p)
        return out
    best = 1 << p
    for base in (mask, refl(mask)):
        for s in range(p):
            v = rot(base, s)
            if v < best: best = v
    return best


def verify_and_profile_1d_box(A, B, p):
    """Verify disjointness, independence of A U B in C_p, return (L1_vec, cA, cB)."""
    rmax = (p - 1) // 2
    sA, sB = set(A), set(B)
    assert len(sA) == len(A) and len(sB) == len(B), "Duplicate vertex in 1D box"
    assert not (sA & sB), "1D box layers overlap"
    for x in A + B:
        assert type(x) is int and 0 <= x < p
    U = A + B
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            d = min((U[i] - U[j]) % p, (U[j] - U[i]) % p)
            assert d >= 2, f"1D box not independent: {U[i]} adj {U[j]}"
    h_in = [0] * (rmax - 1)
    h_ex = [0] * (rmax - 1)
    for L in (A, B):
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                d = min((L[i] - L[j]) % p, (L[j] - L[i]) % p)
                h_in[d - 2] += 1
    for a in A:
        for b in B:
            d = min((a - b) % p, (b - a) % p)
            h_ex[d - 2] += 1
    cA = canonical_1d(A, p)
    cB = canonical_1d(B, p)
    return [len(A) + len(B)] + h_in + h_ex, cA, cB


def canonical_2d(pts, p):
    if not pts:
        return (0,) * p
    rows = [0] * p
    rows_t = [0] * p
    for r, c in pts:
        rows[r] |= 1 << c
        rows_t[c] |= 1 << r
    full = (1 << p) - 1
    def rot(m, s): return ((m << s) | (m >> (p - s))) & full
    def refl(m):
        out = 0
        for i in range(p):
            if (m >> i) & 1: out |= 1 << ((p - i) % p)
        return out
    best = None
    for src in (rows, rows_t):
        for s in range(p):
            for col_t in ([rot(m, s) for m in src], [rot(refl(m), s) for m in src]):
                for rs in range(p):
                    for step in (1, p - 1):
                        cand = tuple(col_t[(rs + step * i) % p] for i in range(p))
                        if best is None or cand < best:
                            best = cand
    return best


def verify_and_profile_2d_box(A, B, p, pair2_idx):
    """Verify disjointness & independence of A U B in C_p^2; return (L2_vec, hA, hB, cA, cB)."""
    np2 = len(pair2_idx)
    pA = []
    for pt in A:
        assert isinstance(pt, list) and len(pt) == 2 and type(pt[0]) is int and type(pt[1]) is int
        pA.append((pt[0], pt[1]))
    pB = []
    for pt in B:
        assert isinstance(pt, list) and len(pt) == 2 and type(pt[0]) is int and type(pt[1]) is int
        pB.append((pt[0], pt[1]))
    sA, sB = set(pA), set(pB)
    assert len(sA) == len(pA) and len(sB) == len(pB), "Duplicate vertex in 2D box"
    assert not (sA & sB), "2D box layers overlap"
    for r, c in pA + pB:
        assert 0 <= r < p and 0 <= c < p, f"Out of range vertex ({r},{c})"
    U = pA + pB
    for i in range(len(U)):
        r1, c1 = U[i]
        for j in range(i + 1, len(U)):
            r2, c2 = U[j]
            d1 = min((r1 - r2) % p, (r2 - r1) % p)
            d2 = min((c1 - c2) % p, (c2 - c1) % p)
            assert max(d1, d2) >= 2, f"2D box not independent: {U[i]} adj {U[j]}"
    hA = [0] * np2
    hB = [0] * np2
    hE = [0] * np2
    for L, h_arr in ((pA, hA), (pB, hB)):
        for i in range(len(L)):
            r1, c1 = L[i]
            for j in range(i + 1, len(L)):
                r2, c2 = L[j]
                d1 = min((r1 - r2) % p, (r2 - r1) % p)
                d2 = min((c1 - c2) % p, (c2 - c1) % p)
                h_arr[pair2_idx[(d1, d2) if d1 <= d2 else (d2, d1)]] += 1
    for r1, c1 in pA:
        for r2, c2 in pB:
            d1 = min((r1 - r2) % p, (r2 - r1) % p)
            d2 = min((c1 - c2) % p, (c2 - c1) % p)
            hE[pair2_idx[(d1, d2) if d1 <= d2 else (d2, d1)]] += 1
    L2v = [len(pA) + len(pB)] + [hA[i] + hB[i] for i in range(np2)] + hE
    cA = canonical_2d(pA, p)
    cB = canonical_2d(pB, p)
    return L2v, hA, hB, cA, cB


def enumerate_c7_2d_orbits_from_scratch():
    """Exhaustive enumeration of ALL 4,821 Aut(C_7^2)-orbits of independent sets in C_7^2!
    Verifies total labeled uncolored sets = 1,796,859 and total labeled colored boxes = 244,643,043.
    """
    # Valid 1D row masks in C_7 (29 masks)
    row_masks = [m for m in range(128) if not (m & (((m << 1) | (m >> 6)) & 127))]
    assert len(row_masks) == 29
    # Compatibility between adjacent rows in C_7^2:
    # row m2 compatible with m1 iff m2 has no bit within +/-1 (mod 7) of any bit of m1!
    compat = {}
    for m1 in row_masks:
        blk = m1 | (((m1 << 1) | (m1 >> 6)) & 127) | (((m1 >> 1) | (m1 << 6)) & 127)
        compat[m1] = [m2 for m2 in row_masks if not (m2 & blk)]

    # Precompute 1D canonical rank for each row mask so we can break Aut(C_7) x cyclic-row symmetry!
    def c1(m):
        def rot(v, s): return ((v << s) | (v >> (7 - s))) & 127
        def refl(v):
            out = 0
            for i in range(7):
                if (v >> i) & 1: out |= 1 << ((7 - i) % 7)
            return out
        best = 128
        for base in (m, refl(m)):
            for s in range(7):
                v = rot(base, s)
                if v < best: best = v
        return best

    c1_map = {m: c1(m) for m in row_masks}
    c1_reps = sorted(set(c1_map.values()))  # 5 canonical 1D row masks!
    assert len(c1_reps) == 5

    # Precompute Aut(C_7) transforms of each row mask (14 transforms) for ultra-fast 2D canonicalization!
    def rot7(m, s): return ((m << s) | (m >> (7 - s))) & 127
    def refl7(m):
        out = 0
        for i in range(7):
            if (m >> i) & 1: out |= 1 << ((7 - i) % 7)
        return out
    row_t = [[0] * 128 for _ in range(14)]
    for m in range(128):
        rm = refl7(m)
        for s in range(7):
            row_t[s][m] = rot7(m, s)
            row_t[7 + s][m] = rot7(rm, s)

    def canon_rows(tup):
        # Compute transpose tuple
        tr = [0] * 7
        for r in range(7):
            m = tup[r]
            if m:
                for c in range(7):
                    if (m >> c) & 1:
                        tr[c] |= 1 << r
        best = tup
        for src in (tup, tuple(tr)):
            for ti in range(14):
                rt = row_t[ti]
                ct = (rt[src[0]], rt[src[1]], rt[src[2]], rt[src[3]], rt[src[4]], rt[src[5]], rt[src[6]])
                mmin = min(ct)
                if mmin > best[0]:
                    continue
                for rs in range(7):
                    if ct[rs] != mmin:
                        continue
                    c_fwd = (ct[rs], ct[(rs+1)%7], ct[(rs+2)%7], ct[(rs+3)%7], ct[(rs+4)%7], ct[(rs+5)%7], ct[(rs+6)%7])
                    if c_fwd < best:
                        best = c_fwd
                    c_bwd = (ct[rs], ct[(rs-1)%7], ct[(rs-2)%7], ct[(rs-3)%7], ct[(rs-4)%7], ct[(rs-5)%7], ct[(rs-6)%7])
                    if c_bwd < best:
                        best = c_bwd
        return best

    # Every Aut(C_7^2)-orbit has a representative where row 0 is in c1_reps AND c1(row_r) >= c1(row_0) for all r!
    # Filter compat tables per minimum c1 rank!
    orbits = set()
    for m0 in c1_reps:
        min_rank = m0  # c1(m0) == m0
        allowed_m = {m for m in row_masks if c1_map[m] >= min_rank}
        comp_sub = {m: [x for x in compat[m] if x in allowed_m] for m in allowed_m}
        comp_m0_set = set(comp_sub[m0])
        for m1 in comp_sub[m0]:
            for m2 in comp_sub[m1]:
                for m3 in comp_sub[m2]:
                    for m4 in comp_sub[m3]:
                        for m5 in comp_sub[m4]:
                            for m6 in comp_sub[m5]:
                                if m6 in comp_m0_set:
                                    orbits.add(canon_rows((m0, m1, m2, m3, m4, m5, m6)))

    assert len(orbits) == 4821, f"Expected 4821 orbits of C_7^2, got {len(orbits)}"

    # Verify exact orbit sizes sum to 1,796,859 (uncolored) and 244,643,043 (colored 2-layer boxes)
    # AND collect all 980 labeled size-10 sets!
    total_uncol = 0
    total_col = 0
    sets10 = set()
    orb_list = sorted(orbits)
    for tup in orb_list:
        sz = sum(bin(m).count("1") for m in tup)
        # Count distinct images under all 392 elements of Aut(C_7^2)
        tr = [0] * 7
        for r in range(7):
            m = tup[r]
            if m:
                for c in range(7):
                    if (m >> c) & 1:
                        tr[c] |= 1 << r
        imgs = set()
        for src in (tup, tuple(tr)):
            for ti in range(14):
                rt = row_t[ti]
                ct = (rt[src[0]], rt[src[1]], rt[src[2]], rt[src[3]], rt[src[4]], rt[src[5]], rt[src[6]])
                for rs in range(7):
                    imgs.add((ct[rs], ct[(rs+1)%7], ct[(rs+2)%7], ct[(rs+3)%7], ct[(rs+4)%7], ct[(rs+5)%7], ct[(rs+6)%7]))
                    imgs.add((ct[rs], ct[(rs-1)%7], ct[(rs-2)%7], ct[(rs-3)%7], ct[(rs-4)%7], ct[(rs-5)%7], ct[(rs-6)%7]))
        osz = len(imgs)
        total_uncol += osz
        total_col += osz * (1 << sz)
        if sz == 10:
            for im in imgs:
                bit = 0
                for r in range(7):
                    bit |= im[r] << (7 * r)
                sets10.add(bit)

    assert total_uncol == 1796859, f"Expected 1,796,859 uncolored sets, got {total_uncol}"
    assert total_col == 244643043, f"Expected 244,643,043 labeled colored boxes, got {total_col}"
    assert len(sets10) == 980, f"Expected 980 size-10 sets, got {len(sets10)}"
    return orb_list, sets10


# =========================================================================
# 2. Verify Certificate 1: Theorem 3 (C_7^3 H_5 Dual + Uncolored Primal)
# =========================================================================

def trans_canon_c7(m):
    pts = [(k // 7, k % 7) for k in range(49) if (m >> k) & 1]
    best = m
    best_sh = (0, 0)
    for dr in range(7):
        for dc in range(7):
            nm = 0
            for r, c in pts:
                nm |= 1 << (((r + dr) % 7) * 7 + ((c + dc) % 7))
            if nm < best:
                best = nm
                best_sh = (dr, dc)
    return best, best_sh


def verify_thm1(cert_path):
    t0 = time.time()
    cert = load_json_no_floats(cert_path)
    assert cert["p"] == 7 and cert["n"] == 3 and cert["target_cap"] == 34
    cos_2pi_7, (r7_lo, r7_hi) = verify_cosine_brackets(7, cert["cosine_brackets_p7"])

    # Step 1A: From-scratch enumeration of C_7^2 + H_5 graph + odd girth 21 + integer embeddings!
    orb_list, sets10 = enumerate_c7_2d_orbits_from_scratch()
    adj = {}
    n_edges = 0
    for T in sorted(sets10):
        bits = [1 << k for k in range(49) if (T >> k) & 1]
        for comb5 in combinations(bits, 5):
            A = sum(comb5)
            B = T ^ A
            if A < B:
                adj.setdefault(A, []).append(B)
                adj.setdefault(B, []).append(A)
                n_edges += 1
    assert len(adj) == 60760, f"Expected 60,760 H_5 vertices, got {len(adj)}"
    assert n_edges == 123480, f"Expected 123,480 H_5 edges, got {n_edges}"

    type_map = {(4704, True): 0, (2450, True): 1, (2352, False): 2, (1225, False): 3, (245, False): 4}
    vis = {}
    vert_comp = {}
    comp_counts = [0] * 5
    nb_comps_by_min = {}

    for v in sorted(adj):
        if v in vis:
            continue
        q = deque([v])
        vis[v] = 0
        nodes = [v]
        is_bip = True
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in vis:
                    vis[w] = 1 - vis[u]
                    q.append(w)
                    nodes.append(w)
                elif vis[w] == vis[u]:
                    is_bip = False
        ct = type_map[(len(nodes), is_bip)]
        comp_counts[ct] += 1
        for u in nodes:
            vert_comp[u] = ct
        if not is_bip:
            nb_comps_by_min[min(nodes)] = (ct, nodes)

    assert comp_counts == [4, 14, 2, 2, 2], f"Unexpected H_5 component counts: {comp_counts}"

    # Verify EXACT ODD GIRTH = 21 on all 6 non-bipartite components (checking 1 rep per Z_7^2-translation orbit!)
    # First verify Z_7^2 translation invariance of each non-bipartite component so checking 1 rep per orbit is 100% exhaustive!
    def shift_mask_c7(m, dr, dc):
        out = 0
        for k in range(49):
            if (m >> k) & 1:
                out |= 1 << ((((k // 7) + dr) % 7) * 7 + (((k % 7) + dc) % 7))
        return out

    for min_m, (ct, nodes) in nb_comps_by_min.items():
        node_set = set(nodes)
        reps = set()
        for u in nodes:
            can, _ = trans_canon_c7(u)
            reps.add(can)
        # Verify Z_7^2 translation invariance of component
        for r0 in reps:
            assert shift_mask_c7(r0, 1, 0) in node_set and shift_mask_c7(r0, 0, 1) in node_set
        odd_girth = None
        for src in reps:
            dist = {src: 0}
            dq = deque([src])
            best_local = None
            while dq:
                u = dq.popleft()
                du = dist[u]
                if best_local is not None and 2 * du + 1 >= best_local:
                    break
                for w in adj[u]:
                    if w not in dist:
                        dist[w] = du + 1
                        dq.append(w)
                    elif (dist[w] + du) % 2 == 0:
                        cyc = dist[w] + du + 1
                        if best_local is None or cyc < best_local:
                            best_local = cyc
            assert best_local is not None
            if odd_girth is None or best_local < odd_girth:
                odd_girth = best_local
        assert odd_girth == 21, f"Expected odd girth 21 for nb component {min_m}, got {odd_girth}"

    # Verify pure-integer Z_7^2-Fourier embeddings for all 6 non-bipartite components!
    h5c = cert["h5_embeddings"]
    expected_tnames = ["bip_4704", "bip_2450", "nb_2352", "nb_1225", "nb_245"]
    assert h5c["type_names"] == expected_tnames, f"Unexpected type_names: {h5c['type_names']}"
    omega = h5c["omega"]
    assert len(omega) == 7 and all(isinstance(p, list) and len(p) == 2 and type(p[0]) is int and type(p[1]) is int for p in omega)
    type_Mmax = [1, 1, 0, 0, 0]
    type_emax = [r7_hi - Fraction(1), r7_hi - Fraction(1), None, None, None]
    nb_list = h5c["nonbipartite_components"]
    assert len(nb_list) == 6
    seen_min = set()
    for nc in nb_list:
        mm = nc["min_node_mask"]
        assert type(mm) is int and mm in nb_comps_by_min and mm not in seen_min
        seen_min.add(mm)
        ct, nodes = nb_comps_by_min[mm]
        assert nc["comp_type"] == ct and nc["type_name"] == expected_tnames[ct] and nc["num_vertices"] == len(nodes)
        assert isinstance(nc["xi"], list) and len(nc["xi"]) == 2
        xi1, xi2 = nc["xi"]
        assert type(xi1) is int and type(xi2) is int and 0 <= xi1 < 7 and 0 <= xi2 < 7
        rep_vec_map = {}
        for item in nc["rep_vectors"]:
            assert isinstance(item, list) and len(item) == 3
            rm, rx, ry = item
            assert type(rm) is int and type(rx) is int and type(ry) is int
            assert rm not in rep_vec_map, "Duplicate rep_vectors entry"
            rep_vec_map[rm] = (rx, ry)
        assert len(rep_vec_map) == nc["num_z7_orbits"]
        vec_u = {}
        c_mmax = 0
        for u in nodes:
            can, (dr, dc) = trans_canon_c7(u)
            assert can in rep_vec_map, f"Missing Z_7^2 rep {can} in H_5 cert"
            rx, ry = rep_vec_map[can]
            pr, pc = (-dr) % 7, (-dc) % 7
            kk = (xi1 * pr + xi2 * pc) % 7
            cx, sy = omega[kk]
            vx = rx * cx - ry * sy
            vy = rx * sy + ry * cx
            n2 = vx * vx + vy * vy
            assert n2 > 0
            vec_u[u] = (vx, vy, n2)
            if n2 > c_mmax:
                c_mmax = n2
        assert c_mmax == nc["exact_M_max"], "M_max mismatch in H_5 cert"
        c_emax = None
        for u in nodes:
            vx1, vy1, n1 = vec_u[u]
            for w in adj[u]:
                if u < w:
                    vx2, vy2, n2 = vec_u[w]
                    val = r7_hi * Fraction(n1 + n2, 2) + Fraction(vx1 * vx2 + vy1 * vy2)
                    if c_emax is None or val > c_emax:
                        c_emax = val
        assert c_emax < 0, f"H_5 edge_max >= 0: {c_emax}"
        assert c_emax == pair_to_frac(nc["exact_edge_max"]), "edge_max mismatch in H_5 cert"
        if c_mmax > type_Mmax[ct]:
            type_Mmax[ct] = c_mmax
        if type_emax[ct] is None or c_emax > type_emax[ct]:
            type_emax[ct] = c_emax

    assert type_Mmax == h5c["type_M_max"]
    assert [pair_to_frac(x) for x in h5c["type_edge_max"]] == type_emax
    W_one_rat = r7_hi / 2
    W_both_rat = [type_emax[c] / Fraction(type_Mmax[c]) for c in range(5)]

    # Step 1B: Exhaustive EXACT dual verification of two-layer SDP + H_5 on C_7^3 (T=34)!
    dual = cert["two_layer_h5_dual"]
    y_rat = [pair_to_frac(v) for v in dual["y_fourier"]]
    a1_rat = [pair_to_frac(v) for v in dual["a1_1d"]]
    a2_rat = [pair_to_frac(v) for v in dual["a2_2d"]]
    c1_rat = pair_to_frac(dual["c1_cap"])
    c2_rat = pair_to_frac(dual["c2_cap"])
    mu_rat = [pair_to_frac(v) for v in dual["mu_h5"]]
    D_F = dual["gram_factor_denom"]
    G1 = dual["G1_int"]
    G2 = dual["G2_int"]
    assert isinstance(D_F, int) and D_F > 0
    assert all(v >= 0 for v in y_rat) and c1_rat >= 0 and c2_rat >= 0 and all(v >= 0 for v in mu_rat)
    assert len(a1_rat) == 5 and len(a2_rat) == 15 and len(mu_rat) == 5
    assert all(len(row) == 6 and all(isinstance(x, int) for x in row) for row in G1)
    assert all(len(row) == 18 and all(isinstance(x, int) for x in row) for row in G2)

    profiles, allowed, nonzeros, mult7 = build_fourier_mult(7, 3)
    N = len(allowed)
    allowed_idx = {pr: i for i, pr in enumerate(allowed)}
    assert len(y_rat) == len(nonzeros)

    # Exact E1 (5xN) & E2 (15xN) for n=3
    E1_rat = [[Fraction(0) for _ in range(N)] for _ in range(5)]
    for di, dval in enumerate((2, 3)):
        for j in range(2):
            E1_rat[1 + di][allowed_idx[tuple(sorted((0,)*(2-j)+(1,)*j+(dval,)))]] -= Fraction(comb(1, j))
            E1_rat[3 + di][allowed_idx[tuple(sorted((0,)*(1-j)+(1,)*(j+1)+(dval,)))]] -= Fraction(comb(1, j))
    pairs7 = [(a, b) for a in range(4) for b in range(a, 4) if b >= 2]
    p2_idx = {q: i for i, q in enumerate(pairs7)}
    E2_rat = [[Fraction(0) for _ in range(N)] for _ in range(15)]
    for qi, q in enumerate(pairs7):
        oq = orbit_size(q)
        E2_rat[1 + qi][allowed_idx[tuple(sorted(q + (0,)))]] -= Fraction(oq, 2)
        E2_rat[8 + qi][allowed_idx[tuple(sorted(q + (1,)))]] -= Fraction(oq, 2)

    # Check ALL N global f_pi dual inequalities with C_{q,pi}^{hi}!
    for pi in range(N):
        lhs = Fraction(orbit_size(allowed[pi]))
        for qi in range(len(nonzeros)):
            c_hi = sum(Fraction(mult7[qi][pi][kk]) * cos_2pi_7[kk][1] for kk in range(4))
            lhs += y_rat[qi] * c_hi
        for r in range(5):
            lhs -= E1_rat[r][pi] * a1_rat[r]
        for r in range(15):
            lhs -= E2_rat[r][pi] * a2_rat[r]
        assert lhs <= 0, f"Theorem 3 dual f_pi={pi} violated: {frac_str(lhs, 10)}"

    # Check ALL 1D colored boxes of C_7 from scratch!
    D_F2 = Fraction(D_F * D_F)
    n1_checked = 0
    for m in range(128):
        if m & (((m << 1) | (m >> 6)) & 127): continue
        pts = [i for i in range(7) if (m >> i) & 1]
        sz = len(pts)
        for hm in ([0] if sz == 0 else range(1 << (sz - 1))):
            A = [pts[i] for i in range(sz) if (hm >> i) & 1]
            B = [pts[i] for i in range(sz) if not ((hm >> i) & 1)]
            L1v, _, _ = verify_and_profile_1d_box(A, B, 7)
            pA = [0] * 6; pB = [0] * 6
            pA[len(A)] = 1; pB[len(B)] = 1
            for L, pvec in ((A, pA), (B, pB)):
                for i in range(len(L)):
                    for j in range(i + 1, len(L)):
                        d = min((L[i] - L[j]) % 7, (L[j] - L[i]) % 7)
                        pvec[4 + d - 2] += 1
            qterm = Fraction(0)
            for row in G1:
                uA = sum(row[k] * pA[k] for k in range(6))
                uB = sum(row[k] * pB[k] for k in range(6))
                qterm += r7_hi * Fraction(uA * uA + uB * uB, 2) + Fraction(uA * uB)
            qterm /= D_F2
            sl = c1_rat + sum(Fraction(L1v[r]) * a1_rat[r] for r in range(5)) - qterm
            assert sl >= 0, f"Theorem 3 dual 1D box violated: {frac_str(sl, 10)}"
            n1_checked += 1

    # Check ALL 325,948 canonical 2D colored boxes of C_7^2 (every half-mask of every one of 4,821 orbits!)
    # Put EVERYTHING over a single common integer denominator so checking all 304,193 unique boxes takes ~2s in pure int!
    # Compute the exact integer common denominator D_all of (c2_rat, a2_rat, mu_rat*W_one_rat, mu_rat*W_both_rat, r7_hi/(2*D_F^2), 1/D_F^2)!
    from math import gcd
    def lcm(a, b): return a * b // gcd(a, b)
    w_one_terms = [mu_rat[c] * W_one_rat for c in range(5)]
    w_both_terms = [mu_rat[c] * W_both_rat[c] for c in range(5)]
    r_half_df2 = r7_hi / (2 * D_F2)
    inv_df2 = Fraction(1) / D_F2
    all_fr = [c2_rat] + a2_rat + w_one_terms + w_both_terms + [r_half_df2, inv_df2]
    D_all = 1
    for fr in all_fr:
        D_all = lcm(D_all, fr.denominator)
    c2_I = int(c2_rat * D_all)
    a2_I = [int(x * D_all) for x in a2_rat]
    w1_I = [int(x * D_all) for x in w_one_terms]
    w2_I = [int(x * D_all) for x in w_both_terms]
    r_I = int(r_half_df2 * D_all)
    dot_I = int(inv_df2 * D_all)
    # Precompute pair distance table for 49x49 vertices of C_7^2!
    pd49 = [[-1] * 49 for _ in range(49)]
    for u in range(49):
        r1, c1 = divmod(u, 7)
        for v in range(49):
            r2, c2 = divmod(v, 7)
            d1 = min((r1 - r2) % 7, (r2 - r1) % 7)
            d2 = min((c1 - c2) % 7, (c2 - c1) % 7)
            if max(d1, d2) >= 2:
                pd49[u][v] = p2_idx[(d1, d2) if d1 <= d2 else (d2, d1)]

    # Check ALL 325,948 half-mask colorings across all 4,821 orbits (deduplicating identical (prof23, tag) in exact int)!
    n_boxes_total = 0
    seen_prof = set()
    min_sl_I = None
    # Pre-split G2 rows into nonzero indices for fast exact int evaluation
    G2_nz = [[(k, row[k]) for k in range(18) if row[k] != 0] for row in G2]
    for tup in orb_list:
        pts = [r * 7 + c for r in range(7) for c in range(7) if (tup[r] >> c) & 1]
        sz = len(pts)
        # Precompute local pair indices for this orbit
        loc_pd = [[pd49[pts[i]][pts[j]] for j in range(sz)] for i in range(sz)]
        masks = [0] if sz == 0 else range(1 << (sz - 1))
        for hm in masks:
            n_boxes_total += 1
            idxA = [i for i in range(sz) if (hm >> i) & 1]
            idxB = [i for i in range(sz) if not ((hm >> i) & 1)]
            sA, sB = len(idxA), len(idxB)
            # H_5 tag
            tag = -1
            if sA == 5 or sB == 5:
                mA = 0
                for i in idxA: mA |= 1 << pts[i]
                mB = 0
                for i in idxB: mB |= 1 << pts[i]
                cA = vert_comp.get(mA, -1) if sA == 5 else -1
                cB = vert_comp.get(mB, -1) if sB == 5 else -1
                if cA >= 0 and cB >= 0:
                    assert cA == cB
                    tag = 5 + cA
                elif cA >= 0:
                    tag = cA
                elif cB >= 0:
                    tag = cB
            hA = [0] * 7; hB = [0] * 7; hI = [0] * 7
            for a_i in range(sA):
                ia = idxA[a_i]
                row_pd = loc_pd[ia]
                for a_j in range(a_i + 1, sA):
                    hA[row_pd[idxA[a_j]]] += 1
            for b_i in range(sB):
                ib = idxB[b_i]
                row_pd = loc_pd[ib]
                for b_j in range(b_i + 1, sB):
                    hB[row_pd[idxB[b_j]]] += 1
            for ia in idxA:
                row_pd = loc_pd[ia]
                for ib in idxB:
                    hI[row_pd[ib]] += 1
            if (sA, tuple(hA)) > (sB, tuple(hB)):
                key = (sB, sA, tuple(hB), tuple(hA), tuple(hI), tag)
            else:
                key = (sA, sB, tuple(hA), tuple(hB), tuple(hI), tag)
            if key in seen_prof:
                continue
            seen_prof.add(key)
            # Exact integer evaluation of dual slack * D_all!
            lin_I = c2_I + sz * a2_I[0]
            for q in range(7):
                lin_I += (hA[q] + hB[q]) * a2_I[1 + q] + hI[q] * a2_I[8 + q]
            if tag >= 5:
                lin_I -= w2_I[tag - 5]
            elif tag >= 0:
                lin_I -= w1_I[tag]
            pA = [0] * 11 + hA; pA[sA] = 1
            pB = [0] * 11 + hB; pB[sB] = 1
            s_sq = 0; s_dot = 0
            for nz_row in G2_nz:
                uA = 0; uB = 0
                for k, v in nz_row:
                    uA += v * pA[k]
                    uB += v * pB[k]
                s_sq += uA * uA + uB * uB
                s_dot += uA * uB
            sl_I = lin_I - r_I * s_sq - dot_I * s_dot
            if sl_I < 0:
                raise AssertionError(f"Theorem 3 dual 2D box violated! slack={frac_str(Fraction(sl_I, D_all), 10)}")
            if min_sl_I is None or sl_I < min_sl_I:
                min_sl_I = sl_I

    assert n_boxes_total == 325948, f"Expected 325,948 canonical boxes, got {n_boxes_total}"
    cap1_rat = Fraction(49, 34 * 4)
    cap2_rat = Fraction(7, 34 * 2)
    U_rat = Fraction(1) + sum(y_rat) + a1_rat[0] + a2_rat[0] + c1_rat * cap1_rat + c2_rat * cap2_rat
    assert U_rat == pair_to_frac(dual["certified_upper_bound"]), "Dual bound U mismatch"
    assert U_rat < Fraction(3465, 100), f"Dual U too large: {frac_str(U_rat)}"

    # Step 1C: Exact uncolored planar-slice primal lower bound on C_7^3 (T=34)!
    pr1 = cert["uncolored_primal"]
    assert pr1["p"] == 7 and pr1["n"] == 3 and pr1["target_cap"] == 34
    f_rat = [Fraction(0)] * N
    seen_pi = set()
    for item in pr1["f_weights"]:
        assert isinstance(item, list) and len(item) == 2 and type(item[0]) is int
        pi, wp = item
        w = pair_to_frac(wp)
        assert 0 <= pi < N and pi not in seen_pi and w >= 0
        seen_pi.add(pi)
        f_rat[pi] = w
    # Uncolored 1D (3 eqs) & 2D (8 eqs)
    E1u = [[Fraction(0) for _ in range(N)] for _ in range(3)]
    for di, dval in enumerate((2, 3)):
        for j in range(3):
            E1u[1 + di][allowed_idx[tuple(sorted((0,)*(2-j)+(1,)*j+(dval,)))]] -= Fraction(comb(2, j))
    E2u = [[Fraction(0) for _ in range(N)] for _ in range(8)]
    for qi, q in enumerate(pairs7):
        oq = orbit_size(q)
        for j in range(2):
            E2u[1 + qi][allowed_idx[tuple(sorted(q+(0,)*(1-j)+(1,)*j))]] -= Fraction(oq * comb(1, j), 2)

    # Check 1D uncolored profiles are actual valid 1D independent set profiles in C_7!
    valid_1d_uncol = set()
    for m in range(128):
        if m & (((m << 1) | (m >> 6)) & 127): continue
        pts = [i for i in range(7) if (m >> i) & 1]
        h = [0, 0]
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                d = min((pts[i] - pts[j]) % 7, (pts[j] - pts[i]) % 7)
                h[d - 2] += 1
        valid_1d_uncol.add((len(pts), h[0], h[1]))

    sum_z = Fraction(0)
    lhs1 = [Fraction(0)] * 3
    for item in pr1["z_1d_uncolored"]:
        prof = tuple(item["profile"])
        assert prof in valid_1d_uncol, f"Invalid 1D uncolored profile {prof}"
        w = pair_to_frac(item["weight"])
        assert w >= 0
        sum_z += w
        for r in range(3): lhs1[r] += Fraction(prof[r]) * w
    assert sum_z <= cap1_rat
    for r in range(3):
        rhs = Fraction(1 if r == 0 else 0) - sum(E1u[r][pi] * f_rat[pi] for pi in range(N))
        assert lhs1[r] == rhs, f"Uncolored 1D eq {r} mismatch"

    sum_x = Fraction(0)
    lhs2 = [Fraction(0)] * 8
    for item in pr1["x_2d_uncolored"]:
        pts = item["points"]
        L2v, hA, _, _, _ = verify_and_profile_2d_box(pts, [], 7, p2_idx)
        prof_calc = [len(pts)] + hA
        assert prof_calc == item["profile"], "Uncolored 2D profile mismatch"
        w = pair_to_frac(item["weight"])
        assert w >= 0
        sum_x += w
        for r in range(8): lhs2[r] += Fraction(prof_calc[r]) * w
    assert sum_x <= cap2_rat
    for r in range(8):
        rhs = Fraction(1 if r == 0 else 0) - sum(E2u[r][pi] * f_rat[pi] for pi in range(N))
        assert lhs2[r] == rhs, f"Uncolored 2D eq {r} mismatch"

    for qi in range(len(nonzeros)):
        s = Fraction(1)
        for pi in range(N):
            if f_rat[pi] == 0: continue
            c_lo = sum(Fraction(mult7[qi][pi][kk]) * cos_2pi_7[kk][0] for kk in range(4))
            s += f_rat[pi] * c_lo
        assert s >= 0, f"Theorem 3(3) Fourier qi={qi} violated"

    LB_uncol = Fraction(1) + sum(Fraction(orbit_size(allowed[pi])) * f_rat[pi] for pi in range(N))
    assert LB_uncol == pair_to_frac(pr1["certified_lower_bound"])
    assert LB_uncol > U_rat + Fraction(35, 100), "Strict separation failed"

    print(f"[VERIFIED] Theorem 3 (C_7^3, T=34): two-layer+H_5 dual U = {frac_str(U_rat)} < Uncolored LB = {frac_str(LB_uncol)} "
          f"(gap = -{frac_str(LB_uncol - U_rat)}, all 325,948 boxes & H_5 odd girth 21 checked in {int(time.time()-t0)}s)")


# =========================================================================
# 3. Verify Certificate 2A & 2B: Theorem 2 Primal Barriers (C_7^3,4,5 & C_9^4,5,6)
# =========================================================================

def verify_thm2_file(cert_path):
    t0 = time.time()
    cert = load_json_no_floats(cert_path)
    p = cert["p"]
    rmax = (p - 1) // 2
    bkey = f"cosine_brackets_p{p}"
    cos_2pi, (r_lo, r_hi) = verify_cosine_brackets(p, cert[bkey])
    pairs2 = [(a, b) for a in range(rmax + 1) for b in range(a, rmax + 1) if b >= 2]
    pair2_idx = {q: i for i, q in enumerate(pairs2)}
    np2 = len(pairs2)
    nd1 = rmax - 1
    n_eq1 = 1 + 2 * nd1
    n_eq2 = 1 + 2 * np2

    expected_sched = (
        [(7, 3, 34, "complete_aut_orbit"), (7, 4, 115, "complete_aut_orbit"), (7, 5, 401, "complete_aut_orbit")]
        if p == 7 else
        [(9, 4, 348, "complete_aut_orbit"), (9, 5, 1547, "hist_30x30"), (9, 6, 6784, "hist_30x30")]
    )
    assert len(cert["instances"]) == len(expected_sched), "Unexpected instance count in Theorems 4-5 cert"

    for inst_idx, inst in enumerate(cert["instances"]):
        assert inst["p"] == p
        n = inst["n"]
        target = inst["target_cap"]
        psd_mode = inst.get("psd_mode", "complete_aut_orbit")
        assert (p, n, target, psd_mode) == expected_sched[inst_idx], f"Unexpected Theorems 4-5 instance header {(p, n, target, psd_mode)}"
        profiles, allowed, nonzeros, mult = build_fourier_mult(p, n)
        N = len(allowed)
        allowed_idx = {pr: i for i, pr in enumerate(allowed)}
        k = n - 2

        f_rat = [Fraction(0)] * N
        seen_pi = set()
        for item in inst["f_weights"]:
            assert isinstance(item, list) and len(item) == 2 and type(item[0]) is int
            pi, wp = item
            w = pair_to_frac(wp)
            assert 0 <= pi < N and pi not in seen_pi and w >= 0
            seen_pi.add(pi)
            f_rat[pi] = w

        # Exact E1, E2
        E1_rat = [[Fraction(0) for _ in range(N)] for _ in range(n_eq1)]
        for di, dval in enumerate(range(2, rmax + 1)):
            for j in range(n - 1):
                E1_rat[1 + di][allowed_idx[tuple(sorted((0,)*(n-1-j)+(1,)*j+(dval,)))]] -= Fraction(comb(n-2, j))
                E1_rat[1 + nd1 + di][allowed_idx[tuple(sorted((0,)*(n-2-j)+(1,)*(j+1)+(dval,)))]] -= Fraction(comb(n-2, j))
        E2_rat = [[Fraction(0) for _ in range(N)] for _ in range(n_eq2)]
        for qi, q in enumerate(pairs2):
            oq = orbit_size(q)
            for j in range(k):
                E2_rat[1 + qi][allowed_idx[tuple(sorted(q+(0,)*(k-j)+(1,)*j))]] -= Fraction(oq * comb(k-1, j), 2)
                E2_rat[1 + np2 + qi][allowed_idx[tuple(sorted(q+(0,)*(k-1-j)+(1,)*(j+1)))]] -= Fraction(oq * comb(k-1, j), 2)

        # Verify 1D boxes, Pascal equalities, cap1, and complete 1D orbit PSD!
        cap1 = Fraction(p ** (n - 1), target * (2 ** (n - 1)))
        cap2 = Fraction(p ** (n - 2), target * (2 ** (n - 2)))
        lhs1 = [Fraction(0)] * n_eq1
        sum_z = Fraction(0)
        z_orbs_data = []
        for b in inst["boxes_1d"]:
            w = pair_to_frac(b["weight"])
            assert w > 0
            L1v, cA, cB = verify_and_profile_1d_box(b["A"], b["B"], p)
            sum_z += w
            for r in range(n_eq1): lhs1[r] += Fraction(L1v[r]) * w
            z_orbs_data.append((cA, cB, w))
        assert sum_z <= cap1, f"C_{p}^{n} cap1 violated"
        for r in range(n_eq1):
            rhs = Fraction(1 if r == 0 else 0) - sum(E1_rat[r][pi] * f_rat[pi] for pi in range(N))
            assert lhs1[r] == rhs, f"C_{p}^{n} 1D eq {r} residual != 0"

        o1_list = sorted(set(x[0] for x in z_orbs_data) | set(x[1] for x in z_orbs_data))
        assert len(o1_list) == inst["num_active_1d_orbits"], "num_active_1d_orbits mismatch"
        o1_map = {u: i for i, u in enumerate(o1_list)}
        M1 = [[Fraction(0) for _ in range(len(o1_list))] for _ in range(len(o1_list))]
        for cA, cB, w in z_orbs_data:
            ia, ib = o1_map[cA], o1_map[cB]
            M1[ia][ia] += r_lo * w / 2; M1[ib][ib] += r_lo * w / 2
            M1[ia][ib] += w / 2; M1[ib][ia] += w / 2
        piv1 = verify_ldlt_strictly_pd(M1, f"C_{p}^{n} M1_1D")

        # Verify 2D boxes, Pascal equalities, cap2, and 2D PSD!
        lhs2 = [Fraction(0)] * n_eq2
        sum_x = Fraction(0)
        x_data = []
        n_sl = 0
        for b in inst["boxes_2d"]:
            w = pair_to_frac(b["weight"])
            assert w > 0
            L2v, hA, hB, cA, cB = verify_and_profile_2d_box(b["A"], b["B"], p, pair2_idx)
            sum_x += w
            for r in range(n_eq2): lhs2[r] += Fraction(L2v[r]) * w
            if cA == cB: n_sl += 1
            x_data.append((len(b["A"]), len(b["B"]), hA, hB, cA, cB, w))
        assert sum_x <= cap2, f"C_{p}^{n} cap2 violated"
        assert n_sl == inst["num_selfloop_2d_boxes"], "num_selfloop_2d_boxes mismatch"
        for r in range(n_eq2):
            rhs = Fraction(1 if r == 0 else 0) - sum(E2_rat[r][pi] * f_rat[pi] for pi in range(N))
            assert lhs2[r] == rhs, f"C_{p}^{n} 2D eq {r} residual != 0"

        if psd_mode == "complete_aut_orbit":
            o2_list = sorted(set(x[4] for x in x_data) | set(x[5] for x in x_data))
            expected_d2 = inst.get("num_active_2d_orbits", inst.get("psd_2d_dim"))
            assert len(o2_list) == expected_d2, "2D orbit count mismatch"
            o2_map = {u: i for i, u in enumerate(o2_list)}
            M2 = [[Fraction(0) for _ in range(len(o2_list))] for _ in range(len(o2_list))]
            for _, _, _, _, cA, cB, w in x_data:
                ia, ib = o2_map[cA], o2_map[cB]
                M2[ia][ia] += r_lo * w / 2; M2[ib][ib] += r_lo * w / 2
                M2[ia][ib] += w / 2; M2[ib][ia] += w / 2
            piv2 = verify_ldlt_strictly_pd(M2, f"C_{p}^{n} M2_complete_orbit")
        elif psd_mode == "hist_30x30":
            assert p == 9 and inst["psd_2d_dim"] == 30
            M2 = [[Fraction(0) for _ in range(30)] for _ in range(30)]
            for sA, sB, hA, hB, _, _, w in x_data:
                # Verify exact span identity sum(hA) == C(sA, 2) and sum(hB) == C(sB, 2)
                assert sum(hA) == sA * (sA - 1) // 2 and sum(hB) == sB * (sB - 1) // 2
                pA = [0] * 30; pB = [0] * 30
                pA[sA] = 1; pB[sB] = 1
                for kk in range(11):
                    pA[19 + kk] = hA[kk]; pB[19 + kk] = hB[kk]
                nzA = [i for i in range(30) if pA[i]]
                nzB = [i for i in range(30) if pB[i]]
                hw = r_lo * w / 2; w2 = w / 2
                for i in nzA:
                    for j in nzA: M2[i][j] += hw * pA[i] * pA[j]
                for i in nzB:
                    for j in nzB: M2[i][j] += hw * pB[i] * pB[j]
                for i in nzA:
                    for j in nzB:
                        v = w2 * pA[i] * pB[j]
                        M2[i][j] += v; M2[j][i] += v
            piv2 = verify_ldlt_strictly_pd(M2, f"C_{p}^{n} M2_hist_30x30")
        else:
            raise AssertionError(f"Unknown psd_mode: {psd_mode}")

        # Verify ALL global Fourier PSD inequalities with cos_2pi_lo!
        for qi in range(len(nonzeros)):
            s = Fraction(1)
            for pi in range(N):
                if f_rat[pi] == 0: continue
                c_lo = sum(Fraction(mult[qi][pi][kk]) * cos_2pi[kk][0] for kk in range(rmax + 1))
                s += f_rat[pi] * c_lo
            assert s >= 0, f"C_{p}^{n} Fourier qi={qi} violated: {frac_str(s, 10)}"

        obj = Fraction(1) + sum(Fraction(orbit_size(allowed[pi])) * f_rat[pi] for pi in range(N))
        assert obj == pair_to_frac(inst["certified_lower_bound"]), f"C_{p}^{n} OBJ mismatch"
        assert obj > Fraction(target), f"C_{p}^{n} OBJ {frac_str(obj)} <= target {target}"

        print(f"[VERIFIED] Theorem {4 if p == 7 else 5} (C_{p}^{n}, T={target}, {psd_mode}): OBJ = {frac_str(obj)} > {target} "
              f"(1D dim={len(o1_list)} min_piv={frac_str(piv1, 9)}, 2D dim={len(M2)} min_piv={frac_str(piv2, 9)})")
    print(f"  -> {cert_path.name} verified in {int(time.time()-t0)}s")


# =========================================================================
# 4. Verify Certificate 3: Theorem 6 (C_7^4 3D-slice LP and induced boxes)
# =========================================================================

def verify_thm3(cert_path):
    t0 = time.time()
    cert = load_json_no_floats(cert_path)
    assert cert["p"] == 7 and cert["n"] == 4 and cert["target_cap"] == 115 and cert["reigning_bound"] == 115
    cos_2pi_7, _ = verify_cosine_brackets(7, cert["cosine_brackets_p7"])

    profiles, allowed, nonzeros, mult7 = build_fourier_mult(7, 4)
    N = len(allowed)
    allowed_idx = {pr: i for i, pr in enumerate(allowed)}
    p3_list = [q for q in combinations_with_replacement(range(4), 3) if q[-1] >= 2]
    assert len(p3_list) == 16
    p3_idx = {q: i for i, q in enumerate(p3_list)}

    f_rat = [Fraction(0)] * N
    seen_pi = set()
    for item in cert["f_weights"]:
        assert isinstance(item, list) and len(item) == 2 and type(item[0]) is int
        pi, wp = item
        w = pair_to_frac(wp)
        assert 0 <= pi < N and pi not in seen_pi and w >= 0
        seen_pi.add(pi)
        f_rat[pi] = w

    E3_rat = [[Fraction(0) for _ in range(N)] for _ in range(17)]
    for qi, q in enumerate(p3_list):
        oq = orbit_size(q)
        E3_rat[1 + qi][allowed_idx[tuple(sorted(q + (0,)))]] -= Fraction(oq, 2)
        E3_rat[1 + qi][allowed_idx[tuple(sorted(q + (1,)))]] -= Fraction(oq, 2)

    cap3 = Fraction(7, 2 * 115)
    assert cap3 == pair_to_frac(cert["cap3_rhs"])

    lhs3 = [Fraction(0)] * 17
    sum_y = Fraction(0)
    sets_verified = []
    for item in cert["sets_3d_c7"]:
        pts = []
        for v in item["points"]:
            assert isinstance(v, list) and len(v) == 3 and all(type(c) is int for c in v)
            pts.append((v[0], v[1], v[2]))
        assert len(set(pts)) == len(pts), "Duplicate 3D vertex"
        for x, y, z in pts:
            assert 0 <= x < 7 and 0 <= y < 7 and 0 <= z < 7
        # Pairwise independence & exact 3D profile
        h3 = [0] * 16
        for i in range(len(pts)):
            x1, y1, z1 = pts[i]
            for j in range(i + 1, len(pts)):
                x2, y2, z2 = pts[j]
                d0 = min((x1 - x2) % 7, (x2 - x1) % 7)
                d1 = min((y1 - y2) % 7, (y2 - y1) % 7)
                d2 = min((z1 - z2) % 7, (z2 - z1) % 7)
                assert max(d0, d1, d2) >= 2, f"3D set not independent: {pts[i]} adj {pts[j]}"
                h3[p3_idx[tuple(sorted((d0, d1, d2)))]] += 1
        pr_calc = [len(pts)] + h3
        assert pr_calc == item["profile_3d"], "3D profile mismatch"
        w = pair_to_frac(item["weight"])
        assert w > 0
        sum_y += w
        for r in range(17): lhs3[r] += Fraction(pr_calc[r]) * w
        sets_verified.append((pts, w))

    assert sum_y <= cap3, "3D cap violated"
    for r in range(17):
        rhs = Fraction(1 if r == 0 else 0) - sum(E3_rat[r][pi] * f_rat[pi] for pi in range(N))
        assert lhs3[r] == rhs, f"3D eq {r} residual != 0"

    # Also verify induced 1D and 2D Pascal-split equalities & caps directly from the verified 3D sets!
    pairs2 = [(a, b) for a in range(4) for b in range(a, 4) if b >= 2]
    p2_idx = {q: i for i, q in enumerate(pairs2)}
    lhs2_sz = Fraction(0); lhs2_in = [Fraction(0)] * 7; lhs2_ex = [Fraction(0)] * 7; sum_x2 = Fraction(0)
    lhs1_sz = Fraction(0); lhs1_in = [Fraction(0)] * 2; lhs1_ex = [Fraction(0)] * 2; sum_z1 = Fraction(0)
    for pts, w in sets_verified:
        # 2D induced boxes (average over 3 axes, weight per consecutive pair = w / 6)
        for ax in range(3):
            layers = [[] for _ in range(7)]
            for pt in pts:
                other = [pt[c] for c in range(3) if c != ax]
                layers[pt[ax]].append((other[0], other[1]))
            for t in range(7):
                A, B = layers[t], layers[(t + 1) % 7]
                wb = w / 6
                sum_x2 += wb
                lhs2_sz += wb * (len(A) + len(B))
                for L in (A, B):
                    for i in range(len(L)):
                        for j in range(i + 1, len(L)):
                            d0 = min((L[i][0] - L[j][0]) % 7, (L[j][0] - L[i][0]) % 7)
                            d1 = min((L[i][1] - L[j][1]) % 7, (L[j][1] - L[i][1]) % 7)
                            lhs2_in[p2_idx[(d0, d1) if d0 <= d1 else (d1, d0)]] += wb
                for a in A:
                    for b in B:
                        d0 = min((a[0] - b[0]) % 7, (b[0] - a[0]) % 7)
                        d1 = min((a[1] - b[1]) % 7, (b[1] - a[1]) % 7)
                        lhs2_ex[p2_idx[(d0, d1) if d0 <= d1 else (d1, d0)]] += wb
        # 1D induced boxes (average over the 6 ordered (free_ax, step_ax) pairs):
        # for each fixed (free_ax, step_ax, other_ax): 7 strips on other_ax x 7 consecutive pairs along step_ax,
        # each vertex belongs to 2 boxes along other_ax (width 2) x 2 boxes along step_ax (width 2) -> weight = w / (4 * 6) = w / 24!)
        for free_ax in range(3):
            others = [c for c in range(3) if c != free_ax]
            for step_ax, side_ax in ((others[0], others[1]), (others[1], others[0])):
                wb1 = w / 24
                for s_base in range(7):
                    # 1D layers for t=0..6 with side_ax in {s_base, (s_base+1)%7}
                    lines = [[] for _ in range(7)]
                    for pt in pts:
                        if pt[side_ax] == s_base or pt[side_ax] == (s_base + 1) % 7:
                            lines[pt[step_ax]].append(pt[free_ax])
                    for t in range(7):
                        A, B = lines[t], lines[(t + 1) % 7]
                        sum_z1 += wb1
                        lhs1_sz += wb1 * (len(A) + len(B))
                        for L in (A, B):
                            for i in range(len(L)):
                                for j in range(i + 1, len(L)):
                                    d = min((L[i] - L[j]) % 7, (L[j] - L[i]) % 7)
                                    lhs1_in[d - 2] += wb1
                        for a in A:
                            for b in B:
                                d = min((a - b) % 7, (b - a) % 7)
                                lhs1_ex[d - 2] += wb1

    assert lhs2_sz == Fraction(1) and sum_x2 <= Fraction(49, 4 * 115)
    assert lhs1_sz == Fraction(1) and sum_z1 <= Fraction(343, 8 * 115)
    for qi, q in enumerate(pairs2):
        oq = orbit_size(q)
        rhs_in = Fraction(oq, 2) * sum(Fraction(comb(1, j)) * f_rat[allowed_idx[tuple(sorted(q+(0,)*(2-j)+(1,)*j))]] for j in range(2))
        rhs_ex = Fraction(oq, 2) * sum(Fraction(comb(1, j)) * f_rat[allowed_idx[tuple(sorted(q+(0,)*(1-j)+(1,)*(j+1)))]] for j in range(2))
        assert lhs2_in[qi] == rhs_in and lhs2_ex[qi] == rhs_ex
    for di, dval in enumerate((2, 3)):
        rhs_in = sum(Fraction(comb(2, j)) * f_rat[allowed_idx[tuple(sorted((0,)*(3-j)+(1,)*j+(dval,)))]] for j in range(3))
        rhs_ex = sum(Fraction(comb(2, j)) * f_rat[allowed_idx[tuple(sorted((0,)*(2-j)+(1,)*(j+1)+(dval,)))]] for j in range(3))
        assert lhs1_in[di] == rhs_in and lhs1_ex[di] == rhs_ex

    # Verify ALL 34 global Fourier constraints on C_7^4 with cos_2pi_lo!
    for qi in range(len(nonzeros)):
        s = Fraction(1)
        for pi in range(N):
            if f_rat[pi] == 0: continue
            c_lo = sum(Fraction(mult7[qi][pi][kk]) * cos_2pi_7[kk][0] for kk in range(4))
            s += f_rat[pi] * c_lo
        assert s >= 0, f"Theorem 6 Fourier qi={qi} violated"

    obj = Fraction(1) + sum(Fraction(orbit_size(allowed[pi])) * f_rat[pi] for pi in range(N))
    assert obj == pair_to_frac(cert["certified_lower_bound"])
    assert obj > Fraction(115), f"Theorem 6 OBJ {frac_str(obj)} <= 115"
    print(f"[VERIFIED] Theorem 6 (C_7^4, T=115, 3D-slice LP and induced boxes): OBJ = {frac_str(obj)} > 115 "
          f"({len(sets_verified)} sets, sizes={[len(x[0]) for x in sets_verified]}, induced 1D & 2D Pascal exact), in {int(time.time()-t0)}s")


def main():
    t_start = time.time()
    run_zero_float_self_audit()
    print("[VERIFIED] Static AST zero-float self-audit passed (0 float literals/calls/imports).")
    cert_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "certs")
    only = sys.argv[2] if len(sys.argv) > 2 else "all"
    assert only in ("all", "theorem3", "theorem4", "theorem5", "theorem6"), f"Unknown verification tag: {only}"
    if only in ("all", "theorem3"):
        verify_thm1(cert_dir / "cert_theorem3_c7_3_h5_dual.json")
    if only in ("all", "theorem4"):
        verify_thm2_file(cert_dir / "cert_theorem4_c7_barriers.json")
    if only in ("all", "theorem5"):
        verify_thm2_file(cert_dir / "cert_theorem5_c9_barriers.json")
    if only in ("all", "theorem6"):
        verify_thm3(cert_dir / "cert_theorem6_c7_4_3d_slices.json")
    print(f"check.py: all assertions held for the four certificates, in {int(time.time()-t_start)}s.")


if __name__ == "__main__":
    main()
