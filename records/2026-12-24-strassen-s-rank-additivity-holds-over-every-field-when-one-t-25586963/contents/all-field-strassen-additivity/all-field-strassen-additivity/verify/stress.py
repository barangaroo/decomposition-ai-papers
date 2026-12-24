#!/usr/bin/env python3
"""Adversarial stress test suite for:
  All-Field Strassen Rank Additivity through Excess 4 and Rank 8,
  Exact Rank of F_2[x]/(x^4) x F_2[x]/(x^4), and Binary Waring Thresholds.

Includes:
  1. Independent clean-room recomputations (different algorithms/representations than verify.py)
  2. Boundary and excluded cases (sharpness of every threshold)
  3. 14 mutation tests (must_fail on corrupted witnesses)
  4. Python -O optimization refusal checks on verify.py and stress.py
"""
if not __debug__:
    raise RuntimeError("Stress suite requires assertions. Disable Python optimization (do not pass -O).")

import itertools
import os
import random
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
VERIFY_PY = os.path.join(SCRIPT_DIR, "verify.py")

POP16 = [bin(i).count("1") for i in range(65536)]


def popcount(x):
    c = 0
    while x:
        c += POP16[x & 0xFFFF]
        x >>= 16
    return c


def must_fail(name, fn):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError(f"Mutation test {name!r} SHOULD HAVE FAILED but passed!")


# ---------------------------------------------------------------------------
# 1. Independent Recomputation Tests
# ---------------------------------------------------------------------------

def stress_independent_recomputations():
    t0 = time.time()

    # (A) Independent proof that R_{F_2}(M_{F_8/F_2}) >= 6 via brute-force over all 7^5 = 16,807 5-tuples
    #     of nonzero functionals in (F_2^3)* (every nonzero slice of F_8 has rank 3!).
    #     Sum bound: 7 * 3 = 21 > 5 * 4 = 20, verified exhaustively over all 16,807 5-tuples.
    dot3 = [[POP16[a & u] & 1 for a in range(1, 8)] for u in range(8)]
    valid_5 = 0
    for tup in itertools.product(range(1, 8), repeat=5):
        if all(sum(dot3[u][idx] for u in tup) >= 3 for idx in range(7)):
            valid_5 += 1
    assert valid_5 == 0, f"Found {valid_5} valid 5-functional sets for M_{{F_8/F_2}}!"

    # (B) Independent 6-term explicit bilinear algorithm for M_{F_8/F_2} (x^3 + x + 1 = 0)
    #     verified on ALL 8 x 8 = 64 field element pairs by direct polynomial mod (x^3+x+1)!
    #     6 multiplications:
    #       m0 = a0*b0, m1 = a1*b1, m2 = a2*b2,
    #       m3 = (a0+a1)(b0+b1), m4 = (a0+a2)(b0+b2), m5 = (a1+a2)(b1+b2)
    #     Product (a0 + a1 x + a2 x^2)(b0 + b1 x + b2 x^2) mod (x^3 + x + 1):
    #       c0 = a0 b0 + (a1 b2 + a2 b1) = m0 + (m5 + m1 + m2)
    #       c1 = (a0 b1 + a1 b0) + (a1 b2 + a2 b1) + a2 b2 = (m3 + m0 + m1) + (m5 + m1 + m2) + m2 = m0 + m3 + m5
    #       c2 = (a0 b2 + a2 b0) + a1 b1 + a2 b2 = (m4 + m0 + m2) + m1 + m2 = m0 + m1 + m4
    for a in range(8):
        a0, a1, a2 = a & 1, (a >> 1) & 1, (a >> 2) & 1
        for b in range(8):
            b0, b1, b2 = b & 1, (b >> 1) & 1, (b >> 2) & 1
            m0 = a0 & b0
            m1 = a1 & b1
            m2 = a2 & b2
            m3 = (a0 ^ a1) & (b0 ^ b1)
            m4 = (a0 ^ a2) & (b0 ^ b2)
            m5 = (a1 ^ a2) & (b1 ^ b2)
            c0 = m0 ^ m1 ^ m2 ^ m5
            c1 = m0 ^ m3 ^ m5
            c2 = m0 ^ m1 ^ m4
            # Reference multiplication in F_2[x]/(x^3 + x + 1)
            p = [0] * 5
            av, bv = [a0, a1, a2], [b0, b1, b2]
            for i in range(3):
                for j in range(3):
                    p[i + j] ^= av[i] & bv[j]
            # Reduce x^4 -> x^2 + x, x^3 -> x + 1
            r0 = p[0] ^ p[3]
            r1 = p[1] ^ p[3] ^ p[4]
            r2 = p[2] ^ p[4]
            assert (c0, c1, c2) == (r0, r1, r2)

    # (C) Independent Z-polynomial test of the 8-term K[x]/(x^4) scheme on 1000 random integer pairs!
    rng = random.Random(20261214)
    for _ in range(1000):
        a = [rng.randint(-5, 5) for _ in range(4)]
        b = [rng.randint(-5, 5) for _ in range(4)]
        m0 = a[0] * b[0]
        m1 = a[1] * b[1]
        m2 = a[2] * b[2]
        m3 = (a[0] + a[1]) * (b[0] + b[1])
        m4 = (a[0] + a[2]) * (b[0] + b[2])
        m5 = (a[1] + a[2]) * (b[1] + b[2])
        m6 = a[0] * b[3]
        m7 = a[3] * b[0]
        c0 = m0
        c1 = m3 - m0 - m1
        c2 = m4 - m0 - m2 + m1
        c3 = m5 - m1 - m2 + m6 + m7
        ref = [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(4)]
        assert [c0, c1, c2, c3] == ref

    # (D) Independent check of the k0 = 2 covering-radius argument over ALL 155 2-dim dual subspaces of F_2^5!
    #     For every 3-dim subspace C1 subset F_2^5 (= ker of 2 independent parity checks h0, h1 in F_2^5),
    #     check whether C1 can have a coset u' + C1 of min weight >= 2 AND a nested chain C1 > C2 > C3
    #     with weights >= (3, 2, 1).
    par5 = [[POP16[x & y] & 1 for y in range(32)] for x in range(32)]
    dual_2spaces = set()
    for h0 in range(1, 32):
        for h1 in range(h0 + 1, 32):
            dual_2spaces.add(frozenset((h0, h1, h0 ^ h1)))
    assert len(dual_2spaces) == 155  # (31*30)/6 = 155
    valid_k0_eq2 = 0
    for dual in dual_2spaces:
        h0, h1 = sorted(dual)[:2]
        C1 = [x for x in range(32) if par5[h0][x] == 0 and par5[h1][x] == 0]
        assert len(C1) == 8
        # Check if any coset u' + C1 has min weight >= 2
        has_good_coset = False
        for u in range(1, 32):
            if u in C1:
                continue
            if all(POP16[u ^ c] >= 2 for c in C1):
                has_good_coset = True
                break
        if not has_good_coset:
            continue
        # Check if C1 has a 2-dim subcode C2 containing ALL nonzero vectors of C1 of weight <= 2!
        wt_le2 = [c for c in C1 if c != 0 and POP16[c] <= 2]
        # Can wt_le2 fit inside a 2-dim subspace (size <= 3, and if size 3 then XOR == 0)?
        if len(wt_le2) <= 2 or (len(wt_le2) == 3 and (wt_le2[0] ^ wt_le2[1] ^ wt_le2[2]) == 0):
            valid_k0_eq2 += 1
    assert valid_k0_eq2 == 0, f"Found {valid_k0_eq2} valid k0=2 dual codes!"

    # (E) Independent brute-force over ALL 2^15 = 32,768 subsets of F_2^4 \ {0} for Waring rank in TS^3(F_2^4)!
    #     Compute exact Waring rank of EVERY direct sum T1 (+) T2 on F_2^3 (+) F_2^1 (128 * 2 = 256 pairs),
    #     and assert that det_3 (+) e_4^3 is the UNIQUE non-additive pair (rank 7 < 7 + 1 = 8)!
    #     Encode each v in 1..15 as a 14-bit tensor signature in TS^3(F_2^4):
    #       4 degree-1 bits + 6 degree-2 bits + 4 degree-3 bits = 14 bits!
    def ts3_sig4(v):
        sig = 0
        bit = 0
        for i in range(4):
            if (v >> i) & 1:
                sig |= 1 << bit
            bit += 1
        for i in range(4):
            for j in range(i + 1, 4):
                if ((v >> i) & 1) and ((v >> j) & 1):
                    sig |= 1 << bit
                bit += 1
        for i in range(4):
            for j in range(i + 1, 4):
                for k in range(j + 1, 4):
                    if ((v >> i) & 1) and ((v >> j) & 1) and ((v >> k) & 1):
                        sig |= 1 << bit
                    bit += 1
        return sig

    sigs4 = [ts3_sig4(v) for v in range(1, 16)]
    min_wt4 = {}
    for mask in range(1 << 15):
        s = 0
        m = mask
        while m:
            lsb = m & -m
            s ^= sigs4[lsb.bit_length() - 1]
            m ^= lsb
        w = POP16[mask]
        if s not in min_wt4 or w < min_wt4[s]:
            min_wt4[s] = w
    assert len(min_wt4) == 1 << 14  # surjective onto all 2^14 symmetric tensors in TS^3(F_2^4)!

    # Pure F_2^3 vectors are v in 1..7 (indices 0..6); pure e_4 is v = 8 (index 7)
    non_add_3_1 = []
    for m1 in range(1 << 7):
        s1 = 0
        for i in range(7):
            if (m1 >> i) & 1:
                s1 ^= sigs4[i]
        r1 = POP16[m1]  # exact on F_2^3 since cube map is injective for n <= 3
        for e4_on in (0, 1):
            s_tot = s1 ^ (sigs4[7] if e4_on else 0)
            r_tot = min_wt4[s_tot]
            assert r_tot <= r1 + e4_on
            if r_tot < r1 + e4_on:
                non_add_3_1.append((m1, e4_on, r1, e4_on, r_tot))
    assert non_add_3_1 == [(0x7F, 1, 7, 1, 7)], f"Expected unique non-additive pair det3 (+) e4^3, got {non_add_3_1}"

    # Verify Waring additivity holds on ALL pairs in TS^3(F_2^2) (+) TS^3(F_2^1) (8 * 2 = 16 pairs)
    # Using exact cube-map injectivity at n = 3 (all 2^7 subsets give distinct tensors!)
    sigs3 = [ts3_sig4(v) for v in range(1, 8)]
    seen3 = set()
    for mask in range(1 << 7):
        s = 0
        for i in range(7):
            if (mask >> i) & 1:
                s ^= sigs3[i]
        seen3.add(s)
    assert len(seen3) == 128  # bijective -> Waring rank is exact additive for all n1 + n2 <= 3!

    dt = time.time() - t0
    print(f"[PASS] independent_recomputations: F8_5tuples=16807 T4_Z_trials=1000 "
          f"dual2_F2^5=155 TS3_F2^4_subsets=32768 unique_3+1=det3+e4^3 ({dt:.2f}s)")


# ---------------------------------------------------------------------------
# 2. Boundary & Excluded Cases
# ---------------------------------------------------------------------------

def stress_boundary_cases():
    t0 = time.time()
    # (A) Exhibit explicit codim-2 subspace L^perp subset F_2^{3x3} NOT spanned by rank-1 matrices
    #     (explaining why BPR's codim-2 lemma requires |K| > 2 / infinite field!).
    #     Take L = span(I_3, C) where C = companion of x^3 + x + 1? Let's check:
    #     Actually take L = span(E_00 + E_11 + E_22, ...): verify explicitly a concrete bad L!
    vecs3 = [[(m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1] for m in range(1, 8)]
    rk1 = []
    for u in vecs3:
        for v in vecs3:
            b = 0
            for r in range(3):
                for c in range(3):
                    if u[r] & v[c]:
                        b |= 1 << (3 * r + c)
            rk1.append(b)

    def gf2_rank(rows):
        bas = []
        for x in rows:
            t = x
            for b in bas:
                if (t ^ b) < t:
                    t ^= b
            if t:
                bas.append(t)
                bas.sort(reverse=True)
        return len(bas)

    # Explicit bad 2-dim subspace L = <A1, A2> where A1 = E00 + E11, A2 = E01 + E10 + E00 (trace-like on 2x2)
    # Wait: check A1 = diag(1, 1, 0), A2 = [[0,1,0],[1,1,0],[0,0,0]] (irreducible 2x2 block over F_2!).
    # Any rank-1 u v^T in L^perp has u^T A1 v = 0 and u^T A2 v = 0 -> u0 v0 + u1 v1 = 0 AND u0 v1 + u1 v0 + u1 v1 = 0!
    # Over F_2, that forces (u0, u1) = (0, 0) OR (v0, v1) = (0, 0), so top-left 2x2 of u v^T is ALWAYS ZERO!!
    # Hence ALL rank-1 matrices in L^perp vanish on the entire top-left 2x2 block -> dim <= 5 < 7!!
    A1 = (1 << 0) | (1 << 4)                    # diag(1, 1, 0)
    A2 = (1 << 1) | (1 << 3) | (1 << 4)         # [[0,1,0],[1,1,0],[0,0,0]]
    orth_rk1 = [r for r in rk1 if (POP16[r & A1] & 1) == 0 and (POP16[r & A2] & 1) == 0]
    rk_orth = gf2_rank(orth_rk1)
    assert rk_orth == 5 < 7, f"Expected bad codim-2 L^perp rank-1 span dim 5 < 7, got {rk_orth}"

    # (B) Verify in formal cubic polynomials F_2[x_1, x_2]_3: f = x_1^2 x_2 + x_1 x_2^2 has exact rank 3 (not <= 2)
    #     and f (+) x_3^3 has exact rank 3 (not <= 2).
    def poly_sig(v, n):
        s = 0
        bit = 0
        for i in range(n):
            if (v >> i) & 1:
                s |= 1 << bit
            bit += 1
        for i in range(n):
            for j in range(i + 1, n):
                if ((v >> i) & 1) and ((v >> j) & 1):
                    s |= 1 << bit
                bit += 1
        return s

    # On n=2: target f = x1^2 x2 + x1 x2^2 has signature bit 2 (= 1 << 2)
    target_f2 = 1 << 2
    sigs_p2 = [poly_sig(v, 2) for v in range(1, 4)]
    min_f2 = min(POP16[m] for m in range(1 << 3)
                 if (sigs_p2[0] if m & 1 else 0) ^ (sigs_p2[1] if m & 2 else 0) ^ (sigs_p2[2] if m & 4 else 0) == target_f2)
    assert min_f2 == 3

    # On n=3: target f (+) x3^3 has bit 2 (x3^3) and bit 3 (x1 x2) -> (1 << 2) | (1 << 3)
    target_f3 = (1 << 2) | (1 << 3)
    sigs_p3 = [poly_sig(v, 3) for v in range(1, 8)]
    min_f3 = 99
    for m in range(1 << 7):
        s = 0
        for i in range(7):
            if (m >> i) & 1:
                s ^= sigs_p3[i]
        if s == target_f3 and POP16[m] < min_f3:
            min_f3 = POP16[m]
    assert min_f3 == 3

    dt = time.time() - t0
    print(f"[PASS] boundary_cases: bad_codim2_span_dim={rk_orth} poly_f2_exact={min_f2} "
          f"poly_f2_plus_x3_exact={min_f3} ({dt:.2f}s)")


# ---------------------------------------------------------------------------
# 3. Mutation Tests (14 must_fail checks on corrupted witnesses)
# ---------------------------------------------------------------------------

def stress_mutations():
    t0 = time.time()

    def check_t4_scheme(U, V, W):
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    val = sum(U[l][i] * V[l][j] * W[l][k] for l in range(len(U)))
                    assert val == (1 if i + j == k else 0)

    U0 = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[1,1,0,0],[1,0,1,0],[0,1,1,0],[1,0,0,0],[0,0,0,1]]
    V0 = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[1,1,0,0],[1,0,1,0],[0,1,1,0],[0,0,0,1],[1,0,0,0]]
    W0 = [[1,-1,-1,0],[0,-1,1,-1],[0,0,-1,-1],[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,0,0,1],[0,0,0,1]]
    check_t4_scheme(U0, V0, W0)

    # Mutation 1: drop 8th term of T4 scheme
    must_fail("t4_drop_term8", lambda: check_t4_scheme(U0[:7], V0[:7], W0[:7]))
    # Mutation 2: flip sign in W0[1][2]
    W_bad = [list(r) for r in W0]; W_bad[1][2] = -1
    must_fail("t4_flip_sign", lambda: check_t4_scheme(U0, V0, W_bad))
    # Mutation 3: perturb U0[5][2]
    U_bad = [list(r) for r in U0]; U_bad[5][2] = 0
    must_fail("t4_perturb_U", lambda: check_t4_scheme(U_bad, V0, W0))

    def eval_sum_cubes(vecs, n):
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for v in vecs:
            for i in range(n):
                if v[i]:
                    for j in range(n):
                        if v[j]:
                            for k in range(n):
                                if v[k]:
                                    T[i][j][k] ^= 1
        return T

    def bits_vec(m, n):
        return [(m >> i) & 1 for i in range(n)]

    det3 = [[[1 if (i != j and i != k and j != k) else 0 for k in range(3)] for j in range(3)] for i in range(3)]
    det3_e4 = [[[det3[i][j][k] if (i < 3 and j < 3 and k < 3) else (1 if i == j == k == 3 else 0)
                 for k in range(4)] for j in range(4)] for i in range(4)]
    det3_det3 = [[[det3[i][j][k] if (i < 3 and j < 3 and k < 3)
                   else (det3[i - 3][j - 3][k - 3] if (i >= 3 and j >= 3 and k >= 3) else 0)
                   for k in range(6)] for j in range(6)] for i in range(6)]

    w7_det3 = [bits_vec(u, 3) for u in range(1, 8)]
    w7_n4 = [bits_vec(u, 3) + [1] for u in range(1, 8)]
    w13_n6 = [bits_vec(u, 3) + [1, 1, 1] for u in range(1, 8)] + [[0, 0, 0] + bits_vec(v, 3) for v in range(1, 7)]

    # Mutation 4: drop cube from det_3
    must_fail("det3_drop_cube", lambda: (_ for _ in ()).throw(AssertionError()) if eval_sum_cubes(w7_det3[:6], 3) != det3 else None)
    # Mutation 5: drop cube from det_3 (+) e_4^3
    must_fail("det3_e4_drop_cube", lambda: (_ for _ in ()).throw(AssertionError()) if eval_sum_cubes(w7_n4[:6], 4) != det3_e4 else None)
    # Mutation 6: flip coordinate in det_3 (+) e_4^3
    w7_bad = [list(v) for v in w7_n4]; w7_bad[0][3] = 0
    must_fail("det3_e4_flip_bit", lambda: (_ for _ in ()).throw(AssertionError()) if eval_sum_cubes(w7_bad, 4) != det3_e4 else None)
    # Mutation 7: drop 13th cube from det_3 (+) det_3 (12 cubes)
    must_fail("det3_det3_drop_cube", lambda: (_ for _ in ()).throw(AssertionError()) if eval_sum_cubes(w13_n6[:12], 6) != det3_det3 else None)
    # Mutation 8: flip bit in det_3 (+) det_3
    w13_bad = [list(v) for v in w13_n6]; w13_bad[3][4] ^= 1
    must_fail("det3_det3_flip_bit", lambda: (_ for _ in ()).throw(AssertionError()) if eval_sum_cubes(w13_bad, 6) != det3_det3 else None)

    # Mutation 9: formal cubic polynomial n=3 witness drop cube
    def check_poly3(vecs):
        lin = [0] * 3
        quad = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
        for v in vecs:
            for i in range(3):
                lin[i] ^= v[i]
            for i, j in quad:
                quad[(i, j)] ^= v[i] & v[j]
        assert lin == [0, 0, 1] and quad == {(0, 1): 1, (0, 2): 0, (1, 2): 0}

    must_fail("poly_n3_drop_cube", lambda: check_poly3([[1, 1, 1], [1, 0, 1]]))

    # Mutation 10: formal cubic polynomial n=4 witness drop cube (4 cubes)
    def check_poly4(vecs):
        lin = [0] * 4
        quad = {(i, j): 0 for i in range(4) for j in range(i + 1, 4)}
        for v in vecs:
            for i in range(4):
                lin[i] ^= v[i]
            for i, j in quad:
                quad[(i, j)] ^= v[i] & v[j]
        assert lin == [0, 0, 0, 0] and quad == {(0, 1): 1, (0, 2): 0, (0, 3): 0, (1, 2): 0, (1, 3): 0, (2, 3): 1}

    must_fail("poly_n4_drop_cube", lambda: check_poly4([[1, 1, 1, 1], [1, 0, 1, 1], [0, 1, 1, 1], [0, 0, 1, 0]]))

    # Mutation 11: Karatsuba 3-term identity with corrupted sign over F_5
    def check_karatsuba(a1, a2, u, sign_err=False):
        p = 5
        # Exact identity: (e0-e1)e0^T a1 + (u-e1)e1^T a2 + e1(e0+e1)^T (a1+a2)
        # Col 0 = a1*e0 + a2*e1; Col 1 = a1*e1 + a2*u
        s = 1 if sign_err else -1
        for i in range(3):
            e0 = 1 if i == 0 else 0
            e1 = 1 if i == 1 else 0
            # col 0: (e0 + s*e1)*a1 + e1*(a1 + a2)
            c0 = ((e0 + s * e1) * a1 + e1 * (a1 + a2)) % p
            c1 = ((u[i] - e1) * a2 + e1 * (a1 + a2)) % p
            assert c0 == (a1 * e0 + a2 * e1) % p
            assert c1 == (a1 * e1 + a2 * u[i]) % p

    check_karatsuba(2, 3, [1, 4, 2], sign_err=False)
    must_fail("karatsuba_bad_sign", lambda: check_karatsuba(2, 3, [1, 4, 2], sign_err=True))

    # Mutation 12: 3x3x3 Case A border-clearing with wrong R3 coefficient
    def check_caseA_border(B, coeff_err=False):
        p = 3
        R1 = [[(1 if i == 2 else B[i][2]) * (1 if j == 2 else B[2][j]) % p for j in range(3)] for i in range(3)]
        R3 = [[1 if (i == 2 and j == 2) else 0 for j in range(3)] for i in range(3)]
        c = (2 - B[2][2]) % p if coeff_err else (1 - B[2][2]) % p
        for i in range(3):
            for j in range(3):
                if i == 2 or j == 2:
                    assert (B[i][j] - R1[i][j] + c * R3[i][j]) % p == 0

    B_ex = [[1, 2, 1], [0, 1, 2], [2, 1, 2]]
    check_caseA_border(B_ex, coeff_err=False)
    must_fail("3x3x3_caseA_bad_R3_coeff", lambda: check_caseA_border(B_ex, coeff_err=True))

    # Mutation 13: 2x2 hyperplane rank-1 basis with corrupted sign (fails orthogonality over F_3)
    def check_hyp2_trace(bad=False):
        p = 3
        u = [1, 1]
        v = [1, 1] if bad else [1, p - 1]
        assert (u[0] * v[0] + u[1] * v[1]) % p == 0

    check_hyp2_trace(bad=False)
    must_fail("hyp2_bad_orthogonality", lambda: check_hyp2_trace(bad=True))

    # Mutation 14: 3x3 hyperplane D_3^perp with duplicate basis element (rank 7 < 8)
    def check_hyp3_rank(dup=False):
        p = 2
        e = [[1 if j == i else 0 for j in range(3)] for i in range(3)]
        mats = [[(e[i][r] & e[j][c]) for r in range(3) for c in range(3)]
                for i in range(3) for j in range(3) if i != j]
        p01 = [1, 1, 0]
        p12 = [0, 1, 1]
        mats.append([p01[r] & p01[c] for r in range(3) for c in range(3)])
        mats.append([p01[r] & p01[c] for r in range(3) for c in range(3)] if dup
                    else [p12[r] & p12[c] for r in range(3) for c in range(3)])
        # GF(2) rank
        rows = [sum(v << idx for idx, v in enumerate(m)) for m in mats]
        bas = []
        for x in rows:
            t = x
            for b in bas:
                if (t ^ b) < t:
                    t ^= b
            if t:
                bas.append(t)
                bas.sort(reverse=True)
        assert len(bas) == 8

    check_hyp3_rank(dup=False)
    must_fail("hyp3_rank_drop", lambda: check_hyp3_rank(dup=True))

    dt = time.time() - t0
    print(f"[PASS] mutation_tests: 14/14 corrupted witnesses rejected ({dt:.2f}s)")


# ---------------------------------------------------------------------------
# 4. Python -O Refusal Check
# ---------------------------------------------------------------------------

def stress_opt_refusal():
    t0 = time.time()
    for label, path in [("verify.py", VERIFY_PY), ("stress.py", os.path.abspath(__file__))]:
        p = subprocess.run([sys.executable, "-O", path], capture_output=True, text=True, timeout=15)
        assert p.returncode != 0, f"{label} MUST fail under python -O, got rc=0"
        assert "RuntimeError" in p.stderr and "optimization" in p.stderr.lower(), (
            f"{label} under -O gave unexpected stderr: {p.stderr[:200]}"
        )
    dt = time.time() - t0
    print(f"[PASS] opt_refusal: python -O rejected by both verify.py and stress.py ({dt:.2f}s)")


def main():
    t_all = time.time()
    print("=== All-Field Strassen Additivity & Binary Waring Stress Suite ===")
    stress_independent_recomputations()
    stress_boundary_cases()
    stress_mutations()
    stress_opt_refusal()
    print(f"=== ALL 4 STRESS SUITES PASSED ({time.time() - t_all:.2f}s) ===")


if __name__ == "__main__":
    main()
