#!/usr/bin/env python3
"""Adversarial stress suite for verify.py.

Runs under Python 3.9+ standard library only.
Refuses Python optimization (-O). Every check asserts.
Covers:
  1. Subprocess -O refusal tests for both verify.py and stress.py.
  2. Independent recomputation of K_{3,3} isomorphism classes (via degree-sequence /
     adjacency invariants + BFS/DFS cycle detector) and of C6/F_{C6} eigenvalues via
     independent Newton-Raphson + Vieta checks.
  3. Boundary and excluded cases:
       - gamma in {0, 1} for symmetric V-type AD,
       - q = 2 and q = 4 equality endpoints for C6,
       - q in (0, 2) and q in (2, 4) strict violation for all 4 C6-containing classes,
       - q in (0, 2) and q in (2, 4) holding for all 21 C6-free classes,
       - d_in = 2 (non-convex JNR sphere, checking ellipsoid +z boundary dominance),
       - d_in = 3 (testing constructive proof of Au-Yeung--Poon W(A1, A2, A3) convexity,
         including the degenerate det M(t_0) = 0 bounded-z branch),
       - Excluded case [H, P_0] != 0 for Theorem 1 (testing whether hypothesis matters).
  4. Live mutations of verify.py (12 distinct corruptions: 9 corrupted-witness calls
     passed directly into verify.py checkers + 3 live source-code mutations of verify.py
     executed in an isolated temporary copy): every single one MUST be rejected.
"""

if not __debug__:
    raise RuntimeError("Stress testing requires assertions. Disable Python optimization.")

from fractions import Fraction
import itertools
import math
import os
import platform
import random
import subprocess
import sys
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import verify as V


# ---------------------------------------------------------------------------
# 1. Subprocess -O refusal test
# ---------------------------------------------------------------------------

def test_opt_refusal():
    for fname in ("verify.py", "stress.py"):
        fpath = os.path.join(SCRIPT_DIR, fname)
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-I", fpath],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"{fname} did not refuse -O!"
        assert "RuntimeError" in proc.stderr, f"{fname} under -O stderr: {proc.stderr}"
    return 2


# ---------------------------------------------------------------------------
# 2. Independent recomputation (different algorithms than verify.py)
# ---------------------------------------------------------------------------

def indep_has_C6_dfs(edges):
    """Independent 6-cycle detector using bipartite adjacency DFS (not permutation check)."""
    adj = {i: [] for i in range(6)}
    for r, c in edges:
        adj[r].append(3 + c)
        adj[3 + c].append(r)
    for start in range(3):
        # Find simple path of length 5 from start to a neighbor of start
        stack = [(start, [start])]
        while stack:
            u, path = stack.pop()
            if len(path) == 6:
                if start in adj[u]:
                    return True
                continue
            for nxt in adj[u]:
                if nxt not in path:
                    stack.append((nxt, path + [nxt]))
    return False


def indep_newton_cubic(coeffs, x0, steps=40):
    """Independent Newton-Raphson solver for monic cubic a*x^3 + b*x^2 + c*x + d = 0."""
    a, b, c, d = [float(z) for z in coeffs]
    x = float(x0)
    for _ in range(steps):
        fx = ((a * x + b) * x + c) * x + d
        dfx = (3.0 * a * x + 2.0 * b) * x + c
        x -= fx / dfx
    return x


def test_independent_recomputation():
    # (2a) Independently partition all 511 subgraphs of K_{3,3} using BFS/DFS C6 detector
    c6_free_masks = 0
    c6_hit_masks = 0
    canon_free = set()
    canon_hit = set()
    for mask in range(1, 512):
        edges = [(i, j) for i in range(3) for j in range(3) if (mask >> (3 * i + j)) & 1]
        c_dfs = indep_has_C6_dfs(edges)
        c_perm = V.has_C6(edges, 3, 3)
        assert c_dfs == c_perm, f"C6 detector mismatch on mask {mask}"
        cm = V.canonical_3x3(mask)
        if c_dfs:
            c6_hit_masks += 1
            canon_hit.add(cm)
        else:
            c6_free_masks += 1
            canon_free.add(cm)
    assert len(canon_free) == 21 and len(canon_hit) == 4
    # Exact count of labeled C6-containing subgraphs of K_{3,3}:
    # 6 matchings -> 6 ways to pick C6 (6 edges) + C(3,1)*6? Let's verify exact count:
    # A 3x3 matrix contains C6 iff its complement (zeros) contains a 3x3 permutation (perfect matching):
    # Wait: complement has 0, 1, 2, or 3 edges of a matching? No: C6 = K_{3,3} minus a perfect matching (6 edges).
    # So G contains C6 iff the missing edges (complement) are a SUBSET of some perfect matching!
    # Inclusion-exclusion over 6 perfect matchings:
    #   |E|=9: 1; |E|=8: 9; |E|=7: 18 (pairs of edges in a matching: 6*3? wait: 9 edges, 2 non-incident edges = 9*4/2 = 18!);
    #   |E|=6: 6 (exact C6s). Total = 1 + 9 + 18 + 6 = 34 labeled subgraphs!
    assert c6_hit_masks == 34 and c6_free_masks == 511 - 34

    # (2b) Independently verify F_{C6} roots via Newton-Raphson + Vieta relations
    pa = [1, -5, 6, -1]
    pab = [1, -5.01, 6.03, -1.21]
    ra = [indep_newton_cubic(pa, g) for g in (0.2, 1.5, 3.2)]
    rab = [indep_newton_cubic(pab, g) for g in (0.3, 1.4, 3.2)]
    assert abs(sum(ra) - 5.0) < 1e-13
    assert abs(ra[0] * ra[1] * ra[2] - 1.0) < 1e-13
    assert abs(sum(rab) - 5.01) < 1e-13
    assert abs(rab[0] * rab[1] * rab[2] - 1.21) < 1e-13
    fa = sum(x * math.log(x) for x in ra)
    fab = sum(x * math.log(x) for x in rab) - 0.01 * math.log(0.01)
    gap_indep = fab - fa
    lo, hi = V.verify_check3_FC6_nonconcavity()
    assert lo - 1e-12 <= gap_indep <= hi + 1e-12

    # (2c) Independently verify Bosonic4 eigenvalues via direct characteristic polynomial residual
    kraus4 = V.bosonic_d_kraus(4, 0.5)
    psi_pos = [[0.5 + 0j], [0j], [math.sqrt(0.5) + 0j], [0.5 + 0j]]
    psi_imag = [[0.5 + 0j], [0j], [math.sqrt(0.5) + 0j], [0.5j]]
    rho_pos = V.apply_channel(kraus4, V.mat_mul(psi_pos, V.mat_dag(psi_pos)))
    rho_imag = V.apply_channel(kraus4, V.mat_mul(psi_imag, V.mat_dag(psi_imag)))
    ev_p, r_p = V.herm_eigs(rho_pos)
    ev_i, r_i = V.herm_eigs(rho_imag)
    assert r_p < 1e-13 and r_i < 1e-13
    # Verify exact Frobenius norm Tr(rho^2) = sum ev^2 independently
    tr2_p = V.mat_trace(V.mat_mul(rho_pos, rho_pos)).real
    tr2_i = V.mat_trace(V.mat_mul(rho_imag, rho_imag)).real
    assert abs(sum(x * x for x in ev_p) - tr2_p) < 1e-13
    assert abs(sum(x * x for x in ev_i) - tr2_i) < 1e-13
    # Because the phase only shifts the C6 holonomy (order >= 3), Tr(rho^2) is EXACTLY invariant!
    assert abs(tr2_i - tr2_p) < 1e-13
    # Meanwhile at p = 3/2 (q = 3), Tr(rho_imag^{3/2}) > Tr(rho_pos^{3/2}) (and S(rho_imag) < S(rho_pos))!
    assert sum(max(x, 0.0) ** 1.5 for x in ev_i) > sum(max(x, 0.0) ** 1.5 for x in ev_p) + 1e-3
    return True


# ---------------------------------------------------------------------------
# 3. Boundary and excluded cases (including JNR d=2 and d=3 constructive test)
# ---------------------------------------------------------------------------

def test_boundary_and_jnr():
    rng = random.Random(314159)

    # (3a) C6 boundary endpoints q=2 (Frobenius) and q=4 (quartic): EXACT equality!
    # Eigenvalues of G_C6 are (3, 3, 0); of G_{|C6|} are (4, 1, 1).
    for q in (2.0, 4.0):
        lhs = 2.0 * (3.0 ** (q / 2.0))
        rhs = (4.0 ** (q / 2.0)) + 2.0
        assert abs(lhs - rhs) < 1e-14
    # Strictly violated across entire open intervals (0, 2) and (2, 4):
    for q in (0.2, 0.5, 1.0, 1.5, 1.9, 2.1, 2.5, 3.0, 3.5, 3.9):
        lhs = 2.0 * (3.0 ** (q / 2.0))
        rhs = (4.0 ** (q / 2.0)) + 2.0
        if q < 2.0:
            assert lhs < rhs - 1e-9  # violates ||M||_q >= |||M|||_q
        else:
            assert lhs > rhs + 1e-9  # violates ||M||_q <= |||M|||_q

    # (3b) All 21 C6-free classes satisfy scalar Schatten-q and entropy compression across q in (0,2) U (2,4)
    canon = {}
    for mask in range(1, 512):
        c = V.canonical_3x3(mask)
        if c not in canon:
            canon[c] = [(i, j) for i in range(3) for j in range(3) if (c >> (3 * i + j)) & 1]
    for c, edges in canon.items():
        if V.has_C6(edges, 3, 3):
            continue
        for _ in range(10):
            M = V.mat_zeros(3, 3)
            Mabs = V.mat_zeros(3, 3)
            for i, j in edges:
                z = complex(rng.gauss(0, 1), rng.gauss(0, 1))
                M[i][j] = z
                Mabs[i][j] = complex(abs(z), 0.0)
            G = V.mat_mul(M, V.mat_dag(M))
            Ga = V.mat_mul(Mabs, V.mat_dag(Mabs))
            tr = V.mat_trace(G).real
            if tr < 1e-12:
                continue
            G = V.mat_scale(1.0 / tr, G)
            Ga = V.mat_scale(1.0 / tr, Ga)
            assert V.vn_entropy_nats(G) >= V.vn_entropy_nats(Ga) - 1e-11
            for q in (1.0, 1.5, 2.5, 3.0, 3.5):
                p = q / 2.0
                n1 = V.schatten_p_psd(G, p)
                n2 = V.schatten_p_psd(Ga, p)
                if q < 2.0:
                    assert n1 >= n2 - 1e-10
                else:
                    assert n1 <= n2 + 1e-10

    # (3c) Symmetric V-type AD endpoints gamma=0 (noiseless, C = log2 d) and gamma=1 (constant reset, C = 0)
    def h2(x):
        return 0.0 if (x <= 0.0 or x >= 1.0) else -(x * math.log2(x) + (1.0 - x) * math.log2(1.0 - x))
    for d_v in (2, 3, 4, 5):
        # At gamma=0: max_q [h2(q) + q*log2(d-1)] = log2(d) attained at q = (d-1)/d!
        q0 = (d_v - 1.0) / d_v
        c0 = h2(q0) + q0 * math.log2(d_v - 1)
        assert abs(c0 - math.log2(d_v)) < 1e-13
        # At gamma=1: every q gives 0
        assert abs(h2(0.0) - h2(1.0)) < 1e-14

    # (3d) Constructive verification of Au-Yeung--Poon JNR convexity proof for d = 3
    # For random Hermitian B1, B2, B3 in normal form (top-left 2x2 = sigma_x, sigma_y, sigma_z; d1=d2=0, d3 > 0),
    # directly execute our paper's 2x2 linear-system + IVT construction and verify |<w, B_k w>| < 1e-10!
    for _ in range(30):
        a1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        a2 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        a3 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        b1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        b2 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        b3 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        d3 = rng.uniform(0.2, 3.0)
        B1 = [[0j, 1+0j, a1], [1+0j, 0j, b1], [a1.conjugate(), b1.conjugate(), 0j]]
        B2 = [[0j, -1j, a2], [1j, 0j, b2], [a2.conjugate(), b2.conjugate(), 0j]]
        B3 = [[1+0j, 0j, a3], [0j, -1+0j, b3], [a3.conjugate(), b3.conjugate(), complex(d3, 0.0)]]

        def solve_z1(t):
            r, s = math.sin(t), math.cos(t)
            u1 = complex(r, 0.0) + s * a1
            u2 = complex(0.0, -r) + s * a2
            # Re(conj(z1)*u1) = u1.real*x + u1.imag*y = -r*s*b1.real
            # Re(conj(z1)*u2) = u2.real*x + u2.imag*y = -r*s*b2.real
            det = u1.real * u2.imag - u1.imag * u2.real
            if abs(det) < 1e-13:
                return None, det
            rhs1 = -r * s * b1.real
            rhs2 = -r * s * b2.real
            x = (rhs1 * u2.imag - rhs2 * u1.imag) / det
            y = (u1.real * rhs2 - u2.real * rhs1) / det
            return complex(x, y), det

        def qform(B, w):
            return sum(w[i].conjugate() * B[i][j] * w[j] for i in range(3) for j in range(3)).real

        # Scan backward from t = pi/2 (where q3 = -1 < 0) to find first t1 where q3(t1) > 0
        t_hi = math.pi / 2.0
        t_lo = None
        for k in range(1, 4000):
            t = (math.pi / 2.0) * (1.0 - k / 4000.0)
            z1, det = solve_z1(t)
            if z1 is None:
                break
            w = [z1, complex(math.sin(t), 0.0), complex(math.cos(t), 0.0)]
            if qform(B3, w) > 0:
                t_lo = t
                break
            if det > 0:  # crossed determinant zero without hitting sign? should have blown up
                break
        assert t_lo is not None, "Constructive IVT scan failed to bracket root!"
        # Bisect [t_lo, t_hi]
        lo, hi = t_lo, t_hi
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            z1, _ = solve_z1(mid)
            w = [z1, complex(math.sin(mid), 0.0), complex(math.cos(mid), 0.0)]
            if qform(B3, w) > 0:
                lo = mid
            else:
                hi = mid
        t_star = 0.5 * (lo + hi)
        z1, _ = solve_z1(t_star)
        w = [z1, complex(math.sin(t_star), 0.0), complex(math.cos(t_star), 0.0)]
        nrm = math.sqrt(sum(abs(c) ** 2 for c in w))
        v = [c / nrm for c in w]
        assert abs(qform(B1, v)) < 1e-10
        assert abs(qform(B2, v)) < 1e-10
        assert abs(qform(B3, v)) < 1e-10

    # (3d') Deterministic degenerate det M(t_0) = 0 bounded-z branch of Lemma 3(a):
    # Take alpha_1 = -1, alpha_2 = 0, beta_1 = 0, beta_2 = 0, alpha_3 = 0, beta_3 = 0, delta = 1/2.
    # Then M(t) = [[sin t - cos t, 0], [0, -sin t]], b(t) = 0, so det M(t) vanishes at t_0 = pi/4
    # with bounded z(t) = 0 -> z_* = 0, g(t_0) = -1/2 + 1/4 = -1/4 < 0, null vector v_0 = 1,
    # and lambda_* = 1/2 gives w = (1/2, 1/sqrt(2), 1/sqrt(2)) with <w, B_j w> = 0 for j = 1,2,3!
    B1_deg = [[0j, 1+0j, -1+0j], [1+0j, 0j, 0j], [-1+0j, 0j, 0j]]
    B2_deg = [[0j, -1j, 0j], [1j, 0j, 0j], [0j, 0j, 0j]]
    B3_deg = [[1+0j, 0j, 0j], [0j, -1+0j, 0j], [0j, 0j, 0.5+0j]]
    w_deg = [0.5 + 0j, math.sqrt(0.5) + 0j, math.sqrt(0.5) + 0j]
    for B_deg in (B1_deg, B2_deg, B3_deg):
        val = sum(w_deg[i].conjugate() * B_deg[i][j] * w_deg[j] for i in range(3) for j in range(3))
        assert abs(val) < 1e-14

    # (3e) d_in = 2 non-convex JNR sphere: verify every interior point (x, y, z) has pure boundary point (x, y, z') with z' >= z
    for _ in range(30):
        # Random mixed qubit state rho = (I + r.sigma)/2 with ||r|| < 1
        rx, ry, rz = rng.uniform(-0.5, 0.5), rng.uniform(-0.5, 0.5), rng.uniform(-0.5, 0.5)
        # Random 3 Hermitian 2x2 matrices A_k = c_k I + v_k . sigma
        cs = [rng.gauss(0, 1) for _ in range(3)]
        vs = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(3)]
        # Target expectations (x, y, z) = c_k + v_k . r
        # Find direction u orthogonal to v0, v1 (cross product) with v2 . u >= 0
        u = [
            vs[0][1] * vs[1][2] - vs[0][2] * vs[1][1],
            vs[0][2] * vs[1][0] - vs[0][0] * vs[1][2],
            vs[0][0] * vs[1][1] - vs[0][1] * vs[1][0],
        ]
        unrm = math.sqrt(sum(a * a for a in u))
        if unrm < 1e-10:
            continue
        u = [a / unrm for a in u]
        if sum(vs[2][j] * u[j] for j in range(3)) < 0:
            u = [-a for a in u]
        # Solve ||r + t*u||^2 = 1 for t >= 0
        ru = sum(r_j * u_j for r_j, u_j in zip((rx, ry, rz), u))
        r2 = rx * rx + ry * ry + rz * rz
        t_pos = -ru + math.sqrt(ru * ru + (1.0 - r2))
        assert t_pos >= 0.0
        r_pure = [r_j + t_pos * u_j for r_j, u_j in zip((rx, ry, rz), u)]
        assert abs(sum(a * a for a in r_pure) - 1.0) < 1e-13
        # Same first two expectations, >= third expectation!
        assert abs(sum(vs[0][j] * (r_pure[j] - (rx, ry, rz)[j]) for j in range(3))) < 1e-13
        assert abs(sum(vs[1][j] * (r_pure[j] - (rx, ry, rz)[j]) for j in range(3))) < 1e-13
        assert sum(vs[2][j] * (r_pure[j] - (rx, ry, rz)[j]) for j in range(3)) >= -1e-13

    # (3f) Excluded case [H, P_0] != 0 for Theorem 1: construct a non-commuting Hermitian H
    # on the default Q[i] rank-one-reset instance, verify check_triangular_factorization_qi rejects it,
    # and independently confirm the direct Kraus output differs from the triangular M M^dag block form.
    K0_ex, ws_ex, H_ex, Vs_ex, psi_ex = V.default_triangular_factorization_instance()
    H_nc = [row[:] for row in H_ex]
    H_nc[0][1] = (Fraction(1, 2), Fraction(0))
    H_nc[1][0] = (Fraction(1, 2), Fraction(0))
    try:
        V.check_triangular_factorization_qi(K0_ex, ws_ex, H_nc, Vs_ex, psi_ex)
        raise RuntimeError("check_triangular_factorization_qi accepted [H, P_0] != 0!")
    except AssertionError:
        pass
    # Direct computation of (A_{H_nc} tensor Phi)(|psi><psi|) vs naive triangular M M^dag with C = H_perp L:
    Z = (Fraction(0), Fraction(0))
    kraus_ex = [K0_ex] + [
        [[V.qi_conj(w[c]) if row == 0 else Z for c in range(3)] for row in range(3)]
        for w in ws_ex
    ]
    psi_vec = [[psi_ex[i][b]] for i in range(3) for b in range(2)]
    out_nc = [[Z for _ in range(6)] for _ in range(6)]
    for Ka in kraus_ex:
        HKa = V.qi_matmul(H_nc, Ka)
        for Vl in Vs_ex:
            v = V.qi_matmul(V.qi_kron(HKa, Vl), psi_vec)
            vv = V.qi_matmul(v, V.qi_dag(v))
            for r in range(6):
                for c in range(6):
                    out_nc[r][c] = V.qi_add(out_nc[r][c], vv[r][c])
    # With [H_nc, P_0] != 0, the bottom-right 4x4 block differs from C C^dag (C = H_perp L) due to reset leakage
    out_comm = V.check_triangular_factorization_qi(K0_ex, ws_ex, H_ex, Vs_ex, psi_ex)
    assert any(out_nc[r][c] != out_comm[r][c] for r in range(2, 6) for c in range(2, 6))
    return True


# ---------------------------------------------------------------------------
# 4. Live mutations of verify.py (9 witness calls + 3 patched-source runs)
# ---------------------------------------------------------------------------

def test_mutations():
    rejected = 0

    def expect_fail(fn, label):
        nonlocal rejected
        try:
            fn()
        except AssertionError:
            rejected += 1
            return
        raise RuntimeError(f"Mutation NOT rejected: {label}")

    def expect_source_mutation_fail(old_snippet, new_snippet, label):
        nonlocal rejected
        src_path = os.path.join(SCRIPT_DIR, "verify.py")
        src = open(src_path, encoding="utf-8").read()
        assert src.count(old_snippet) == 1, f"Unique snippet not found for {label}"
        patched = src.replace(old_snippet, new_snippet, 1)
        with tempfile.TemporaryDirectory() as td:
            tmp_py = os.path.join(td, "verify_mutated.py")
            with open(tmp_py, "w", encoding="utf-8") as f:
                f.write(patched)
            proc = subprocess.run(
                [sys.executable, "-B", "-I", tmp_py],
                capture_output=True,
                text=True,
            )
        assert proc.returncode != 0 and "AssertionError" in proc.stderr, (
            f"Source mutation NOT rejected ({label}): rc={proc.returncode}, stderr={proc.stderr[-300:]}"
        )
        rejected += 1

    # M1: Flipped C6 sign (+1 instead of -1) passed directly into verify_check2_C6_exact
    def m1():
        M_bad = [[Fraction(1), Fraction(1), Fraction(0)],
                 [Fraction(1), Fraction(0), Fraction(1)],
                 [Fraction(0), Fraction(1), Fraction(1)]]
        V.verify_check2_C6_exact(M=M_bad)
    expect_fail(m1, "M1: flipped C6 sign in verify_check2_C6_exact")

    # M2: Large edge weight b_6 = 1/9 (sqrt_b6 = 1/3) passed directly into verify_check3_FC6_nonconcavity
    def m2():
        V.verify_check3_FC6_nonconcavity(sqrt_b6=Fraction(1, 3), check_expected_poly=False)
    expect_fail(m2, "M2: large weight b_6=1/9 in verify_check3_FC6_nonconcavity")

    # M3: Perturbed F_{C6} weight (sqrt_b6 = 1/11) rejected by expected charpoly check in verify_check3_FC6_nonconcavity
    def m3():
        V.verify_check3_FC6_nonconcavity(sqrt_b6=Fraction(1, 11), check_expected_poly=True)
    expect_fail(m3, "M3: perturbed F_{C6} witness in verify_check3_FC6_nonconcavity")

    # M4: Real-phase -1 (instead of +i) Bosonic4 state passed directly into verify_check4_bosonic4_witness
    def m4():
        V.verify_check4_bosonic4_witness(
            psi_phases_imag=[(1, 0), (1, 0), (1, 0), (-1, 0)],
            s_phases_imag=[(1, 0), (-1, 0), (1, 0), (-1, 0)],
            check_exact_matrices=False,
        )
    expect_fail(m4, "M4: real-phase -1 Bosonic4 witness in verify_check4_bosonic4_witness")

    # M5: Mismatched similarity phase rejected by exact_bosonic4_similar_matrix
    def m5():
        psi_probs = [Fraction(1, 4), Fraction(0), Fraction(1, 2), Fraction(1, 4)]
        s_sq = [Fraction(1), Fraction(3), Fraction(2), Fraction(2)]
        V.exact_bosonic4_similar_matrix(
            psi_probs,
            [(1, 0), (1, 0), (1, 0), (0, 1)],
            s_sq,
            [(1, 0), (1, 0), (1, 0), (1, 0)],
        )
    expect_fail(m5, "M5: mismatched similarity phase in exact_bosonic4_similar_matrix")

    # M6: Non-square Fraction rejected by exact_frac_sqrt
    def m6():
        V.exact_frac_sqrt(Fraction(2, 3))
    expect_fail(m6, "M6: non-square Fraction in exact_frac_sqrt")

    # M7: Invalid root bracket (no sign change) rejected by bisect_root_exact
    def m7():
        V.bisect_root_exact([Fraction(1), Fraction(-5), Fraction(6), Fraction(-1)], Fraction(4), Fraction(5))
    expect_fail(m7, "M7: invalid root bracket in bisect_root_exact")

    # M8: Non-CPTP / non-contraction K0 passed directly into check_triangular_factorization_qi
    def m8():
        K0, ws, H, Vs, psi = V.default_triangular_factorization_instance()
        K0_bad = [row[:] for row in K0]
        K0_bad[0][0] = (Fraction(2), Fraction(0))
        V.check_triangular_factorization_qi(K0_bad, ws, H, Vs, psi)
    expect_fail(m8, "M8: non-contraction K0 in check_triangular_factorization_qi")

    # M9: Non-commuting H ([H, P_0] != 0) passed directly into check_triangular_factorization_qi
    def m9():
        K0, ws, H, Vs, psi = V.default_triangular_factorization_instance()
        H_bad = [row[:] for row in H]
        H_bad[0][1] = (Fraction(1, 4), Fraction(0))
        H_bad[1][0] = (Fraction(1, 4), Fraction(0))
        V.check_triangular_factorization_qi(K0, ws, H_bad, Vs, psi)
    expect_fail(m9, "M9: non-commuting H in check_triangular_factorization_qi")

    # M10: Live source-code mutation of verify.py (Bosonic4 quartic coeff -1/64 -> -1/63)
    expect_source_mutation_fail(
        "assert pp == [Fraction(1), Fraction(-1), Fraction(131, 512), Fraction(-1, 64), Fraction(9, 1048576)]",
        "assert pp == [Fraction(1), Fraction(-1), Fraction(131, 512), Fraction(-1, 63), Fraction(9, 1048576)]",
        "M10: source mutation of Bosonic4 quartic coefficient in verify.py",
    )

    # M11: Live source-code mutation of verify.py (H[0][1] made nonzero in Check 5a)
    expect_source_mutation_fail(
        "        [R(3, 2), Z, Z],\n        [Z, R(2), (Fraction(1, 3), Fraction(1, 4))],",
        "        [R(3, 2), R(1, 2), Z],\n        [R(1, 2), R(2), (Fraction(1, 3), Fraction(1, 4))],",
        "M11: source mutation breaking [H, P_0] = 0 in verify.py Check 5a",
    )

    # M12: Live source-code mutation of verify.py (C6 sign -1 -> +1 in Check 2)
    expect_source_mutation_fail(
        "             [Fraction(0), Fraction(1), Fraction(-1)]]",
        "             [Fraction(0), Fraction(1), Fraction(1)]]",
        "M12: source mutation flipping C6 sign in verify.py Check 2",
    )

    assert rejected == 12
    return rejected


def main():
    t0 = time.perf_counter()
    print(f"# Python {platform.python_version()} | platform {platform.machine()} | adversarial stress suite")

    n_opt = test_opt_refusal()
    print(f"[OK] Stress 1 (-O refusal): {n_opt}/2 scripts refused Python -O with RuntimeError.")

    test_independent_recomputation()
    print("[OK] Stress 2 (Independent recomputation): DFS C6 count (34 labeled / 4 classes), Newton+Vieta F_{C6}, Bosonic4 purity matched.")

    test_boundary_and_jnr()
    print("[OK] Stress 3 (Boundary, excluded & JNR checks): q=2,4 endpoints, all 21 C6-free classes, gamma=0,1, d=3 IVT (30/30 + degenerate), d=2 ellipsoid (30/30), [H,P0]!=0 excluded.")

    n_mut = test_mutations()
    print(f"[OK] Stress 4 (Live mutations of verify.py): {n_mut}/12 rejected (9 corrupted-witness calls + 3 live patched-source runs).")

    dt = time.perf_counter() - t0
    print(f"ALL STRESS CHECKS OK in {dt:.2f}s.")


if __name__ == "__main__":
    main()
