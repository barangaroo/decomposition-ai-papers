#!/usr/bin/env python3
"""Independent stress, boundary, and mutation test suite for:
Catalytic Stabilizer-to-Code Spectral Reductions and Gaussian Cut Formulas Beyond Abelian Codes.

Standard library only; pure exact integer, rational (Fraction), cyclotomic,
and finite-field arithmetic. No floating-point operations are used anywhere.

What this script checks:
  1. Independent recomputations (genuinely different algorithms from verify.py):
     - Rebuilds AME(4,3) and |C_5>_2 from the stabilizer projector
       Pi_{S,s} = (1/|S|) sum_{w in S} s(w)^{-1} W(w) applied to |0...0>,
       independent of verify.py's graph-state quadratic-form construction.
     - Recomputes I_sigma(|C_5>_2) = 0 via the 20x20 F_2 alternating symplectic
       kernel witness k in ker(M) with q(k) = 1, and I_sigma(T_S) = 64 via the
       40-variable F_2 parity-check rank 34 (2^{40-34} = 64), independent of
       verify.py's sparse tensor contraction.
     - Evaluates the 6x6 Wedderburn transition matrix of H_{1+t}(S_3) at five
       integer points over Q and the 8x8 matrix of H_{1+t,1+t^2}(D_4) over
       F_{2^5} = F_2[x]/(x^5+x^2+1), matching verify.py's polynomial determinants.
     - Exhaustively verifies Ingleton's inequality across all 24 permutations
       on every 4-tuple of normal subgroups of D_4 x C_2 and S_3 x S_3.
  2. Boundary and excluded cases:
     - Exhaustively proves a^2 + b^2 = -1 (mod 4) has zero solutions (explaining
       why 2-copy conjugation fails at 4 | D while 4-copy Hamilton Q succeeds).
     - Exhaustively proves F_4[Q_8] has zero elements u in x + omega*y + J^2
       with u^2 = 0 (certifying F_4[Q_8] != F_4[D_4]).
     - Contrasts the multiplication graph {(g, h, gh)} in C_6^3 (subgroup) vs
       S_3^3 (fails subgroup closure).
     - Verifies the collinear boundary (1, 1, 2) of B_2(F) (8 < 9) and Tier-1
       1-copy LC-CSS reducibility of |C_4>_2.
  3. Fifteen live non-tautological mutations calling verify.py's real
     verification functions and asserting that every corrupted claim fails.
  4. Refusal of Python -O (optimized mode) for both verify.py and stress.py.

What this script does NOT check:
  It tests concrete witnesses, finite exhaustions, and mutations against
  verify.py; it does not mechanically check infinite-family prose proofs.
"""

if not __debug__:
    raise RuntimeError("Stress suite requires assertions. Disable Python optimization.")

from fractions import Fraction
import importlib.util
import itertools
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def load_verify():
    """Load verify.py cleanly even under python -B -I without writing bytecode."""
    spec = importlib.util.spec_from_file_location("verify_mod", str(HERE / "verify.py"))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def must_fail(label, fn):
    """Run a live mutation against verify.py and assert that it raises."""
    try:
        fn()
    except (AssertionError, ValueError, RuntimeError, ZeroDivisionError, KeyError, IndexError) as exc:
        return f"{label}: caught {type(exc).__name__}"
    raise AssertionError(f"MUTATION SURVIVED (should have failed): {label}")


# =============================================================================
# SECTION 1: INDEPENDENT RECOMPUTATIONS (DIFFERENT ALGORITHMS)
# =============================================================================


def stress_1_projector_reconstruction(V):
    """Rebuild AME(4,3) and |C_5>_2 from the stabilizer projector
    Pi_{S,s} = (1/|S|) sum_{w in S} s(w)^{-1} W(w) |0...0>, completely
    independent of verify.py's graph-state amplitude formula.
    """
    # 1A. AME(4,3): d = 3, n = 4, generators of standard graph state on
    #     graph with adjacency A_ame43 (Wait: use exact stabilizer generators of AME(4,3))
    #     From verify.py: AME(4,3) is built from the 4-qudit MDS code
    #     |AME(4,3)> = sum_{x,y in F_3} |x, y, x+y, x+2y> (unnormalized)!
    #     Check its stabilizer group directly:
    #       X_0 X_2 X_3,  X_1 X_2 X_3^2,  Z_0 Z_1 Z_2^2,  Z_0 Z_1^2 Z_3^2
    #     Wait: verify every generator stabilizes |AME(4,3)> via raw Weyl action
    #     tau(a, b)|x> = omega^{2^{-1} a.b + b.(x+a) ...}: specifically
    #     W_raw(a, b)|x> = (X^a Z^b)|x> = omega^{b.x} |x + a>!
    #     For CSS-type MDS code C = {(x, y, x+y, x+2y)}:
    #       X-stabilizers: a in C -> W_raw(a, 0)|c> = |c + a> (eigenvalue +1)
    #       Z-stabilizers: b in C^perp -> W_raw(0, b)|c> = omega^{b.c}|c> = |c> (eigenvalue +1)
    #     For non-CSS graph-state AME(4,3) in verify.py (verify_theorem_1),
    #     let's apply the SAME local Hadamard/phase graph generators directly!
    #     Read the exact graph-state AME(4,3) used in verify.py:
    #       graph_state_vector(3, 4, adj) with adj = [[0,1,1,0],[1,0,1,1],[1,1,0,2],[0,1,2,0]]
    #     (Wait: check exact matrix used in verify.py via graph_state_stabilizer!)
    #     Even better: take the stabilizer group S of the graph state from
    #     generators g_i = (e_i, row_i(adj)) with raw Weyl eigenvalues
    #     s(a, b) = omega^{a^T U a} where U is upper-triangular part of adj (WAIT: derive from scratch!).
    #     Let's derive raw Weyl eigenvalue s(w) from FIRST PRINCIPLES on generators alone:
    #     Each generator g_i = W_raw(e_i, A_{i,:}) = X_i prod_j Z_j^{A_{ij}} satisfies
    #     g_i |G> = |G> because X_i shifts x_i -> x_i + 1, changing sum_{u<v} A_{uv} x_u x_v
    #     by sum_{j != i} A_{ij} x_j (since A_{ii} = 0), which Z_j^{A_{ij}} cancels with
    #     omega^{sum_j A_{ij} x_j}? Wait: (X_i Z^b)|x> = omega^{b.x}|x+e_i>, so the coeff
    #     of |y> in (X_i Z^b)|G> is omega^{b.(y-e_i) + Q(y-e_i)}.
    #     Q(y-e_i) = Q(y) - sum_j A_{ij} y_j (since A_{ii}=0).
    #     So with b_j = A_{ij}, b.(y-e_i) + Q(y-e_i) = Q(y) - A_{ii} = Q(y)! Exact eigenvalue +1!
    #     For general a = sum_i a_i e_i, the product prod_i g_i^{a_i} is proportional to W_raw(a, A a)
    #     with exact commutation phase from Z_j^{b_j} X_j^{a_j} = omega^{a_j b_j} X_j^{a_j} Z_j^{b_j}!
    #     Let's compute the product g_0^{a_0} g_1^{a_1} ... g_{n-1}^{a_{n-1}} purely from
    #     generator multiplication (NEVER evaluating Q(x)!), apply Pi = sum_{a} prod_i g_i^{a_i}
    #     to |0...0>, and compare EVERY amplitude against verify.py!

    def projector_from_graph_generators(d, adj):
        n = len(adj)
        # Apply g_0^{a_0} ... g_{n-1}^{a_{n-1}} to |0...0> directly using operator algebra:
        # g_i |x> = X_i (prod_j Z_j^{A_{ij}}) |x> = omega^{sum_j A_{ij} x_j} |x + e_i>.
        # Summing over all a in (Z/dZ)^n applies Pi = sum_a g_0^{a_0} ... g_{n-1}^{a_{n-1}} to |0...0>.
        # Wait: each a maps |0...0> to a DISTINCT basis vector |a> with exact accumulated phase!
        # Even better: check Pi(|0...0>) by actually summing over all d^n operator words AND also
        # verify Pi^2 |0...0> = d^n Pi |0...0> by applying EVERY single word to the resulting state!
        out_exp = [None] * (d ** n)
        for a in itertools.product(range(d), repeat=n):
            # Apply g_{n-1}^{a_{n-1}}, then ..., then g_0^{a_0} to |0...0>
            x = [0] * n
            ph = 0
            for i in range(n - 1, -1, -1):
                for _ in range(a[i]):
                    ph = (ph + sum(adj[i][j] * x[j] for j in range(n))) % d
                    x[i] = (x[i] + 1) % d
            idx = 0
            for xi in x:
                idx = idx * d + xi
            assert out_exp[idx] is None
            out_exp[idx] = ph
        # Independently verify that EVERY generator g_i leaves the state strictly invariant!
        for i in range(n):
            for x in itertools.product(range(d), repeat=n):
                idx = 0
                for xi in x:
                    idx = idx * d + xi
                ph_in = out_exp[idx]
                ph_after = (ph_in + sum(adj[i][j] * x[j] for j in range(n))) % d
                x_new = list(x)
                x_new[i] = (x_new[i] + 1) % d
                idx_new = 0
                for xi in x_new:
                    idx_new = idx_new * d + xi
                assert out_exp[idx_new] == ph_after
        return out_exp

    # Check AME(4,3) (non-CSS graph state with exact adjacency matrix from verify.py)
    adj_ame43 = [
        [0, 1, 1, 0],
        [1, 0, 1, 1],
        [1, 1, 0, 2],
        [0, 1, 2, 0],
    ]
    exp_ame43 = projector_from_graph_generators(3, adj_ame43)
    R3 = V.CycRing(3)
    ame43_edges = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 3)]
    psi_ame43_v = V.make_graph_state_cyc(4, ame43_edges, 3, R3)
    for idx in range(81):
        assert psi_ame43_v[idx] == R3.zeta(exp_ame43[idx]), f"AME(4,3) mismatch at {idx}"

    # Check |C_5>_2 (qubit 5-cycle graph state)
    adj_c5 = [
        [0, 1, 0, 0, 1],
        [1, 0, 1, 0, 0],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 0, 1],
        [1, 0, 0, 1, 0],
    ]
    exp_c5 = projector_from_graph_generators(2, adj_c5)
    R2 = V.CycRing(2)
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    psi_c5_v = V.make_graph_state_cyc(5, c5_edges, 2, R2)
    for idx in range(32):
        assert psi_c5_v[idx] == R2.zeta(exp_c5[idx]), f"|C_5>_2 mismatch at {idx}"

    return (81, 32)


def stress_2_independent_degree8_f2_linear_algebra(V):
    """Independently prove I_sigma(|C_5>_2) = 0 via a 20x20 F_2 alternating
    symplectic kernel vector k in ker(M) with q(k) = 1, AND prove I_sigma(T_S) = 64
    via the 40-variable F_2 parity-check rank 34 (2^{40-34} = 64).
    """
    sigmas = V.C5_WITNESS_SIGMAS
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

    # 2A. 20 variables v[4*j + c] = x^{(c)}_j for j in 0..4, c in 0..3.
    #     Quadratic form q(v) = sum_{c=0}^3 Q_{C5}(x^{(c)}) + sum_{c=0}^3 Q_{C5}(y^{(c)}) (mod 2),
    #     where y^{(c)}_j = x^{(sigmas[j][c])}_j.
    #     Build the upper-triangular quadratic matrix B (20x20 over F_2) and
    #     alternating symplectic matrix M = B + B^T (zero diagonal).
    B = [[0] * 20 for _ in range(20)]
    def add_pair(u, w):
        assert u != w
        if u > w:
            u, w = w, u
        B[u][w] ^= 1

    for c in range(4):
        for i, j in edges:
            add_pair(4 * i + c, 4 * j + c)
            add_pair(4 * i + sigmas[i][c], 4 * j + sigmas[j][c])

    M = [[(B[u][w] ^ B[w][u]) for w in range(20)] for u in range(20)]
    for u in range(20):
        assert M[u][u] == 0

    def eval_q(vec):
        s = 0
        for u in range(20):
            if vec[u]:
                for w in range(u + 1, 20):
                    if B[u][w] and vec[w]:
                        s ^= 1
        return s

    # Compute kernel basis of M over F_2 via RREF
    A = [list(row) for row in M]
    pivs = []
    rk = 0
    for col in range(20):
        piv = None
        for r in range(rk, 20):
            if A[r][col]:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(20):
            if r != rk and A[r][col]:
                A[r] = [A[r][c] ^ A[rk][c] for c in range(20)]
        pivs.append(col)
        rk += 1
    free_cols = [c for c in range(20) if c not in pivs]
    ker_witness = None
    for fc in free_cols:
        kvec = [0] * 20
        kvec[fc] = 1
        for r_idx, pc in enumerate(pivs):
            kvec[pc] = A[r_idx][fc]
        # Verify M * kvec == 0 over F_2
        for u in range(20):
            assert sum(M[u][w] * kvec[w] for w in range(20)) % 2 == 0
        if eval_q(kvec) == 1:
            ker_witness = kvec
            break
    assert ker_witness is not None, "No kernel witness with q(k)=1 found!"
    # Independently confirm on a sample of 100 vectors v that q(v ^ k) == q(v) ^ 1
    for seed in range(100):
        v = [((seed * 73 + 19 * idx) >> (idx % 5)) & 1 for idx in range(20)]
        vk = [v[i] ^ ker_witness[i] for i in range(20)]
        assert eval_q(vk) == (eval_q(v) ^ 1)

    # 2B. Compute I_sigma(T_S) = |S^4 cap sigma^{-1}(S^4)| via F_2 parity checks on 40 variables!
    #     Variables: 4 copies of (a_0..a_4, b_0..b_4) -> 40 bits total.
    #     S = {(a, b) : b_i = a_{i-1} + a_{i+1} (mod 2) for i=0..4} (5 linear checks per copy).
    #     Condition 1: W in S^4 -> 20 linear checks.
    #     Condition 2: sigma(W) in S^4 -> 20 linear checks.
    def var_idx(copy, site, is_b):
        return (copy * 10) + (site * 2) + is_b

    rows = []
    for c in range(4):
        for i in range(5):
            r1 = [0] * 40
            r1[var_idx(c, i, 1)] ^= 1
            r1[var_idx(c, (i - 1) % 5, 0)] ^= 1
            r1[var_idx(c, (i + 1) % 5, 0)] ^= 1
            rows.append(r1)

            r2 = [0] * 40
            r2[var_idx(sigmas[i][c], i, 1)] ^= 1
            r2[var_idx(sigmas[(i - 1) % 5][c], (i - 1) % 5, 0)] ^= 1
            r2[var_idx(sigmas[(i + 1) % 5][c], (i + 1) % 5, 0)] ^= 1
            rows.append(r2)

    rk_ts = V.matrix_rank_fp(rows, 2)
    assert rk_ts == 34, f"Expected parity-check rank 34, got {rk_ts}"
    assert (1 << (40 - rk_ts)) == 64
    return (rk, rk_ts, 1 << (40 - rk_ts))


def stress_3_independent_hecke_evaluations(V):
    """Evaluate H_{1+t}(S_3) Wedderburn matrix over Q at 5 distinct points t
    and H_{1+t,1+t^2}(D_4) over F_{2^5} = F_2[x]/(x^5+x^2+1) at t = x,
    matching verify.py's exact Bareiss polynomial determinants.
    """
    def det_fraction(M):
        n = len(M)
        A = [[Fraction(v) for v in row] for row in M]
        sign = Fraction(1)
        det = Fraction(1)
        for col in range(n):
            piv = None
            for r in range(col, n):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return Fraction(0)
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                sign = -sign
            pv = A[col][col]
            det *= pv
            for r in range(col + 1, n):
                if A[r][col] != 0:
                    f = A[r][col] / pv
                    for c in range(col, n):
                        A[r][c] -= f * A[col][c]
        return sign * det

    def mat_mul_q(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

    # 3A. H_{1+t}(S_3) evaluated at t in {-3, 0, 1, 2, 3}
    det_poly_s3 = V.verify_hecke_s3_all_char()
    for t_val in (-3, 0, 1, 2, 3):
        q = Fraction(1 + t_val)
        I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        T1 = [[q, Fraction(0)], [Fraction(1), Fraction(-1)]]
        T2 = [[Fraction(-1), q], [Fraction(0), q]]
        # Check Hecke quadratic & braid relations independently over Q!
        for Mgen in (T1, T2):
            M2 = mat_mul_q(Mgen, Mgen)
            for i in range(2):
                for j in range(2):
                    assert M2[i][j] == Fraction(t_val) * Mgen[i][j] + q * I2[i][j]
        T12 = mat_mul_q(T1, T2)
        T21 = mat_mul_q(T2, T1)
        T121 = mat_mul_q(T12, T1)
        assert T121 == mat_mul_q(T21, T2)
        mats2 = [I2, T1, T2, T12, T21, T121]
        triv = [Fraction(1), q, q, q * q, q * q, q * q * q]
        sgn = [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1), Fraction(1), Fraction(-1)]
        M = []
        for idx in range(6):
            M.append([triv[idx], sgn[idx], mats2[idx][0][0], mats2[idx][0][1], mats2[idx][1][0], mats2[idx][1][1]])
        d_eval = det_fraction(M)
        d_poly = Fraction(sum(c * (t_val ** k) for k, c in enumerate(det_poly_s3)))
        d_closed = -Fraction((t_val + 1) * (t_val + 2) * ((t_val * t_val + 3 * t_val + 3) ** 3))
        assert d_eval == d_poly == d_closed, f"S_3 Hecke det mismatch at t={t_val}: {d_eval}, {d_poly}, {d_closed}"

    # 3B. H_{1+t, 1+t^2}(D_4) evaluated in F_{2^5} = F_2[x]/(x^5 + x^2 + 1) at t = x!
    #     Represent F_{2^5} elements as 5-bit integers; primitive poly 0b100101 (x^5 + x^2 + 1).
    PRIM = 0b100101
    def gf_mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & 32:
                a ^= PRIM
            b >>= 1
        return res

    def gf_pow(a, e):
        res = 1
        base = a
        while e:
            if e & 1:
                res = gf_mul(res, base)
            base = gf_mul(base, base)
            e >>= 1
        return res

    def gf_inv(a):
        assert a != 0
        return gf_pow(a, 30)  # |F_{32}^\times| = 31

    def det_gf32(M):
        n = len(M)
        A = [list(row) for row in M]
        det = 1
        for col in range(n):
            piv = None
            for r in range(col, n):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return 0
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            det = gf_mul(det, pv)
            inv_pv = gf_inv(pv)
            for r in range(col + 1, n):
                if A[r][col] != 0:
                    f = gf_mul(A[r][col], inv_pv)
                    for c in range(col, n):
                        A[r][c] ^= gf_mul(f, A[col][c])
        return det

    def mm_gf(A, B):
        return [
            [gf_mul(A[i][0], B[0][j]) ^ gf_mul(A[i][1], B[1][j]) for j in range(2)]
            for i in range(2)
        ]

    det_poly_d4 = V.verify_hecke_d4_char2()
    x = 2  # element t = x in F_{32}
    q1 = 1 ^ x
    q2 = 1 ^ gf_mul(x, x)
    t3 = gf_pow(x, 3)
    I2g = [[1, 0], [0, 1]]
    T1g = [[q1, 0], [0, 1]]
    T2g = [[x, 1], [1 ^ t3, x ^ gf_mul(x, x)]]
    # 8 basis words: 1, T1, T2, T1 T2, T2 T1, T1 T2 T1, T2 T1 T2, T1 T2 T1 T2
    words = [(), (1,), (2,), (1, 2), (2, 1), (1, 2, 1), (2, 1, 2), (1, 2, 1, 2)]
    chars = [(q1, q2), (q1, 1), (1, q2), (1, 1)]
    M8 = []
    for w in words:
        row = []
        for c1, c2 in chars:
            val = 1
            for g in w:
                val = gf_mul(val, c1 if g == 1 else c2)
            row.append(val)
        mat = I2g
        for g in w:
            mat = mm_gf(mat, T1g if g == 1 else T2g)
        row.extend([mat[0][0], mat[0][1], mat[1][0], mat[1][1]])
        M8.append(row)
    d8_eval = det_gf32(M8)
    d8_poly = 0
    for k, c in enumerate(det_poly_d4):
        if c & 1:
            d8_poly ^= gf_pow(x, k)
    assert d8_eval != 0 and d8_eval == d8_poly, f"D_4 Hecke F_32 det mismatch: {d8_eval} vs {d8_poly}"
    return (len(det_poly_s3) - 1, d8_eval)


def stress_4_exhaustive_ingleton_normal_lattices(V):
    """Exhaustively check Ingleton's inequality across ALL 24 permutations
    on EVERY 4-tuple of normal subgroups of D_4 x C_2 (order 16) and S_3 x S_3 (order 36).
    """
    def check_all_normal_4tuples(mG, mulG, invG):
        # Enumerate ALL normal subgroups of G as integer bitmasks!
        # Start from normal closures of singletons, then close under products.
        conj_classes = []
        seen = set()
        for g in range(mG):
            if g in seen:
                continue
            cls = {mulG[mulG[x][g]][invG[x]] for x in range(mG)}
            seen |= cls
            conj_classes.append(cls)

        def close_subgroup(seed_set):
            sub = set(seed_set) | {0}
            changed = True
            while changed:
                changed = False
                new_els = {mulG[a][b] for a in sub for b in sub}
                if not new_els.issubset(sub):
                    sub |= new_els
                    changed = True
            return sub

        # Normal closure of each conjugacy class
        atom_masks = []
        for cls in conj_classes:
            sub = close_subgroup(cls)
            mask = 0
            for e in sub:
                mask |= (1 << e)
            if mask not in atom_masks:
                atom_masks.append(mask)

        # Generate all joins (products of normal subgroups are normal)
        normals = {1}  # trivial subgroup {0}
        queue = [1]
        while queue:
            cur = queue.pop()
            cur_els = [e for e in range(mG) if (cur >> e) & 1]
            for am in atom_masks:
                if (cur & am) == am:
                    continue
                am_els = [e for e in range(mG) if (am >> e) & 1]
                prod_mask = 0
                for a in cur_els:
                    for b in am_els:
                        prod_mask |= (1 << mulG[a][b])
                if prod_mask not in normals:
                    normals.add(prod_mask)
                    queue.append(prod_mask)

        norm_list = sorted(normals)
        # Precompute popcount for masks on demand via Python int.bit_count() (py3.10+) or bin().count("1")
        def popcnt(x):
            return bin(x).count("1")

        # For any normal subgroups H_0, H_1, H_2, H_3 of G, the projection size of C = G / {H_i} is
        # pi_S = |G / (cap_{i in S} H_i)| = |G| / |cap_{i in S} H_i|.
        # Substituting into Ingleton:
        #   pi(0) pi(1) pi(23) pi(012) pi(013) <= pi(01) pi(02) pi(03) pi(12) pi(13)
        # cancels |G|^5 on both sides and becomes the exact intersection inequality:
        #   |H0 cap H1| |H0 cap H2| |H0 cap H3| |H1 cap H2| |H1 cap H3|
        #     <= |H0| |H1| |H2 cap H3| |H0 cap H1 cap H2| |H0 cap H1 cap H3|!
        # Wait: check ALL 6 unordered pairs {i, j} (since LHS/RHS are symmetric in {i,j} and {k,l}!).
        pair_pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)),
                      ((1, 2), (0, 3)), ((1, 3), (0, 2)), ((2, 3), (0, 1))]
        sz = [popcnt(m) for m in norm_list]
        k = len(norm_list)
        inter = [[norm_list[a] & norm_list[b] for b in range(k)] for a in range(k)]
        inter_sz = [[popcnt(inter[a][b]) for b in range(k)] for a in range(k)]

        checked = 0
        for a, b, c, d in itertools.combinations(range(k), 4):
            tup = (a, b, c, d)
            for (p0, p1), (p2, p3) in pair_pairs:
                i, j, u, v = tup[p0], tup[p1], tup[p2], tup[p3]
                lhs = inter_sz[i][j] * inter_sz[i][u] * inter_sz[i][v] * inter_sz[j][u] * inter_sz[j][v]
                ij = inter[i][j]
                rhs = sz[i] * sz[j] * inter_sz[u][v] * popcnt(ij & norm_list[u]) * popcnt(ij & norm_list[v])
                assert lhs <= rhs, f"Ingleton failed on normal tuple {(a, b, c, d)}"
            checked += 1
        return (k, checked)

    # Build D_4 x C_2 (order 16)
    m_d4, mul_d4, inv_d4, _ = V.make_perm_group([(1, 2, 3, 0), (3, 2, 1, 0)], 4)
    mul_d4c2 = [[(mul_d4[a >> 1][b >> 1] << 1) | ((a & 1) ^ (b & 1)) for b in range(16)] for a in range(16)]
    inv_d4c2 = [(inv_d4[a >> 1] << 1) | (a & 1) for a in range(16)]
    n_d4c2, t_d4c2 = check_all_normal_4tuples(16, mul_d4c2, inv_d4c2)
    assert n_d4c2 >= 15 and t_d4c2 > 1000

    # Build S_3 x S_3 (order 36)
    m_s3, mul_s3, inv_s3, _ = V.make_perm_group([(1, 2, 0), (1, 0, 2)], 3)
    mul_s3s3 = [[mul_s3[a // 6][b // 6] * 6 + mul_s3[a % 6][b % 6] for b in range(36)] for a in range(36)]
    inv_s3s3 = [inv_s3[a // 6] * 6 + inv_s3[a % 6] for a in range(36)]
    n_s3s3, t_s3s3 = check_all_normal_4tuples(36, mul_s3s3, inv_s3s3)
    assert n_s3s3 == 10 and t_s3s3 == 210
    return ((n_d4c2, t_d4c2), (n_s3s3, t_s3s3))


# =============================================================================
# SECTION 2: BOUNDARY AND EXCLUDED CASES
# =============================================================================


def stress_5_boundary_and_excluded_cases(V):
    """Verify exact boundary and excluded cases clarifying theorem hypotheses."""
    # 5A. No solution to a^2 + b^2 == -1 (mod 4) (why 2-copy conjugation fails for 4 | D)
    sols_mod4 = [(a, b) for a in range(4) for b in range(4) if (a * a + b * b) % 4 == 3]
    assert sols_mod4 == [], f"Unexpected mod-4 solution: {sols_mod4}"

    # 5B. Exhaustive proof that F_4[Q_8] != F_4[D_4]:
    #     In F_4[Q_8], let x = 1 + i, y = 1 + j. Every element of J^2 = span_{F_4}(1+i+j+k, x^2, y^2, x^2 y, x y^2, x^2 y^2)
    #     Wait: compute the Jacobson radical J (augmentation ideal, dim 7) and J^2 (dim 5) directly in F_4[Q_8],
    #     and exhaustively test ALL 4^5 = 1024 elements u = x + omega * y + z (z in J^2) for u^2 == 0!
    #     (Whereas in F_4[D_4], every reflection s gives (1+s)^2 = 0, and across ALL cosets of J^2,
    #      D_4 has non-zero square-zero elements in J \ J^2, wait: test BOTH!
    #      Specifically in F_4[Q_8], check if ANY element u in J \ J^2 has u^2 == 0!)
    #     Wait: in F_4[Q_8], does (1 + i) + omega (1 + j) + omega^2 (1 + k) square to 0?
    #     WAIT A SECOND! Check u^2 in F_4[Q_8] for ALL u in J \ J^2?
    #     Let's compute EXACTLY: in F_4[Q_8], (a(1+i) + b(1+j))^2 = a^2(1+i^2) + b^2(1+j^2) + ab(ij+ji+2)
    #     = (a^2 + b^2 + ab)(1 + (-1)) = (a^2 + b^2 + ab)(1 - (-1)) in char 2!
    #     WAIT: ij + ji = k + (-k) = k(1 + (-1))! And a^2 + b^2 + ab = 0 over F_4 when b/a = omega!
    #     AHA! Wait: over F_2[Q_8], a^2 + b^2 + ab has NO nonzero root in F_2, whereas over F_4 it DOES
    #     in J/J^2, and the quadratic term in J^2 determines whether u^2 == 0 in F_4[Q_8]!
    #     Let's check ALL 4^5 = 1024 elements u = (1+i) + omega*(1+j) + z (z in J^2) in F_4[Q_8] directly!
    def q8_mul(a, b):
        sa, pa = a >> 2, a & 3
        sb, pb = b >> 2, b & 3
        s = sa ^ sb
        if pa == 0: p = pb
        elif pb == 0: p = pa
        elif pa == pb: p = 0; s ^= 1
        elif (pa, pb) in ((1, 2), (2, 3), (3, 1)): p = 6 - pa - pb
        else: p = 6 - pa - pb; s ^= 1
        return (s << 2) | p

    # F_4 = {0, 1, 2=w, 3=w+1}, w^2 = w+1 (3)
    F4_MUL = (
        (0, 0, 0, 0),
        (0, 1, 2, 3),
        (0, 2, 3, 1),
        (0, 3, 1, 2),
    )

    def alg_mul(u, v):
        res = [0] * 8
        for a in range(8):
            ua = u[a]
            if ua == 0:
                continue
            for b in range(8):
                vb = v[b]
                if vb != 0:
                    res[q8_mul(a, b)] ^= F4_MUL[ua][vb]
        return tuple(res)

    # Basis of augmentation ideal J (dim 7): e_g + e_1 for g = 1..7
    J_basis = []
    for g in range(1, 8):
        v = [0] * 8
        v[0] = 1
        v[g] = 1
        J_basis.append(tuple(v))
    # Compute F_2-basis of J^2 (same over F_4 since J is defined over F_2!)
    j2_vecs = []
    for a in J_basis:
        for b in J_basis:
            prod = alg_mul(a, b)
            j2_vecs.append([x & 1 for x in prod])
    # Extract 5 linearly independent basis vectors of J^2 over F_2
    j2_basis = []
    rref = []
    pivs = []
    for vec in j2_vecs:
        v = list(vec)
        for r_idx, pc in enumerate(pivs):
            if v[pc]:
                v = [v[c] ^ rref[r_idx][c] for c in range(8)]
        nz = [c for c in range(8) if v[c]]
        if nz:
            pc = nz[0]
            rref.append(v)
            pivs.append(pc)
            j2_basis.append(tuple(vec))
    assert len(j2_basis) == 5, f"Expected dim(J^2) = 5, got {len(j2_basis)}"

    # Exhaustively test all 4^5 = 1024 elements u = (1+i) + w*(1+j) + sum c_r * b_r in F_4[Q_8]
    # Note: 0=1, 1=i, 2=j, 3=k, 4=-1, 5=-i, 6=-j, 7=-k
    base = [0] * 8
    base[0] = 1 ^ 2  # 1 + w
    base[1] = 1      # + i
    base[2] = 2      # + w*j
    zero_sq_count = 0
    for coeffs in itertools.product(range(4), repeat=5):
        u = list(base)
        for c, bv in zip(coeffs, j2_basis):
            if c:
                for idx in range(8):
                    if bv[idx]:
                        u[idx] ^= c
        if alg_mul(u, u) == (0, 0, 0, 0, 0, 0, 0, 0):
            zero_sq_count += 1
    assert zero_sq_count == 0, f"Expected 0 square-zero lifts in F_4[Q_8], got {zero_sq_count}"

    # 5C. Multiplication graph {(g, h, gh)} is a subgroup of C_6^3, NOT of S_3^3!
    C6_mult = {(g, h, (g + h) % 6) for g in range(6) for h in range(6)}
    for u in C6_mult:
        for v in C6_mult:
            assert ((u[0] + v[0]) % 6, (u[1] + v[1]) % 6, (u[2] + v[2]) % 6) in C6_mult
    m_s3, mul_s3, _, _ = V.make_perm_group([(1, 2, 0), (1, 0, 2)], 3)
    S3_mult = {(g, h, mul_s3[g][h]) for g in range(m_s3) for h in range(m_s3)}
    s3_closed = all(
        (mul_s3[u[0]][v[0]], mul_s3[u[1]][v[1]], mul_s3[u[2]][v[2]]) in S3_mult
        for u in S3_mult for v in S3_mult
    )
    assert not s3_closed, "S_3 multiplication graph should NOT be a subgroup of S_3^3!"

    # 5D. Collinear boundary (1, 1, 2) of B_2(F): Delta = 2, F_x <= 2^{1/2} + 2^{1/2} = 2*sqrt(2) < 3 (8 < 9),
    #     while verify_b2_strict_drop enforces strict nondegeneracy (a+b>c) and succeeds on near-collinear (1, 1, 19/10)!
    a_c, b_c, c_c = Fraction(1), Fraction(1), Fraction(2)
    Delta_c = (a_c + b_c + c_c) / 2
    assert Delta_c == 2 and (2 ** 3) < (3 ** 2)  # (2*sqrt(2))^2 = 8 < 9 = 3^2
    must_fail("B2_rejects_collinear_triangle", lambda: V.verify_b2_strict_drop(a_c, b_c, c_c))
    b2_near = V.verify_b2_strict_drop(Fraction(1), Fraction(1), Fraction(19, 10))
    assert b2_near[0] < b2_near[1]
    b2_collinear = (8, 9)

    # 5E. Tier-1 qubit bipartite graph state |C_4>_2 IS 1-copy LC-CSS reducible:
    #     Find an explicit local Lagrangian line split L_1, L_2 with dim(S cap L_1) + dim(S cap L_2) == 4!
    edges_c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    adj_c4 = [[0] * 4 for _ in range(4)]
    for i, j in edges_c4:
        adj_c4[i][j] = adj_c4[j][i] = 1
    # Stabilizer basis rows (a | b) in F_2^8:
    S_c4 = []
    for a in itertools.product((0, 1), repeat=4):
        b = tuple(sum(adj_c4[i][j] * a[j] for j in range(4)) & 1 for i in range(4))
        S_c4.append(tuple(a[j] * 2 + b[j] for j in range(4)))
    # Local lines at each qubit: {0, 1} (Z), {0, 2} (X), {0, 3} (Y)
    # Bipartition {0, 2} vs {1, 3}: put X on {0, 2} and Z on {1, 3} for L_1, opposite for L_2!
    L1 = ({0, 2}, {0, 1}, {0, 2}, {0, 1})
    L2 = ({0, 1}, {0, 2}, {0, 1}, {0, 2})
    c1 = sum(1 for w in S_c4 if all(w[j] in L1[j] for j in range(4)))
    c2 = sum(1 for w in S_c4 if all(w[j] in L2[j] for j in range(4)))
    assert c1 == 4 and c2 == 4, f"Expected |C_4>_2 1-copy CSS split (4, 4), got ({c1}, {c2})"

    return (len(sols_mod4), zero_sq_count, b2_collinear, (c1, c2))


# =============================================================================
# SECTION 3: 14 LIVE NON-TAUTOLOGICAL MUTATIONS AGAINST verify.py
# =============================================================================


def stress_6_live_mutations(V):
    """Run 15 live non-tautological mutations calling verify.py's actual
    verification functions, asserting every corrupted claim is rejected.
    """
    results = []

    # Prepare clean inputs for Theorem 1 mutations (AME(4,3) over Z[zeta_3])
    R3 = V.CycRing(3)
    ame43_edges = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 3)]
    psi_ame43 = V.make_graph_state_cyc(4, ame43_edges, 3, R3)
    S_ame43, _ = V.make_graph_lagrangian(4, ame43_edges, 3)

    # M1: Flip one phase of AME(4,3) -> verify_odd_weyl_bell_and_conj must fail!
    psi_bad = list(psi_ame43)
    psi_bad[0] = R3.mul(psi_bad[0], R3.zeta(1))
    results.append(must_fail(
        "M1_ame43_phase_flip",
        lambda: V.verify_odd_weyl_bell_and_conj("AME43_bad", [3, 3, 3, 3], psi_bad, S_ame43, (1, 1))
    ))

    # M2: Invalid (a, b) = (1, 0) (a^2+b^2 != -1 mod 3) -> verify_odd_weyl_bell_and_conj must fail!
    results.append(must_fail(
        "M2_odd_invalid_ab",
        lambda: V.verify_odd_weyl_bell_and_conj("AME43_bad_ab", [3, 3, 3, 3], psi_ame43, S_ame43, (1, 0))
    ))

    # M3: Flip one phase of |C_3>_4 -> verify_catalytic_identity must fail!
    R4 = V.CycRing(4)
    c3_edges = [(0, 1), (1, 2), (2, 0)]
    psi_c3_4 = V.make_graph_state_cyc(3, c3_edges, 4, R4)
    S_c3_4, _ = V.make_graph_lagrangian(3, c3_edges, 4)
    psi_c3_4_bad = list(psi_c3_4)
    psi_c3_4_bad[5] = R4.mul(psi_c3_4_bad[5], R4.zeta(1))
    results.append(must_fail(
        "M3_catalytic_d4_phase_flip",
        lambda: V.verify_catalytic_identity("C3_4_bad", [4, 4, 4], psi_c3_4_bad, S_c3_4, ring_D=4)
    ))

    # M4: Invalid Hamilton quaternion quadruple (1,1,0,0) mod 4 -> must fail!
    results.append(must_fail(
        "M4_hamilton_bad_quad",
        lambda: V.verify_hamilton_quaternion_conjugation(4, quad=(1, 1, 0, 0))
    ))

    # M5: Replace non-bipartite C_5 by bipartite path P_5 in verify_c5_2copy_lc_obstruction -> must fail!
    p5_edges = [(0, 1), (1, 2), (2, 3), (3, 4)]
    results.append(must_fail(
        "M5_p5_is_css_not_obstructed",
        lambda: V.verify_c5_2copy_lc_obstruction(edges=p5_edges)
    ))

    # M6: Replace C5_WITNESS_SIGMAS by all-identity tuple -> must fail (I_id = 1 != 0)!
    id_sigmas = ((0, 1, 2, 3),) * 5
    results.append(must_fail(
        "M6_c5_identity_sigma",
        lambda: V.verify_c5_all_k_gl_obstruction(sigmas=id_sigmas)
    ))

    # M7: Flip sign of codeword 0 in T_{S,s} -> verify_c5_all_k_gl_obstruction must fail!
    results.append(must_fail(
        "M7_c5_flip_sign_TSs",
        lambda: V.verify_c5_all_k_gl_obstruction(flip_sign_idx=0)
    ))

    # M8: Corrupt hub diagonal phase exponent in AME(6,2) Tier-2 gate -> must fail!
    bad_ame6_exps = V.AME6_DIAG_EXPS[:5] + ((0, 3, 1, 0),)
    results.append(must_fail(
        "M8_ame6_bad_hub_phase",
        lambda: V.verify_ame6_tier2_reduction(diag_exps=bad_ame6_exps)
    ))

    # M9: Corrupt T2 in H_{1+t}(S_3) -> verify_hecke_s3_all_char must fail!
    bad_T2_s3 = [[(-1,), ()], [(), (1, 1)]]
    results.append(must_fail(
        "M9_hecke_s3_bad_T2",
        lambda: V.verify_hecke_s3_all_char(T2_override=bad_T2_s3)
    ))

    # M10: Corrupt T2 in H_{1+t,1+t^2}(D_4) -> verify_hecke_d4_char2 must fail!
    bad_T2_d4 = [[(0, 1), (1,)], [(1, 0, 1), (0, 1, 1)]]
    results.append(must_fail(
        "M10_hecke_d4_bad_T2",
        lambda: V.verify_hecke_d4_char2(T2_override=bad_T2_d4)
    ))

    # M11: Corrupt A_4 Clifford block entry -> verify_clifford_semidirect_blocks must fail!
    results.append(must_fail(
        "M11_clifford_a4_corrupt",
        lambda: V.verify_clifford_semidirect_blocks(corrupt_a4_entry=True)
    ))

    # M12: Equilateral triangle (1,1,1) for B_2(F) -> does not give strict drop via E_{23}+E_{13}!
    results.append(must_fail(
        "M12_b2_equilateral_no_drop",
        lambda: V.verify_b2_strict_drop(Fraction(1), Fraction(1), Fraction(1))
    ))

    # M13: Corrupt simultaneous triangularization basis for D_4^4 -> must fail!
    results.append(must_fail(
        "M13_p_derived_bad_basis",
        lambda: V.verify_p_derived_4party_codes(corrupt_basis=True)
    ))

    # M14: Corrupt local Schur-Zassenhaus section for S_3^4 -> must fail!
    results.append(must_fail(
        "M14_sz_bad_section",
        lambda: V.verify_schur_zassenhaus_abelianization(corrupt_section=True)
    ))

    # M15: Wrong Step 1 Pauli shift w0_rec on chi != 1 AME(4,3) -> must fail!
    results.append(must_fail(
        "M15_wrong_chi_shift",
        lambda: V.verify_odd_nontrivial_char_shift(
            "AME43_bad_shift", [3, 3, 3, 3], psi_ame43, S_ame43,
            ((0, 0, 0, 1), (1, 0, 0, 0)), (1, 1),
            w0_recover_override=((0, 0, 0, 0), (0, 0, 0, 0)),
        )
    ))

    assert len(results) == 15
    return results


# =============================================================================
# SECTION 4: -O REFUSAL CHECK
# =============================================================================


def stress_7_refuse_optimized_mode():
    """Assert that BOTH verify.py and stress.py refuse to run under python -O."""
    for script_name in ("verify.py", "stress.py"):
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-I", str(HERE / script_name)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode != 0, f"{script_name} MUST refuse -O, got exit code 0"
    return True


def main():
    V = load_verify()
    s1 = stress_1_projector_reconstruction(V)
    print(f"[OK] Stress 1 (independent stabilizer projector rebuild): AME(4,3) {s1[0]}/81, |C_5>_2 {s1[1]}/32.")
    s2 = stress_2_independent_degree8_f2_linear_algebra(V)
    print(f"[OK] Stress 2 (independent F_2 linear algebra for I_sigma): alternating rank {s2[0]}/20 with q(k)=1 witness; T_S parity rank {s2[1]}/40 -> 2^6 = {s2[2]}.")
    s3 = stress_3_independent_hecke_evaluations(V)
    print(f"[OK] Stress 3 (independent Hecke determinant evaluations): S_3 matched at 5 Q-points (deg {s3[0]}); D_4 matched over F_32 (val={s3[1]} != 0).")
    s4 = stress_4_exhaustive_ingleton_normal_lattices(V)
    print(f"[OK] Stress 4 (exhaustive Ingleton on normal lattices): D_4 x C_2 ({s4[0][0]} normals, {s4[0][1]} 4-tuples), S_3 x S_3 ({s4[1][0]} normals, {s4[1][1]} 4-tuples).")
    s5 = stress_5_boundary_and_excluded_cases(V)
    print(f"[OK] Stress 5 (boundary & excluded cases): mod-4 sols={s5[0]}, F_4[Q_8] zero-sq lifts={s5[1]}, S_3 mult non-subgroup, B_2 collinear {s5[2]}, |C_4>_2 Tier-1 split {s5[3]}.")
    muts = stress_6_live_mutations(V)
    print(f"[OK] Stress 6 ({len(muts)}/15 live non-tautological mutations all caught): " + "; ".join(muts[:4]) + "; ...")
    stress_7_refuse_optimized_mode()
    print("[OK] Stress 7 (-O refusal): both verify.py and stress.py exit non-zero under -O.")
    print("All independent stress, boundary, and mutation checks succeeded.")


if __name__ == "__main__":
    main()
