#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Stress tests for the paper "Patarin's mirror inequality for distinct solutions of group
equations: where it fails in cyclic and abelian groups, and many forbidden values".

1. Independent recomputation: Method A (Cayley-table DP, bitset-intersection counts, transfer
   matrix, wedge counts by integer multiplication) against Method B (native backtracking, exact
   rational greedy chain, slice-addition wedge counts), and a check that the 16-bit digit decoding
   used by the wedge counts is independent of the machine byte order (including a simulated
   big-endian machine).
2. Boundary and excluded cases for Theorems 1-4:
   - the sharp wrap threshold N = 4q^2 - 2q - 1 against N = 4q^2 - 2q - 2 (Lemma 1.2(1));
   - the wrapping gain eta(2, 11) = 3/4 > eta_Z(2) = 23/32 (Lemma 1.3);
   - a blocked system with M_j = 0;
   - a Corollary 3.6 instance on Z/6000Z with M_1 much larger than M_2.
3. 19 mathematical mutations, each of which must be rejected (`must_fail`).
4. `python3 -O` is refused by `micro_test.py`, `verify_independent.py` and `stress.py`.
5. No floating-point arithmetic.
"""

from fractions import Fraction
import itertools
from pathlib import Path
import subprocess
import sys

import micro_test as ma
import verify_independent as mb

HERE = Path(__file__).resolve().parent
MUTATIONS = 0


def must_fail(label: str, thunk) -> None:
    """Assert that a corrupted witness or false mathematical bound raises AssertionError/ValueError."""
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"Mutation unexpectedly survived: {label}")


def independent_recomputation() -> None:
    # 1. Five-way agreement on Z/15Z with forbidden set: A1 (DP) == A2a (bitset intersections, k = 3)
    #    == A2b (TM) == B1 (BT) == B2 (Markov)
    ga15 = ma.make_cyclic_group(15)
    gb15 = mb.native_cyclic(15)
    F15 = {0, 4, 9, 14}
    sh15 = [(0, 2), (0, 2), (0, 2)]
    c_dp = ma.count_disjoint_dp(ga15, sh15, F15)
    c_ie = ma.count_disjoint_ie_bitset(ga15, sh15, F15)
    c_tm = ma.count_disjoint_transfer_matrix_rods(ga15, 2, 3, F15)
    c_bt = mb.count_disjoint_backtrack_b(gb15, sh15, F15)
    c_mc = mb.evaluate_greedy_markov_b(gb15, sh15, F15)["exact_count"]
    assert c_dp == c_ie == c_tm == c_bt == c_mc

    # 2. Order-2 involution transfer-matrix branch (d == 2) on F_2^4
    ga16 = ma.make_elem_abelian_2(4)
    F16 = {0, 1, 2, 5, 9}
    for k in (1, 2, 3, 4):
        assert ma.count_disjoint_dp(ga16, [(0, 3)] * k, F16) == ma.count_disjoint_transfer_matrix_rods(ga16, 3, k, F16)

    # 3. 1D Kronecker convolution vs independent 1D slice-addition on Carry-Free Projective Plane (q=7)
    w7_sl = mb.independent_slice_projective_wedges(7, 8)
    assert ma._projective_step_wedges_exact(7, 8) == [w7_sl[t] for t in range(8)]

    # Byte-order check of the 16-bit digit decoding used by the wedge counts: compare with
    # int.from_bytes on each 2-byte little-endian chunk of a random-looking packed integer.
    digs = [(40503 * i * i + 7919 * i + 1) % 65536 for i in range(64)]
    packed = sum(d << (16 * i) for i, d in enumerate(digs))
    raw = packed.to_bytes(128, "little")
    assert list(ma.unpack_u16_digits(packed, 128)) == digs == [
        int.from_bytes(raw[2 * i: 2 * i + 2], "little") for i in range(64)
    ]

    # Simulated big-endian machine: an array whose frombytes reads each 2-byte item big-endian
    # (as 'H' does on such a machine) and sys.byteorder == "big". All 65536 digit values and the
    # q = 7 wedge counts must still decode correctly; without the byteswap they would not.
    import array as _array

    import sys as _real_sys

    class _BigEndianArray(_array.array):
        def frombytes(self, b):
            if _real_sys.byteorder == "little":  # emulate big-endian item loading on a little-endian host
                sw = bytearray(b)
                sw[0::2], sw[1::2] = b[1::2], b[0::2]
                b = bytes(sw)
            super().frombytes(b)  # on a big-endian host native loading already is big-endian

    class _FakeArrayModule:
        array = _BigEndianArray

    class _FakeSys:
        byteorder = "big"

    class _FakeSysLittle:
        byteorder = "little"

    all_digs = list(range(65536))
    packed_all = sum(d << (16 * i) for i, d in enumerate(all_digs))
    w7_native = ma._projective_step_wedges_exact(7, 8)
    saved = (ma.array, ma.sys)
    try:
        ma.array, ma.sys = _FakeArrayModule, _FakeSys
        assert list(ma.unpack_u16_digits(packed_all, 2 * 65536)) == all_digs
        assert ma._projective_step_wedges_exact(7, 8) == w7_native
        ma.sys = _FakeSysLittle  # simulated big-endian loading without the byteswap must fail
        assert list(ma.unpack_u16_digits(packed_all, 2 * 65536)) != all_digs
    finally:
        ma.array, ma.sys = saved

    # Regression: a chain that loses mass at an early step must not have the identity of Theorem 3(2)
    # asserted later (Z/8Z, F = {0, 1}, rods with differences 3, 4, 2).
    res8 = mb.evaluate_greedy_markov_b(mb.native_cyclic(8), [(0, 3), (0, 4), (0, 2)], {0, 1})
    assert res8["exact_count"] == ma.count_disjoint_dp(ma.make_cyclic_group(8), [(0, 3), (0, 4), (0, 2)], {0, 1}) == 4

    # 4. Mixed component sizes on Z/16Z with a forbidden set: Method A DP and bitset intersections
    #    (k = 3) against Method B backtracking
    ga16c = ma.make_cyclic_group(16)
    gb16c = mb.native_cyclic(16)
    F16c = {3, 7, 8}
    shm = [(0, 1, 5), (0, 2), (0, 6)]
    c1 = ma.count_disjoint_dp(ga16c, shm, F16c)
    assert c1 == ma.count_disjoint_ie_bitset(ga16c, shm, F16c) == mb.count_disjoint_backtrack_b(gb16c, shm, F16c) > 0


def boundary_cases() -> None:
    # 1. Sharp Freiman difference-box wrap threshold N = 4q^2 - 2q - 1 vs 4q^2 - 2q - 2 (q = 5: 89 vs 88)
    w_89 = {((dx + 10 * dy) % 89) for dx in range(-4, 5) for dy in range(-4, 5)}
    w_88 = {((dx + 10 * dy) % 88) for dx in range(-4, 5) for dy in range(-4, 5)}
    assert len(w_89) == 81 and len(w_88) == 80

    # 2. Wrapping enhancement at q = 2, N = 11: eta(2, 11) == 3/4 > eta_Z(2) == 23/32 > 1/5 (Lemma 1.3)
    lns11 = ma.carry_free_freiman_lines(11, 2, include_vertical=False)
    D11 = [[{(a - b) % 11 for a in lns11[i] for b in lns11[j]} for j in range(2)] for i in range(2)]
    mw11 = max(
        sum(
            1 for st in range(2) for gt in D11[si][st]
            for sj in range(2) for d in D11[st][sj]
            if ((gt + d) % 11) not in D11[si][sj]
        )
        for si in range(2)
    )
    eta_2_11 = 1 - Fraction(mw11, 64)
    assert eta_2_11 == Fraction(3, 4) > Fraction(23, 32) > Fraction(1, 5)

    # 3. Blocked M_j == 0 coset parity obstruction on Z/8Z with F = {0, 2, 4, 6}
    ga8 = ma.make_cyclic_group(8)
    f_evens = {0, 2, 4, 6}
    assert ma.count_disjoint_dp(ga8, [(0, 1)], f_evens) == 0
    assert ma.count_disjoint_ie_bitset(ga8, [(0, 1)], f_evens) == 0
    assert ma.count_disjoint_transfer_matrix_rods(ga8, 1, 1, f_evens) == 0

    # 5. Asymmetric M_1 >> M_2 Corollary 3.6 regression check on Z/6000Z :
    #    F = {0, 2, ..., 5718} (|F| = 2860), A_1 = (0, 2, 4) (n_1 = 3), A_2 = (0, 1) (n_2 = 2)
    N6000 = 6000
    F6000 = set(range(0, 5720, 2))
    assert len(F6000) == 2860
    A1_6000, A2_6000 = (0, 2, 4), (0, 1)
    G1_6000 = [g for g in range(N6000) if all(((g + a) % N6000) not in F6000 for a in A1_6000)]
    G2_6000 = [g for g in range(N6000) if all(((g + a) % N6000) not in F6000 for a in A2_6000)]
    M1_6000, M2_6000 = len(G1_6000), len(G2_6000)
    assert M1_6000 == 3138 and M2_6000 == 280
    cnt1_6000 = [0] * N6000
    for g in G1_6000:
        for a in A1_6000:
            cnt1_6000[(g + a) % N6000] += 1
    cnt2_6000 = [0] * N6000
    for g in G2_6000:
        for a in A2_6000:
            cnt2_6000[(g + a) % N6000] += 1
    uh1_6000 = Fraction(max(cnt1_6000), M1_6000)
    uh2_6000 = Fraction(max(cnt2_6000), M2_6000)
    assert uh1_6000 == Fraction(3, 3138) == Fraction(1, 1046)
    assert uh2_6000 == Fraction(2, 280) == Fraction(1, 140)
    sum_n3_6000 = 3 ** 3 + 2 ** 3
    assert sum_n3_6000 == 35 == Fraction(1, 8) * min(M1_6000, M2_6000)
    s_F_6000 = 9 * uh1_6000 + 4 * uh2_6000
    assert s_F_6000 == Fraction(1361, 36610) <= Fraction(1, 8)
    # Verified corrected deduction via (1 / (2 * min_j M_j)) * sum_j n_j^3 <= 1/16:
    assert 3 * uh2_6000 == Fraction(3, 140) <= Fraction(sum_n3_6000, 2 * min(M1_6000, M2_6000)) == Fraction(1, 16)
    # Exact disjoint count on Z/6000Z and Corollary 3.6 tilted-marginal bound verification:
    g1_set = set(G1_6000)
    # (g1 + A1) cap (g2 + A2) != emptyset iff g1 in g2 + {0, 1} - {0, 2, 4} = g2 + {-4, -3, -2, -1, 0, 1}
    exact_sol_6000 = sum(
        M1_6000 - sum(1 for d in (-4, -3, -2, -1, 0, 1) if ((g2 + d) % N6000) in g1_set)
        for g2 in G2_6000
    )
    lhs_ratio_6000 = Fraction(exact_sol_6000, M1_6000 * M2_6000)
    m_F_6000 = 2 * uh1_6000 + 1 * uh2_6000
    ip12_6000 = sum(Fraction(cnt1_6000[x] * cnt2_6000[x], M1_6000 * M2_6000) for x in range(N6000))
    u2_u1sq_6000 = sum(Fraction(cnt2_6000[x] * (cnt1_6000[x] ** 2), M2_6000 * (M1_6000 ** 2)) for x in range(N6000))
    theta = Fraction(16, 15)
    bq1_6000 = theta * uh1_6000
    exp_gram_6000 = -4 * s_F_6000 * m_F_6000 - ip12_6000 - (theta * theta) / (2 * (1 - bq1_6000)) * u2_u1sq_6000
    ma.assert_frac_ge_exp(lhs_ratio_6000, exp_gram_6000, "Z/6000Z Cor 3.6 Gram")
    neg_ln_lb_6000, _ = ma.neg_ln_one_minus_interval(bq1_6000)
    exp_sec_6000 = -4 * s_F_6000 * m_F_6000 - uh2_6000 * 3 * (neg_ln_lb_6000 / bq1_6000)
    ma.assert_frac_ge_exp(lhs_ratio_6000, exp_sec_6000, "Z/6000Z Cor 3.6 Secant")


def mutations() -> None:
    ga16 = ma.make_elem_abelian_2(4)
    f16 = {0, 1, 2, 3}
    c16 = ma.count_disjoint_dp(ga16, [(0, 4), (0, 5)], f16)  # 32

    # 1. Extending [Note 000108, Corollary 3.2] (N-|F|)_p / N^e to |F| = N/4
    def mut1():
        assert Fraction(c16, 1) >= Fraction(ma.ff_int(12, 4), 16 ** 2)
    must_fail("Note 000108 Corollary 3.2 bound at |F|=N/4", mut1)

    # 2. Marginal-blind M^k (N-|F|)_{2k} / (N-|F|)^{2k} under coset shadow
    def mut2():
        assert Fraction(c16, 1) >= Fraction(64 * ma.ff_int(12, 4), 12 ** 4)
    must_fail("marginal-blind bound under coset shadow", mut2)

    # 3. Naive heuristic M^k (N/2)_{2k} / (N/2)^{2k} == exact coset average M^k ((N/4)_k / (N/4)^k)^2 (26.25 != 36!)
    def mut3():
        assert Fraction(64 * ma.ff_int(8, 4), 8 ** 4) == Fraction(64 * (ma.ff_int(4, 2) ** 2), 4 ** 4)
    must_fail("equating non-bipartite heuristic (N/2)_{2k}/(N/2)^{2k} with exact coset average", mut3)

    # 4. Mirror inequality at xi*p/N = 97*9506/2^22 < 0.22 on Z/2^22Z (q = 97, k = 98), refuted by the
    #    exact product bound (ratio at most 0.985078)
    def mut4():
        w97 = ma._projective_step_wedges_exact(97, 98)
        N = 4194304
        nums = []
        dens = []
        for t in range(1, 98):
            rn = N - (t - 1) * 97 * 97
            dt = N * rn
            nt = dt - (t * 97 * 97) * rn + w97[t]
            if nt < dt:
                nums.append(nt)
                dens.append(dt)
        import math as _m
        assert _m.prod(nums) * (N ** (97 * 98)) >= _m.prod(dens) * ma.ff_int(N, 97 * 98)
    must_fail("mirror inequality at xi*p/N < 0.22 on Z/2^22 Z", mut4)

    # 5. Dropping carry-free factor 2 in base-2q Freiman plane (base q=3, slopes 0 and 2 in Z/37Z)
    def mut5():
        a0 = [x + 3 * ((0 * x) % 3) for x in range(3)]
        a2 = [x + 3 * ((2 * x) % 3) for x in range(3)]
        assert len({(b - a) % 37 for a in a0 for b in a2}) == 9
    must_fail("non-carry-free base-q plane cross-difference injectivity", mut5)

    # 6. Violating sharp Freiman wrap threshold N >= 4q^2 - 2q - 1 at N = 4q^2 - 2q - 2 (q=3, N=28)
    def mut6():
        ls = ma.carry_free_freiman_lines(28, 3)
        w = {((dx + 6 * dy) % 28) for dx in range(-2, 3) for dy in range(-2, 3)}
        assert len(ls[0]) == 3 and len(w) == 25
    must_fail("Freiman difference box below sharp threshold 4q^2 - 2q - 1", mut6)

    # 7. Falsely claiming false intermediate constant 48*4*192^2*(1199/1198)^2 < 7089708
    def mut7():
        assert 48 * 4 * (192 ** 2) * (Fraction(1199, 1198) ** 2) < 7089708
    must_fail("false rounded constant 7089708 caught by exact rational check", mut7)

    # 8. Falsely claiming tilted Gram inner product equals uniform Gram 16/(3N) on coset shadow
    def mut8():
        gb_f2 = mb.native_f2n(4)
        H = {e for e in gb_f2.elems if e[0] == 0 and e[1] == 0}
        res = mb.evaluate_greedy_markov_b(gb_f2, [((0, 0, 0, 0), (0, 1, 0, 0)), ((0, 0, 0, 0), (0, 1, 0, 1))], H)
        assert res["gram_sum"] == Fraction(16, 48)
    must_fail("uniform Gram inner product on coset-shadow system", mut8)

    # 9. Falsely claiming M_j == N - n_j |F| when rod difference lies in subgroup F = H
    def mut9():
        assert ma.count_disjoint_dp(ga16, [(0, 1)], f16) == 16 - 2 * 4
    must_fail("naive union-bound equality M_j == N - 2|F|", mut9)

    # 10. Extending mirror inequality to sum equation P_1 + P_2 = 0 mod 8
    def mut10():
        sols = sum(1 for a in range(8) for b in range(8) if a != b and (a + b) % 8 == 0)
        assert Fraction(sols, 1) >= Fraction(ma.ff_int(8, 2), 8)
    must_fail("sum equation P_1 + P_2 = 0 mod 8", mut10)

    # 11. Extending mirror inequality to 4-ary XOR equation P_1^P_2^P_3^P_4 = 1 in F_2^3
    def mut11():
        sols = sum(1 for t in itertools.permutations(range(8), 4) if (t[0] ^ t[1] ^ t[2] ^ t[3]) == 1)
        assert Fraction(sols, 1) >= Fraction(ma.ff_int(8, 4), 8)
    must_fail("4-ary XOR equation on F_2^3", mut11)

    # 12. Omitting two-permutation loss factor < 1 on S_3 (24 < 25)
    def mut12():
        s3 = ma.make_symmetric_group(3)
        c = ma.count_disjoint_multiorbit_dp(s3, 2, [((0, 0), (0, 1)), ((0, 0), (1, 1))])
        assert Fraction(c, 1) >= Fraction(ma.ff_int(6, 2) ** 2, 36)
    must_fail("omitting two-permutation loss factor on S_3", mut12)

    # 13. Non-abelian right-quotient g_2 * g_1^{-1} instead of left-quotient g_1^{-1} * g_2 on D_8 with F={4}
    def mut13():
        d8 = ma.make_dihedral_group(4)
        F = {4}
        a, b = (0, 1), (0, 3)
        t = ma.count_disjoint_dp(d8, [a, b], F)
        dij = {d8.mul[x][d8.inv[y]] for x in a for y in b}
        va = [g for g in range(8) if all(d8.mul[g][x] not in F for x in a)]
        vb = [g for g in range(8) if all(d8.mul[g][y] not in F for y in b)]
        w = sum(1 for g1 in va for g2 in vb if d8.mul[g2][d8.inv[g1]] not in dij)
        assert w == t
    must_fail("non-abelian right-quotient instead of left-quotient on D_8", mut13)

    # 14. Degenerate component shape (duplicate constant) rejected
    def mut14():
        ma.count_disjoint_dp(ga16, [(0, 0)])
    must_fail("degenerate component with duplicate constant", mut14)

    # 15. The outward-rounded checker assert_frac_ge_exp rejects a false lower bound
    #     (one direction only: 999999/1000000 >= exp(0) is false)
    def mut15():
        ma.assert_frac_ge_exp(Fraction(999999, 1000000), Fraction(0, 1), "false < 1 >= exp(0)")
    must_fail("assert_frac_ge_exp rejects false lower bound", mut15)

    # 17. False intermediate inequality sigma_{i-1} * u_hat_i <= (1/2) s_F when M_1 >> M_2 on Z/6000Z
    #     (M_1 = 3138, M_2 = 280, n_1 = 3, n_2 = 2: 3/140 = 1569/73220 > 1361/73220 = s_F / 2)
    def mut17_cor36_false_step():
        uh1 = Fraction(1, 1046)
        uh2 = Fraction(1, 140)
        s_f = 9 * uh1 + 4 * uh2
        assert 3 * uh2 <= Fraction(1, 2) * s_f
    must_fail("false intermediate step sigma_1 * u_hat_2 <= s_F / 2 when M_1 >> M_2 (Z/6000Z)", mut17_cor36_false_step)

    # 18. Conflating 2D non-wrapping modular plane eta_{Z^2}^{(2D)}(5) = 7533/15625 with 1D eta_Z(5) = 7583/15625
    def mut18_2d_vs_1d_eta():
        assert mb.independent_eta_2d_modular_plane_b(5) == Fraction(7583, 15625)
    must_fail("conflating 2D eta_{Z^2}^{(2D)}(5) with 1D base-2q carry-enhanced eta_Z(5)", mut18_2d_vs_1d_eta)

    # 19. An upward-rounded square root must not pass where a lower bound is required (Lemma 3.5(2) check)
    def mut19_sqrt_upward_in_ub():
        ub = ma.sqrt_upper_frac(Fraction(2, 1))
        assert ub * ub <= Fraction(2, 1)
    must_fail("upward-rounded sqrt rejected where downward lower bound is required", mut19_sqrt_upward_in_ub)

    # 20. Falsely claiming zero tilt-drift R_2 == 0 on asymmetric non-flat forbidden set (Z/17Z, F={0..4})
    def mut20_nonzero_tilt_drift():
        r2 = mb.compute_two_step_rod_markov_q2_b(mb.native_cyclic(17), [(0, 1), (0, 2), (0, 4)], {0, 1, 2, 3, 4})["R2"]
        assert all(v == 0 for v in r2.values())
    must_fail("falsely claiming zero step-2 tilt-drift R_2 == 0 on asymmetric F", mut20_nonzero_tilt_drift)


def optimized_python_refused() -> None:
    for script_name in ("micro_test.py", "verify_independent.py", "stress.py"):
        proc = subprocess.run(
            [sys.executable, "-O", str(HERE / script_name)],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"{script_name} failed to refuse python -O!"
        assert "Verification requires assertions" in proc.stderr, (
            f"{script_name} stderr missing assertion guard message under -O: {proc.stderr!r}"
        )


if __name__ == "__main__":
    independent_recomputation()
    boundary_cases()
    mutations()
    optimized_python_refused()
    assert MUTATIONS == 19, f"Expected 19 rejected mutations, got {MUTATIONS}"
    print(f"STRESS_OK: independent recomputation, boundary cases, -O refusal on all 3 scripts, and {MUTATIONS} mutations rejected.")
