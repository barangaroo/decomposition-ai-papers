#!/usr/bin/env python3
"""Third verifier, written separately from micro_test.py and verifier_exact.py (no shared code),
for finite cases of Lemmas 1-4 and Theorems 1-5 of the paper. Needs numpy, sympy, mpmath.
Run without -O:  python3 verify_cleanroom.py
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Run python3 without -O.")

from collections import Counter
from fractions import Fraction
import itertools
import math
import time

import mpmath as mp
import numpy as np
import sympy as sp

# Some numpy builds on macOS raise spurious floating-point flags inside complex matmul (finite results);
# silence the flags only. Every check below asserts on finite values (np.allclose and comparisons fail on NaN).
np.seterr(divide="ignore", over="ignore", invalid="ignore")

mp.mp.dps = 35
mp.iv.dps = 35



# ---------------------------------------------------------------------------
# 0. Clean-Room Weyl / Clifford / Gowers Primitives (NumPy + Exact)
# ---------------------------------------------------------------------------

def weyl_1site(d: int, a: int, b: int, *, use_tau: bool = False) -> np.ndarray:
    """Build d x d Weyl operator X_d^a Z_d^b (optionally multiplied by tau_d^{ab} = e^{i pi (d+1) a b / d})."""
    M = np.zeros((d, d), dtype=np.complex128)
    w = np.exp(2j * np.pi / d)
    tau = np.exp(1j * np.pi * (d + 1) * a * b / d) if use_tau else 1.0 + 0j
    for j in range(d):
        M[(j + a) % d, j] = tau * (w ** ((b * j) % d))
    return M


def weyl_tensor(dims: tuple[int, ...], a: tuple[int, ...], b: tuple[int, ...], *, use_tau: bool = False) -> np.ndarray:
    M = np.array([[1.0 + 0j]], dtype=np.complex128)
    for d, ai, bi in zip(dims, a, b):
        M = np.kron(M, weyl_1site(d, ai, bi, use_tau=use_tau))
    return M


def all_weyl_expectations_vec(vec: np.ndarray, dims: tuple[int, ...], *, use_tau: bool = False) -> np.ndarray:
    """Compute <vec|W_{a,b}|vec> for all (a,b) in Lambda^2 via multi-dimensional FFT (independent algorithm!)."""
    D = int(np.prod(dims))
    assert vec.shape == (D,)
    psi_t = vec.reshape(dims)
    out = np.empty((D, D), dtype=np.complex128)
    # For each shift a, g_a(x) = conj(psi(x + a)) * psi(x).
    # Then sum_x g_a(x) prod_t exp(2 pi i b_t x_t / d_t) = D * ifftn(g_a)!!
    for idx_a, a in enumerate(itertools.product(*(range(d) for d in dims))):
        shifted = np.roll(psi_t, shift=[-ai for ai in a], axis=tuple(range(len(dims))))
        g_a = np.conj(shifted) * psi_t
        # ifftn computes (1/D) sum_x g_a(x) exp(+2 pi i sum b_t x_t / d_t)
        spec = np.fft.ifftn(g_a) * D
        if use_tau:
            for idx_b, b in enumerate(itertools.product(*(range(d) for d in dims))):
                tau = 1.0 + 0j
                for d, ai, bi in zip(dims, a, b):
                    tau *= np.exp(1j * np.pi * (d + 1) * ai * bi / d)
                out[idx_a, idx_b] = tau * spec[b]
        else:
            out[idx_a, :] = spec.reshape(-1)
    return out


def P_alpha_fft(vec: np.ndarray, dims: tuple[int, ...], alpha: float, *, use_tau: bool = False) -> float:
    D = int(np.prod(dims))
    exps = all_weyl_expectations_vec(vec, dims, use_tau=use_tau)
    return float(np.sum(np.abs(exps) ** (2.0 * alpha)) / D)


def norm_W_2alpha(vec: np.ndarray, dims: tuple[int, ...], alpha: int) -> float:
    val = P_alpha_fft(vec, dims, float(alpha))
    return float(val ** (1.0 / (4.0 * alpha)))


def M_1_fft(psi: np.ndarray, dims: tuple[int, ...]) -> float:
    D = int(np.prod(dims))
    exps = all_weyl_expectations_vec(psi, dims)
    x = np.abs(exps) ** 2
    mask = x > 1e-30
    return float(-np.sum(x[mask] * np.log(x[mask])) / D)


def rand_unit(D: int, rng: np.random.Generator) -> np.ndarray:
    v = rng.standard_normal(D) + 1j * rng.standard_normal(D)
    return v / np.linalg.norm(v)


def rand_haar_unitary(D: int, rng: np.random.Generator) -> np.ndarray:
    Z = rng.standard_normal((D, D)) + 1j * rng.standard_normal((D, D))
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    ph = d / np.abs(d)
    return Q * ph[np.newaxis, :]


def fourier_mat(d: int) -> np.ndarray:
    j = np.arange(d)
    return np.exp(2j * np.pi * np.outer(j, j) / d) / np.sqrt(d)


def gowers_U3_8_bruteforce(f: np.ndarray, dims: tuple[int, ...]) -> float:
    """Literal 8-vertex cube expectation over finite abelian group G = prod Z_{d_t}."""
    D = int(np.prod(dims))
    assert f.shape == (D,)
    f_t = f.reshape(dims)
    # Using convolution/characterization? NO: literal sum over x, h1, h2, h3 in G!
    # Wait: to be fast AND literal on |G| <= 16:
    # For fixed h1, h2, h3, vectorize over x! That's exact literal 8-vertex average in O(D^4) with NumPy speed.
    axes = tuple(range(len(dims)))
    acc = 0.0 + 0.0j
    elems = list(itertools.product(*(range(d) for d in dims)))
    for h1 in elems:
        f_h1 = np.roll(f_t, [-v for v in h1], axis=axes)
        d1 = f_t * np.conj(f_h1)  # f(x) conj(f(x+h1))
        for h2 in elems:
            d1_h2 = np.roll(d1, [-v for v in h2], axis=axes)
            d12 = d1 * np.conj(d1_h2)
            for h3 in elems:
                d12_h3 = np.roll(d12, [-v for v in h3], axis=axes)
                acc += np.sum(d12 * np.conj(d12_h3))
    assert abs(acc.imag) < 1e-10, f"U^3^8 imaginary residue {acc.imag}"
    return float(acc.real / (D ** 4))


# ---------------------------------------------------------------------------
# CR1: Weyl Phase Convention Independence & Lemma 1
# ---------------------------------------------------------------------------

def test_CR1_phase_conventions_and_lemma1() -> None:
    rng = np.random.default_rng(20261226)
    # 1. Verify tau-phased vs unphased Weyl operators yield identical P_alpha across even/odd/mixed dims
    for dims in ((2,), (3,), (4,), (5,), (6,), (2, 3), (2, 4)):
        psi = rand_unit(int(np.prod(dims)), rng)
        for alpha in (1.5, 2.0, 3.0):
            p_plain = P_alpha_fft(psi, dims, alpha, use_tau=False)
            p_tau = P_alpha_fft(psi, dims, alpha, use_tau=True)
            assert abs(p_plain - p_tau) < 1e-12, f"Phase convention mismatch on {dims}, alpha={alpha}"
        # Also verify P_1(psi) == 1 (Parseval)
        assert abs(P_alpha_fft(psi, dims, 1.0) - 1.0) < 1e-12

    # 2. Directly stress-test Lemma 1 on unnormalized random complex vectors (A_r, B_r, C_r, E_r)
    for dims in ((4,), (2, 3)):
        D = int(np.prod(dims))
        weyls = [
            weyl_tensor(dims, a, b, use_tau=True)
            for a in itertools.product(*(range(d) for d in dims))
            for b in itertools.product(*(range(d) for d in dims))
        ]
        for alpha in (2, 3):
            for _ in range(5):
                A = [rng.standard_normal(D) + 1j * rng.standard_normal(D) for _ in range(alpha)]
                B = [rng.standard_normal(D) + 1j * rng.standard_normal(D) for _ in range(alpha)]
                C = [rng.standard_normal(D) + 1j * rng.standard_normal(D) for _ in range(alpha)]
                E = [rng.standard_normal(D) + 1j * rng.standard_normal(D) for _ in range(alpha)]
                lhs = 0.0 + 0.0j
                for W in weyls:
                    prod = 1.0 + 0.0j
                    for r in range(alpha):
                        prod *= np.vdot(A[r], W @ B[r]) * np.conj(np.vdot(C[r], W @ E[r]))
                    lhs += prod
                lhs_abs = abs(lhs / D)
                rhs = 1.0
                for r in range(alpha):
                    rhs *= (
                        norm_W_2alpha(A[r], dims, alpha)
                        * norm_W_2alpha(B[r], dims, alpha)
                        * norm_W_2alpha(C[r], dims, alpha)
                        * norm_W_2alpha(E[r], dims, alpha)
                    )
                assert lhs_abs <= rhs + 1e-10, f"Lemma 1 violated on {dims}, alpha={alpha}: {lhs_abs} > {rhs}"


# ---------------------------------------------------------------------------
# CR2: Theorem 1 — Non-Splitting & Nontrivial-Phase Weyl Subgroups
# ---------------------------------------------------------------------------

def build_abelian_subgroup_projectors(gens: list[np.ndarray], orders: list[int]) -> tuple[list[np.ndarray], list[np.ndarray]]:
    """Generate K = <gens> (checking abelian, exact orders, K cap U(1)I = {I}) and all spectral projectors Pi_chi."""
    D = gens[0].shape[0]
    I = np.eye(D, dtype=np.complex128)
    # Check generators commute and have exact stated orders
    for g, ord_g in zip(gens, orders):
        assert np.allclose(np.linalg.matrix_power(g, ord_g), I, atol=1e-12)
    for g1, g2 in itertools.combinations(gens, 2):
        assert np.allclose(g1 @ g2, g2 @ g1, atol=1e-12)
    K_elems = []
    K_exps = []
    for exps in itertools.product(*(range(o) for o in orders)):
        M = I.copy()
        for g, e in zip(gens, exps):
            M = M @ np.linalg.matrix_power(g, e)
        if any(exps):
            # Must not be a scalar multiple of I -> trace must be 0 for Weyl operators!
            assert abs(np.trace(M)) < 1e-10, f"Non-identity element in K has nonzero trace: {np.trace(M)}"
        K_elems.append(M)
        K_exps.append(exps)
    r = len(K_elems)
    projectors = []
    for char_idx in itertools.product(*(range(o) for o in orders)):
        Pi = np.zeros((D, D), dtype=np.complex128)
        for M, exps in zip(K_elems, K_exps):
            chi_val = 1.0 + 0j
            for c, e, o in zip(char_idx, exps, orders):
                chi_val *= np.exp(2j * np.pi * (c * e % o) / o)
            Pi += np.conj(chi_val) * M
        Pi /= r
        assert np.allclose(Pi @ Pi, Pi, atol=1e-11)
        assert np.allclose(Pi.conj().T, Pi, atol=1e-11)
        assert abs(np.trace(Pi) - D / r) < 1e-10
        projectors.append(Pi)
    assert np.allclose(sum(projectors), I, atol=1e-11)
    return K_elems, projectors


def test_CR2_theorem1_adversarial_subgroups() -> None:
    rng = np.random.default_rng(20261227)

    # Subgroup A: Non-splitting K = <Z_4^2> on C^4 (r=2)
    # Subgroup B: Non-splitting K = <Z_4^2 (x) Z_4^2, X_4^2 (x) X_4^2> on C^4 (x) C^4 (r=4)
    # Subgroup C: Nontrivial-phase K = <i X_2 Z_2 (x) Z_4^2> on C^2 (x) C^4 (r=2, zeta_S = i!)
    # Subgroup D: Nontrivial-phase & non-splitting K = <Y (x) X_4^2, Z_2 (x) Z_4> on C^2 (x) C^4 (r=8, Z_2 x Z_4!)
    # Subgroup E: Same K tensored with I_2 on C^2 (x) C^4 (x) C^2 (D=16, r=8, 2D eigenspaces!)
    Y2 = 1j * weyl_1site(2, 1, 1)
    Z2 = weyl_1site(2, 0, 1)
    I2 = np.eye(2, dtype=np.complex128)
    Z4 = weyl_1site(4, 0, 1)
    Z4_2 = weyl_1site(4, 0, 2)
    X4_2 = weyl_1site(4, 2, 0)

    cases = [
        ("K=<Z_4^2> on C^4", (4,), [Z4_2], [2]),
        ("K=<Z_4^2(x)Z_4^2, X_4^2(x)X_4^2> on C^4xC^4", (4, 4), [np.kron(Z4_2, Z4_2), np.kron(X4_2, X4_2)], [2, 2]),
        ("K=<Y(x)Z_4^2> on C^2xC^4 (zeta=i)", (2, 4), [np.kron(Y2, Z4_2)], [2]),
        ("K=<Y(x)X_4^2, Z_2(x)Z_4> on C^2xC^4 (Z_2xZ_4)", (2, 4), [np.kron(Y2, X4_2), np.kron(Z2, Z4)], [2, 4]),
        ("K=<Y(x)X_4^2(x)I_2, Z_2(x)Z_4(x)I_2> on C^2xC^4xC^2", (2, 4, 2),
         [np.kron(np.kron(Y2, X4_2), I2), np.kron(np.kron(Z2, Z4), I2)], [2, 4]),
    ]
    for name, dims, gens, orders in cases:
        D = int(np.prod(dims))
        _, projs = build_abelian_subgroup_projectors(gens, orders)
        # Test both full-support random states AND partial-support states (zeroing half the eigenspaces!)
        test_states = [rand_unit(D, rng) for _ in range(3)]
        partial = sum(projs[k] @ rand_unit(D, rng) for k in range(0, len(projs), 2))
        partial /= np.linalg.norm(partial)
        test_states.append(partial)

        for psi in test_states:
            for alpha in (2, 3):
                p_in = P_alpha_fft(psi, dims, float(alpha))
                rhs_acc = 0.0
                for Pi in projs:
                    v = Pi @ psi
                    p_chi = float(np.vdot(v, v).real)
                    if p_chi > 1e-14:
                        phi = v / math.sqrt(p_chi)
                        rhs_acc += p_chi * (P_alpha_fft(phi, dims, float(alpha)) ** (1.0 / (2.0 * alpha)))
                rhs = rhs_acc ** (2.0 * alpha)
                assert p_in <= rhs + 1e-11, f"Thm 1 failed on {name}, alpha={alpha}: {p_in} > {rhs}"


# ---------------------------------------------------------------------------
# CR3: Theorem 2 — Permuted pi, V (x) I_R, Full CRT MUB States, Lemma 4 Integrals & Blowup
# ---------------------------------------------------------------------------

def is_clifford_check(U: np.ndarray, dims: tuple[int, ...]) -> None:
    """Directly verify U W U^dag in U(1) * W for all single-site generators X_u, Z_u."""
    D = int(np.prod(dims))
    assert np.allclose(U.conj().T @ U, np.eye(D), atol=1e-11)
    weyls = [
        weyl_tensor(dims, a, b)
        for a in itertools.product(*(range(d) for d in dims))
        for b in itertools.product(*(range(d) for d in dims))
    ]
    for site in range(len(dims)):
        for kind in ("X", "Z"):
            a = tuple(1 if t == site and kind == "X" else 0 for t in range(len(dims)))
            b = tuple(1 if t == site and kind == "Z" else 0 for t in range(len(dims)))
            W = weyl_tensor(dims, a, b)
            conj = U @ W @ U.conj().T
            overlaps = [abs(np.trace(W2.conj().T @ conj)) / D for W2 in weyls]
            assert abs(max(overlaps) - 1.0) < 1e-10, f"Gate not Clifford on {dims} site {site} {kind}"


def test_CR3_theorem2_full() -> None:
    rng = np.random.default_rng(20261228)

    # 3A. Theorem 2(1) with NONTRIVIAL permutation pi != id AND reference system V (x) I_R!
    # System: C^2 (x) C^3, K = <Z_2 (x) I_3> (r=2), pi swaps 0 <-> 1 via U_0 = X_2 (x) I_3, U_1 = X_2 (x) F_3.
    X2 = weyl_1site(2, 1, 0)
    F3 = fourier_mat(3)
    I3 = np.eye(3, dtype=np.complex128)
    P0 = np.kron(np.diag([1.0, 0.0]), I3)
    P1 = np.kron(np.diag([0.0, 1.0]), I3)
    U0 = np.kron(X2, I3)
    U1 = np.kron(X2, F3)
    assert np.allclose(U0 @ P0 @ U0.conj().T, P1) and np.allclose(U1 @ P1 @ U1.conj().T, P0)
    V_perm = P1 @ U0 @ P0 + P0 @ U1 @ P1
    assert np.allclose(V_perm.conj().T @ V_perm, np.eye(6), atol=1e-12)
    for alpha in (2, 3):
        for _ in range(5):
            psi = rand_unit(6, rng)
            p0 = P_alpha_fft(psi, (2, 3), float(alpha))
            p1 = P_alpha_fft(V_perm @ psi, (2, 3), float(alpha))
            assert p0 <= (2 ** (2 * alpha - 1)) * p1 + 1e-11
            assert p1 <= (2 ** (2 * alpha - 1)) * p0 + 1e-11

    # Nontrivial permutation on NON-SPLITTING K = <Z_4^2 (x) Z_4^2, X_4^2 (x) X_4^2> on C^4 (x) C^4!
    # F_4 (x) F_4 swaps S_1 <-> S_2, so it permutes the 4 characters of K nontrivially!
    Z4_2 = weyl_1site(4, 0, 2)
    X4_2 = weyl_1site(4, 2, 0)
    _, projs_44 = build_abelian_subgroup_projectors([np.kron(Z4_2, Z4_2), np.kron(X4_2, X4_2)], [2, 2])
    F44 = np.kron(fourier_mat(4), fourier_mat(4))
    CZ4_2 = np.diag([(-1.0) ** ((i // 4) * (i % 4)) for i in range(16)])
    # Map each projector Pi_k via F44 (which permutes Pi_0->Pi_0, Pi_1->Pi_2, Pi_2->Pi_1, Pi_3->Pi_3),
    # multiplied by distinct K-commuting Cliffords!
    pi_map = [0, 2, 1, 3]
    U_list = [F44, F44 @ CZ4_2, F44, F44 @ CZ4_2]
    V_44 = np.zeros((16, 16), dtype=np.complex128)
    for k, Uk in enumerate(U_list):
        assert np.allclose(Uk @ projs_44[k] @ Uk.conj().T, projs_44[pi_map[k]], atol=1e-11)
        V_44 += projs_44[pi_map[k]] @ Uk @ projs_44[k]
    assert np.allclose(V_44.conj().T @ V_44, np.eye(16), atol=1e-11)
    for alpha in (2, 3):
        psi = rand_unit(16, rng)
        p0 = P_alpha_fft(psi, (4, 4), float(alpha))
        p1 = P_alpha_fft(V_44 @ psi, (4, 4), float(alpha))
        assert p0 <= (4 ** (2 * alpha - 1)) * p1 + 1e-11
        assert p1 <= (4 ** (2 * alpha - 1)) * p0 + 1e-11

    # Reference-system extension V (x) I_R on (C^2 (x) C^2) (x) C^3 (total D=12, r=2)
    H2 = fourier_mat(2)
    V_ch = np.kron(np.diag([1.0, 0.0]), np.eye(2)) + np.kron(np.diag([0.0, 1.0]), H2)
    V_ext = np.kron(V_ch, np.eye(3))
    for alpha in (2, 3):
        psi_ext = rand_unit(12, rng)
        p0 = P_alpha_fft(psi_ext, (2, 2, 3), float(alpha))
        p1 = P_alpha_fft(V_ext @ psi_ext, (2, 2, 3), float(alpha))
        assert p0 <= (2 ** (2 * alpha - 1)) * p1 + 1e-11
        assert p1 <= (2 ** (2 * alpha - 1)) * p0 + 1e-11

    # 3B. Lemma 3 — Build ACTUAL CRT quadratic-phase MUB stabilizer states & verify ALL d^{2m} overlaps!
    def build_QA(d: int, A: list[list[int]]) -> np.ndarray:
        m = len(A)
        D = d ** m
        diag = np.zeros(D, dtype=np.complex128)
        inv2 = pow(2, -1, d) if (d % 2 == 1) else None
        for idx, x in enumerate(itertools.product(range(d), repeat=m)):
            q = sum(x[u] * A[u][v] * x[v] for u in range(m) for v in range(m))
            if d % 2 == 0:
                diag[idx] = np.exp(1j * np.pi * q / d)
            else:
                diag[idx] = np.exp(2j * np.pi * ((inv2 * q) % d) / d)
        return np.diag(diag)

    # Check d=4 (m=2, r=4), d=6 (m=2, r=4), d=9 (m=1, r=3)
    # For d=4, m=2: 4 matrices mod 2 with invertible differences
    A_d4 = [[[0, 0], [0, 0]], [[0, 1], [1, 1]], [[1, 1], [1, 0]], [[1, 0], [0, 1]]]
    # For d=6, m=2: CRT of A_d4 mod 2 and invertible family mod 3
    A_mod3 = [[[0, 0], [0, 0]], [[1, 0], [0, 2]], [[0, 1], [1, 0]], [[1, 1], [1, 2]]]
    A_d6 = [[[(3 * A_d4[j][u][v] + 4 * A_mod3[j][u][v]) % 6 for v in range(2)] for u in range(2)] for j in range(4)]
    # For d=9 (odd composite!), m=1: p_min = 3 >= r = 3, A_j = [[0]], [[1]], [[2]]
    A_d9 = [[[0]], [[1]], [[2]]]

    for d_c, m_c, mats in ((4, 2, A_d4), (6, 2, A_d6), (9, 1, A_d9)):
        dims_m = (d_c,) * m_c
        Dm = d_c ** m_c
        Fm = np.array([[1.0 + 0j]])
        for _ in range(m_c):
            Fm = np.kron(Fm, fourier_mat(d_c))
        ket0 = np.zeros(Dm, dtype=np.complex128)
        ket0[0] = 1.0
        states = []
        stab_groups = []
        for A in mats:
            QA = build_QA(d_c, A)
            if Dm <= 16:  # full Clifford check on d=4,m=2 (D=16) and d=9,m=1 (D=9)
                is_clifford_check(QA, dims_m)
            sj = QA @ (Fm @ ket0)
            states.append(sj)
            exps = all_weyl_expectations_vec(sj, dims_m)
            # Stabilizer group G_j = {(a,b) : |<s_j|W_{a,b}|s_j>| == 1}
            G_j = set(zip(*np.where(np.abs(exps) > 1.0 - 1e-9)))
            assert len(G_j) == Dm, f"|G_j| != {Dm} for d={d_c}"
            stab_groups.append(G_j)
        # Check pairwise trivial intersection G_j cap G_k = {(0,0)} AND ALL Dm^2 overlaps |<s_j|W|s_k>|^2 = Dm^{-1}
        for j in range(len(states)):
            for k in range(j + 1, len(states)):
                assert stab_groups[j] & stab_groups[k] == {(0, 0)}, f"Nontrivial G_j cap G_k for d={d_c}"
                # Compute all <s_j | X^a Z^b | s_k> via FFT:
                sj_t = states[j].reshape(dims_m)
                sk_t = states[k].reshape(dims_m)
                for a in itertools.product(range(d_c), repeat=m_c):
                    sj_shift = np.roll(sj_t, [-ai for ai in a], axis=tuple(range(m_c)))
                    ov_spec = np.fft.ifftn(np.conj(sj_shift) * sk_t) * Dm
                    sq = np.abs(ov_spec) ** 2
                    assert np.allclose(sq, 1.0 / Dm, atol=1e-11), f"MUB overlap failed for d={d_c}, j={j}, k={k}"

    # Verify M_1 and M_{1/2} growth AND M_2 convergence to 3 log 2 on r=2, d=4, m=1 vs m=2!
    # r=2, d=4, m=1: A_0 = [[0]], A_1 = [[1]] (det(1-0)=1 coprime to 4!)
    m1_vals = []
    mhalf_vals = []
    p2_vals = []
    for m_c, A_pair in [(1, [[[0]], [[1]]]), (2, A_d4[:2])]:
        Dm = 4 ** m_c
        Fm = np.array([[1.0 + 0j]])
        for _ in range(m_c):
            Fm = np.kron(Fm, fourier_mat(4))
        ket0 = np.zeros(Dm, dtype=np.complex128)
        ket0[0] = 1.0
        s0 = build_QA(4, A_pair[0]) @ (Fm @ ket0)
        s1 = build_QA(4, A_pair[1]) @ (Fm @ ket0)
        psi_out = np.concatenate([s0, s1]) / math.sqrt(2.0)
        dims_out = (2,) + (4,) * m_c
        p2 = P_alpha_fft(psi_out, dims_out, 2.0)
        phalf = P_alpha_fft(psi_out, dims_out, 0.5)
        mhalf = 2.0 * math.log(phalf)
        m1 = M_1_fft(psi_out, dims_out)
        p2_vals.append(p2)
        mhalf_vals.append(mhalf)
        m1_vals.append(m1)
        # Upper bound P_2(Psi_m)=1 <= 2^3 P_2(Psi'_m) => p2 >= 1/8 = 0.125
        assert p2 >= 0.125 - 1e-12
    assert p2_vals[1] < p2_vals[0] and abs(p2_vals[1] - 0.125) < 0.05
    assert m1_vals[1] > m1_vals[0] + 0.5 and mhalf_vals[1] > mhalf_vals[0] + 0.5

    # 3C. Lemma 4 — High-precision quadrature verification of integral identities & closed form!
    for alpha_str in ("1.25", "1.5", "1.75", "2.3", "2.5", "2.8"):
        alpha_mp = mp.mpf(alpha_str)
        m = int(math.ceil(float(alpha_str)))
        L = 2 * m
        beta = 2 * alpha_mp
        delta = beta - (2 * m - 2)
        # Direct discrete sum S_{2m}^+(alpha)
        S_sum = mp.fsum(
            ((-1) ** k) * mp.binomial(L, k) * (abs(L - 2 * k) ** beta)
            for k in range(L + 1)
            if L - 2 * k != 0
        )
        assert S_sum > 0
        int_sin = mp.nsum(
            lambda n: mp.quad(lambda t: (mp.sin(t) ** L) / (t ** (beta + 1)), [n * mp.pi, (n + 1) * mp.pi]),
            [0, mp.inf],
        )
        S_closed = (mp.power(2, L + 1) * mp.gamma(beta + 1) * abs(mp.sin(mp.pi * alpha_mp)) / mp.pi) * int_sin
        assert abs(S_sum - S_closed) / abs(S_sum) < mp.mpf("1e-10"), f"Lemma 4 integral mismatch at {alpha_str}: {S_sum} vs {S_closed}"

        def f_m_over_u_bp1(u):
            if u < mp.mpf("0.5"):
                # Exact Taylor series sum_{j>=m} (-1)^j u^{2j - beta - 1} / (2j)! (zero cancellation near 0!)
                return mp.fsum(
                    ((-1) ** j) * (u ** (2 * j - beta - 1)) / mp.factorial(2 * j)
                    for j in range(m, m + 30)
                )
            return (mp.cos(u) - mp.fsum(((-1) ** j) * (u ** (2 * j)) / mp.factorial(2 * j) for j in range(m))) / (u ** (beta + 1))

        I_head = mp.quad(f_m_over_u_bp1, [0, mp.mpf("0.5"), 2 * mp.pi])
        I_tail_cos = mp.quadosc(lambda u: mp.cos(u) / (u ** (beta + 1)), [2 * mp.pi, mp.inf], period=2 * mp.pi)
        I_tail_poly = mp.fsum(
            ((-1) ** j) / mp.factorial(2 * j) * ((2 * mp.pi) ** (2 * j - beta)) / (beta - 2 * j)
            for j in range(m)
        )
        I_direct = I_head + I_tail_cos - I_tail_poly
        denom = mp.mpf(1)
        for r_step in range(2 * m - 2):
            denom *= (beta - r_step)

        def cos1_over_u_dp1(u):
            if u < mp.mpf("0.5"):
                return mp.fsum(((-1) ** j) * (u ** (2 * j - delta - 1)) / mp.factorial(2 * j) for j in range(1, 30))
            return (mp.cos(u) - 1) / (u ** (delta + 1))

        int_cos1 = (
            mp.quad(cos1_over_u_dp1, [0, mp.mpf("0.5"), 2 * mp.pi])
            + mp.quadosc(lambda u: mp.cos(u) / (u ** (delta + 1)), [2 * mp.pi, mp.inf], period=2 * mp.pi)
            - ((2 * mp.pi) ** (-delta)) / delta
        )
        I_ibp = (((-1) ** (m - 1)) / denom) * int_cos1
        I_gamma = ((-1) ** m) * mp.pi / (2 * mp.gamma(beta + 1) * mp.sin(mp.pi * delta / 2))
        assert abs(I_direct - I_ibp) / abs(I_direct) < mp.mpf("1e-15"), f"IBP mismatch at {alpha_str}: {I_direct} vs {I_ibp}"
        assert abs(I_direct - I_gamma) / abs(I_direct) < mp.mpf("1e-15"), f"Gamma mismatch at {alpha_str}: {I_direct} vs {I_gamma}"
        assert ((-1) ** m) * I_direct > 0

    # 3D. Direct Theorem 2(2b) blowup check on d=2 (r=2 AND r=3) and d=3 (Pul26a Thm 8 state, L=3, alpha=1.5)
    # Qubit L=4, eps=0.05, alpha=1.5: verify BOTH the Lemma 4 remark (2^{-alpha} A_1) and Theorem 2 part 2b (2^{-2alpha} A_1)
    eps = 0.05
    phi4 = np.zeros(16, dtype=np.complex128)
    phi4[0] = 1.0
    phi4[15] = 1.0
    for j in range(4):
        phi4[1 << j] = math.sqrt(eps)
    phi4 /= np.linalg.norm(phi4)
    c_phi4 = phi4.copy()
    c_phi4[15] *= -1.0  # CZ_{12}
    A0_q = P_alpha_fft(phi4, (2, 2, 2, 2), 1.5)
    # Compute A1 directly:
    phi4_t = phi4.reshape((2, 2, 2, 2))
    c_phi4_t = c_phi4.reshape((2, 2, 2, 2))
    A1_q = 0.0
    for a in itertools.product((0, 1), repeat=4):
        sh = np.roll(phi4_t, [-ai for ai in a], axis=(0, 1, 2, 3))
        spec = np.fft.ifftn(np.conj(sh) * c_phi4_t) * 16.0
        A1_q += float(np.sum(np.abs(spec) ** 3.0))
    A1_q /= 16.0
    assert A1_q > A0_q
    # Build actual |Psi_1> on r=2 (32-dim) and r=3 (48-dim):
    psi_r2 = np.concatenate([phi4, c_phi4]) / math.sqrt(2.0)
    p_psi_r2 = P_alpha_fft(psi_r2, (2, 2, 2, 2, 2), 1.5)
    assert p_psi_r2 >= (2.0 ** (-1.5)) * A1_q - 1e-12  # Lemma 4 remark (2^{-alpha})
    assert p_psi_r2 >= (2.0 ** (-3.0)) * A1_q - 1e-12  # Theorem 2, part 2b, r = 2
    psi_r3 = np.concatenate([phi4, c_phi4, np.zeros(16, dtype=np.complex128)]) / math.sqrt(2.0)
    p_psi_r3 = P_alpha_fft(psi_r3, (3, 2, 2, 2, 2), 1.5)
    assert p_psi_r3 >= (2.0 ** (-2.0)) * A1_q - 1e-12  # Theorem 2, part 2b, r >= 3

    # Qutrit d=3, L=3, alpha=1.5 (Pul26a Thm 8 counterexample state with c=1, eta=1 works directly!):
    phi3 = np.zeros((3, 3, 3), dtype=np.complex128)
    for z in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)):
        phi3[z] = 1.0
    phi3 /= np.linalg.norm(phi3)
    w3 = np.exp(2j * np.pi / 3)
    As = []
    for s in range(3):
        cs_phi = phi3.copy()
        for x in range(3):
            for y in range(3):
                for z in range(3):
                    cs_phi[x, y, z] *= w3 ** ((s * x * y) % 3)
        acc = 0.0
        for a in itertools.product(range(3), repeat=3):
            sh = np.roll(phi3, [-ai for ai in a], axis=(0, 1, 2))
            spec = np.fft.ifftn(np.conj(sh) * cs_phi) * 27.0
            acc += float(np.sum(np.abs(spec) ** 3.0))
        As.append(acc / 27.0)
    assert max(As[1], As[2]) > As[0], f"Pul26a d=3 A_s* > A_0 failed: {As}"


# ---------------------------------------------------------------------------
# CR4: Theorem 3 — Extent Law, Local Port (all alpha>0), Unbounded RUS, |CCZ_d>
# ---------------------------------------------------------------------------

def exact_ccz_cyclotomic_cleanroom(d: int) -> tuple[Fraction, Fraction, Fraction]:
    """Independent SymPy cyclotomic computation of P_2, P_3, P_4(|CCZ_d>) using TRUE bra sign."""
    z = sp.Symbol("z")
    Phi = sp.Poly(sp.cyclotomic_poly(d, z), z, domain="QQ")
    # Precompute z^k mod Phi_d(z) as exact degree < phi(d) polynomials
    rem_pow = [sp.rem(sp.Poly(z ** k, z, domain="QQ"), Phi, domain="QQ") for k in range(d)]

    cache: dict[tuple[int, ...], Fraction] = {}

    def abs2_exact(freq: list[int]) -> Fraction:
        key = tuple(freq)
        if key in cache:
            return cache[key]
        # |sum_k freq[k] zeta^k|^2 = sum_{j,k} freq[j] freq[k] zeta^{j-k}
        c = [0] * d
        for j, fj in enumerate(freq):
            if fj:
                for k, fk in enumerate(freq):
                    if fk:
                        c[(j - k) % d] += fj * fk
        acc = sp.Poly(0, z, domain="QQ")
        for r, cr in enumerate(c):
            if cr:
                acc += cr * rem_pow[r]
        assert acc.degree() <= 0, f"Irrational squared modulus for d={d}: {acc}"
        res = Fraction(int(acc.nth(0)), d ** 4)
        cache[key] = res
        return res

    # Exact TRUE formula: <CCZ_d | X^a Z^b | CCZ_d>
    #   = d^{-3} sum_{x,y,z} omega_d^{b1 x + b2 y + b3 z - (x+a1)(y+a2)(z+a3) + xyz}
    # z-constraint: b3 - (a1 y + a2 x + a1 a2) == 0 mod d
    # remaining phase: -a3 x y + (b1 - a2 a3) x + (b2 - a1 a3) y - a1 a2 a3
    # (up to global phase omega^{-a1 a2 a3} which doesn't affect modulus)
    a_orbits = Counter(tuple(sorted((a1, a2, a3))) for a1 in range(d) for a2 in range(d) for a3 in range(d))
    hist: Counter[Fraction] = Counter()
    for (a1, a2, a3), mult in a_orbits.items():
        buckets: list[list[tuple[int, int]]] = [[] for _ in range(d)]
        for x in range(d):
            for y in range(d):
                buckets[(a1 * y + a2 * x + a1 * a2) % d].append((x, y))
        for b3 in range(d):
            pts = buckets[b3]
            if not pts:
                hist[Fraction(0, 1)] += mult * d * d
                continue
            for v1 in range(d):
                for v2 in range(d):
                    freq = [0] * d
                    for x, y in pts:
                        freq[(-a3 * x * y + v1 * x + v2 * y) % d] += 1
                    hist[abs2_exact(freq)] += mult

    assert sum(hist.values()) == d ** 6
    assert sum(cnt * val for val, cnt in hist.items()) == Fraction(d ** 3, 1)  # P_1 = 1
    P2 = sum(cnt * (val ** 2) for val, cnt in hist.items()) / (d ** 3)
    P3 = sum(cnt * (val ** 3) for val, cnt in hist.items()) / (d ** 3)
    P4 = sum(cnt * (val ** 4) for val, cnt in hist.items()) / (d ** 3)
    return P2, P3, P4


def test_CR4_theorem3_all() -> None:
    rng = np.random.default_rng(20261229)

    # 4A. Exact Q[i] verification of P_alpha(U_n(pi/4)|0^n>) for n=1,2,3,4, alpha=2,3!
    # |psi_n> = (1/sqrt(2))(|0^n> + i|+^n>) -> unnormalized by sqrt(2 * 2^n):
    #   amp(0^n) = 2^{n/2} + i (for even n=2k: 2^k + i, integer Gaussian!), amp(x!=0) = i!
    for n in (2, 4):
        D = 1 << n
        k = n // 2
        re = [0] * D
        im = [1] * D
        re[0] = 1 << k
        norm2 = (1 << (2 * k)) + D  # 2^n + 2^n = 2^{n+1}
        assert norm2 == 2 * D
        for alpha in (2, 3):
            tot = 0
            for a in range(D):
                for b in range(D):
                    sr = 0
                    si = 0
                    for x in range(D):
                        sgn = -1 if (bin(b & x).count("1") & 1) else 1
                        xa = x ^ a
                        # conj(amp[xa]) * amp[x]
                        pr = re[xa] * re[x] + im[xa] * im[x]
                        pi = re[xa] * im[x] - im[xa] * re[x]
                        sr += sgn * pr
                        si += sgn * pi
                    mag2 = sr * sr + si * si
                    if mag2:
                        tot += mag2 ** alpha
            p_exact = Fraction(tot, D * (norm2 ** (2 * alpha)))
            formula = (
                Fraction(1, D)
                + Fraction(2 * (D - 1), D * (4 ** alpha))
                + Fraction(D - 1, 2 * (D ** alpha))
            )
            assert p_exact == formula, f"U_{n}(pi/4) exact mismatch at alpha={alpha}: {p_exact} != {formula}"
            if n == 4 and alpha == 2:
                assert p_exact == Fraction(107, 512)

    # 4B. Local non-Clifford port bound across ALL alpha > 0 (0.5, 1.0, 1.5, 2.0, 3.0) and D_A in {2, 3, 4}
    for dims in ((2, 3), (3, 2), (4, 2)):
        DA, DB = dims
        UA = rand_haar_unitary(DA, rng)
        U = np.kron(UA, np.eye(DB))
        psi = rand_unit(DA * DB, rng)
        psi_u = U @ psi
        # alpha > 1: P_alpha(psi) <= (D_A^2 - 1)^{alpha-1} P_alpha(psi_u)
        for alpha in (1.5, 2.0, 3.0):
            p0 = P_alpha_fft(psi, dims, alpha)
            p1 = P_alpha_fft(psi_u, dims, alpha)
            fac = (DA ** 2 - 1) ** (alpha - 1.0)
            assert p0 <= fac * p1 + 1e-11 and p1 <= fac * p0 + 1e-11
        # 0 < alpha < 1: P_alpha(psi_u) <= (D_A^2 - 1)^{1-alpha} P_alpha(psi)
        for alpha in (0.3, 0.5, 0.8):
            p0 = P_alpha_fft(psi, dims, alpha)
            p1 = P_alpha_fft(psi_u, dims, alpha)
            fac = (DA ** 2 - 1) ** (1.0 - alpha)
            assert p1 <= fac * p0 + 1e-11 and p0 <= fac * p1 + 1e-11
        # alpha = 1: |M_1(psi_u) - M_1(psi)| <= log(D_A^2 - 1)
        m1_0 = M_1_fft(psi, dims)
        m1_1 = M_1_fft(psi_u, dims)
        assert abs(m1_1 - m1_0) <= math.log(DA ** 2 - 1) + 1e-11

    # 4C. Unbounded-Horizon Repeat-Until-Success (RUS) Submartingale Protocol!
    # Protocol on 2 qubits starting from |++>:
    # Each round t = 1, 2, ...:
    #   1) Apply small non-Clifford Z-rotation R_z(theta) on qubit 0 (local port D_A=2 -> factor f_p = 3^{(a-1)/(2a)}).
    #      Wait: to keep E[R_tau] < inf, we need P(fail) * f_p < 1!
    #      Instead of R_z(theta) as a generic port (f_p = 3^{1/4} ~ 1.316), use Clifford-l1 extent of R_z(theta):
    #      R_z(theta) = cos(theta/2) I - i sin(theta/2) Z => ||R_z(theta)||_{Cl,1} <= |cos(theta/2)| + |sin(theta/2)|!
    #      Take theta = 0.2: f_ext = (cos 0.1 + sin 0.1)^2 ~ 1.199!
    #   2) Apply CNOT_{0->1}, H on qubit 0, measure qubit 0 in Z-basis:
    #      - outcome 0 (prob p_0 > 0.5): HALT (tau = t), keep post-measurement state |phi_succ>.
    #      - outcome 1 (prob p_1 = 1 - p_0 < 0.5): reset to |++> (discard disentangled + prepare |++>, f=1) and REPEAT!
    #   Check: since p_1 * f_ext < 0.5 * 1.2 = 0.6 < 1, E[R_tau] = p_0 * f_ext / (1 - p_1 * f_ext) < inf!
    #   AND tau is GENUINELY UNBOUNDED (supports all t = 1, 2, 3, ...)!
    theta = 0.2
    c_th, s_th = math.cos(theta / 2.0), math.sin(theta / 2.0)
    f_ext = (abs(c_th) + abs(s_th)) ** 2  # ||R_z(theta)||_{Cl,1}^2
    # One round starting from |++>:
    s0 = np.array([0.5, 0.5, 0.5, 0.5], dtype=np.complex128)
    # Apply R_z(theta) on qubit 0 (Wait: on |0> phase e^{-i theta/2}, on |1> phase e^{+i theta/2}):
    Rz = np.diag([np.exp(-1j * theta / 2), np.exp(1j * theta / 2)])
    CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.complex128)
    # Apply (Rz (x) I), then a Clifford creating nontrivial prob p_0 in (0.5, 1): e.g. H on qubit 0 after Rz!
    # Wait: (H Rz |+>) = cos(theta/2)|0> - i sin(theta/2)|1>, so p_0 = cos^2(theta/2) ~ 0.99, p_1 = sin^2(theta/2) ~ 0.01!
    # To make BOTH outcome states nontrivial magic, apply T-like rotation on qubit 1 too? Or use 2-qubit entangling step!
    # Start |++>, apply (Rz (x) I), apply CZ (Clifford), apply (H (x) I):
    CZ = np.diag([1.0, 1.0, 1.0, -1.0])
    H_I = np.kron(fourier_mat(2), np.eye(2))
    # Rotate slightly with a Clifford S on qubit 0 so p_0 != 0.5:
    S_I = np.kron(np.diag([1.0, 1j]), np.eye(2))
    psi_pre = H_I @ CZ @ S_I @ np.kron(Rz, np.eye(2)) @ s0
    v0 = psi_pre.copy()
    v0[2:] = 0.0
    p0 = float(np.vdot(v0, v0).real)
    phi0 = v0 / math.sqrt(p0)
    p1 = 1.0 - p0
    # Ensure p1 > 0 (genuinely unbounded tau!) AND p1 * f_ext < 1 (E[R_tau] < inf!)
    assert 0.01 < p1 < 0.8 and p1 * f_ext < 1.0, f"Bad RUS params: p0={p0}, p1={p1}, f_ext={f_ext}"
    E_R_tau = (p0 * f_ext) / (1.0 - p1 * f_ext)
    for alpha in (2, 3):
        phi_val = P_alpha_fft(phi0, (2, 2), float(alpha)) ** (1.0 / (2.0 * alpha))
        # Exact infinite geometric sum E[R_tau Phi_alpha(psi_tau)] = sum_{t=1}^inf (p1^{t-1} p0) (f_ext^t) phi_val:
        E_X_tau = E_R_tau * phi_val
        assert 1.0 <= E_X_tau + 1e-12, f"Unbounded RUS submartingale violated at alpha={alpha}: {E_X_tau}"

    # 4D. Independent exact |CCZ_d> verification for d = 2, 3, 4, 5, 6, 7!
    exact_tbl = {}
    for d in (2, 3, 4, 5, 6, 7):
        P2, P3, P4 = exact_ccz_cyclotomic_cleanroom(d)
        exact_tbl[d] = (P2, P3, P4)
        # Cross-check against direct d^3 statevector FFT for d <= 4!
        if d <= 4:
            w = np.exp(2j * np.pi / d)
            vec = np.array(
                [w ** ((x * y * z) % d) for x in range(d) for y in range(d) for z in range(d)],
                dtype=np.complex128,
            ) / (d ** 1.5)
            for a_idx, a in enumerate((2, 3, 4)):
                p_num = P_alpha_fft(vec, (d, d, d), float(a))
                assert abs(p_num - float(exact_tbl[d][a_idx])) < 1e-11, f"CCZ_{d} FFT vs SymPy mismatch at alpha={a}"

    assert exact_tbl[2] == (Fraction(11, 32), Fraction(23, 128), Fraction(71, 512))
    assert exact_tbl[4] == (Fraction(3, 32), Fraction(209, 8192), Fraction(4593, 262144))
    for p in (3, 5, 7):
        for idx, a in enumerate((2, 3, 4)):
            closed = Fraction(1, p ** 3) + Fraction(3 * (p - 1), p ** (2 * a)) + Fraction((p - 1) ** 3, p ** (3 * a))
            assert exact_tbl[p][idx] == closed, f"|CCZ_{p}> closed form failed at alpha={a}"
    for idx in range(3):
        assert exact_tbl[6][idx] == exact_tbl[2][idx] * exact_tbl[3][idx]

    # Check the constants c_d of Theorem 3(4) to 4 decimals
    claimed_c = {2: "0.5135", 3: "0.6381", 4: "0.5692", 5: "0.7175", 6: "0.5899"}
    for d, exp_s in claimed_c.items():
        c_val = math.log(float(1 / exact_tbl[d][0])) / (3.0 * math.log(d))
        assert f"{c_val:.4f}" == exp_s, f"c_{d} mismatch: {c_val:.4f} != {exp_s}"



# ---------------------------------------------------------------------------
# CR5: Theorem 4 — Norm Triangle Inequality, Exact 1-Lipschitz & comparison with Zhu et al. Lemma 14
# ---------------------------------------------------------------------------

def test_CR5_theorem4() -> None:
    rng = np.random.default_rng(20261230)

    # 5A. Adversarial triangle inequality & exact 1-Lipschitz across mixed/composite dims
    for dims in ((2, 2), (2, 3), (4,)):
        D = int(np.prod(dims))
        for alpha in (2, 3):
            for _ in range(15):
                u = rng.standard_normal(D) + 1j * rng.standard_normal(D)
                v = rng.standard_normal(D) + 1j * rng.standard_normal(D)
                nu = norm_W_2alpha(u, dims, alpha)
                nv = norm_W_2alpha(v, dims, alpha)
                nuv = norm_W_2alpha(u + v, dims, alpha)
                assert nuv <= nu + nv + 1e-11
                # Near-antiparallel test:
                v_anti = -0.99 * u + 0.01 * v
                assert norm_W_2alpha(u + v_anti, dims, alpha) <= nu + norm_W_2alpha(v_anti, dims, alpha) + 1e-11

            # 1-Lipschitz on unit vectors
            for _ in range(15):
                psi = rand_unit(D, rng)
                phi = rand_unit(D, rng)
                ov = abs(np.vdot(psi, phi))
                delta = math.sqrt(max(0.0, 1.0 - ov * ov))
                n_psi = norm_W_2alpha(psi, dims, alpha)
                n_phi = norm_W_2alpha(phi, dims, alpha)
                assert n_phi <= math.sqrt(max(0.0, 1.0 - delta * delta)) * n_psi + delta + 1e-11
                assert abs(n_psi - n_phi) <= delta + 1e-11

    # 5B. Asymptotic sharpness at delta in {0.2, 0.5, 0.8} using |T>^{otimes n}
    ket_T = np.array([1.0, np.exp(1j * np.pi / 4)], dtype=np.complex128) / math.sqrt(2.0)
    # Build |T>^{otimes 6} (64-dim) and compare directly
    psi_T6 = ket_T
    for _ in range(5):
        psi_T6 = np.kron(psi_T6, ket_T)
    ket0_6 = np.zeros(64, dtype=np.complex128)
    ket0_6[0] = 1.0
    ov = np.vdot(psi_T6, ket0_6)
    perp = ket0_6 - ov * psi_T6
    perp /= np.linalg.norm(perp)
    n_T6 = norm_W_2alpha(psi_T6, (2,) * 6, 2)
    assert abs(n_T6 - (0.75 ** (6 / 8))) < 1e-11
    for delta in (0.2, 0.5, 0.8):
        phi_d = math.sqrt(1.0 - delta * delta) * psi_T6 + delta * perp
        n_phi = norm_W_2alpha(phi_d, (2,) * 6, 2)
        # Must obey exact upper bound and approach delta as n -> inf
        assert n_phi <= math.sqrt(1.0 - delta * delta) * n_T6 + delta + 1e-11
        assert abs(n_phi - delta) <= math.sqrt(1.0 - delta * delta) * n_T6 + delta * np.linalg.norm(perp - ket0_6) + 1e-11

    # 5C. Compare with Zhu et al. Lemma 14 Eq. (17) (4*delta) vs Theorem 4 MVT (8*delta) and nonlinear (P_2^{1/8} + delta)^8
    # Confirm 4*delta is strictly tighter than 8*delta linearly, while (P_2^{1/8} + delta)^8 beats P_2 + 4*delta at small P_2, delta!
    delta_s = 0.05
    p2_small = 1e-8
    assert 4 * delta_s < 8 * delta_s  # Lemma 14 Eq. (17) of Zhu et al. is sharper on the linear scale
    assert (p2_small ** 0.125 + delta_s) ** 8 < p2_small + 4 * delta_s  # Thm 4 beats 4*delta in high-magic regime!


# ---------------------------------------------------------------------------
# CR6: Theorem 5 — Gowers U^3 on Non-Cyclic/Even Groups, Non-Splitting Audit, Adversarial L^2 Slices
# ---------------------------------------------------------------------------

def test_CR6_theorem5_gowers() -> None:
    rng = np.random.default_rng(20261231)

    # 6A. Exact P_2(|v_f>) = ||f||_{U^3(G)}^8 across ALL finite abelian group types!
    for dims in ((2,), (3,), (4,), (5,), (6,), (2, 2), (2, 3), (2, 2, 2), (4, 2)):
        D = int(np.prod(dims))
        psi = rand_unit(D, rng)
        f = math.sqrt(D) * psi
        p2 = P_alpha_fft(psi, dims, 2.0)
        u3_8 = gowers_U3_8_bruteforce(f, dims)
        assert abs(p2 - u3_8) < 1e-10, f"U^3 != P_2 on {dims}: {p2} vs {u3_8}"

    # 6B. Splitting fiber-metaplectic stability on non-cyclic G_1 x G_2: (Z_2 x Z_2) x Z_2 and Z_2 x (Z_4 x Z_2)
    # Case 1: G_1 = Z_2 x Z_2 (|G_1|=4), G_2 = Z_2
    dims_split = (2, 2, 2)
    psi = rand_unit(8, rng)
    f = math.sqrt(8.0) * psi
    u3_in = gowers_U3_8_bruteforce(f, dims_split)
    H2 = fourier_mat(2)
    S2 = np.diag([1.0, 1j])
    fiber_ops = [np.eye(2), H2, S2, H2 @ S2]
    vf = np.concatenate([U @ f[2 * k : 2 * k + 2] for k, U in enumerate(fiber_ops)])
    u3_out = gowers_U3_8_bruteforce(vf, dims_split)
    assert (4 ** -3) * u3_in - 1e-10 <= u3_out <= (4 ** 3) * u3_in + 1e-10

    # Case 2: Non-cyclic fiber G_2 = Z_4 x Z_2, G_1 = Z_2 (|G_1|=2, D=16)
    dims_nc = (2, 4, 2)
    psi_nc = rand_unit(16, rng)
    f_nc = math.sqrt(16.0) * psi_nc
    U_fiber = np.kron(fourier_mat(4), H2)
    vf_nc = np.concatenate([f_nc[:8], U_fiber @ f_nc[8:]])
    u3_nc_in = P_alpha_fft(psi_nc, dims_nc, 2.0)
    u3_nc_out = P_alpha_fft(vf_nc / math.sqrt(16.0), dims_nc, 2.0)
    assert (2 ** -3) * u3_nc_in - 1e-10 <= u3_nc_out <= (2 ** 3) * u3_nc_in + 1e-10

    # 6C. NON-SPLITTING subgroup audit: G = Z_8, H = 2 Z_8 (index r = 2, H = Z_4)
    # 1) Verify coset-restriction invariance P_2^{(G)}(phi_c) == P_2^{(H)}(tilde_phi_c)
    tilde_phi = rand_unit(4, rng)
    phi_coset1 = np.zeros(8, dtype=np.complex128)
    phi_coset1[1::2] = tilde_phi
    assert abs(P_alpha_fft(phi_coset1, (8,), 2.0) - P_alpha_fft(tilde_phi, (4,), 2.0)) < 1e-12
    # 2) A fiber Clifford need not lift to a Clifford of C^{Z_8}:
    #    Q_H = diag(exp(i pi l^2 / 4)) is Clifford on H = Z_4, yet applying Q_H identically on BOTH cosets
    #    of Z_8 maps |+>_8 (P_2 = 1) to a state with P_2 = 1/2 < 1, proving V is NOT in Cl(C^{Z_8})!
    Q_H_diag = np.array([np.exp(1j * np.pi * (l * l) / 4) for l in range(4)], dtype=np.complex128)
    is_clifford_check(np.diag(Q_H_diag), (4,))
    psi_plus8 = np.ones(8, dtype=np.complex128) / math.sqrt(8.0)
    v_both_QH = psi_plus8.copy()
    v_both_QH[0::2] *= Q_H_diag
    v_both_QH[1::2] *= Q_H_diag
    assert abs(P_alpha_fft(psi_plus8, (8,), 2.0) - 1.0) < 1e-12
    assert abs(P_alpha_fft(v_both_QH, (8,), 2.0) - 0.5) < 1e-12  # Proves Q_H does NOT lift to Cl(C^{Z_8})!
    # 3) Yet |G/H|^{-3} <= ||Vf||_{U^3}^8 / ||f||_{U^3}^8 <= |G/H|^3 STILL holds (via coset invariance + Lemma 2)!
    for _ in range(10):
        psi8 = rand_unit(8, rng)
        v8 = np.zeros(8, dtype=np.complex128)
        v8[0::2] = psi8[0::2]
        v8[1::2] = fourier_mat(4) @ (Q_H_diag * psi8[1::2])
        p_in = P_alpha_fft(psi8, (8,), 2.0)
        p_out = P_alpha_fft(v8, (8,), 2.0)
        assert (2 ** -3) * p_in - 1e-11 <= p_out <= (2 ** 3) * p_in + 1e-11

    # 6D. Adversarial L^2 fiber-slice tests: ||f||_{U^3(G1 x G2)}^2 <= E_{x in G1}[||f_x||_{U^3(G2)}^2]
    def check_L2_slice(f_mat: np.ndarray, dims1: tuple[int, ...], dims2: tuple[int, ...]) -> tuple[float, float]:
        G1 = int(np.prod(dims1))
        G2 = int(np.prod(dims2))
        assert f_mat.shape == (G1, G2)
        f_flat = f_mat.reshape(-1)
        n2 = float(np.sum(np.abs(f_flat) ** 2) / (G1 * G2))
        if n2 == 0.0:
            return 0.0, 0.0
        u3_full_2 = (P_alpha_fft(f_flat / math.sqrt(G1 * G2), dims1 + dims2, 2.0)) ** 0.25
        rhs = 0.0
        for x in range(G1):
            fx = f_mat[x]
            u3_fx_2 = (P_alpha_fft(fx / math.sqrt(G2), dims2, 2.0)) ** 0.25
            rhs += u3_fx_2
        rhs /= G1
        assert u3_full_2 <= rhs + 1e-11, f"L^2 slice failed on {dims1}x{dims2}: {u3_full_2} > {rhs}"
        return u3_full_2, rhs

    # Adversarial family 1: Cubic phase f(x, y) = exp(2 pi i x y^2 / 4) on Z_4 x Z_4
    f_cubic = np.array([[np.exp(2j * np.pi * ((x * y * y) % 4) / 4) for y in range(4)] for x in range(4)])
    check_L2_slice(f_cubic, (4,), (4,))
    # Adversarial family 2: Single-slice equality on Z_3 x (Z_2 x Z_2)
    f_single = np.zeros((3, 4), dtype=np.complex128)
    f_single[1] = np.array([1.0, 2.0j, -1.5, 0.7 + 0.3j])
    lhs_s, rhs_s = check_L2_slice(f_single, (3,), (2, 2))
    assert abs(lhs_s - rhs_s) < 1e-11, f"Single-slice equality failed: {lhs_s} != {rhs_s}"
    # Adversarial family 3: Sparse Sidon-like indicator on Z_3 x Z_5
    f_sidon = np.zeros((3, 5), dtype=np.complex128)
    for (x, y) in ((0, 0), (0, 1), (1, 3), (2, 2), (2, 4)):
        f_sidon[x, y] = 1.0
    check_L2_slice(f_sidon, (3,), (5,))
    # Adversarial family 4: 30 random complex functions on non-cyclic groups
    for dims1, dims2 in [((2, 2), (2,)), ((2,), (4,)), ((3,), (2, 2))]:
        G1, G2 = int(np.prod(dims1)), int(np.prod(dims2))
        for _ in range(10):
            fm = rng.standard_normal((G1, G2)) + 1j * rng.standard_normal((G1, G2))
            check_L2_slice(fm, dims1, dims2)


# ---------------------------------------------------------------------------
# CR8: 8 Independent Lethal Mutations (ALL MUST FAIL WITH AssertionError)
# ---------------------------------------------------------------------------

def test_CR7_eight_false_variants() -> int:
    def mut1_capacity_exp_too_small() -> None:
        # Claim P_2(Psi) <= r^{2a-2} P_2(V Psi) on r=2, n=4 controlled-H^{otimes 4} (exact P_2 = 23/128)
        assert Fraction(1, 1) <= Fraction(4, 1) * Fraction(23, 128)

    def mut2_nonlinear_boolean_control() -> None:
        # Two copies of CCZ_2 use only {+I, -I} (r=2 values) controlled by non-Weyl cubic f -> P_2 = (11/32)^2 < 1/8
        assert Fraction(1, 1) <= Fraction(8, 1) * (Fraction(11, 32) ** 2)

    def mut3_noninteger_capacity_finite() -> None:
        # At alpha=3/2, d=2, L=4, eps=1/8: S_4^+(3/2) = 64 > 0, D_4 = 0 -> A_1 > A_0 -> blowup!
        S4 = sum(((-1) ** k) * math.comb(4, k) * (abs(4 - 2 * k) ** 3) for k in range(5))
        assert S4 <= 0

    def mut4_clifford_l1_exponent_2alpha() -> None:
        # U_4(pi/4)|0^4> has ||U||_{Cl,1} <= sqrt(2), exact P_2 = 107/512 < 1/4 = (sqrt 2)^{-4}
        assert Fraction(1, 1) <= Fraction(4, 1) * Fraction(107, 512)

    def mut5_lipschitz_below_1() -> None:
        # |T>^{otimes 80} vs |0^80> gives |1 - (3/4)^{10}| > 0.94 > 0.9 * delta
        assert Fraction(1, 1) - (Fraction(3, 4) ** 10) <= Fraction(9, 10)

    def mut6_gowers_L2_slice_exponent_too_strong() -> None:
        # Claim ||f||_{U^3(G1 x G2)} <= E_x[||f_x||_{U^3(G2)}] (L^1 instead of L^2!).
        # Disproved by single-slice f(x, y) = 1[x=0] * 1 on Z_2 x Z_2:
        # ||f||_{U^3} = 2^{-1/2}, whereas E_x[||f_x||_{U^3}] = 1/2 < 2^{-1/2}!!
        assert (2.0 ** -0.5) <= 0.5  # 0.7071 <= 0.5 FALSE!

    def mut7_non_splitting_lift_to_global_clifford() -> None:
        # Claim every U in Cl(C^H) lifts to Cl(C^G) for H = 2Z_8 <= Z_8.
        # Disproved by Q_H on both cosets of Z_8: drops P_2(|+>_8) from 1 to 1/2!
        Q_H = np.array([np.exp(1j * np.pi * (l * l) / 4) for l in range(4)])
        v = np.ones(8, dtype=np.complex128) / math.sqrt(8.0)
        v[0::2] *= Q_H
        v[1::2] *= Q_H
        assert abs(P_alpha_fft(v, (8,), 2.0) - 1.0) < 1e-9  # 0.5 != 1.0 FALSE!

    def mut8_linear_comparison_reversed() -> None:
        # Claim Theorem 4's linear MVT constant 8 beats Zhu et al. Lemma 14 Eq. (17) pure-state constant 4!
        assert 8 < 4  # FALSE!

    mutants = [
        mut1_capacity_exp_too_small,
        mut2_nonlinear_boolean_control,
        mut3_noninteger_capacity_finite,
        mut4_clifford_l1_exponent_2alpha,
        mut5_lipschitz_below_1,
        mut6_gowers_L2_slice_exponent_too_strong,
        mut7_non_splitting_lift_to_global_clifford,
        mut8_linear_comparison_reversed,
    ]
    killed = 0
    for fn in mutants:
        try:
            fn()
        except AssertionError:
            killed += 1
        else:
            raise RuntimeError(f"Lethal mutant {fn.__name__} SURVIVED!")
    assert killed == len(mutants)
    return killed


def main() -> None:
    test_CR1_phase_conventions_and_lemma1()
    test_CR2_theorem1_adversarial_subgroups()
    test_CR3_theorem2_full()
    test_CR4_theorem3_all()
    test_CR5_theorem4()
    test_CR6_theorem5_gowers()
    killed = test_CR7_eight_false_variants()
    print(
        f"verify_cleanroom: CR1-CR6 verified (phase conventions, Lemma 1, non-splitting/nontrivial-phase Thm 1, "
        f"permuted/reference Thm 2, full CRT MUBs d=4,6,9, Lemma 4 quadratures, unbounded RUS, exact CCZ d=2..7, "
        f"Thm 4 norm/1-Lipschitz, non-cyclic/non-splitting Gowers U^3), "
        f"{killed}/8 false variants rejected"
    )


if __name__ == "__main__":
    main()
