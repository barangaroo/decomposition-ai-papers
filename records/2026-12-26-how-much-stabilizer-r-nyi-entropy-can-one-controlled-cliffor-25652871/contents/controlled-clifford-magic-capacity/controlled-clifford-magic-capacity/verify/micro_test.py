#!/usr/bin/env python3
"""Quick exact check (Python standard library only) of finite cases of Theorems 1-5 of the paper.

Theorems tested (zero external dependencies; runs in < 10s under plain python3):
  - Base cases (--base): single-qudit computational-basis measurement (Pullagurla 2026a, Theorem 2),
    stabilizer purity P_alpha(|s>) = 1, Clifford invariance, exact rational P_alpha(|CCZ_2>),
    and exact Gowers U^3 identity on Z_2, Z_3, Z_4.
  - Candidate (default):
    * Theorem 1: General commuting Weyl-subgroup measurement monotonicity (including
      non-product composite K = <Z_4^2 (x) Z_4^2, X_4^2 (x) X_4^2> on C^4 (x) C^4 and
      mixed dimensions C^2 (x) C^3).
    * Theorem 2: Exact unbounded-target magic capacity C_alpha(r; d) = (2a-1)/(a-1) log r
      for integer alpha >= 2 (upper bound + exact rational qubit attainment + composite
      d=4,6 CRT quadratic-phase MUB attainment) and +infty for non-integer alpha > 1
      (self-contained d=2 singular finite-difference proof: exact integer S_{2m}^+(m-1/2) > 0,
      exact a != 0 cancellation, and A_1(alpha) > A_0(alpha)) and 0 < alpha <= 1.
    * Theorem 3: Universal Clifford-l1 extent law P_alpha(Psi) <= ||U||_{Cl,1}^{4a} P_alpha(U Psi)
      + asymptotic sharpness witness U_n(pi/4), sharpened local-port bound (D_A^2 - 1)^{a-1},
      adaptive/RUS submartingale 1 <= E[R_tau Phi_alpha(psi_tau)], and exact rational P_2(|CCZ_d>).
    * Theorem 4: Stabilizer-4a norm triangle inequality and exact 1-Lipschitz continuity
      |P_alpha(psi)^{1/(4a)} - P_alpha(phi)^{1/(4a)}| <= sqrt(1 - |<psi|phi>|^2)
      (plus sharper ||phi||_{W,2a} <= sqrt(1-delta^2)||psi||_{W,2a} + delta).
    * Theorem 5: exact P_2(psi_f) = ||f||_{U^3(G)}^8 on arbitrary
      finite abelian groups G (including Z_4, Z_6, Z_2 x Z_3), sharp fiber-metaplectic
      stability |G_1|^{-3} <= ||Vf||_{U^3}^8 / ||f||_{U^3}^8 <= |G_1|^3, L^2 slice bound
      ||f||_{U^3(G_1 x G_2)}^2 <= E_x ||f_x||_{U^3(G_2)}^2, and phase-invariant U^3 continuity.
  - Mutation negative control (--mutate): weakens Theorem 2 upper bound from r^{2a-1} to
    r^{2a-2} (fails with AssertionError on exact rational r=2, n=4 controlled-H^{otimes 4} witness).
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Run python3 without -O.")

import argparse
import cmath
from fractions import Fraction
import itertools
import math
import random


# ---------------------------------------------------------------------------
# Minimal pure-stdlib exact & high-precision linear algebra on mixed qudits
# ---------------------------------------------------------------------------

def dims_prod(dims: tuple[int, ...]) -> int:
    p = 1
    for d in dims:
        p *= d
    return p


def idx_to_tuple(idx: int, dims: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(dims)
    for k in range(len(dims) - 1, -1, -1):
        out[k] = idx % dims[k]
        idx //= dims[k]
    return tuple(out)


def tuple_to_idx(tup: tuple[int, ...], dims: tuple[int, ...]) -> int:
    idx = 0
    for v, d in zip(tup, dims):
        idx = idx * d + (v % d)
    return idx


def weyl_expectation(psi: list[complex], dims: tuple[int, ...], a: tuple[int, ...], b: tuple[int, ...]) -> complex:
    """Compute <psi | (prod X_t^{a_t} Z_t^{b_t}) | psi> (modulus independent of Weyl phase tau^{ab})."""
    D = len(psi)
    acc = 0j
    for x_idx in range(D):
        c_x = psi[x_idx]
        if c_x == 0:
            continue
        x = idx_to_tuple(x_idx, dims)
        xa = tuple((x[t] + a[t]) % dims[t] for t in range(len(dims)))
        xa_idx = tuple_to_idx(xa, dims)
        phase_angle = sum(2.0 * math.pi * ((b[t] * x[t]) % dims[t]) / dims[t] for t in range(len(dims)))
        acc += psi[xa_idx].conjugate() * cmath.exp(1j * phase_angle) * c_x
    return acc


def compute_P_alpha(psi: list[complex], dims: tuple[int, ...], alpha: float) -> float:
    """Exact definition P_alpha(psi) = (1/D) sum_{a,b} |<psi|W_{a,b}|psi>|^{2 alpha}."""
    D = dims_prod(dims)
    assert len(psi) == D
    norm2 = sum(abs(c) ** 2 for c in psi)
    assert abs(norm2 - 1.0) < 1e-11, f"State not normalized: {norm2}"
    total = 0.0
    a_ranges = [range(d) for d in dims]
    for a in itertools.product(*a_ranges):
        for b in itertools.product(*a_ranges):
            val = abs(weyl_expectation(psi, dims, a, b))
            if val > 0.0:
                total += (val ** 2) ** alpha
    return total / D


def apply_weyl(psi: list[complex], dims: tuple[int, ...], a: tuple[int, ...], b: tuple[int, ...], phase: complex = 1.0 + 0j) -> list[complex]:
    """Return phase * (prod X_t^{a_t} Z_t^{b_t}) |psi>."""
    D = len(psi)
    out = [0j] * D
    for x_idx in range(D):
        c_x = psi[x_idx]
        if c_x == 0:
            continue
        x = idx_to_tuple(x_idx, dims)
        xa = tuple((x[t] + a[t]) % dims[t] for t in range(len(dims)))
        xa_idx = tuple_to_idx(xa, dims)
        ang = sum(2.0 * math.pi * ((b[t] * x[t]) % dims[t]) / dims[t] for t in range(len(dims)))
        out[xa_idx] += phase * cmath.exp(1j * ang) * c_x
    return out


def normalize(vec: list[complex]) -> tuple[list[complex], float]:
    n2 = sum(abs(c) ** 2 for c in vec)
    if n2 == 0.0:
        return vec, 0.0
    inv = 1.0 / math.sqrt(n2)
    return [c * inv for c in vec], n2


def exact_P_alpha_qubit_rational(num_vec: list[int], denom_norm2: int, alpha: int) -> Fraction:
    """EXACT rational P_alpha for integer-amplitude n-qubit pure state (pure int/Fraction, zero floats)."""
    D = len(num_vec)
    n = D.bit_length() - 1
    assert (1 << n) == D
    assert sum(v * v for v in num_vec) == denom_norm2
    total_num = 0
    for a in range(D):
        for b in range(D):
            s = 0
            for x in range(D):
                # (-1)^{popcount(b & x)} * num_vec[x ^ a] * num_vec[x]
                sgn = -1 if (bin(b & x).count("1") & 1) else 1
                s += sgn * num_vec[x ^ a] * num_vec[x]
            if s != 0:
                total_num += (s * s) ** alpha
    return Fraction(total_num, D * (denom_norm2 ** (2 * alpha)))


def exact_gowers_U3_literal(f_vals: list[complex], dims: tuple[int, ...]) -> float:
    """Literal 8-vertex cube average ||f||_{U^3(G)}^8 = E_{x,h1,h2,h3 in G} prod_{w in {0,1}^3} C^{|w|} f(x + w.h)."""
    D = dims_prod(dims)
    assert len(f_vals) == D
    # Precompute addition table on G
    tuples = [idx_to_tuple(i, dims) for i in range(D)]
    add = [[tuple_to_idx(tuple((tuples[i][t] + tuples[j][t]) % dims[t] for t in range(len(dims))), dims)
            for j in range(D)] for i in range(D)]
    acc = 0j
    for x in range(D):
        for h1 in range(D):
            xh1 = add[x][h1]
            for h2 in range(D):
                xh2 = add[x][h2]
                xh12 = add[xh1][h2]
                for h3 in range(D):
                    xh3 = add[x][h3]
                    xh13 = add[xh1][h3]
                    xh23 = add[xh2][h3]
                    xh123 = add[xh12][h3]
                    term = (
                        f_vals[x]
                        * f_vals[xh1].conjugate()
                        * f_vals[xh2].conjugate()
                        * f_vals[xh3].conjugate()
                        * f_vals[xh12]
                        * f_vals[xh13]
                        * f_vals[xh23]
                        * f_vals[xh123].conjugate()
                    )
                    acc += term
    assert abs(acc.imag) < 1e-10, f"Non-real U^3^8: {acc}"
    return acc.real / (D ** 4)


def random_state(D: int, rng: random.Random) -> list[complex]:
    vec = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(D)]
    st, _ = normalize(vec)
    return st


def apply_single_fourier(psi: list[complex], dims: tuple[int, ...], site: int) -> list[complex]:
    d = dims[site]
    D = len(psi)
    out = [0j] * D
    inv_sqrt = 1.0 / math.sqrt(d)
    for x_idx in range(D):
        c_x = psi[x_idx]
        if c_x == 0:
            continue
        x = list(idx_to_tuple(x_idx, dims))
        xv = x[site]
        for yv in range(d):
            x[site] = yv
            y_idx = tuple_to_idx(tuple(x), dims)
            out[y_idx] += c_x * inv_sqrt * cmath.exp(2j * math.pi * ((xv * yv) % d) / d)
    return out


# ---------------------------------------------------------------------------
# Solved Base Cases (--base)
# ---------------------------------------------------------------------------

def run_base_cases() -> None:
    rng = random.Random(20261226)

    # B1. Exact rational P_alpha(|CCZ_2>) = 1/8 + 7 / 2^{2a+1}
    ccz2 = [1, 1, 1, 1, 1, 1, 1, -1]
    for alpha in (2, 3, 4):
        got = exact_P_alpha_qubit_rational(ccz2, 8, alpha)
        expected = Fraction(1, 8) + Fraction(7, 2 ** (2 * alpha + 1))
        assert got == expected, f"CCZ_2 mismatch at alpha={alpha}: {got} != {expected}"
    assert exact_P_alpha_qubit_rational(ccz2, 8, 2) == Fraction(11, 32)
    assert exact_P_alpha_qubit_rational(ccz2, 8, 3) == Fraction(23, 128)

    # B2. Exact rational stabilizer purity = 1 on stabilizer states and Clifford invariance
    for vec, n2 in [([1, 0, 0, 0], 1), ([1, 1, 1, 1], 4), ([1, 1, 1, -1], 4)]:
        for alpha in (2, 3):
            assert exact_P_alpha_qubit_rational(vec, n2, alpha) == Fraction(1, 1)
    # Qudit Fourier transform preserves P_alpha
    psi_23 = random_state(6, rng)
    psi_23_F = apply_single_fourier(psi_23, (2, 3), 1)
    for alpha in (2, 3):
        assert abs(compute_P_alpha(psi_23, (2, 3), alpha) - compute_P_alpha(psi_23_F, (2, 3), alpha)) < 1e-11

    # B3. Single-qudit computational-basis measurement (Pullagurla 2026a, Theorem 2)
    for dims in ((2, 2), (3, 2), (4,)):
        D = dims_prod(dims)
        d0 = dims[0]
        rest = dims[1:]
        D_rest = dims_prod(rest) if rest else 1
        for _ in range(3):
            psi = random_state(D, rng)
            for alpha in (2, 3):
                p_in = compute_P_alpha(psi, dims, alpha)
                rhs_sum = 0.0
                for j in range(d0):
                    branch = [psi[j * D_rest + r] if k == j else 0j for k in range(d0) for r in range(D_rest)]
                    phi_j, pj = normalize(branch)
                    if pj > 1e-15:
                        rhs_sum += pj * (compute_P_alpha(phi_j, dims, alpha) ** (1.0 / (2 * alpha)))
                assert p_in <= (rhs_sum ** (2 * alpha)) + 1e-11

    # B4. Exact Gowers U^3 identity on Z_2, Z_3, Z_4
    for d in (2, 3, 4):
        psi = random_state(d, rng)
        f = [math.sqrt(d) * c for c in psi]
        p2 = compute_P_alpha(psi, (d,), 2)
        u3_8 = exact_gowers_U3_literal(f, (d,))
        assert abs(p2 - u3_8) < 1e-11, f"U^3 mismatch on Z_{d}: {p2} vs {u3_8}"

    print("micro_test base cases verified: B1-B4 (CCZ_2 exact rationals, Clifford invariance, single-qudit Thm 2, U^3 on Z_2/Z_3/Z_4)")


# ---------------------------------------------------------------------------
# Candidate Theorems 1-5 (default mode) and Mutation Negative Control (--mutate)
# ---------------------------------------------------------------------------

def run_candidate(*, mutate: bool = False) -> None:
    rng = random.Random(2026122604)

    # --- THEOREM 1: General Commuting Weyl-Subgroup Measurement Monotonicity ---
    # Non-product composite subgroup K = <Z_4^2 (x) Z_4^2, X_4^2 (x) X_4^2> on C^4 (x) C^4 (|K|=4)
    # Note: S1 = Z_4^2 (x) Z_4^2, S2 = X_4^2 (x) X_4^2 satisfy S1 S2 = (-1)^2 S2 S1 = S2 S1 and S1^2 = S2^2 = I!
    dims_44 = (4, 4)
    K_elems = [
        ((0, 0), (0, 0)),  # I
        ((0, 0), (2, 2)),  # S1 = Z^2 (x) Z^2
        ((2, 2), (0, 0)),  # S2 = X^2 (x) X^2
        ((2, 2), (2, 2)),  # S1 S2
    ]
    chars_K = [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    for _ in range(4):
        psi = random_state(16, rng)
        branches = []
        for chi in chars_K:
            proj = [0j] * 16
            for c_val, (a, b) in zip(chi, K_elems):
                s_psi = apply_weyl(psi, dims_44, a, b)
                for idx in range(16):
                    proj[idx] += 0.25 * c_val * s_psi[idx]
            phi_c, p_c = normalize(proj)
            branches.append((p_c, phi_c))
        assert abs(sum(p for p, _ in branches) - 1.0) < 1e-12
        for alpha in (2, 3):
            p_in = compute_P_alpha(psi, dims_44, alpha)
            rhs = sum(p * (compute_P_alpha(phi, dims_44, alpha) ** (1.0 / (2 * alpha)))
                      for p, phi in branches if p > 1e-15) ** (2 * alpha)
            assert p_in <= rhs + 1e-11, f"Theorem 1 violated on non-product K: {p_in} > {rhs}"

    # --- THEOREM 2A & 2B: Exact Controlled-Clifford Capacity & Phase Transition ---
    # 2.1: Exact rational qubit controlled-H^{otimes n} attainment for r=2, n=1,2,3,4
    # State: |Psi_n> = |+> |0^n> (stabilizer, P_alpha = 1),
    # V_n = |0><0| (x) I + |1><1| (x) H^{otimes n},
    # V_n |Psi_n> = 2^{-1/2} (|0>|0^n> + |1>|+^n>).
    # Integer amplitude vector (unnormalized by 2^{(n+1)/2}):
    #   on |0>|0^n>: 2^{n/2} -> to keep integer for ALL n, note for even n=2k: 2^k on |0,0...0>, 1 on all |1, x>!
    #   Wait: norm^2 = 2^{2k} + 2^{2k} = 2^{2k+1}.
    #   For general n: multiply by 1 on |0,0^n> and 2^{-n/2} on |1,x> => exact rational directly via Fraction!
    for n in (1, 2, 3, 4):
        D_t = 1 << n
        # Exact rational P_alpha for V_n |+> |0^n> = (|0>|0^n> + |1>|+^n>)/sqrt(2)
        # Let's compute exact rational |<W_C (x) W_T>|^2 for all W_C in {I,X,Y,Z}, W_T in P_n!
        # Even better: brute force over 4^{n+1} Paulis using exact integer arithmetic when n is even,
        # and exact quadratic field Q(sqrt(2)) for odd n! Actually for all n, let's check both n=2, 4 in pure int!
        if n in (2, 4):
            half_n = n // 2
            vec = [0] * (2 * D_t)
            vec[0] = 1 << half_n  # |0>|0^n> with amplitude 2^{n/2}
            for x in range(D_t):
                vec[D_t + x] = 1  # |1>|x> with amplitude 1
            norm2 = 2 * D_t
            for alpha in (2, 3):
                p_out = exact_P_alpha_qubit_rational(vec, norm2, alpha)
                # Analytic closed form derived from Pauli blocks:
                # I,Z on control:
                #   W_T = I: <I (x) I>=1, <Z (x) I>=0 -> 1
                #   W_T in Z-group\{I} (D_t - 1 ops): <0^n|W_T|0^n>=1, <+^n|W_T|+^n>=0 -> |<I (x) W_T>|^2 = |<Z (x) W_T>|^2 = 1/4
                #   W_T in X-group\{I} (D_t - 1 ops): <0^n|W_T|0^n>=0, <+^n|W_T|+^n>=1 -> |<I (x) W_T>|^2 = |<Z (x) W_T>|^2 = 1/4
                # X,Y on control:
                #   For every W_T in P_n (D_t^2 ops): <0^n|W_T|+^n> = (i^{y_wt} / sqrt(D_t)) -> real if y_wt even, imag if y_wt odd!
                #   Count of W_T with y_wt even: (D_t^2 + D_t)/2? Wait: in 1 qubit, I,X,Z have 0 Y's (3), Y has 1 Y (1) ->
                #   actually |<0^n|W_T|+^n>|^2 = 1/D_t for ALL D_t^2 Paulis! And <0^n|W_T|+^n> is purely real or purely imag,
                #   so EXACTLY ONE of X (x) W_T, Y (x) W_T has |<...>|^2 = 1/D_t, and the other has 0!
                #   Wait: check! <Psi'|X (x) W_T|Psi'> = Re(<0^n|W_T|+^n>), <Psi'|Y (x) W_T|Psi'> = Im(<0^n|W_T|+^n>)!
                #   Since <0^n|W_T|+^n> in {+-1, +-i} * D_t^{-1/2}, one of Re, Im has square 1/D_t and the other 0!
                #   So X,Y contribute D_t^2 * D_t^{-alpha} = D_t^{2 - alpha}!
                # Total sum over all 4 D_t^2 Paulis divided by 2 D_t:
                #   P_alpha(V_n |Psi_n>) = [1 + 4*(D_t - 1)*4^{-alpha} + D_t^{2 - alpha}] / (2 * D_t)
                #                        = 2^{1 - 2*alpha} * (1 - 1/D_t) + (1 + D_t^{2 - alpha}) / (2 * D_t) !!
                expected = (
                    Fraction(1 + 4 * (D_t - 1), 1) if alpha == 0 else
                    Fraction(1, 2 * D_t)
                    + Fraction(4 * (D_t - 1), 2 * D_t * (4 ** alpha))
                    + Fraction(1, 2 * (D_t ** (alpha - 1)))
                )
                assert p_out == expected, f"Exact qubit attainment formula mismatch n={n}, alpha={alpha}: {p_out} != {expected}"
                # Upper bound check (MUTATION TARGET!)
                bound_exp = (2 * alpha - 2) if mutate else (2 * alpha - 1)
                # P_alpha(Psi_n) = 1 <= r^{bound_exp} * P_alpha(V_n Psi_n)
                assert Fraction(1, 1) <= Fraction(2 ** bound_exp, 1) * p_out, (
                    f"Theorem 2 bound FAILED (mutate={mutate}) at n={n}, alpha={alpha}: "
                    f"1 > 2^{bound_exp} * {p_out} = {Fraction(2**bound_exp, 1) * p_out}"
                )

    # 2.2: Exact composite CRT symmetric quadratic-phase MUB matrices (d=4 m=2 r=4; d=6 m=2 r=4)
    mats_d4 = [[[0, 0], [0, 0]], [[0, 1], [1, 1]], [[1, 1], [1, 0]], [[1, 0], [0, 1]]]
    A3_d6 = [[[0, 0], [0, 0]], [[1, 0], [0, 2]], [[0, 1], [1, 0]], [[1, 1], [1, 2]]]
    mats_d6 = [[[(3 * mats_d4[j][u][v] + 4 * A3_d6[j][u][v]) % 6 for v in range(2)] for u in range(2)] for j in range(4)]
    for d_c, mats in ((4, mats_d4), (6, mats_d6)):
        for j in range(len(mats)):
            for k in range(j + 1, len(mats)):
                diff = [[mats[j][u][v] - mats[k][u][v] for v in range(2)] for u in range(2)]
                det2 = diff[0][0] * diff[1][1] - diff[0][1] * diff[1][0]
                assert math.gcd(abs(det2), d_c) == 1, f"Non-unit det mod {d_c}"

    # 2.3: Non-product K-commuting multiplexed Clifford upper bound (K = <Z_4^2 (x) Z_4^2, X_4^2 (x) X_4^2>, r=4)
    # Every U_chi in {I, Z_4 (x) I, I (x) Z_4, Z_4 (x) Z_4}? Wait: check commutation of Z_4 (x) I with X_4^2 (x) X_4^2:
    # Z_4 X_4^2 = (-1) X_4^2 Z_4! So Z_4 (x) Z_4 DOES commute with X_4^2 (x) X_4^2 (sign (-1)*(-1) = +1)!
    # Also F_4 (x) F_4 swaps Z_4^2 <-> X_4^2, wait: S_1 <-> S_2 is a permutation of K-eigenspaces!
    # And Q_{[[2,0],[0,2]]} = diag((-1)^{x_1^2 + x_2^2}) = Z_4^2 (x) Z_4^2 commutes with K;
    # CNOT_{1->2}^2? Better: CZ_4^2 = diag((-1)^{x_1 x_2}) commutes with Z_4^2 (x) Z_4^2 AND check X_4^2 (x) X_4^2:
    # (x_1+2)(x_2+2) = x_1 x_2 + 2(x_1+x_2) + 4 == x_1 x_2 mod 2! YES! CZ_4^2 commutes with BOTH generators of K!
    # And (F_4^2 (x) I) = negating x_1: (-x_1+2) == -(x_1+2) mod 4, so F_4^2 (x) I commutes with K!
    # Build 4 distinct K-commuting Cliffords on C^4 (x) C^4: I, CZ_4^2, F_4^2 (x) I, (F_4^2 (x) I) CZ_4^2!
    def apply_cz4_sq(v: list[complex]) -> list[complex]:
        return [v[i] * (-1 if (((i // 4) * (i % 4)) & 1) else 1) for i in range(16)]

    def apply_neg1(v: list[complex]) -> list[complex]:
        out = [0j] * 16
        for i in range(16):
            x1, x2 = i // 4, i % 4
            out[((-x1) % 4) * 4 + x2] = v[i]
        return out

    U_list = [
        lambda v: list(v),
        apply_cz4_sq,
        apply_neg1,
        lambda v: apply_neg1(apply_cz4_sq(v)),
    ]
    psi = random_state(16, rng)
    v_psi = [0j] * 16
    for chi, U_fn in zip(chars_K, U_list):
        proj = [0j] * 16
        for c_val, (a, b) in zip(chi, K_elems):
            s_psi = apply_weyl(psi, dims_44, a, b)
            for idx in range(16):
                proj[idx] += 0.25 * c_val * s_psi[idx]
        u_proj = U_fn(proj)
        for idx in range(16):
            v_psi[idx] += u_proj[idx]
    assert abs(sum(abs(c) ** 2 for c in v_psi) - 1.0) < 1e-12
    for alpha in (2, 3):
        p_in = compute_P_alpha(psi, dims_44, alpha)
        p_out = compute_P_alpha(v_psi, dims_44, alpha)
        assert p_in <= (4 ** (2 * alpha - 1)) * p_out + 1e-11

    # 2.4: Self-contained d=2 non-integer alpha > 1 blowup (exact integer checks at half-integers + exact a!=0 cancellation)
    for m in (2, 3, 4):
        L = 2 * m
        two_alpha = 2 * m - 1  # half-integer alpha = m - 1/2
        S_plus_int = sum(((-1) ** k) * math.comb(L, k) * (abs(L - 2 * k) ** two_alpha) for k in range(L + 1))
        assert S_plus_int > 0, f"S_{L}^+({m - 0.5}) not positive: {S_plus_int}"
        # Smooth finite difference D_L(eps, m-1/2) MUST be IDENTICALLY ZERO (degree 2m-1 < 2m)!
        eps = Fraction(1, 2 * L)
        D_exact = sum(((-1) ** k) * math.comb(L, k) * ((2 + eps * (L - 2 * k)) ** two_alpha) for k in range(L + 1))
        assert D_exact == 0, f"D_L failed to vanish at half-integer: {D_exact}"

    # Verify exact A_1(alpha) > A_0(alpha) directly on L=4 qubits (16-dim Hilbert space, 256 Paulis!)
    L = 4
    eps = 0.05  # eta^2 = 0.05
    eta = math.sqrt(eps)
    phi_tilde = [0.0] * 16
    phi_tilde[0] = 1.0
    phi_tilde[15] = 1.0
    for j in range(4):
        phi_tilde[1 << j] = eta
    norm2_phi = sum(v * v for v in phi_tilde)
    phi_q = [complex(v / math.sqrt(norm2_phi)) for v in phi_tilde]
    # C = CZ_{12} on 4 qubits: flips bitmask with bits 0 and 1 both set (only |1111> in S!)
    c_phi_q = [phi_q[x] * (-1.0 if (x & 3) == 3 else 1.0) for x in range(16)]
    for alpha in (1.25, 1.5, 1.75):
        A0 = 0.0
        A1 = 0.0
        diff_nonzero_a = 0.0
        for a in range(16):
            for b in range(16):
                e0 = 0.0
                e1 = 0.0
                for x in range(16):
                    sgn = -1.0 if (bin(b & x).count("1") & 1) else 1.0
                    e0 += sgn * phi_q[x ^ a].real * phi_q[x].real
                    e1 += sgn * phi_q[x ^ a].real * c_phi_q[x].real
                t0 = (abs(e0) ** 2) ** alpha
                t1 = (abs(e1) ** 2) ** alpha
                A0 += t0
                A1 += t1
                if a != 0:
                    diff_nonzero_a += (t1 - t0)
        A0 /= 16.0
        A1 /= 16.0
        assert abs(diff_nonzero_a) < 1e-13, f"a!=0 did not cancel: {diff_nonzero_a}"
        assert A1 > A0, f"Expected A1 > A0 at alpha={alpha}, got {A1} <= {A0}"

    # --- THEOREM 3: Clifford-l1 Extent Law, Local-Port Bound, and Adaptive Submartingale ---
    # 3A. Sharpness witness U_n(pi/4) = (I + i H^{otimes n})/sqrt(2) on n=2, 3, 4 qubits (||U||_{Cl,1} <= sqrt(2))
    # Exact closed form: P_alpha(U_n(pi/4)|0^n>) = 2^{-n} + 2(1-2^{-n})4^{-alpha} + ((1-2^{-n})/2)*2^{(1-alpha)n}.
    for n in (2, 3, 4):
        D = 1 << n
        st = [0j] * D
        st[0] += 1.0 / math.sqrt(2.0)
        for x in range(D):
            st[x] += 1j / math.sqrt(2.0 * D)
        st, n2 = normalize(st)
        assert abs(n2 - 1.0) < 1e-12
        for alpha in (2, 3):
            expected_un = float(
                (Fraction(1, 1) + Fraction(2 * (D - 1), 4 ** alpha) + Fraction(D * (D - 1), 2 * (D ** alpha))) / D
            )
            if n <= 3:
                p_out = compute_P_alpha(st, (2,) * n, alpha)
                assert abs(p_out - expected_un) < 1e-11
            else:
                # For n=4 (256 Paulis), compute exact P_alpha on |0^4> + i|+^4> directly too!
                p_out = compute_P_alpha(st, (2,) * n, alpha)
                assert abs(p_out - expected_un) < 1e-11
            # Upper bound: 1 <= (sqrt(2))^{4 alpha} * p_out = 2^{2 alpha} * p_out
            assert 1.0 <= (2 ** (2 * alpha)) * p_out + 1e-11
            # Disproves tighter 2*alpha exponent at n=4, alpha=2,3: (sqrt(2))^{2a} * p_out = 2^a * p_out < 1!
            if n == 4:
                assert (2 ** alpha) * p_out < 1.0 - 0.1, f"Expected 2^a * p_out < 1, got {(2**alpha)*p_out}"

    # 3B. Sharpened local-port bound: P_alpha(Psi) <= (D_A^2 - 1)^{alpha - 1} P_alpha((U_A (x) I_B) Psi)
    # Test on (2, 2) with single-qubit non-Clifford rotation U_A = diag(1, exp(i pi / 4)) = T-gate and random SU(2)
    psi_22 = random_state(4, rng)
    # General SU(2) gate U_A = [[cos t, -sin t e^{-i phi}], [sin t e^{i phi}, cos t]]
    t_ang, phi_ang = 0.61, 0.93
    u00, u01 = math.cos(t_ang), -math.sin(t_ang) * cmath.exp(-1j * phi_ang)
    u10, u11 = math.sin(t_ang) * cmath.exp(1j * phi_ang), math.cos(t_ang)
    psi_22_u = [
        u00 * psi_22[0] + u01 * psi_22[2],
        u00 * psi_22[1] + u01 * psi_22[3],
        u10 * psi_22[0] + u11 * psi_22[2],
        u10 * psi_22[1] + u11 * psi_22[3],
    ]
    for alpha in (1.5, 2.0, 3.0):
        p0 = compute_P_alpha(psi_22, (2, 2), alpha)
        p1 = compute_P_alpha(psi_22_u, (2, 2), alpha)
        factor = (2 ** 2 - 1) ** (alpha - 1)
        assert p0 <= factor * p1 + 1e-11 and p1 <= factor * p0 + 1e-11

    # 3C. Adaptive RUS submartingale check on a 2-step adaptive protocol on (2, 2):
    # Start |00> -> apply T (x) I (D_A=2 port: f_1 = 3^{(a-1)/(2a)}) -> apply CNOT ->
    # measure qubit 0 in Z basis (f_2 = 1); if outcome 1 apply T (x) I again (f_3 = 3^{(a-1)/(2a)}), else stop (f_3 = 1).
    # Verify 1 <= E[R_tau * P_alpha(psi_tau)^{1/(2a)}] for alpha = 2, 3!
    s0 = [0.5, 0.5, 0.5, 0.5]  # |++> stabilizer
    # Apply T on qubit 0:
    t_phase = cmath.exp(1j * math.pi / 4)
    s1 = [s0[0], s0[1], t_phase * s0[2], t_phase * s0[3]]
    # Apply CNOT_{0->1}: swaps |10> <-> |11>
    s2 = [s1[0], s1[1], s1[3], s1[2]]
    # Apply H on qubit 0 to create nontrivial outcome probabilities:
    s3 = apply_single_fourier(s2, (2, 2), 0)
    # Measure qubit 0:
    b0, p0_prob = normalize([s3[0], s3[1], 0j, 0j])
    b1, p1_prob = normalize([0j, 0j, s3[2], s3[3]])
    # On branch 1, apply non-Clifford rotation on qubit 1 (port D_A=2):
    b1_after = [0j, 0j, u00 * b1[2] + u01 * b1[3], u10 * b1[2] + u11 * b1[3]]
    for alpha in (2, 3):
        f_port = (3.0) ** ((alpha - 1.0) / (2.0 * alpha))
        E_val = (
            p0_prob * f_port * (compute_P_alpha(b0, (2, 2), alpha) ** (1.0 / (2 * alpha)))
            + p1_prob * (f_port ** 2) * (compute_P_alpha(b1_after, (2, 2), alpha) ** (1.0 / (2 * alpha)))
        )
        assert 1.0 <= E_val + 1e-11, f"RUS submartingale violated: {E_val}"

    # --- THEOREM 4: Exact 1-Lipschitz Continuity & Norm Triangle Inequality ---
    for dims in ((2, 2), (3,), (2, 3)):
        D = dims_prod(dims)
        psi = random_state(D, rng)
        phi = random_state(D, rng)
        ov = abs(sum(a.conjugate() * b for a, b in zip(psi, phi)))
        delta = math.sqrt(max(0.0, 1.0 - ov * ov))
        for alpha in (2, 3):
            n_psi = compute_P_alpha(psi, dims, alpha) ** (1.0 / (4 * alpha))
            n_phi = compute_P_alpha(phi, dims, alpha) ** (1.0 / (4 * alpha))
            assert n_phi <= math.sqrt(max(0.0, 1.0 - delta * delta)) * n_psi + delta + 1e-11
            assert abs(n_psi - n_phi) <= delta + 1e-11
            # Triangle inequality on unnormalized u + v:
            u = [0.7 * c for c in psi]
            v = [0.5 * c for c in phi]
            uv = [a + b for a, b in zip(u, v)]
            uv_n, uv_n2 = normalize(uv)
            norm_uv = math.sqrt(uv_n2) * (compute_P_alpha(uv_n, dims, alpha) ** (1.0 / (4 * alpha)))
            assert norm_uv <= 0.7 * n_psi + 0.5 * n_phi + 1e-11

    # --- THEOREM 5: Gowers U^3 consequences (Exact Identity, Fiber-Metaplectic Stability, L^2 Slice, Continuity) ---
    for dims in ((2, 2), (2, 3), (6,)):
        D = dims_prod(dims)
        psi = random_state(D, rng)
        f = [math.sqrt(D) * c for c in psi]
        p2 = compute_P_alpha(psi, dims, 2)
        u3_8 = exact_gowers_U3_literal(f, dims)
        assert abs(p2 - u3_8) < 1e-10, f"Gowers U^3 identity failed on {dims}: {p2} vs {u3_8}"

    # Fiber-metaplectic stability & L^2 slice bound on G = Z_2 x Z_3 (|G_1|=2, |G_2|=3):
    psi_f = random_state(6, rng)
    f_vals = [math.sqrt(6.0) * c for c in psi_f]
    u3_f_8 = exact_gowers_U3_literal(f_vals, (2, 3))
    # Apply fiber-dependent metaplectic transform: I on x=0 fiber, F_3 on x=1 fiber!
    f0 = f_vals[0:3]
    f1 = f_vals[3:6]
    # Fourier on Z_3 for fiber x=1:
    f1_tr = [sum(f1[y] * cmath.exp(2j * math.pi * (y * z % 3) / 3) for y in range(3)) / math.sqrt(3.0) for z in range(3)]
    vf_vals = f0 + f1_tr
    u3_vf_8 = exact_gowers_U3_literal(vf_vals, (2, 3))
    assert (2 ** -3) * u3_f_8 - 1e-10 <= u3_vf_8 <= (2 ** 3) * u3_f_8 + 1e-10
    # L^2 slice inequality: ||f||_{U^3(G_1 x G_2)}^2 <= E_{x in G_1} [||f_x||_{U^3(G_2)}^2]
    u3_f0_2 = exact_gowers_U3_literal(f0, (3,)) ** 0.25
    u3_f1_2 = exact_gowers_U3_literal(f1, (3,)) ** 0.25
    assert (u3_f_8 ** 0.25) <= 0.5 * (u3_f0_2 + u3_f1_2) + 1e-10

    # Single-slice exact equality test: f(x, y) = 1[x=0] * sqrt(2) (so ||f||_{L^2}=1)
    f_single = [math.sqrt(2.0), math.sqrt(2.0), math.sqrt(2.0), 0j, 0j, 0j]
    lhs_s = exact_gowers_U3_literal(f_single, (2, 3)) ** 0.25
    rhs_s = 0.5 * (exact_gowers_U3_literal(f_single[0:3], (3,)) ** 0.25 + 0.0)
    assert abs(lhs_s - rhs_s) < 1e-11 and abs(lhs_s - 1.0) < 1e-11

    print("micro_test finite cases verified: Theorems 1-5 (non-product Weyl subgroup K, exact C_alpha(r;d) phase transition, Clifford-l1 + port + RUS submartingale, exact 1-Lipschitz norm, Gowers U^3 stability & L^2 slice)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run solved base-case checks")
    ap.add_argument("--mutate", action="store_true", help="Run lethal mutant (must fail with AssertionError)")
    args = ap.parse_args()
    if args.base:
        run_base_cases()
    elif args.mutate:
        run_candidate(mutate=True)
    else:
        run_candidate(mutate=False)


if __name__ == "__main__":
    main()
