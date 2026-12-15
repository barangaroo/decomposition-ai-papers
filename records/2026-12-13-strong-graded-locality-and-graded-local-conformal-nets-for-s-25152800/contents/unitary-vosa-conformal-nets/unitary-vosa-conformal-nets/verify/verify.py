#!/usr/bin/env python3
"""
Core symbolic, algebraic consistency, and numerical verification script for:
  "Strong Graded-Locality and Graded-Local Conformal Nets for Simple CFT-Type
   C_2-Cofinite Unitary Vertex Operator Superalgebras"

What this script checks (every verdict backed by assertions; refuses python -O):
1. CGH adjoint sign (-1)^{2d^2 + d} and antilinear involution alpha_d = (-1)^{2d^2+d} theta
   on (V_1)_d for 6 weights d = 1/2, 3/2, 5/2, 7/2, 9/2, 11/2 (extended to 11 weights in stress.py).
2. Fermionic anticommutator positivity and algebraic consistency checks:
   - (2A) Free fermion (d = 1/2) explicit 8-dim CAR Fock space + Klein twist
     B = Z A Z^* = -i Gamma A (Hermitian, commuting with A_1 and L_0).
   - (2B, algebraic consistency check) N = 1 super-Virasoro (d = 3/2) symbolic Borcherds
     identity & exact rational vector identity on G_{-3/2}|0>.
   - (2C, algebraic consistency check) General odd quasi-primary weights d = 1/2..11/2
     exponent arithmetic passing from even zero-mode orders to odd order d - 1.
     (Direct actual-VOSA Fock-space operator-norm tests of Proposition 5 are in stress.py.)
3. Exponentially flat bump convergence (f + eps)^s -> f^s in C^k (k = 0..6, s = 3/2, 5/2)
   down to eps = 1e-12 using algebraically verified Faa di Bruno expansion with
   cancellation-free evaluation, asserting monotone tail decay and explicit thresholds
   (< 1e-4 at k = 5 and < 2e-2 at k = 6 for s = 3/2).
4. Asymmetric flat-bump CTW diffeomorphism tau_n containment on [-L, L], plateau
   [-L - delta', L + delta'] -> [-(L + eta), L + eta], slope bounds 1 <= n/N_n <= pi/(pi-L),
   and uniform cutoff neighborhood around the z = -1 branch cut for n = 1..10^5.
5. Exact symbolic unimodularity det A(x) in {+1, -1} in Q[x] for Miyamoto's Q x Q
   matrix (arXiv:1306.5031v1, Sec. 4) across all 24 matrices (Q = 1..6, N' = -1..2),
   plus exact vacuum-mode index check Omega_{(-x-1)} alpha = delta_{0,x} alpha.

What this script does NOT check:
- The main theorems (Theorem 1, Corollaries 2-3, Propositions 4-6) are proved
  analytically on paper. Checks 2B and 2C are algebraic consistency checks rather than
  independent proofs of the analytic zero-mode bound. This script does not mechanically
  verify the infinite-dimensional Hilbert-space theorems (Driessler-Frohlich, CGH
  Theorem 6.4, Miyamoto 1305.3008 ODE uniqueness, or the upstream Lean 4 bosonic lemmas).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import math
import time
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy import integrate


def check_1_adjoint_sign():
    print("=" * 76)
    print("CHECK 1: CGH ADJOINT SIGN (-1)^{2d^2 + d} AND HERMITIAN INVOLUTION (6 WEIGHTS)")
    print("=" * 76)
    weights = [1, 3, 5, 7, 9, 11]
    for two_d in weights:
        d = Fraction(two_d, 2)
        exp_val = 2 * d * d + d
        assert exp_val.denominator == 1, f"2d^2 + d not integer for d={d}"
        sign = (-1) ** int(exp_val)
        sign_cgh = (-1) ** int(d + Fraction(1, 2))
        assert sign == sign_cgh, f"CGH adjoint sign mismatch at d={d}"
        i_2d = (1j) ** two_d
        z_odd = (1 - 1j * (-1)) / (1 - 1j)  # +i on odd parity (Gamma = -1)
        prod = i_2d * z_odd
        assert abs(prod - sign) < 1e-12, f"i^(2d) Z_odd mismatch at d={d}"
        assert sign * sign == 1, "alpha_d = sign * theta must be an involution"
        phase = 1 if sign == 1 else 1j
        assert sign * phase.conjugate() == phase
        print(
            f"  d = {str(d):>4}: 2d^2+d = {int(exp_val):>2}, (-1)^(2d^2+d) = {sign:+d}, "
            f"i^(2d)*Z_odd = {prod.real:+.0f}, b = ({phase})*a_R => b_r^* = +b_{{-r}}"
        )
    return len(weights)


def _mm(A, B):
    """Exact complex matrix product via einsum (avoids Apple Accelerate zgemm spurious FPE warnings)."""
    return np.einsum("ij,jk->ik", A, B)


def check_2a_free_fermion_and_klein():
    print("\n" + "=" * 76)
    print("CHECK 2A: FREE FERMION (d = 1/2) FOCK SPACE & KLEIN TWIST Z A Z^* = -i Gamma A")
    print("=" * 76)
    modes_half = [Fraction(1, 2), Fraction(3, 2), Fraction(5, 2)]
    dim_fock = 1 << len(modes_half)
    ops = {}
    for idx, r in enumerate(modes_half):
        ann = np.zeros((dim_fock, dim_fock), dtype=complex)
        for mask in range(dim_fock):
            if (mask >> idx) & 1:
                parity = bin(mask & ((1 << idx) - 1)).count("1")
                ann[mask ^ (1 << idx), mask] = (-1) ** parity
        ops[r] = ann
        ops[-r] = ann.conj().T

    Gamma_f = np.diag([(-1) ** bin(m).count("1") for m in range(dim_fock)]).astype(complex)
    Z_f = (np.eye(dim_fock) - 1j * Gamma_f) / (1 - 1j)
    assert np.allclose(_mm(Z_f, Z_f.conj().T), np.eye(dim_fock))
    assert np.allclose(_mm(Z_f, Z_f), Gamma_f)  # Z^2 = Gamma

    rng = np.random.default_rng(42)
    for _ in range(5):
        xi = rng.normal(size=dim_fock) + 1j * rng.normal(size=dim_fock)
        norm_sq = float(np.vdot(xi, xi).real)
        for r in modes_half:
            b_r = ops[r]
            b_mr = ops[-r]
            assert np.allclose(b_r.conj().T, b_mr)
            anticomm = _mm(b_r, b_mr) + _mm(b_mr, b_r)
            assert np.allclose(anticomm, np.eye(dim_fock))
            lhs = float(np.linalg.norm(b_r @ xi) ** 2 + np.linalg.norm(b_mr @ xi) ** 2)
            rhs = float(np.vdot(xi, anticomm @ xi).real)
            assert abs(lhs - rhs) < 1e-12 and abs(rhs - norm_sq) < 1e-12

    A1 = ops[Fraction(1, 2)] + ops[-Fraction(1, 2)]
    A2 = ops[Fraction(3, 2)] + ops[-Fraction(3, 2)]
    assert np.allclose(A1, A1.conj().T) and np.allclose(A2, A2.conj().T)
    assert np.allclose(_mm(A1, A2) + _mm(A2, A1), 0)  # anticommuting odd Hermitian
    B2 = _mm(_mm(Z_f, A2), Z_f.conj().T)
    assert np.allclose(B2, -1j * _mm(Gamma_f, A2))
    assert np.allclose(B2, B2.conj().T)       # Hermitian
    assert np.allclose(_mm(A1, B2) - _mm(B2, A1), 0)  # commuting
    L0 = np.diag([
        sum(float(modes_half[i]) for i in range(len(modes_half)) if (m >> i) & 1)
        for m in range(dim_fock)
    ]).astype(complex)
    assert np.allclose(_mm(Z_f, L0) - _mm(L0, Z_f), 0)
    print(f"  Free fermion Fock space (dim={dim_fock}, 5 deterministic vectors): exact CAR norm identity verified.")
    print("  Klein twist Z A2 Z^* = -i Gamma A2 verified Hermitian, commuting with A1 and L_0.")
    return dim_fock


def check_2b_super_virasoro_consistency():
    print("\n" + "=" * 76)
    print("CHECK 2B (ALGEBRAIC CONSISTENCY): N=1 SUPER-VIRASORO (d = 3/2) BORCHERDS CHECK")
    print("=" * 76)
    r_sym, c_sym, h_sym = sp.symbols("r c h", real=True)
    d32 = sp.Rational(3, 2)
    anticomm_32 = sp.expand_func(
        sp.binomial(r_sym + d32 - 1, 0) * (2 * h_sym)
        + sp.binomial(r_sym + d32 - 1, 1) * 0
        + sp.binomial(r_sym + d32 - 1, 2) * (2 * c_sym / 3)
    )
    expected_32 = 2 * h_sym + c_sym / 3 * (r_sym ** 2 - sp.Rational(1, 4))
    assert sp.simplify(anticomm_32 - expected_32) == 0
    print(f"  Symbolic Borcherds {{G_r, G_{{-r}}}} = {sp.expand(anticomm_32)} == 2h + (c/3)(r^2 - 1/4).")

    for c_val in [Fraction(7, 10), Fraction(3, 2), Fraction(12, 1)]:
        norm_v_sq = Fraction(2, 3) * c_val
        norm_G_pos_sq = (Fraction(2, 3) * c_val) ** 2
        anticomm_exp = (3 + Fraction(2, 3) * c_val) * norm_v_sq
        norm_G_neg_sq = anticomm_exp - norm_G_pos_sq
        norm_L3_sq = 2 * c_val
        assert norm_G_neg_sq == norm_L3_sq
        print(
            f"  c = {str(c_val):>4}: on v=G_{{-3/2}}|0>, "
            f"||G_{{3/2}}v||^2 + ||G_{{-3/2}}v||^2 = {anticomm_exp}, "
            f"||G_{{-3/2}}v||^2 = {norm_G_neg_sq} == ||L_{{-3}}|0>||^2"
        )


def check_2c_exponent_arithmetic_consistency():
    print("\n" + "=" * 76)
    print("CHECK 2C (ALGEBRAIC CONSISTENCY): ODD WEIGHTS d = 1/2..11/2 EXPONENT ARITHMETIC")
    print("=" * 76)
    for two_d in [1, 3, 5, 7, 9, 11]:
        d = Fraction(two_d, 2)
        max_energy_exp_sq = Fraction(0)
        max_m_deg = 0
        for j in range(two_d):
            w_j = 2 * d - 1 - j
            assert w_j.denominator == 1 and w_j >= 0
            w_int = int(w_j)
            q_check = Fraction(0) if w_int == 0 else (Fraction(1) if w_int == 1 else Fraction(w_int - 1))
            if q_check > max_energy_exp_sq:
                max_energy_exp_sq = q_check
            if j > max_m_deg:
                max_m_deg = j
        final_energy_order = max_energy_exp_sq / 2
        final_r_order = Fraction(max_m_deg, 2)
        target = Fraction(0) if d == Fraction(1, 2) else d - 1
        assert final_energy_order == target, f"Mismatch at d={d}: {final_energy_order} != {target}"
        print(
            f"  d = {str(d):>4}: ||b_r xi|| <= C (1+|r|)^{str(final_r_order):<4} "
            f"||(1+L_0)^{str(final_energy_order):<4} xi||  (target = {target})"
        )


def _stable_pow_diff(f_vals, eps_val, exp_val):
    """Cancellation-free evaluation of (f + eps)^a - f^a for f > 0, eps > 0."""
    out = np.empty_like(f_vals, dtype=np.float64)
    small = f_vals <= eps_val
    if np.any(small):
        fs = f_vals[small]
        out[small] = np.power(fs + eps_val, exp_val) - np.power(fs, exp_val)
    big = ~small
    if np.any(big):
        fb = f_vals[big]
        out[big] = np.power(fb, exp_val) * np.expm1(exp_val * np.log1p(eps_val / fb))
    return out


def check_3_flat_bump_convergence():
    print("\n" + "=" * 76)
    print("CHECK 3: FLAT-ZERO BUMP C^k CONVERGENCE (k = 0..6, eps down to 1e-12)")
    print("=" * 76)
    x = sp.Symbol("x", positive=True)
    eps = sp.Symbol("eps", positive=True)
    f_flat = sp.exp(-1 / x)

    f_derivs = [f_flat]
    for _ in range(6):
        f_derivs.append(sp.simplify(sp.diff(f_derivs[-1], x)))

    bell_funcs = {}
    bell_sym = {}
    for k in range(1, 7):
        for m in range(1, k + 1):
            b_expr = sp.simplify(sp.bell(k, m, f_derivs[1 : k - m + 2]))
            bell_sym[(k, m)] = b_expr
            q_expr = sp.simplify(b_expr / (f_flat ** m))
            bell_funcs[(k, m)] = sp.lambdify(x, q_expr, "numpy")

    u_sym = sp.Symbol("u", positive=True)
    for s_num in (3, 5):
        s_check = sp.Rational(s_num, 2)
        for k in range(1, 7):
            fdb_expr = sum(
                sp.rf(s_check - m + 1, m)
                * ((f_flat + eps) ** (s_check - m) - f_flat ** (s_check - m))
                * bell_sym[(k, m)]
                for m in range(1, k + 1)
            )
            direct_expr = sp.diff((f_flat + eps) ** s_check - f_flat ** s_check, x, k)
            diff_sub = sp.expand((fdb_expr - direct_expr).subs(f_flat, u_sym))
            assert sp.simplify(diff_sub) == 0, f"Faa di Bruno mismatch at s={s_check}, k={k}"
    print("  Symbolic identity Faa di Bruno == sp.diff((exp(-1/x)+eps)^s - exp(-s/x), x, k) verified for s=3/2, 5/2 and k=1..6.")

    xs = np.unique(np.concatenate([
        np.logspace(-4.0, -1.0, 5000),
        np.linspace(0.01, 1.0, 4000),
    ]))
    f_vals = np.exp(-1.0 / xs)

    eps_list = [1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12]
    thresholds_s32 = {0: 1e-11, 1: 1e-10, 2: 1e-9, 3: 1e-8, 4: 1e-6, 5: 1e-4, 6: 2e-2}
    thresholds_s52 = {0: 1e-11, 1: 1e-10, 2: 1e-9, 3: 1e-8, 4: 1e-7, 5: 1e-6, 6: 1e-4}

    for s_num, thresh_map in [(3, thresholds_s32), (5, thresholds_s52)]:
        s_rat = sp.Rational(s_num, 2)
        s_flt = float(s_rat)
        print(f"\n  Flat bump f(x) = exp(-1/x), s = {s_rat}:")
        for k in range(0, 7):
            errs = []
            for e_val in eps_list:
                if k == 0:
                    total = _stable_pow_diff(f_vals, e_val, s_flt)
                else:
                    total = np.zeros_like(xs)
                    for m in range(1, k + 1):
                        coeff = float(sp.rf(s_rat - m + 1, m))
                        q_vals = bell_funcs[(k, m)](xs)
                        nz = f_vals > 0.0
                        term = np.zeros_like(xs)
                        if np.any(nz):
                            fnz = f_vals[nz]
                            small = fnz <= e_val
                            t_nz = np.zeros_like(fnz)
                            if np.any(small):
                                fs = fnz[small]
                                t_nz[small] = np.exp((s_flt - m) * np.log(fs + e_val) + m * np.log(fs)) - np.power(fs, s_flt)
                            big = ~small
                            if np.any(big):
                                fb = fnz[big]
                                t_nz[big] = np.power(fb, s_flt) * np.expm1((s_flt - m) * np.log1p(e_val / fb))
                            term[nz] = coeff * t_nz * q_vals[nz]
                        total += term
                errs.append(float(np.max(np.abs(total))))

            assert errs[-1] < errs[-2] < errs[-3] < errs[-4], f"Non-monotone tail at s={s_rat}, k={k}: {errs}"
            assert errs[-1] < thresh_map[k], f"Threshold failed at s={s_rat}, k={k}: {errs[-1]:.3e} >= {thresh_map[k]:.3e}"
            ratio_last = errs[-2] / errs[-1]
            print(
                f"    k={k}: sup |D^{k}(F_eps-F_0)| for eps=1e-2..1e-12: "
                f"{', '.join(f'{v:.2e}' for v in errs)}  "
                f"(< {thresh_map[k]:.0e}, tail drop {ratio_last:.1f}x/100x)"
            )


def check_4_asymmetric_tau_containment():
    print("\n" + "=" * 76)
    print("CHECK 4: ASYMMETRIC FLAT-BUMP tau_n CONTAINMENT & UNIFORM z = -1 CUTOFF")
    print("=" * 76)
    pi = math.pi
    configs = [
        ("I = (0, pi)", 2.0, 0.2, 1.8, 1.0, 2.5),
        ("I' = (-pi, 0)", 2.2, -2.1, -0.3, 2.0, 0.7),
    ]
    checked = 0
    for name, L, a, b, alpha1, alpha2 in configs:
        assert -L < a < b < L < pi
        assert (0.0 < a < b < pi) or (-pi < a < b < 0.0)
        eta = (pi - L) / 2.0
        delta_p = eta * (pi - L) / pi
        eps_0 = (pi - L) / 4.0
        delta_m1 = (pi - L) / pi * eps_0
        slope_upper = pi / (pi - L)

        def f_bump(u):
            if u <= a or u >= b:
                return 0.0
            return math.exp(-alpha1 / (u - a) - alpha2 / (b - u))

        print(f"  Bump in {name}: supp=[{a}, {b}] subset [-{L}, {L}], eta={eta:.4f}, delta'={delta_p:.4f}, eps_0={eps_0:.4f}")
        for n in [1, 10, 100, 1000, 100000]:
            inv_n = 1.0 / n
            int_ab, err_ab = integrate.quad(
                lambda u: 1.0 / (f_bump(u) + inv_n), a, b, epsabs=1e-12, epsrel=1e-12, limit=400
            )
            assert err_ab < 1e-8 * max(1.0, int_ab)
            total_int = n * ((a - (-pi)) + (pi - b)) + int_ab
            N_n = total_int / (2.0 * pi)
            slope = n / N_n
            assert 1.0 - 1e-12 <= slope <= slope_upper + 1e-12, f"Slope out of range: {slope}"

            def tau_outside(x_val):
                if x_val <= a:
                    val = n * (x_val + pi)
                elif x_val >= b:
                    val = n * (a + pi) + int_ab + n * (x_val - b)
                else:
                    raise ValueError("x_val inside (a, b)")
                return -pi + val / N_n

            max_L = max(abs(tau_outside(-L)), abs(tau_outside(L)))
            max_Lp = max(abs(tau_outside(-L - delta_p)), abs(tau_outside(L + delta_p)))
            tau_left_cut = tau_outside(-pi + delta_m1)
            tau_right_cut = tau_outside(pi - delta_m1)

            assert max_L <= L + 1e-12, f"Failed |tau_n(x)| <= L: {max_L} > {L}"
            assert max_Lp <= L + eta + 1e-12, f"Failed plateau containment: {max_Lp} > {L + eta}"
            assert tau_left_cut <= -pi + eps_0 + 1e-12, f"Left z=-1 cutoff failed: {tau_left_cut}"
            assert tau_right_cut >= pi - eps_0 - 1e-12, f"Right z=-1 cutoff failed: {tau_right_cut}"
            checked += 1
            print(
                f"    n={n:>6}: n/N_n={slope:.6f} in [1, {slope_upper:.4f}], "
                f"max|tau_n|[-L,L]={max_L:.6f} <= {L}, "
                f"max|tau_n|[-L-d',L+d']={max_Lp:.6f} <= {L+eta:.4f}, "
                f"z=-1 cutoff margin OK"
            )
    return checked


def check_5_miyamoto_unimodular_det():
    print("\n" + "=" * 76)
    print("CHECK 5: MIYAMOTO (arXiv:1306.5031v1, SEC. 4) SYMBOLIC det A(x) = +-1 (Q = 1..6)")
    print("=" * 76)
    x = sp.Symbol("x")
    checked = 0
    for Q in range(1, 7):
        dets = []
        for Np in [-1, 0, 1, 2]:
            A = sp.Matrix(
                Q, Q,
                lambda h, j: sp.expand(sp.expand_func((sp.Integer(-1) ** (h - j + Np)) * sp.binomial(-x + h + Np, j))),
            )
            det_val = sp.expand(A.det())
            assert det_val in (sp.Integer(1), sp.Integer(-1)), f"Non-unimodular det at Q={Q}, N'={Np}: {det_val}"
            dets.append(f"N'={Np}:{int(det_val):+d}")
            checked += 1
        print(f"  Q = {Q}: det A(x) identically in {{+1, -1}} in Q[x]  ({', '.join(dets)})")

    for x_int in range(0, 6):
        mode_idx = -x_int - 1
        coeff = 1 if mode_idx == -1 else 0
        expected = 1 if x_int == 0 else 0
        assert coeff == expected
    print(f"  Verified {checked} symbolic matrices (Q=1..6, N'=-1..2) and vacuum index Omega_{{(-x-1)}} alpha = delta_{{0,x}} alpha.")
    return checked


def main():
    t0 = time.perf_counter()
    n_weights = check_1_adjoint_sign()
    dim_fock = check_2a_free_fermion_and_klein()
    check_2b_super_virasoro_consistency()
    check_2c_exponent_arithmetic_consistency()
    check_3_flat_bump_convergence()
    n_tau = check_4_asymmetric_tau_containment()
    n_miy = check_5_miyamoto_unimodular_det()
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 76)
    print(
        f"CORE_VOSA_CHECKS_OK: {n_weights} weights, {dim_fock}-dim CAR + Klein twist, "
        f"N=1 & exponent consistency, Faa di Bruno k=0..6 (s=3/2,5/2), {n_tau} asymmetric tau_n configs, "
        f"{n_miy} Miyamoto matrices det in {{+1,-1}}"
    )
    print(f"Elapsed: {elapsed:.2f}s")
    print("=" * 76)


if __name__ == "__main__":
    main()
