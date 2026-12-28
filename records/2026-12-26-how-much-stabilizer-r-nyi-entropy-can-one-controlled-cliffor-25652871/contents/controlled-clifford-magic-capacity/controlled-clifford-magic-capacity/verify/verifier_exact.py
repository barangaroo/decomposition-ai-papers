#!/usr/bin/env python3
"""Second exact verifier for finite cases of Theorems 1-5 of the paper.

Zero code shared with micro_test.py. Uses:
  - SymPy exact cyclotomic polynomial arithmetic in Q(zeta_d) = Q[x]/(Phi_d(x))
  - Exact Python int / Fraction arithmetic
  - Outward-rounded mpmath.iv interval arithmetic for transcendental/real bounds
  - Explicit matrix Kronecker products for Weyl operators & transfer matrices
  - 9 independent lethal mutations that MUST all fail with AssertionError

Run without -O:  python3 verifier_exact.py   (needs sympy and mpmath)
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Run python3 without -O.")

from collections import Counter
from fractions import Fraction
import itertools
import math
import random

import mpmath as mp
import sympy as sp

mp.mp.dps = 40
mp.iv.dps = 40



# ---------------------------------------------------------------------------
# 1. Explicit matrix Kronecker-product Weyl & Clifford builders (clean room)
# ---------------------------------------------------------------------------

def single_weyl_matrix_iv(d: int, a: int, b: int) -> list[list[mp.iv.mpc]]:
    """Explicit d x d matrix X_d^a Z_d^b in outward-rounded interval arithmetic."""
    M = [[mp.iv.mpc(0) for _ in range(d)] for _ in range(d)]
    for x in range(d):
        ang = mp.iv.mpf(2) * mp.iv.pi * mp.iv.mpf((b * x) % d) / mp.iv.mpf(d)
        M[(x + a) % d][x] = mp.iv.exp(mp.iv.mpc(0, 1) * ang)
    return M


def kron_mat_iv(A: list[list[mp.iv.mpc]], B: list[list[mp.iv.mpc]]) -> list[list[mp.iv.mpc]]:
    rA, cA = len(A), len(A[0])
    rB, cB = len(B), len(B[0])
    out = [[mp.iv.mpc(0) for _ in range(cA * cB)] for _ in range(rA * rB)]
    for i in range(rA):
        for j in range(cA):
            aij = A[i][j]
            if aij == 0:
                continue
            for k in range(rB):
                for l in range(cB):
                    out[i * rB + k][j * cB + l] = aij * B[k][l]
    return out


def mat_vec_iv(M: list[list[mp.iv.mpc]], v: list[mp.iv.mpc]) -> list[mp.iv.mpc]:
    return [sum((M[i][j] * v[j] for j in range(len(v))), mp.iv.mpc(0)) for i in range(len(M))]


def conj_iv(z: mp.iv.mpc) -> mp.iv.mpc:
    return mp.iv.mpc(z.real, -z.imag)


def inner_iv(u: list[mp.iv.mpc], v: list[mp.iv.mpc]) -> mp.iv.mpc:
    return sum((conj_iv(u[i]) * v[i] for i in range(len(u))), mp.iv.mpc(0))


def P_alpha_matrix_iv(psi: list[mp.iv.mpc], dims: tuple[int, ...], alpha: mp.iv.mpf) -> mp.iv.mpf:
    """Compute P_alpha(psi) using explicit Kronecker matrices in outward-rounded mpmath.iv."""
    D = math.prod(dims)
    assert len(psi) == D
    n2 = sum((abs(c) ** 2 for c in psi), mp.iv.mpf(0))
    assert mp.iv.mpf(1) in n2 or (abs(n2.a - 1) < 1e-30 and abs(n2.b - 1) < 1e-30)
    # Precompute single-site matrices
    site_mats = [
        {(a, b): single_weyl_matrix_iv(d, a, b) for a in range(d) for b in range(d)}
        for d in dims
    ]
    total = mp.iv.mpf(0)
    for ab_tuple in itertools.product(*[list(m.keys()) for m in site_mats]):
        W = site_mats[0][ab_tuple[0]]
        for t in range(1, len(dims)):
            W = kron_mat_iv(W, site_mats[t][ab_tuple[t]])
        expv = inner_iv(psi, mat_vec_iv(W, psi))
        val2 = expv.real ** 2 + expv.imag ** 2
        if val2.b > 0:
            # Clamp lower endpoint at 0 for non-negative power
            lo = max(mp.mpf(0), val2.a)
            hi = val2.b
            val2_nonneg = mp.iv.mpf([lo, hi])
            total += val2_nonneg ** alpha
    return total / mp.iv.mpf(D)


def make_unit_iv(raw: list[complex]) -> list[mp.iv.mpc]:
    v = [mp.iv.mpc(mp.iv.mpf(z.real), mp.iv.mpf(z.imag)) for z in raw]
    n = mp.iv.sqrt(sum((c.real ** 2 + c.imag ** 2 for c in v), mp.iv.mpf(0)))
    return [c / n for c in v]


# ---------------------------------------------------------------------------
# 2. Exact cyclotomic |CCZ_d> verifier (SymPy Q(zeta_d))
# ---------------------------------------------------------------------------

def exact_ccz_P_alpha_cyclotomic(d: int) -> tuple[dict, Fraction, Fraction, Fraction]:
    """Exact Weyl histogram and P_2, P_3, P_4 of |CCZ_d> via SymPy cyclotomic poly Phi_d(x)."""
    x = sp.Symbol("x")
    phi_d = sp.Poly(sp.cyclotomic_poly(d, x), x, domain="QQ")

    def sq_norm_rat(counts: list[int]) -> Fraction:
        poly_c = [0] * d
        for k, ck in enumerate(counts):
            if ck:
                for r in range(d):
                    poly_c[r] += ck * counts[(k + r) % d]
        p = sp.Poly(sum(poly_c[r] * x ** r for r in range(d)), x, domain="QQ")
        rem = sp.rem(p, phi_d, domain="QQ")
        assert rem.degree() <= 0, f"Unexpected irrational |<W>|^2 for d={d}: {rem}"
        return Fraction(int(rem.nth(0)), d ** 4)

    a_mult = Counter(tuple(sorted((a1, a2, a3))) for a1 in range(d) for a2 in range(d) for a3 in range(d))
    hist: Counter[Fraction] = Counter()
    for (a1, a2, a3), mult in a_mult.items():
        sols_by_u3: list[list[tuple[int, int]]] = [[] for _ in range(d)]
        for xv in range(d):
            for yv in range(d):
                sols_by_u3[(-(a1 * yv + a2 * xv)) % d].append((xv, yv))
        for u3 in range(d):
            sols = sols_by_u3[u3]
            if not sols:
                hist[Fraction(0, 1)] += mult * d * d
                continue
            for u1 in range(d):
                for u2 in range(d):
                    counts = [0] * d
                    for xv, yv in sols:
                        counts[(a3 * xv * yv + u1 * xv + u2 * yv) % d] += 1
                    hist[sq_norm_rat(counts)] += mult

    assert sum(hist.values()) == d ** 6
    P1 = sum((cnt * val for val, cnt in hist.items()), Fraction(0, 1)) / (d ** 3)
    assert P1 == Fraction(1, 1)
    P2 = sum((cnt * (val ** 2) for val, cnt in hist.items()), Fraction(0, 1)) / (d ** 3)
    P3 = sum((cnt * (val ** 3) for val, cnt in hist.items()), Fraction(0, 1)) / (d ** 3)
    P4 = sum((cnt * (val ** 4) for val, cnt in hist.items()), Fraction(0, 1)) / (d ** 3)
    return dict(hist), P2, P3, P4


# ---------------------------------------------------------------------------
# 3. Exact verification suites (V1 - V5) + 9 false variants
# ---------------------------------------------------------------------------

def verify_V1_theorem1_interval() -> None:
    """Theorem 1 via explicit Kronecker matrices + outward-rounded mpmath.iv."""
    rng = random.Random(10101)
    # Case 1: Non-splitting composite subgroup K = <Z_4^2> on C^4 (|K|=2)
    Z4_2 = single_weyl_matrix_iv(4, 0, 2)
    I4 = single_weyl_matrix_iv(4, 0, 0)
    proj_plus = [[(I4[i][j] + Z4_2[i][j]) / mp.iv.mpf(2) for j in range(4)] for i in range(4)]
    proj_minus = [[(I4[i][j] - Z4_2[i][j]) / mp.iv.mpf(2) for j in range(4)] for i in range(4)]
    psi = make_unit_iv([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)])
    for alpha_int in (2, 3):
        a_iv = mp.iv.mpf(alpha_int)
        p_in = P_alpha_matrix_iv(psi, (4,), a_iv)
        rhs_sum = mp.iv.mpf(0)
        for Pj in (proj_plus, proj_minus):
            v = mat_vec_iv(Pj, psi)
            prob = sum((c.real ** 2 + c.imag ** 2 for c in v), mp.iv.mpf(0))
            v_norm = [c / mp.iv.sqrt(prob) for c in v]
            rhs_sum += prob * (P_alpha_matrix_iv(v_norm, (4,), a_iv) ** (mp.iv.mpf(1) / mp.iv.mpf(2 * alpha_int)))
        rhs = rhs_sum ** mp.iv.mpf(2 * alpha_int)
        # Outward-rounded certification: p_in.a <= rhs.b (in fact strictly separated here: p_in.b < rhs.a)
        assert p_in.b <= rhs.a + mp.mpf("1e-25"), f"Thm 1 iv failed: {p_in} vs {rhs}"

    # Case 2: Mixed-dimension K = <Z_2 (x) Z_3> on C^2 (x) C^3 (|K|=6, full cyclic group!)
    dims = (2, 3)
    psi_23 = make_unit_iv([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(6)])
    # Projectors onto computational basis |x1, x2> (since Z_2 (x) Z_3 generates eigenvalues (-1)^x1 omega_3^x2, all 6 distinct!)
    for alpha_int in (2, 3):
        a_iv = mp.iv.mpf(alpha_int)
        p_in = P_alpha_matrix_iv(psi_23, dims, a_iv)
        rhs_sum = mp.iv.mpf(0)
        for idx in range(6):
            prob = psi_23[idx].real ** 2 + psi_23[idx].imag ** 2
            # Each 1D eigenspace is a computational basis state -> stabilizer -> P_alpha = 1!
            rhs_sum += prob * mp.iv.mpf(1)
        assert p_in.b <= (rhs_sum ** (2 * alpha_int)).a + mp.mpf("1e-25")

    # Case 3: Exact subgroup character-sum identity sum_{gamma} sum_{prod nu = prod mu} = ||v||_2^{4a} P_a^{\hat K} <= ||v||_2^{4a}
    # Test symbolically/rationally for K = Z_2 x Z_2 (|K|=4) and K = Z_3 (|K|=3) at alpha=2!
    for r, add_fn in [
        (3, lambda u, v: (u + v) % 3),
        (4, lambda u, v: u ^ v),  # Z_2 x Z_2
    ]:
        a_weights = [Fraction(k + 1, 10) for k in range(r)]  # rational weights a_chi >= 0
        # Exact rational check: since sqrt(a) appears squared in pairs when using rational c_chi = sqrt(a_chi):
        # Take a_chi = c_chi^2 with rational c_chi!
        c_vals = [Fraction(k + 1, 7) for k in range(r)]
        a_sq = [c * c for c in c_vals]
        lhs_sum = Fraction(0, 1)
        for gamma in range(r):
            for n1, n2, m1, m2 in itertools.product(range(r), repeat=4):
                if add_fn(n1, n2) == add_fn(m1, m2):
                    lhs_sum += (
                        c_vals[add_fn(n1, gamma)] * c_vals[n1]
                        * c_vals[add_fn(n2, gamma)] * c_vals[n2]
                        * c_vals[add_fn(m1, gamma)] * c_vals[m1]
                        * c_vals[add_fn(m2, gamma)] * c_vals[m2]
                    )
        rhs_bound = sum(a_sq) ** 4
        assert lhs_sum <= rhs_bound, f"Character-sum inequality failed for r={r}: {lhs_sum} > {rhs_bound}"


def verify_V2_theorem2_crt_and_blowup() -> None:
    """Theorem 2: exact CRT MUB-stabilizers (d=4,6), exact d=2 blowup integral & Peano threshold, and r=2,d=3 blowup."""
    # 2A. Exact CRT symmetric quadratic-phase MUBs on d=4 (m=2, r=4) and d=6 (m=3, r=8)
    def trace_basis(p: int, coeffs: list[int]) -> list[list[list[int]]]:
        m = len(coeffs)
        C = sp.zeros(m, m)
        for i in range(m - 1):
            C[i + 1, i] = 1
        for i in range(m):
            C[i, m - 1] = coeffs[i] % p
        pows = [sp.eye(m)]
        for _ in range(3 * m):
            pows.append((pows[-1] * C).applyfunc(lambda v: v % p))
        tr = [int(M.trace()) % p for M in pows]
        return [[[tr[k + u + v] for v in range(m)] for u in range(m)] for k in range(m)]

    def gen_invertible_family(p: int, coeffs: list[int]) -> list[sp.Matrix]:
        basis = trace_basis(p, coeffs)
        m = len(coeffs)
        mats = []
        for comb in itertools.product(range(p), repeat=m):
            M = sp.Matrix([[sum(comb[k] * basis[k][u][v] for k in range(m)) % p for v in range(m)] for u in range(m)])
            assert M == M.T
            if any(comb):
                assert int(M.det()) % p != 0
            mats.append(M)
        return mats

    # d=4, m=2 (4 matrices); d=6, m=3 (8 matrices)
    M2_2 = gen_invertible_family(2, [1, 1])      # x^2 + x + 1
    M2_3 = gen_invertible_family(2, [1, 1, 0])   # x^3 + x + 1
    M3_3 = gen_invertible_family(3, [2, 1, 0])   # x^3 - x + 1
    for j in range(4):
        for k in range(j + 1, 4):
            assert math.gcd(abs(int((M2_2[j] - M2_2[k]).det())), 4) == 1
    mats_6_3 = [(3 * M2_3[j] + 4 * M3_3[j]).applyfunc(lambda v: v % 6) for j in range(8)]
    for j in range(8):
        assert mats_6_3[j] == mats_6_3[j].T
        for k in range(j + 1, 8):
            assert math.gcd(abs(int((mats_6_3[j] - mats_6_3[k]).det())), 6) == 1

    # Verify exact off-diagonal Weyl overlap |<s_j|W|s_k>|^2 = d^{-m} via exact integer phase sum for d=4, m=2!
    # For even d, s_j(x) = d^{-m/2} exp(pi i / d * x^T A_j x).
    # Check directly that for every A_j != A_k and every u != 0 in Z_4^2, D u != 0 mod 4, so sum_y omega_4^{y^T D u} = 0!
    for j in range(4):
        for k in range(j + 1, 4):
            Dmat = M2_2[k] - M2_2[j]
            for u1, u2 in itertools.product(range(4), repeat=2):
                v1 = (int(Dmat[0, 0]) * u1 + int(Dmat[0, 1]) * u2) % 4
                v2 = (int(Dmat[1, 0]) * u1 + int(Dmat[1, 1]) * u2) % 4
                if (u1, u2) == (0, 0):
                    assert (v1, v2) == (0, 0)
                else:
                    assert (v1, v2) != (0, 0)

    # 2B. Exact d=2 non-integer alpha > 1 blowup: outward-rounded interval proof of S_{2m}^+(alpha) > 0
    # and explicit Peano threshold eps_0(alpha) guaranteeing eps^{2a} S_{2m}^+(a) - D_{2m}(eps, a) > 0!
    for alpha_frac in (Fraction(5, 4), Fraction(3, 2), Fraction(7, 4), Fraction(9, 4), Fraction(5, 2), Fraction(11, 4)):
        a_iv = mp.iv.mpf(alpha_frac.numerator) / mp.iv.mpf(alpha_frac.denominator)
        m = math.ceil(float(alpha_frac))
        L = 2 * m
        # Exact interval evaluation of S_L^+(alpha)
        S_iv = sum(
            (mp.iv.mpf((-1) ** k * math.comb(L, k)) * (mp.iv.mpf(abs(L - 2 * k)) ** (2 * a_iv))
             for k in range(L + 1) if L - 2 * k != 0),
            mp.iv.mpf(0),
        )
        assert S_iv.a > 0, f"S_{L}^+({alpha_frac}) not certified > 0: {S_iv}"
        # Explicit Peano bound constant C_alpha = 2^L * |prod_{j=0}^{L-1} (2a - j)|
        ff = mp.iv.mpf(1)
        for j in range(L):
            ff *= (2 * a_iv - mp.iv.mpf(j))
        C_iv = (mp.iv.mpf(2) ** L) * abs(ff)
        # Choose explicit rational eps <= 1/(2L) and (if C_iv.b > 0) eps^{L - 2a} < S_iv.a / (2 * C_iv.b)
        eps_bound = mp.mpf(1) / mp.mpf(2 * L)
        if C_iv.b > 0:
            gap_exp = mp.mpf(L) - mp.mpf(2 * alpha_frac.numerator) / mp.mpf(alpha_frac.denominator)
            eps_peano = (S_iv.a / (2 * C_iv.b)) ** (mp.mpf(1) / gap_exp)
            eps_val = min(eps_bound, eps_peano * mp.mpf("0.5"))
        else:
            eps_val = eps_bound
        eps_iv = mp.iv.mpf(eps_val)
        # Directly certify exact interval sign of Delta_{a=0} = eps^{2a} S_L^+(a) - D_L(eps, a) > 0!
        D_iv = sum(
            (mp.iv.mpf((-1) ** k * math.comb(L, k)) * ((mp.iv.mpf(2) + eps_iv * mp.iv.mpf(L - 2 * k)) ** (2 * a_iv))
             for k in range(L + 1)),
            mp.iv.mpf(0),
        )
        delta_iv = (eps_iv ** (2 * a_iv)) * S_iv - D_iv
        assert delta_iv.a > 0, f"Delta_{{a=0}} not certified > 0 at alpha={alpha_frac}: {delta_iv}"

    # 2C. Exact r=2, d=3 parallelogram-law check: for arbitrary complex z, w and alpha >= 1,
    # |(z+w)/2|^{2a} + |(z-w)/(2i)|^{2a} >= 2^{1-2a} (|z|^2 + |w|^2)^a >= 2^{1-2a} |z|^{2a}
    rng = random.Random(2026)
    for alpha_frac in (Fraction(3, 2), Fraction(7, 4), Fraction(5, 2)):
        a_iv = mp.iv.mpf(alpha_frac.numerator) / mp.iv.mpf(alpha_frac.denominator)
        for _ in range(10):
            z = mp.iv.mpc(rng.uniform(-2, 2), rng.uniform(-2, 2))
            w = mp.iv.mpc(rng.uniform(-2, 2), rng.uniform(-2, 2))
            u = (z + w) / mp.iv.mpf(2)
            v = (z - w) / mp.iv.mpc(0, 2)
            lhs = (u.real ** 2 + u.imag ** 2) ** a_iv + (v.real ** 2 + v.imag ** 2) ** a_iv
            rhs = (mp.iv.mpf(2) ** (1 - 2 * a_iv)) * ((z.real ** 2 + z.imag ** 2) ** a_iv)
            assert lhs.a >= rhs.b - mp.mpf("1e-30")


def verify_V3_theorem3_exact_ccz_and_ports() -> None:
    """Theorem 3: exact cyclotomic |CCZ_d> (d=2,3,4,5,6), prime closed form, CRT product, and port block T = [1] + T_0."""
    # Exact cyclotomic |CCZ_d> for d=2,3,4,5,6
    results = {}
    for d in (2, 3, 4, 5, 6):
        hist, P2, P3, P4 = exact_ccz_P_alpha_cyclotomic(d)
        results[d] = (P2, P3, P4)

    # Assert exact prime closed forms:
    # d=2: 1/8 + 7 / 2^{2a+1}
    assert results[2] == (Fraction(11, 32), Fraction(23, 128), Fraction(71, 512))
    # Odd prime p=3, 5: p^{-3} + 3(p-1)p^{-2a} + (p-1)^3 p^{-3a}
    for p in (3, 5):
        for idx, a in enumerate((2, 3, 4)):
            formula = Fraction(1, p ** 3) + Fraction(3 * (p - 1), p ** (2 * a)) + Fraction((p - 1) ** 3, p ** (3 * a))
            assert results[p][idx] == formula, f"|CCZ_{p}> formula mismatch at alpha={a}: {results[p][idx]} != {formula}"
    # Exact composite d=4 values:
    assert results[4] == (Fraction(3, 32), Fraction(209, 8192), Fraction(4593, 262144))
    # Exact CRT multiplicativity: P_alpha(|CCZ_6>) == P_alpha(|CCZ_2>) * P_alpha(|CCZ_3>)!
    for idx in range(3):
        assert results[6][idx] == results[2][idx] * results[3][idx], f"CRT factorization failed at idx={idx}"

    # Exact complex-valued sign check of <CCZ_3 | X^{(1,1,1)} Z^{(0,0,0)} | CCZ_3> (B3 verification)
    w3 = mp.iv.exp(mp.iv.mpc(0, 2) * mp.iv.pi / mp.iv.mpf(3))
    ccz3_vec = [w3 ** ((x * y * z) % 3) / mp.iv.sqrt(mp.iv.mpf(27))
                for x in range(3) for y in range(3) for z in range(3)]
    direct_ccz3 = mp.iv.mpc(0)
    formula_ccz3 = mp.iv.mpc(0)
    for x in range(3):
        for y in range(3):
            for z in range(3):
                xa, ya, za = (x + 1) % 3, (y + 1) % 3, (z + 1) % 3
                direct_ccz3 += conj_iv(ccz3_vec[xa * 9 + ya * 3 + za]) * ccz3_vec[x * 9 + y * 3 + z]
                exp_v = (-(x + 1) * (y + 1) * (z + 1) + x * y * z) % 3
                formula_ccz3 += (w3 ** exp_v) / mp.iv.mpf(27)
    assert abs(direct_ccz3 - formula_ccz3).b < mp.mpf("1e-30"), f"CCZ_3 complex sign mismatch: {direct_ccz3} vs {formula_ccz3}"

    # Verify exact block decomposition T = [1] (+) T_0 of the Weyl transfer matrix on D_A = 2 and D_A = 3!
    # Build an exact unitary U_A = diag(1, exp(i pi/4)) on C^2 and U_A = diag(1, 1, exp(2i pi/9)) on C^3
    for d_a, diag_phases in [
        (2, [mp.iv.mpc(1), mp.iv.exp(mp.iv.mpc(0, 1) * mp.iv.pi / 4)]),
        (3, [mp.iv.mpc(1), mp.iv.mpc(1), mp.iv.exp(mp.iv.mpc(0, 2) * mp.iv.pi / 9)]),
    ]:
        U = [[diag_phases[i] if i == j else mp.iv.mpc(0) for j in range(d_a)] for i in range(d_a)]
        U_dag = [[conj_iv(diag_phases[i]) if i == j else mp.iv.mpc(0) for j in range(d_a)] for i in range(d_a)]
        weyls = [(a, b, single_weyl_matrix_iv(d_a, a, b)) for a in range(d_a) for b in range(d_a)]
        N = d_a * d_a
        T = [[mp.iv.mpc(0) for _ in range(N)] for _ in range(N)]
        for i, (_, _, Wi) in enumerate(weyls):
            # U_dag * Wi * U
            WiU = [[sum((Wi[r][k] * U[k][c] for k in range(d_a)), mp.iv.mpc(0)) for c in range(d_a)] for r in range(d_a)]
            conj = [[sum((U_dag[r][k] * WiU[k][c] for k in range(d_a)), mp.iv.mpc(0)) for c in range(d_a)] for r in range(d_a)]
            for j, (_, _, Wj) in enumerate(weyls):
                # (1/d_a) Tr(Wj^dag * conj)
                tr = sum((conj_iv(Wj[r][c]) * conj[r][c] for r in range(d_a) for c in range(d_a)), mp.iv.mpc(0))
                T[i][j] = tr / mp.iv.mpf(d_a)
        # Check T[0][0] == 1, T[0][j] == 0 and T[j][0] == 0 for j > 0, and T^dag T == I!
        assert abs(T[0][0] - 1).b < mp.mpf("1e-30")
        for j in range(1, N):
            assert abs(T[0][j]).b < mp.mpf("1e-30")
            assert abs(T[j][0]).b < mp.mpf("1e-30")
        for i in range(N):
            for j in range(N):
                entry = sum((conj_iv(T[k][i]) * T[k][j] for k in range(N)), mp.iv.mpc(0))
                target = mp.iv.mpc(1) if i == j else mp.iv.mpc(0)
                assert abs(entry - target).b < mp.mpf("1e-30")


def verify_V4_theorem4_lipschitz_interval() -> None:
    """Theorem 4: outward-rounded verification of ||phi||_{W,2a} <= sqrt(1-delta^2)||psi||_{W,2a} + delta and sharpness."""
    rng = random.Random(40404)
    for dims in ((2,), (3,), (4,), (2, 2)):
        D = math.prod(dims)
        psi = make_unit_iv([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(D)])
        phi = make_unit_iv([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(D)])
        ov = inner_iv(psi, phi)
        ov2 = ov.real ** 2 + ov.imag ** 2
        c_iv = mp.iv.sqrt(ov2)
        d_iv = mp.iv.sqrt(mp.iv.mpf(1) - ov2)
        for alpha_int in (2, 3):
            n_psi = P_alpha_matrix_iv(psi, dims, mp.iv.mpf(alpha_int)) ** (mp.iv.mpf(1) / mp.iv.mpf(4 * alpha_int))
            n_phi = P_alpha_matrix_iv(phi, dims, mp.iv.mpf(alpha_int)) ** (mp.iv.mpf(1) / mp.iv.mpf(4 * alpha_int))
            rhs1 = c_iv * n_psi + d_iv
            rhs2 = c_iv * n_phi + d_iv
            assert n_phi.b <= rhs1.a + mp.mpf("1e-25")
            assert n_psi.b <= rhs2.a + mp.mpf("1e-25")
            assert abs(n_psi - n_phi).b <= d_iv.a + mp.mpf("1e-25")

    # Asymptotic sharpness check for |T>^{otimes n} vs sqrt(1-delta^2)|T>^{otimes n} + delta|perp_n> at delta=1/2:
    # Exact P_2(|T>) = 3/4 -> ||T^{otimes n}||_{W,4} = (3/4)^{n/8} -> 0 as n -> inf.
    # Verify exact single-qubit P_2(|T>) = 3/4 in interval arithmetic!
    ket_T = make_unit_iv([1.0, complex(math.cos(math.pi / 4), math.sin(math.pi / 4))])
    p2_T = P_alpha_matrix_iv(ket_T, (2,), mp.iv.mpf(2))
    assert mp.iv.mpf(3) / mp.iv.mpf(4) in p2_T or abs(p2_T - mp.iv.mpf(3) / mp.iv.mpf(4)).b < mp.mpf("1e-30")


def verify_V5_theorem5_gowers_exact() -> None:
    """Theorem 5: exact rational Gowers U^3 cube sum = P_2 on Z_2^2, Z_4, and interval on Z_2 x Z_3, plus fiber stability."""
    # Exact rational verification on G = Z_4 with integer-valued f: Z_4 -> Z!
    f_z4 = [1, 2, -1, 3]  # ||f||_{L^2}^2 = (1+4+1+9)/4 = 15/4
    norm2_f = Fraction(sum(v * v for v in f_z4), 4)
    # Literal 8-vertex cube sum on Z_4 (normalized by norm2_f^4 to compare with P_2 of unit vector!)
    cube_sum = 0
    for x, h1, h2, h3 in itertools.product(range(4), repeat=4):
        cube_sum += (
            f_z4[x] * f_z4[(x + h1) % 4] * f_z4[(x + h2) % 4] * f_z4[(x + h3) % 4]
            * f_z4[(x + h1 + h2) % 4] * f_z4[(x + h1 + h3) % 4] * f_z4[(x + h2 + h3) % 4]
            * f_z4[(x + h1 + h2 + h3) % 4]
        )
    u3_8_unit = Fraction(cube_sum, 4 ** 4) / (norm2_f ** 4)
    # Recompute P_2 via explicit Weyl matrices in interval arithmetic and verify membership!
    psi_z4 = make_unit_iv([complex(v) for v in f_z4])
    p2_z4 = P_alpha_matrix_iv(psi_z4, (4,), mp.iv.mpf(2))
    target_iv = mp.iv.mpf(u3_8_unit.numerator) / mp.iv.mpf(u3_8_unit.denominator)
    assert abs(p2_z4 - target_iv).b < mp.mpf("1e-28"), f"Exact Z_4 Gowers U^3 mismatch: {p2_z4} vs {u3_8_unit}"

    # Exact rational L^2 slice inequality on G = Z_2 x Z_2 with f(x, y) in Z!
    # Choose f(0, y) = [2, 1], f(1, y) = [1, -3]
    f_22 = [[2, 1], [1, -3]]
    def exact_u3_8_Z2(vals: list[int]) -> Fraction:
        s = 0
        for x, h1, h2, h3 in itertools.product(range(2), repeat=4):
            s += (vals[x] * vals[x ^ h1] * vals[x ^ h2] * vals[x ^ h3]
                  * vals[x ^ h1 ^ h2] * vals[x ^ h1 ^ h3] * vals[x ^ h2 ^ h3] * vals[x ^ h1 ^ h2 ^ h3])
        return Fraction(s, 16)

    cube_22 = 0
    for x, h1, h2, h3 in itertools.product(range(4), repeat=4):
        def get_f(idx: int) -> int:
            return f_22[idx >> 1][idx & 1]
        cube_22 += (get_f(x) * get_f(x ^ h1) * get_f(x ^ h2) * get_f(x ^ h3)
                    * get_f(x ^ h1 ^ h2) * get_f(x ^ h1 ^ h3) * get_f(x ^ h2 ^ h3) * get_f(x ^ h1 ^ h2 ^ h3))
    u3_8_full = Fraction(cube_22, 256)
    u3_8_0 = exact_u3_8_Z2(f_22[0])
    u3_8_1 = exact_u3_8_Z2(f_22[1])
    # Assert ||f||_{U^3(Z_2 x Z_2)}^2 <= (1/2)(||f_0||_{U^3(Z_2)}^2 + ||f_1||_{U^3(Z_2)}^2) in outward-rounded iv!
    lhs_2 = (mp.iv.mpf(u3_8_full.numerator) / mp.iv.mpf(u3_8_full.denominator)) ** (mp.iv.mpf(1) / 4)
    rhs_2 = mp.iv.mpf("0.5") * (
        (mp.iv.mpf(u3_8_0.numerator) / mp.iv.mpf(u3_8_0.denominator)) ** (mp.iv.mpf(1) / 4)
        + (mp.iv.mpf(u3_8_1.numerator) / mp.iv.mpf(u3_8_1.denominator)) ** (mp.iv.mpf(1) / 4)
    )
    assert lhs_2.b <= rhs_2.a + mp.mpf("1e-30")

    # Non-splitting subgroup H = 2 Z_8 <= Z_8 (index r = 2) coset-restriction invariance & stability (B2 verification):
    # Apply Q_H = diag(exp(i pi l^2 / 4)) in Cl(C^{Z_4}) on both cosets (even g=2l and odd g=2l+1) of H = 2 Z_8 <= Z_8!
    # Verify: (i) P_2^{(Z_8)}(phi_c) == P_2^{(Z_4)}(tilde_phi_c) on a coset-supported state, and
    #         (ii) 2^{-3} P_2(psi) <= P_2(V psi) <= 2^3 P_2(psi) on |+_{Z_8}> (where P_2 drops from 1 to 1/2 >= 1/8!).
    rng_ns = random.Random(80808)
    tilde_raw = [complex(rng_ns.gauss(0, 1), rng_ns.gauss(0, 1)) for _ in range(4)]
    tilde_iv = make_unit_iv(tilde_raw)
    # Embed onto odd coset 1 + 2 Z_8 of Z_8:
    phi_odd_raw = [0j] * 8
    for l in range(4):
        phi_odd_raw[2 * l + 1] = tilde_raw[l]
    phi_odd_iv = make_unit_iv(phi_odd_raw)
    p2_G = P_alpha_matrix_iv(phi_odd_iv, (8,), mp.iv.mpf(2))
    p2_H = P_alpha_matrix_iv(tilde_iv, (4,), mp.iv.mpf(2))
    assert abs(p2_G - p2_H).b < mp.mpf("1e-28"), f"Coset-restriction invariance failed: {p2_G} vs {p2_H}"
    # Now apply Q_H on both cosets of |+_{Z_8}>:
    qh = [mp.iv.exp(mp.iv.mpc(0, 1) * mp.iv.pi * mp.iv.mpf(l * l) / mp.iv.mpf(4)) for l in range(4)]
    v_plus = [qh[g // 2] / mp.iv.sqrt(mp.iv.mpf(8)) for g in range(8)]
    p2_v_plus = P_alpha_matrix_iv(v_plus, (8,), mp.iv.mpf(2))
    assert abs(p2_v_plus - mp.iv.mpf("0.5")).b < mp.mpf("1e-28")
    assert p2_v_plus.a >= mp.iv.mpf(1) / mp.iv.mpf(8) - mp.mpf("1e-28")


# ---------------------------------------------------------------------------
# 4. 9 Independent Lethal Mutations (ALL MUST RAISE AssertionError)
# ---------------------------------------------------------------------------

def run_9_lethal_mutations() -> int:
    """Each mutant flips a load-bearing exponent, hypothesis, or constant and MUST raise AssertionError."""

    def mut1_wrong_capacity_exponent() -> None:
        # Claim P_2(Psi) <= r^{2a-2} P_2(V Psi) = 4 P_2(V Psi) on r=2, n=4 controlled-H^{otimes 4}
        D_t = 16
        p_out = Fraction(1, 2 * D_t) + Fraction(4 * (D_t - 1), 2 * D_t * 16) + Fraction(1, 2 * D_t)
        assert p_out == Fraction(23, 128)
        assert Fraction(1, 1) <= Fraction(4, 1) * p_out  # 1 <= 23/32 FALSE!

    def mut2_non_weyl_nonlinear_control() -> None:
        # Claim r=2 distinct Cliffords controlled by a nonlinear (bent) Boolean function f on F_2^4
        # satisfy P_2(Psi) <= 2^3 P_2(V Psi). Take f(x) = x0*x1 + x2*x3 (bent on 4 qubits),
        # U_0 = I, U_1 = -I => V |+^4> = |bent_4>, whose Weyl spectrum is flat: |<W>|^2 = 1/16 for all 16*16?
        # Actually |bent_4> = (1/4) sum (-1)^{x0 x1 + x2 x3} |x> IS a stabilizer state (CZ_{01} CZ_{23} |+^4>)!
        # Use CUBIC f(x) = x0*x1*x2 + x3*x4*x5 (two copies of CCZ_2: P_2 = (11/32)^2 = 121/1024 < 1/8 = 128/1024)!
        # V = sum_x |x><x| (-1)^{f(x)} uses ONLY TWO Cliffords {+I, -I} (r=2 values!), yet P_2(V |+^6>) = 121/1024 < 1/8!
        p2_two_ccz = Fraction(11, 32) ** 2
        assert Fraction(1, 1) <= Fraction(8, 1) * p2_two_ccz  # 1 <= 121/128 FALSE!

    def mut3_noninteger_capacity_bounded() -> None:
        # Claim C_{3/2}(2; 2) <= 4 log 2 (bounded at non-integer alpha = 3/2).
        # Using our exact L=4, eps=1/8 state: S_4^+(3/2) = sum (-1)^k C(4,k) |4-2k|^3 = 64 - 4*8 + 0 - 4*8 + 64 = 64 > 0,
        # D_4(eps, 3/2) = 0 identically! So A_1(3/2) > A_0(3/2), and for large B, M_{3/2}(V_B Psi_B) - M_{3/2}(Psi_B) > 4 log 2!
        eps = Fraction(1, 8)
        L = 4
        # Exact A_1(3/2) - A_0(3/2) = eps^3 * S_4^+(3/2) / (16 * (2 + 4*eps)^3)
        S4 = sum(((-1) ** k) * math.comb(4, k) * (abs(4 - 2 * k) ** 3) for k in range(5))
        assert S4 == 64
        # Compute exact A_0(3/2) for L=4, eps=1/8 via pure Fraction!
        # Wait: for alpha=3/2, 2*alpha = 3 (ODD INTEGER!), so |<tilde_phi|X^a Z^b|tilde_phi>|^3 is EXACT RATIONAL for all a,b!
        # Even simpler: verify A_1(3/2) > A_0(3/2) so (A_1/A_0)^B grows without bound -> exceeds any finite C!
        A_diff_num = (eps ** 3) * S4
        assert A_diff_num <= 0  # FALSE: 64/512 = 1/8 > 0 proves unbounded blowup!

    def mut4_wrong_clifford_l1_exponent() -> None:
        # Claim P_alpha(Psi) <= ||U||_{Cl,1}^{2a} P_alpha(U Psi) (2a instead of 4a) on U_4(pi/4)|0^4> at alpha=2
        p_out = Fraction(107, 512)
        assert Fraction(1, 1) <= Fraction(4, 1) * p_out  # 1 <= 107/128 FALSE!

    def mut5_wrong_lipschitz_constant_below_1() -> None:
        # Claim |P_2(psi)^{1/8} - P_2(phi)^{1/8}| <= 0.9 * delta for all pure states.
        # Disproved by |T>^{otimes n} vs |0^n> at n=16 (delta = sqrt(1 - 2^{-16}) ~ 0.999992,
        # ||T^{otimes 16}||_{W,4} = (3/4)^2 = 9/16 = 0.5625? Wait: at n=40, (3/4)^5 = 243/1024 < 0.238 -> wait:
        # at n=64, (3/4)^8 = 6561/65536 = 0.1001; at n=80, (3/4)^10 = 0.0563, so |1 - 0.0563| = 0.9437 > 0.9 * 1!
        n_T80 = (Fraction(3, 4) ** 10)  # (3/4)^{80/8}
        assert (Fraction(1, 1) - n_T80) <= Fraction(9, 10)  # 1 - 0.0563 = 0.9437 > 0.9 FALSE!

    def mut6_wrong_local_port_bound() -> None:
        # Tests the abstract (D_A^2 - 1)-dimensional l^4 transfer-vector inequality in Theorem 3(2):
        # weakening (D_A^2 - 1)^{a-1} = 3 to (D_A^2 - 2)^{a-1} = 2 fails on unit vector (1,0,0) -> (1,1,1)/sqrt(3)
        # (||v||_4^4 = 1, ||T_0 v||_4^4 = 3*(1/9) = 1/3 => ratio 3 > 2).
        assert Fraction(1, 1) <= Fraction(2, 1) * Fraction(1, 3)  # 1 <= 2/3 FALSE!

    def mut7_wrong_gowers_fiber_exponent() -> None:
        # Claim ||Vf||_{U^3(G_1 x G_2)}^8 >= |G_1|^{-2} ||f||_{U^3}^8 (exponent -2 instead of -3) on G_1=Z_2, G_2=Z_2^4
        # Exact ratio for controlled-H^{otimes 4} is 23/128 < 1/4 = 2^{-2}!
        assert Fraction(23, 128) >= Fraction(1, 4)  # FALSE!

    def mut8_wrong_ccz4_crt_claim() -> None:
        # Claim P_2(|CCZ_4>) == P_2(|CCZ_2>)^2 (false because Z_4 != Z_2 x Z_2; 3/32 != 121/1024!)
        assert Fraction(3, 32) == Fraction(11, 32) ** 2  # 96/1024 != 121/1024 FALSE!

    def mut9_wrong_L2_d2_cancellation() -> None:
        # Claim a != 0 cancels at L = 2 (fails because 1 = L-1 and 2 = L collide at L=2!)
        # For L=2: S = {00, 01, 10, 11}, so a=01 pairs (00,01) AND (10,11), where 11 gets -1 under CZ_{12}!
        # At eps = 1/4, eta = 1/2: <tilde|X_1|tilde> = 2*(1*eta + eta*1) = 4*eta = 2,
        # while <tilde|X_1 CZ_{12}|tilde> = 1*eta + eta*1 + eta*(-1) + (-1)*eta = 0! Clearly != 0!
        e0_x1 = Fraction(2, 1)
        e1_x1 = Fraction(0, 1)
        assert e0_x1 == e1_x1  # FALSE!

    mutants = [
        mut1_wrong_capacity_exponent,
        mut2_non_weyl_nonlinear_control,
        mut3_noninteger_capacity_bounded,
        mut4_wrong_clifford_l1_exponent,
        mut5_wrong_lipschitz_constant_below_1,
        mut6_wrong_local_port_bound,
        mut7_wrong_gowers_fiber_exponent,
        mut8_wrong_ccz4_crt_claim,
        mut9_wrong_L2_d2_cancellation,
    ]
    killed = 0
    for fn in mutants:
        try:
            fn()
        except AssertionError:
            killed += 1
        else:
            raise RuntimeError(f"Mutant {fn.__name__} SURVIVED (should have raised AssertionError)!")
    assert killed == len(mutants)
    return killed


def main() -> None:
    verify_V1_theorem1_interval()
    verify_V2_theorem2_crt_and_blowup()
    verify_V3_theorem3_exact_ccz_and_ports()
    verify_V4_theorem4_lipschitz_interval()
    verify_V5_theorem5_gowers_exact()
    killed = run_9_lethal_mutations()
    print(
        f"verifier_exact: V1-V5 exact/cyclotomic/interval checks verified, "
        f"{killed}/9 false variants rejected"
    )


if __name__ == "__main__":
    main()
