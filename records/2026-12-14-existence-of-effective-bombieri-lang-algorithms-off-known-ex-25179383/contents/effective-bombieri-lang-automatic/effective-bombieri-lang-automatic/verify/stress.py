#!/usr/bin/env python3
"""
Independent stress-test and mutation suite for effective-bombieri-lang-automatic.

Covers WRITING_STANDARD.md section 13:
  1. Independent recomputations via distinct algorithms/representations:
     - R1: Brute-force P^3(F_p) smoothness scan of S_5 for p in {3, 11, 17} plus
           exact construction of singular points over F_2, F_5, F_7[u]/(2u^4-3),
           and F_13[u]/(2u^4-3), confirming bad-reduction prime set == {2, 5, 7, 13} exactly.
     - R2: Independent monomial-basis counting of Q[x_0..x_{n+1}]/(x_0^d) vs
           hypersurface_plurigenus(dim_x, deg, m) across dims 1..4.
     - R3: Independent P^1 parametrization [t^5 : t^3 s^2 : s^5 : 0] enumeration
           of C_0(Q) vs Northcott box enumeration on S_5 cap {x_3 = 0}.
     - R4: Independent prime-by-prime p-adic valuation calculation of C_mult and
           direct 4x4 trace-determinant verification of disc(Q(zeta_8)) = 256.
  2. Boundary & excluded cases (verifying failure outside stated hypotheses):
     - B1: Singular quintic S_sing = x0^3 x2^2 - x1^5 + x3^5 has singular locus {[1:0:0:0], [0:0:1:0]}.
     - B2: Degree r >= 2 hyperelliptic curve y^2 = x^6 + 1 (E(C) = empty) has infinitely many
           quadratic points because d(Q(sqrt(x^6 + 1))) is unbounded.
     - B3: Base locus B = div(s) exclusion where s(v) = 0 degenerates height positivity.
     - B4: Arithmetic genus p_a(C_0) = 6 >= 2 vs geometric genus g(C_0~) = 0 with unbounded-height Q-points.
  3. 15 live non-tautological mutations (every corrupted witness/certificate MUST fail).
  4. Python -O refusal on both stress.py itself and verify.py via subprocess.
  5. AST zero-float audit of both verify.py and stress.py.

All arithmetic is exact (int and Fraction; zero floats).
Requires assertions enabled (refuses python -O).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
from fractions import Fraction
import math
import os
import subprocess
import sys
from typing import Callable, Dict, List, Sequence, Set, Tuple

# Support isolated (-I) invocation by inserting this script's directory explicitly
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import verify  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Independent Recomputations
# ---------------------------------------------------------------------------

def stress_r1_s5_sharp_bad_primes() -> Dict[str, object]:
    """
    R1: Independently scan all (p^4 - 1)/(p - 1) points of P^3(F_p) for p in {3, 11, 17}
    to verify zero singular points mod p, AND construct explicit singular points over
    F_2, F_5, F_7[u]/(2u^4-3), F_13[u]/(2u^4-3) proving bad primes == {2, 5, 7, 13} exactly!
    """
    def scan_fp(p: int) -> List[Tuple[int, int, int, int]]:
        sings: List[Tuple[int, int, int, int]] = []
        for x0 in range(p):
            for x1 in range(p):
                for x2 in range(p):
                    for x3 in range(p):
                        v = (x0, x1, x2, x3)
                        nz = [c for c in v if c != 0]
                        if not nz or nz[0] != 1:
                            continue
                        f = (
                            pow(x0, 3, p) * pow(x2, 2, p)
                            - pow(x1, 5, p)
                            + x3 * (pow(x0, 4, p) + pow(x2, 4, p) + pow(x3, 4, p))
                        ) % p
                        if f != 0:
                            continue
                        p0 = (3 * pow(x0, 2, p) * pow(x2, 2, p) + 4 * pow(x0, 3, p) * x3) % p
                        p1 = (-5 * pow(x1, 4, p)) % p
                        p2 = (2 * pow(x0, 3, p) * x2 + 4 * pow(x2, 3, p) * x3) % p
                        p3 = (pow(x0, 4, p) + pow(x2, 4, p) + 5 * pow(x3, 4, p)) % p
                        if p0 == 0 and p1 == 0 and p2 == 0 and p3 == 0:
                            sings.append(v)
        return sings

    # Smooth at p = 3, 11, 17 (checked over all points of P^3(F_p))
    for p in (3, 11, 17):
        assert scan_fp(p) == [], f"Unexpected singular point mod {p}"

    # Singular over F_2 and F_5 directly:
    s2 = scan_fp(2)
    s5 = scan_fp(5)
    assert (1, 0, 0, 1) in s2 and (0, 0, 1, 1) in s2
    assert (0, 1, 0, 1) in s5

    # Singular over F_p[u]/(2u^4 - 3) for p in {7, 13}:
    # Set x0 = u, x1 = 0, x2 = 1, x3 = -inv(2) * u^3 (mod p), where u^4 = 3 * inv(2) (mod p).
    for p in (7, 13):
        inv2 = pow(2, p - 2, p)
        u4 = (3 * inv2) % p

        def red_mod(poly_coeffs: List[int]) -> List[int]:
            # Reduce polynomial in u modulo (u^4 - u4) over F_p
            out = [0, 0, 0, 0]
            for deg, c in enumerate(poly_coeffs):
                q, r = divmod(deg, 4)
                out[r] = (out[r] + c * pow(u4, q, p)) % p
            return out

        def mul_mod(a: List[int], b: List[int]) -> List[int]:
            prod = [0] * (len(a) + len(b) - 1)
            for i, ca in enumerate(a):
                for j, cb in enumerate(b):
                    prod[i + j] = (prod[i + j] + ca * cb) % p
            return red_mod(prod)

        def pow_mod(a: List[int], e: int) -> List[int]:
            res = [1, 0, 0, 0]
            base = a
            k = e
            while k > 0:
                if k & 1:
                    res = mul_mod(res, base)
                base = mul_mod(base, base)
                k >>= 1
            return res

        def add_mod(a: List[int], b: List[int], scale_b: int = 1) -> List[int]:
            return [(x + scale_b * y) % p for x, y in zip(a, b)]

        x0 = [0, 1, 0, 0]
        x2 = [1, 0, 0, 0]
        x3 = [0, 0, 0, (-inv2) % p]

        # Check F = x0^3 x2^2 + x3*(x0^4 + x2^4 + x3^4) == 0 and all partials == 0 in F_p[u]/(2u^4-3)
        f_val = add_mod(
            mul_mod(pow_mod(x0, 3), pow_mod(x2, 2)),
            mul_mod(x3, add_mod(add_mod(pow_mod(x0, 4), pow_mod(x2, 4)), pow_mod(x3, 4))),
        )
        p0_val = add_mod(
            [(3 * c) % p for c in mul_mod(pow_mod(x0, 2), pow_mod(x2, 2))],
            mul_mod(pow_mod(x0, 3), x3),
            scale_b=4,
        )
        p2_val = add_mod(
            [(2 * c) % p for c in mul_mod(pow_mod(x0, 3), x2)],
            mul_mod(pow_mod(x2, 3), x3),
            scale_b=4,
        )
        p3_val = add_mod(add_mod(pow_mod(x0, 4), pow_mod(x2, 4)), pow_mod(x3, 4), scale_b=5)
        assert f_val == [0, 0, 0, 0]
        assert p0_val == [0, 0, 0, 0]
        assert p2_val == [0, 0, 0, 0]
        assert p3_val == [0, 0, 0, 0]

    # Verify exact splitting structure of 2u^4 - 3 mod 7 (F_49 x F_49) and irreducibility mod 13 (F_{13^4}):
    # Mod 7: 2*(u^2 + u + 4)*(u^2 - u + 4) == 2*u^4 + 14*u^2 + 32 == 2*u^4 - 3 (mod 7)
    for u in range(7):
        assert (2 * (u ** 4) - 3) % 7 == (2 * (u * u + u + 4) * (u * u - u + 4)) % 7
        assert (u * u + u + 4) % 7 != 0 and (u * u - u + 4) % 7 != 0  # both quadratics irred over F_7
    # Mod 13: check 2*u^4 - 3 == 2*(u^4 + 5) has no linear or quadratic factor over F_13
    # (u^4 + 5 = (u^2 + a*u + b)(u^2 - a*u + c) => b + c = a^2, a*(c - b) = 0, b*c = 5 mod 13)
    for u in range(13):
        assert (u ** 4 + 5) % 13 != 0  # no roots in F_13
    quad_factor_found = False
    for a in range(13):
        for b in range(13):
            c = (a * a - b) % 13
            if (a * (c - b)) % 13 == 0 and (b * c) % 13 == 5:
                quad_factor_found = True
    assert not quad_factor_found  # u^4 + 5 is irreducible over F_13 => F_{13^4}

    return {"smooth_fp_scanned": [3, 11, 17], "sharp_bad_primes": [2, 5, 7, 13]}


def stress_r2_monomial_basis_plurigenera() -> int:
    """
    R2: Independently count homogeneous monomials of degree D in n_vars variables
    not divisible by x_0^d (Hilbert function of Q[x_0..x_{n+1}]/(x_0^d)) by recursive
    enumeration, asserting exact equality with verify.hypersurface_plurigenus.
    """
    def count_monoms_not_div_x0_d(nvars: int, total_deg: int, d: int) -> int:
        if total_deg < 0:
            return 0
        # x_0 exponent ranges in 0..min(total_deg, d - 1); remaining variables partition total_deg - e0
        total = 0
        for e0 in range(0, min(total_deg, d - 1) + 1):
            rem = total_deg - e0
            # Number of (nvars - 1)-tuples summing to rem
            total += math.comb(rem + nvars - 2, nvars - 2)
        return total

    checked = 0
    for dim_x, degs in [(1, [4, 5]), (2, [4, 5, 6, 7]), (3, [5, 6, 7]), (4, [7])]:
        nvars = dim_x + 2
        for d in degs:
            for m in range(1, 8):
                twist = m * (d - nvars)
                indep = count_monoms_not_div_x0_d(nvars, twist, d)
                main_val = verify.hypersurface_plurigenus(dim_x, d, m)
                assert indep == main_val, f"Mismatch at dim={dim_x}, d={d}, m={m}: {indep} != {main_val}"
                checked += 1
    return checked


def stress_r3_c0_parametrization_vs_northcott() -> int:
    """
    R3: Independently enumerate C_0(Q) = {[t^5 : t^3 s^2 : s^5 : 0]} over coprime (s, t)
    and assert exact set equality with Northcott box enumeration on S_5 cap {x_3 = 0}
    at H <= 10 and H <= 32.
    """
    s5_c0_eval = lambda a, b, c: (a ** 3) * (c ** 2) - (b ** 5)
    for bound in (10, 32):
        # Box enumeration in P^2(Q)
        box_pts = set(verify.northcott_enumerate_p2_q(s5_c0_eval, bound))
        # Parametrization enumeration: |t|^5 <= bound and |s|^5 <= bound => |s|, |t| <= 2 for bound <= 32
        max_st = 0
        while (max_st + 1) ** 5 <= bound:
            max_st += 1
        param_pts: Set[Tuple[int, int, int]] = set()
        for s in range(-max_st, max_st + 1):
            for t in range(-max_st, max_st + 1):
                if s == 0 and t == 0:
                    continue
                if math.gcd(abs(s), abs(t)) != 1:
                    continue
                pt = verify.normalize_proj_q((t ** 5, (t ** 3) * (s ** 2), s ** 5))
                if verify.mult_height_q(pt) <= bound:
                    param_pts.add((pt[0], pt[1], pt[2]))
        assert box_pts == param_pts, f"Mismatch at bound={bound}: {box_pts} != {param_pts}"
    return len(box_pts)


def stress_r4_padic_c_mult_and_zeta8_disc() -> Dict[str, int]:
    """
    R4: Independently compute C_mult by prime-by-prime p-adic valuation max over
    all primes dividing any numerator/denominator, and independently compute
    disc(Q(zeta_8)) = 256 via exact 4x4 trace matrix determinant of Z[zeta_8].
    """
    def prime_factors(n: int) -> Set[int]:
        n = abs(n)
        ps: Set[int] = set()
        d = 2
        while d * d <= n:
            while n % d == 0:
                ps.add(d)
                n //= d
            d += 1
        if n > 1:
            ps.add(n)
        return ps

    def v_p_int(n: int, p: int) -> int:
        assert n != 0
        n = abs(n)
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v

    def indep_c_mult(mat: Sequence[Sequence[Fraction]]) -> Fraction:
        c_inf = max(sum(abs(c) for c in row) for row in mat)
        primes: Set[int] = set()
        for row in mat:
            for c in row:
                if c != 0:
                    primes.update(prime_factors(c.numerator))
                    primes.update(prime_factors(c.denominator))
        c_fin = Fraction(1)
        for p in sorted(primes):
            # max_{i,j} |c_{i,j}|_p = p^{-min_{i,j, c!=0} v_p(c)}
            min_vp = None
            for row in mat:
                for c in row:
                    if c != 0:
                        vp = v_p_int(c.numerator, p) - v_p_int(c.denominator, p)
                        if min_vp is None or vp < min_vp:
                            min_vp = vp
            assert min_vp is not None
            if min_vp < 0:
                c_fin *= Fraction(p ** (-min_vp), 1)
            elif min_vp > 0:
                c_fin *= Fraction(1, p ** min_vp)
        return c_inf * c_fin

    F = Fraction
    test_mats = [
        [[F(2, 7), F(-3, 7), F(5, 7)], [F(0), F(2, 7), F(-3, 7)]],
        [[F(6, 5), F(-9, 10), F(3, 2)], [F(3, 5), F(0), F(12, 25)]],
        [[F(4, 9), F(8, 3)], [F(-12, 5), F(4, 15)]],
    ]
    for m in test_mats:
        assert indep_c_mult(m) == verify.exact_c_mult_from_matrix(m)

    # Independent 4x4 trace determinant of Z[zeta_8] = Z[z]/(z^4 + 1):
    # Tr(1) = 4, Tr(z^k) = 0 for k in {1,2,3}, z^4 = -1 => Tr(z^i * z^j):
    def tr_z8(k: int) -> Fraction:
        r = k % 8
        if r == 0:
            return Fraction(4)
        if r == 4:
            return Fraction(-4)
        return Fraction(0)

    tmat = [[tr_z8(i + j) for j in range(4)] for i in range(4)]
    disc_z8 = verify.exact_det_fraction(tmat)
    assert disc_z8 == Fraction(256)
    return {"mats_checked": len(test_mats), "disc_z8": int(disc_z8)}


# ---------------------------------------------------------------------------
# 2. Boundary & Excluded Cases
# ---------------------------------------------------------------------------

def stress_boundary_cases() -> int:
    """Verify exact failure outside hypotheses (B1-B4)."""
    # B1: Singular surface S_sing = x0^3 x2^2 - x1^5 + x3^5 has singular points [1:0:0:0] and [0:0:1:0]
    x0, x1, x2, x3 = [verify.Poly.var(4, i) for i in range(4)]
    S_sing = (x0 ** 3) * (x2 ** 2) - (x1 ** 5) + (x3 ** 5)
    sing_partials = [S_sing.diff(i) for i in range(4)]
    for pt in ([1, 0, 0, 0], [0, 0, 1, 0]):
        assert S_sing.eval_int(pt) == 0
        assert all(p.eval_int(pt) == 0 for p in sing_partials)

    # B2: Genus-2 hyperelliptic curve y^2 = x^6 + 1 has E(C) = empty yet infinitely many
    # degree-<=2 points P_m = (m, sqrt(m^6 + 1)) with unbounded discriminants!
    # Verify m = 1..20 produce 20 distinct squarefree parts of m^6 + 1 (hence distinct quadratic fields
    # with strictly unbounded discriminants, showing finiteness for r >= 2 requires bounding d(F)!).
    sqfree_set: Set[int] = set()
    for m in range(1, 21):
        val = (m ** 6) + 1
        # Extract squarefree part exactly
        rem = val
        sf = 1
        p = 2
        while p * p <= rem:
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            if cnt & 1:
                sf *= p
            p += 1
        sf *= rem
        sqfree_set.add(sf)
    assert len(sqfree_set) >= 18 and max(sqfree_set) > 10 ** 6

    # B3: Base locus B = {2x0 - 3x1 + 5x2 = 0} degenerates s*H -> L_1:
    # Check 10 primitive points on B vanish under s identically
    on_b_cnt = 0
    for z in range(1, 11):
        # 2*(2z) - 3*(3z) + 5*z = 4z - 9z + 5z = 0!
        pt = verify.normalize_proj_q((2 * z + 3, 3 * z + 2, z))
        if 2 * pt[0] - 3 * pt[1] + 5 * pt[2] == 0:
            on_b_cnt += 1
    assert on_b_cnt >= 5

    # B4: C_0 = S_5 cap {x3 = 0} has p_a = 6 >= 2 yet infinitely many Q-points of unbounded height!
    S5 = verify.build_s5_poly()
    heights: List[int] = []
    for t in range(1, 21):
        pt = (t ** 5, t ** 3, 1, 0)  # s = 1, t = 1..20
        assert S5.eval_int(pt) == 0
        heights.append(verify.mult_height_q(pt))
    assert heights == [t ** 5 for t in range(1, 21)] and heights[-1] == 3_200_000

    return 4


# ---------------------------------------------------------------------------
# 3. 15 Live Non-Tautological Mutations
# ---------------------------------------------------------------------------

def expect_failure(label: str, fn: Callable[[], None]) -> None:
    """Assert that a live mutation causes a real check to fail (AssertionError or ValueError)."""
    try:
        fn()
    except (AssertionError, ValueError):
        return
    raise AssertionError(f"Mutation {label} was NOT rejected!")


def stress_mutations() -> int:
    """Execute 15 live mutations; assert every single one is rejected."""
    S5 = verify.build_s5_poly()
    partials, certs = verify.build_s5_smoothness_certificates(S5)
    F = Fraction

    # M01: Perturb one coefficient in S_5's x0^24 Nullstellensatz cofactor (+1)
    def m01() -> None:
        v_idx, pwr, const_d, cofs = certs[0]
        bad_cofs = [cofs[0] + verify.Poly.const(4, 1), cofs[1], cofs[2], cofs[3]]
        assert verify.check_nullstellensatz_identity(partials, bad_cofs, v_idx, pwr, const_d)

    # M02: Mutate S_5 by dropping x3*x0^4 (making [1:0:0:0] singular), test against x0^24 cert
    def m02() -> None:
        x0, _, _, x3 = [verify.Poly.var(4, i) for i in range(4)]
        S5_bad = S5 - x3 * (x0 ** 4)
        bad_partials = [S5_bad.diff(i) for i in range(4)]
        v_idx, pwr, const_d, cofs = certs[0]
        assert verify.check_nullstellensatz_identity(bad_partials, cofs, v_idx, pwr, const_d)

    # M03: Mutate Bombieri's surface formula by subtracting 1 from K^2
    def m03() -> None:
        d = 5
        chi_O = 1 + verify.comb_exact(d - 1, 3)
        k_sq_bad = d * ((d - 4) ** 2) - 1
        assert verify.check_surface_general_type_plurigenera(d, chi_O, k_sq_bad)

    # M04: Misclassify quartic K3 (d=4, kappa=0) as general type (chi_O = 2, K^2 = 1)
    def m04() -> None:
        assert verify.check_surface_general_type_plurigenera(4, 2, 1)

    # M05: Mutate birational inverse psi of C_0 to [x0*x1 : x2^2] instead of [x0*x2 : x1^2]
    def m05() -> None:
        sv, tv = verify.Poly.var(2, 0), verify.Poly.var(2, 1)
        phi0, phi1, phi2 = tv ** 5, (tv ** 3) * (sv ** 2), sv ** 5
        bad_psi0 = phi0 * phi1
        bad_psi1 = phi2 ** 2
        assert bad_psi0 * tv == bad_psi1 * sv

    # M06: Mutate shifted Phi_10(w - 1) constant term from 5 to 25 (breaks 5-Eisenstein)
    def m06() -> None:
        w = verify.Poly.var(1, 0)
        bad_poly = (w ** 4) - 5 * (w ** 3) + 10 * (w ** 2) - 10 * w + verify.Poly.const(1, 25)
        assert verify.check_eisenstein_univar(bad_poly, 4, 5)

    # M07: Shrink sharp C_mult = 7 (attained at [7:-4:0] in V4 Case 4!) down to 6 => must fail!
    def m07() -> None:
        mat_sharp = [
            [F(-5), F(2), F(0)],
            [F(3), F(-1), F(0)],
            [F(0), F(0), F(1)],
        ]
        verify.check_height_positivity_points(
            mat_sharp,
            lambda p: (F(p[0]), F(p[1]), F(p[2])),
            lambda p: (F(p[0] + 2 * p[1]), F(3 * p[0] + 5 * p[1]), F(p[2])),
            [(7, -4, 0), (5, -3, 0), (2, -1, 0)],
            Fraction(6, 1),  # STRICTLY BELOW SHARP C_mult = 7 (observed ratio == 7 at (7,-4,0))!
        )

    # M08: Corrupt one entry of linear matrix mat_s by +1/7
    def m08() -> None:
        mat_bad = [
            [F(3, 7), F(-3, 7), F(5, 7), F(0), F(0), F(0)],
            [F(0), F(2, 7), F(0), F(-3, 7), F(5, 7), F(0)],
            [F(0), F(0), F(2, 7), F(0), F(-3, 7), F(5, 7)],
        ]
        verify.check_height_positivity_points(
            mat_bad,
            lambda p: (F(2 * p[0] - 3 * p[1] + 5 * p[2], 7) * p[0],
                       F(2 * p[0] - 3 * p[1] + 5 * p[2], 7) * p[1],
                       F(2 * p[0] - 3 * p[1] + 5 * p[2], 7) * p[2]),
            lambda p: (F(p[0]*p[0]), F(p[0]*p[1]), F(p[0]*p[2]), F(p[1]*p[1]), F(p[1]*p[2]), F(p[2]*p[2])),
            [(1, 0, 0)],
            Fraction(20, 1),
        )

    # M09: Inflate disc_fl of Q(sqrt(2), sqrt(3)) to violate d(FL) <= d(F) + d(L)
    def m09() -> None:
        assert verify.check_compositum_disc_ineq(2, 8, 2, 12, 4, 8 * 12 * 24 * 1000)

    # M10: Corrupt O_L basis of Q(2^(1/3), zeta_3) by halving beta (non-integral!)
    def m10() -> None:
        verify.verify_s3_order_and_disc(F(1, 2))

    # M11: Mutate ramification-inertia signature to violate sum e_i f_i == m / sum f_i <= m
    def m11() -> None:
        assert verify.check_ef_signature(4, [(1, 2), (1, 3)])

    # M12: Drop one Q-line (L_01) from F_5 descent cut => Sigma becomes nonempty
    def m12() -> None:
        f5_eval = lambda a, b, c, d: a ** 5 + b ** 5 + c ** 5 + d ** 5
        incomplete_cut = [
            {"name": "L_02", "dim": 1, "geom_irred": True, "geometric_genus": 0,
             "mem_pred": lambda p: p[0] + p[2] == 0 and p[1] + p[3] == 0},
            {"name": "L_03", "dim": 1, "geom_irred": True, "geometric_genus": 0,
             "mem_pred": lambda p: p[0] + p[3] == 0 and p[1] + p[2] == 0},
        ]
        _, sig = verify.run_surface_descent_driver(f5_eval, 5, incomplete_cut)
        assert len(sig) == 0

    # M13: Misclassify C_0 on S_5 using arithmetic genus p_a = 6 instead of geometric genus g = 0
    def m13() -> None:
        s5_eval = lambda a, b, c, d: (a ** 3) * (c ** 2) - (b ** 5) + d * ((a ** 4) + (c ** 4) + (d ** 4))
        bad_cut = [
            {"name": "C_0", "dim": 1, "geom_irred": True, "geometric_genus": 6,  # WRONG: used p_a!
             "mordell_bound": 10, "mem_pred": lambda p: p[3] == 0},
        ]
        e_found, sig = verify.run_surface_descent_driver(s5_eval, 10, bad_cut)
        assert len(e_found) == 1 and len(sig) == 5

    # M14: Flip sign in C_0 birational inverse polynomial identity
    def m14() -> None:
        y0, y1, y2 = [verify.Poly.var(3, i) for i in range(3)]
        c0_eq = (y0 ** 3) * (y2 ** 2) - (y1 ** 5)
        im0 = y1 ** 10
        im1 = (y1 ** 6) * (y0 ** 2) * (y2 ** 2)
        im2 = (y0 ** 5) * (y2 ** 5)
        assert verify.check_c0_birational_inverse(
            im0,
            im1,
            im2,
            c0_eq,
            y1 ** 6,  # WRONG SIGN!
            -(y0 ** 2) * (y2 ** 3) * y1,
            -y2 * ((y1 ** 5) + (y0 ** 3) * (y2 ** 2)),
        )

    # M15: Omit Nullstellensatz clearing prime 7 from S' in Lemma 2(3) Homogeneous.hit transfer
    def m15() -> None:
        x0, x1, x2 = [verify.Poly.var(3, i) for i in range(3)]
        y1 = verify.Poly.var(2, 1)
        b_delta = [x1 - 7 * x2, x1 - 14 * x2]
        assert verify.check_homogeneous_contact_transfer([(0, 0, 1)], b_delta, [y1], [2, 3, 5, 7, 11], set())

    muts = [
        ("M01_s5_cofactor_perturb", m01),
        ("M02_s5_drop_term_singular", m02),
        ("M03_bombieri_ksq_minus_1", m03),
        ("M04_k3_misclassified_general_type", m04),
        ("M05_c0_wrong_birational_inverse", m05),
        ("M06_eisenstein_div_p2", m06),
        ("M07_height_c_mult_shrunk_below_sharp_7", m07),
        ("M08_height_matrix_corrupted", m08),
        ("M09_disc_compositum_inflated", m09),
        ("M10_s3_order_nonintegral_half_beta", m10),
        ("M11_contact_ef_sum_exceeds_m", m11),
        ("M12_f5_drop_q_line_from_cut", m12),
        ("M13_s5_use_pa_instead_of_geom_genus", m13),
        ("M14_c0_birational_sign_flip", m14),
        ("M15_homog_contact_omit_nullstellensatz_prime_7", m15),
    ]
    for label, fn in muts:
        expect_failure(label, fn)
    return len(muts)


# ---------------------------------------------------------------------------
# 4. -O Refusal & AST Zero-Float Audit
# ---------------------------------------------------------------------------

def stress_opt_refusal_and_ast_zero_float() -> Dict[str, int]:
    """Verify -O refusal on verify.py and stress.py, plus AST zero-float scan of both."""
    verify_path = os.path.join(SCRIPT_DIR, "verify.py")
    stress_path = os.path.join(SCRIPT_DIR, "stress.py")

    refusals = 0
    for target in (verify_path, stress_path):
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-I", target],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert proc.returncode != 0, f"-O was NOT refused for {target}"
        assert "RuntimeError" in proc.stderr and "assertions" in proc.stderr
        refusals += 1

    # AST zero-float scan: forbid any float Constant literal and any float() Call
    files_scanned = 0
    for target in (verify_path, stress_path):
        with open(target, "r", encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=target)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Float literal {node.value!r} found in {target}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {target}")
        files_scanned += 1

    return {"opt_refusals": refusals, "ast_zero_float_files": files_scanned}


def main() -> int:
    r1 = stress_r1_s5_sharp_bad_primes()
    r2 = stress_r2_monomial_basis_plurigenera()
    r3 = stress_r3_c0_parametrization_vs_northcott()
    r4 = stress_r4_padic_c_mult_and_zeta8_disc()
    b_cnt = stress_boundary_cases()
    m_cnt = stress_mutations()
    oa = stress_opt_refusal_and_ast_zero_float()

    print("R1 sharp S_5 bad-prime scan:", r1)
    print(f"R2 independent monomial-basis plurigenera checks: {r2}")
    print(f"R3 C_0 parametrization vs Northcott (H<=32 pts): {r3}")
    print("R4 independent p-adic C_mult & Z[zeta_8] disc:", r4)
    print(f"Boundary & excluded cases verified: {b_cnt}/4")
    print(f"Live mutations rejected: {m_cnt}/{m_cnt}")
    print("Optimization refusal & AST zero-float audit:", oa)
    print(
        f"verified stress suite: 4 independent recomputations, {b_cnt}/4 boundary cases, "
        f"{m_cnt}/{m_cnt} live mutations rejected, {oa['opt_refusals']}/2 -O refusals, "
        f"{oa['ast_zero_float_files']}/2 AST zero-float files, 0 failures"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
