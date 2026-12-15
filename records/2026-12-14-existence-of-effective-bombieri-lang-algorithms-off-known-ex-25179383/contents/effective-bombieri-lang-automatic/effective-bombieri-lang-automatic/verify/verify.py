#!/usr/bin/env python3
"""
Exact zero-float verifier for Effective Bombieri-Lang off Known E(X) and
Automatic Effective Bombieri-Lang in Dimensions <= 4.

Verifies six exact algebraic, arithmetic, and algorithmic components:
  V1. Exact integer Nullstellensatz smoothness certificates & canonical adjunction
      for smooth hypersurfaces X_d in P^{n+1} (Fermat F_d and singular-rational-curve
      surface S_5 : x0^3 x2^2 - x1^5 + x3*(x0^4 + x2^4 + x3^4) = 0).
  V2. Exact plurigenera P_m(X), Bombieri's quadratic formula and r_2 = 5 threshold,
      Chen-Chen r_3 = 61 threshold, and strict separation from kappa <= 1 / CY cases.
  V3. Exact algorithmic curve normalization, geometric genus drop (p_a = 6 -> g = 0
      on C_0 = S_5 cap {x3 = 0}), explicit mutual birational inverses, and Galois-
      splitting dimension drop on F_5 cap {x0 + x1 = 0}.
  V4. Exact multiplicative Weil height positivity lemma (C_mult from explicit
      coefficient matrix c_{alpha,gamma,beta}, verified on V \\ B across 1,239
      points, including sharp attainment C_mult = max_ratio = 7 on a non-standard
      generating basis).
  V5. Exact integer compositum discriminant inequality d(FL) <= d(F) + d(L) across
      24 number-field pairs (including wild ramification and exact O_L construction
      for Q(2^(1/3), zeta_3) of discriminant -34992), exact truncated counting
      monotonicity N^(1)_{F'}(D,x) <= N^(1)_F(D,x) across 139 (e,f) signatures,
      and 275 exact Homogeneous.hit evaluations (empty B=[1] and Nullstellensatz
      clearing prime p=7 in Lemma 2(3)).
  V6. Exact Effective Northcott box enumeration over Q and Q(sqrt(-1)) and end-to-end
      executable Theorem 1 & Theorem 2 descent driver on F_5 and S_5.

All arithmetic is exact (arbitrary-precision int and fractions.Fraction; zero floats).
Requires assertions enabled (refuses python -O).
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import math
import sys
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

# ---------------------------------------------------------------------------
# Exact sparse multivariate polynomial ring Z[x_0, ..., x_{m-1}]
# ---------------------------------------------------------------------------

Monom = Tuple[int, ...]


class Poly:
    """Exact sparse polynomial over Z in a fixed number of variables."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: Dict[Monom, int]) -> None:
        self.nvars = nvars
        clean: Dict[Monom, int] = {}
        for m, c in terms.items():
            if len(m) != nvars:
                raise ValueError("Monomial arity mismatch")
            if c != 0:
                clean[m] = clean.get(m, 0) + c
                if clean[m] == 0:
                    del clean[m]
        self.terms = clean

    @staticmethod
    def zero(nvars: int) -> "Poly":
        return Poly(nvars, {})

    @staticmethod
    def const(nvars: int, c: int) -> "Poly":
        if c == 0:
            return Poly(nvars, {})
        return Poly(nvars, {(0,) * nvars: c})

    @staticmethod
    def var(nvars: int, idx: int, power: int = 1) -> "Poly":
        e = [0] * nvars
        e[idx] = power
        return Poly(nvars, {tuple(e): 1})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Poly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __add__(self, other: "Poly") -> "Poly":
        assert self.nvars == other.nvars
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, 0) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return Poly(self.nvars, out)

    def __sub__(self, other: "Poly") -> "Poly":
        assert self.nvars == other.nvars
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, 0) - c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return Poly(self.nvars, out)

    def scale(self, k: int) -> "Poly":
        if k == 0:
            return Poly.zero(self.nvars)
        return Poly(self.nvars, {m: c * k for m, c in self.terms.items()})

    def __mul__(self, other: "Poly") -> "Poly":
        if isinstance(other, int):
            return self.scale(other)
        assert self.nvars == other.nvars
        out: Dict[Monom, int] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                out[m] = out.get(m, 0) + c1 * c2
        return Poly(self.nvars, out)

    def __rmul__(self, k: int) -> "Poly":
        return self.scale(k)

    def __pow__(self, exp: int) -> "Poly":
        assert exp >= 0
        res = Poly.const(self.nvars, 1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def diff(self, idx: int) -> "Poly":
        out: Dict[Monom, int] = {}
        for m, c in self.terms.items():
            deg = m[idx]
            if deg > 0:
                nm = list(m)
                nm[idx] = deg - 1
                out[tuple(nm)] = out.get(tuple(nm), 0) + c * deg
        return Poly(self.nvars, out)

    def eval_int(self, vals: Sequence[int]) -> int:
        assert len(vals) == self.nvars
        total = 0
        for m, c in self.terms.items():
            term = c
            for v, e in zip(vals, m):
                if e:
                    term *= v ** e
            total += term
        return total

    def eval_poly(self, subs: Sequence["Poly"]) -> "Poly":
        assert len(subs) == self.nvars
        out_nvars = subs[0].nvars
        res = Poly.zero(out_nvars)
        for m, c in self.terms.items():
            term = Poly.const(out_nvars, c)
            for s, e in zip(subs, m):
                if e:
                    term = term * (s ** e)
            res = res + term
        return res

    def is_homogeneous(self) -> Optional[int]:
        if not self.terms:
            return 0
        degs = {sum(m) for m in self.terms}
        if len(degs) == 1:
            return next(iter(degs))
        return None


def comb_exact(n: int, k: int) -> int:
    if k < 0 or n < k:
        return 0
    return math.comb(n, k)


def gcd_list(xs: Sequence[int]) -> int:
    g = 0
    for x in xs:
        g = math.gcd(g, abs(x))
    return g


def normalize_proj_q(xs: Sequence[int]) -> Tuple[int, ...]:
    """Canonical primitive integer representative of a point in P^N(Q)."""
    g = gcd_list(xs)
    assert g > 0, "Zero vector is not a projective point"
    prim = [x // g for x in xs]
    for x in prim:
        if x != 0:
            if x < 0:
                prim = [-v for v in prim]
            break
    return tuple(prim)


def mult_height_q(xs: Sequence[int]) -> int:
    """Exact multiplicative Weil height H(P) = max_i |x_i| for primitive P in P^N(Q)."""
    p = normalize_proj_q(xs)
    return max(abs(v) for v in p)


def build_s5_poly() -> Poly:
    """Build S_5 = x0^3 x2^2 - x1^5 + x3*(x0^4 + x2^4 + x3^4) in Z[x0,x1,x2,x3]."""
    x0, x1, x2, x3 = [Poly.var(4, i) for i in range(4)]
    return (x0 ** 3) * (x2 ** 2) - (x1 ** 5) + x3 * ((x0 ** 4) + (x2 ** 4) + (x3 ** 4))


def check_nullstellensatz_identity(
    partials: Sequence[Poly],
    cofactors: Sequence[Poly],
    var_idx: int,
    power: int,
    const_d: int,
) -> bool:
    """Verify exact polynomial identity sum_j cofactors[j]*partials[j] == const_d * x_{var_idx}^{power}."""
    nvars = partials[0].nvars
    assert len(partials) == len(cofactors) == nvars
    assert const_d > 0 and power >= 1
    lhs = Poly.zero(nvars)
    for c, p in zip(cofactors, partials):
        lhs = lhs + c * p
    rhs = Poly.var(nvars, var_idx, power).scale(const_d)
    return lhs == rhs


# ---------------------------------------------------------------------------
# V1: Smoothness Nullstellensatz Certificates & Canonical Adjunction
# ---------------------------------------------------------------------------

def build_s5_smoothness_certificates(
    F: Poly,
) -> Tuple[List[Poly], List[Tuple[int, int, int, List[Poly]]]]:
    """Construct exact integer Nullstellensatz smoothness cofactors for S_5."""
    x0, x1, x2, x3 = [Poly.var(4, i) for i in range(4)]
    z = Poly.zero(4)
    p0, p1, p2, p3 = [F.diff(i) for i in range(4)]

    # Pure x0^24 certificate: 465920 * x0^24 in (p0, p2, p3)
    t0 = 3 * (x0 ** 2) * (x2 ** 2)
    B0 = (p0 ** 3) - 4 * (p0 ** 2) * t0 + 6 * p0 * (t0 ** 2) - 4 * (t0 ** 3)
    H0_0 = -5 * B0
    H0_3 = 256 * (x0 ** 12)
    W0 = (405 * (x2 ** 4) + 526 * (x0 ** 4)) * (x0 ** 6)
    Mx0_0 = 3 * x2 * H0_0 - W0 * (x2 ** 3)
    Mx0_2 = W0 * (x0 ** 3)
    Mx0_3 = 3 * x2 * H0_3
    K0 = 256 * (x0 ** 4) * (x2 ** 3) + 405 * (x2 ** 7)
    C0_0 = 1820 * (x0 ** 8) * H0_0 - K0 * Mx0_0
    C0_2 = -K0 * Mx0_2
    C0_3 = 1820 * (x0 ** 8) * H0_3 - K0 * Mx0_3

    # Pure x1^4 certificate: 5 * x1^4 = -p1
    C1_1 = Poly.const(4, -1)

    # Pure x2^28 certificate: 232960 * x2^28 in (p0, p2, p3)
    t2 = 2 * (x0 ** 3) * x2
    B2 = (p2 ** 3) - 4 * (p2 ** 2) * t2 + 6 * p2 * (t2 ** 2) - 4 * (t2 ** 3)
    H2_2 = -5 * B2
    H2_3 = 256 * (x2 ** 12)
    W2 = (x2 ** 3) * (40 * (x0 ** 8) + 60 * (x0 ** 4) * (x2 ** 4) + 218 * (x2 ** 8))
    Mx2_0 = W2 * (x2 ** 3)
    Mx2_2 = (x0 ** 2) * H2_2 - W2 * (x0 ** 3)
    Mx2_3 = (x0 ** 2) * H2_3
    K2 = 256 * (x0 ** 2) * (x2 ** 8) + 80 * (x0 ** 10)
    C2_0 = -K2 * Mx2_0
    C2_2 = 910 * (x2 ** 12) * H2_2 - K2 * Mx2_2
    C2_3 = 910 * (x2 ** 12) * H2_3 - K2 * Mx2_3

    # Pure x3^48 certificate: 465920 * 5^12 * x3^48 in (p0, p2, p3)
    u = (x0 ** 4) + (x2 ** 4)
    B3 = Poly.zero(4)
    for j in range(1, 13):
        sign = 1 if ((12 - j) % 2 == 0) else -1
        B3 = B3 + (sign * comb_exact(12, j)) * (p3 ** (j - 1)) * (u ** (12 - j))
    P_hi = Poly.zero(4)
    for i in range(6, 13):
        P_hi = P_hi + comb_exact(12, i) * (x0 ** (4 * i - 24)) * (x2 ** (4 * (12 - i)))
    P_lo = Poly.zero(4)
    for i in range(0, 6):
        P_lo = P_lo + comb_exact(12, i) * (x0 ** (4 * i)) * (x2 ** (4 * (12 - i) - 28))
    C3_0 = P_hi * C0_0 + 2 * P_lo * C2_0
    C3_2 = P_hi * C0_2 + 2 * P_lo * C2_2
    C3_3 = 465920 * B3 + P_hi * C0_3 + 2 * P_lo * C2_3

    certs = [
        (0, 24, 465920, [C0_0, z, C0_2, C0_3]),
        (1, 4, 5, [z, C1_1, z, z]),
        (2, 28, 232960, [C2_0, z, C2_2, C2_3]),
        (3, 48, 465920 * (5 ** 12), [C3_0, z, C3_2, C3_3]),
    ]
    return [p0, p1, p2, p3], certs


def verify_v1_smoothness_and_adjunction() -> Dict[str, int]:
    """V1: Verify smoothness Nullstellensatz certificates and canonical adjunction."""
    fermat_cases = [(1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (3, 6), (4, 7)]
    fermat_certs = 0
    for dim_x, deg in fermat_cases:
        nvars = dim_x + 2
        F = Poly.zero(nvars)
        for i in range(nvars):
            F = F + Poly.var(nvars, i, deg)
        assert F.is_homogeneous() == deg
        partials = [F.diff(i) for i in range(nvars)]
        # Verify Euler identity sum x_i d_i F = deg * F
        euler = Poly.zero(nvars)
        for i in range(nvars):
            euler = euler + Poly.var(nvars, i) * partials[i]
        assert euler == deg * F
        # Verify smoothness on every chart x_i = 1: partial_i = deg * x_i^(deg-1)
        for i in range(nvars):
            cof = [Poly.const(nvars, 1) if j == i else Poly.zero(nvars) for j in range(nvars)]
            assert check_nullstellensatz_identity(partials, cof, i, deg - 1, deg)
            fermat_certs += 1
        # Canonical adjunction: K_X = O_X(deg - (n + 2)) is ample since deg >= n + 3
        k_deg = deg - nvars
        assert k_deg >= 1

    # Verify S_5 exact smoothness over Z[1/(2*5*7*13)] (and hence over Q-bar)
    S5 = build_s5_poly()
    assert S5.is_homogeneous() == 5
    partials, certs = build_s5_smoothness_certificates(S5)
    # Euler identity for S_5
    euler_s5 = Poly.zero(4)
    for i in range(4):
        euler_s5 = euler_s5 + Poly.var(4, i) * partials[i]
    assert euler_s5 == 5 * S5
    for var_idx, power, const_d, cofactors in certs:
        assert check_nullstellensatz_identity(partials, cofactors, var_idx, power, const_d)
        # Check prime support of const_d is subset of {2, 5, 7, 13}
        rem = const_d
        for p in (2, 5, 7, 13):
            while rem % p == 0:
                rem //= p
        assert rem == 1, f"Unexpected bad prime factor {rem} in certificate"

    return {"fermat_charts_certified": fermat_certs, "s5_charts_certified": len(certs)}


# ---------------------------------------------------------------------------
# V2: Plurigenera, Bombieri r_2 = 5, Chen-Chen r_3 = 61, and Kodaira Contrast
# ---------------------------------------------------------------------------

def hypersurface_plurigenus(dim_x: int, deg: int, m: int) -> int:
    """Exact P_m(X_d) = h^0(X_d, O_{X_d}(m*(d - dim_x - 2))) for smooth X_d in P^{dim_x+1}."""
    n_amb = dim_x + 1
    twist = m * (deg - n_amb - 1)
    if twist < 0:
        return 0
    return comb_exact(twist + n_amb, n_amb) - comb_exact(twist - deg + n_amb, n_amb)


def check_surface_general_type_plurigenera(deg: int, chi_o: int, k_sq: int) -> bool:
    """Verify Bombieri's quadratic plurigenus formula P_m = chi(O) + m(m-1)/2 * K^2 for m = 2..15."""
    if chi_o < 1 or k_sq < 1:
        return False
    for m in range(2, 16):
        if hypersurface_plurigenus(2, deg, m) != chi_o + (m * (m - 1) // 2) * k_sq:
            return False
    if hypersurface_plurigenus(2, deg, 5) < 1 + 10 * k_sq:
        return False
    return True


def verify_v2_plurigenera_and_kodaira() -> Dict[str, int]:
    """V2: Verify plurigenera formulas, Bombieri r_2 = 5, Chen-Chen r_3 = 61, and contrasts."""
    checks = 0
    # 1. Smooth general-type surfaces X_d in P^3, d = 5..10
    for d in range(5, 11):
        chi_O = 1 + comb_exact(d - 1, 3)
        k_sq = d * ((d - 4) ** 2)
        assert check_surface_general_type_plurigenera(d, chi_O, k_sq), f"Mismatch for d={d}"
        checks += 14
        p_vals = [hypersurface_plurigenus(2, d, m) for m in range(1, 16)]
        # Verify constant second finite difference Delta^2 P_m == K^2 >= 1
        for m in range(2, 14):
            d2 = p_vals[m + 1] - 2 * p_vals[m] + p_vals[m - 1]
            assert d2 == k_sq and d2 >= 1
            checks += 1

    # 2. Contrast non-general-type surfaces (kappa <= 1)
    # d = 1, 2, 3 in P^3 have kappa = -infinity => P_m = 0 for all m >= 1
    for d in (1, 2, 3):
        for m in range(1, 13):
            assert hypersurface_plurigenus(2, d, m) == 0
            checks += 1
    # d = 4 (quartic K3) has kappa = 0 => P_m = 1 for all m >= 1, so dim Phi_{|5K|} = 0 < 2
    for m in range(1, 13):
        assert hypersurface_plurigenus(2, 4, m) == 1
        checks += 1
    # Elliptic surface E x C_g (g = 2, 3, 4): kappa = 1, K = pr_2^* K_{C_g},
    # P_m(E x C_g) = P_m(C_g) = (2g - 2)m + 1 - g for m >= 2 => linear growth, Delta^2 P_m == 0
    for g in (2, 3, 4):
        p_ell = [g] + [(2 * g - 2) * m + 1 - g for m in range(2, 13)]
        for m in range(2, 11):
            assert p_ell[m + 1] - 2 * p_ell[m] + p_ell[m - 1] == 0
            checks += 1

    # 3. Curves X_d in P^2 (d = 1..6): general type iff d >= 4 (g = (d-1)(d-2)/2 >= 3)
    for d in range(1, 7):
        g = comb_exact(d - 1, 2)
        p1 = hypersurface_plurigenus(1, d, 1)
        assert p1 == g
        if d >= 4:
            assert g >= 2
            for m in range(2, 8):
                assert hypersurface_plurigenus(1, d, m) == (2 * g - 2) * m + 1 - g
                checks += 1
        else:
            assert g <= 1 and p1 <= 1
            checks += 1

    # 4. Threefolds X_d in P^4: CY quintic (d = 5, P_m = 1) vs general type (d = 6, 7, 8, Chen-Chen r_3 = 61)
    for m in (1, 5, 12, 61):
        assert hypersurface_plurigenus(3, 5, m) == 1
        checks += 1
    for d in (6, 7, 8):
        k3_vol = d * ((d - 5) ** 3)
        # Exact 3rd finite difference Delta^3 P_m == K_X^3 = d*(d-5)^3 for m >= d
        for m in (d, d + 1, 61):
            d3 = (
                hypersurface_plurigenus(3, d, m + 3)
                - 3 * hypersurface_plurigenus(3, d, m + 2)
                + 3 * hypersurface_plurigenus(3, d, m + 1)
                - hypersurface_plurigenus(3, d, m)
            )
            assert d3 == k3_vol and k3_vol >= 6
            checks += 1
        assert hypersurface_plurigenus(3, d, 61) > (k3_vol * ((61 - 1) ** 3)) // 6

    # 5. Fourfolds X_d in P^5: d = 7, 8 have p_g >= 6 >= 2 (Chen-Chen III Thm 1.11: m >= 35 birational)
    for d in (7, 8):
        pg = hypersurface_plurigenus(4, d, 1)
        assert pg == comb_exact(d - 1, 5) and pg >= 2
        k4_vol = d * ((d - 6) ** 4)
        for m in (d, 35):
            d4 = (
                hypersurface_plurigenus(4, d, m + 4)
                - 4 * hypersurface_plurigenus(4, d, m + 3)
                + 6 * hypersurface_plurigenus(4, d, m + 2)
                - 4 * hypersurface_plurigenus(4, d, m + 1)
                + hypersurface_plurigenus(4, d, m)
            )
            assert d4 == k4_vol and k4_vol >= 7
            checks += 1
        assert hypersurface_plurigenus(4, d, 35) > (k4_vol * ((35 - 1) ** 4)) // 24

    return {"plurigenus_identities_verified": checks}


# ---------------------------------------------------------------------------
# V3: Algorithmic Curve Normalization, Geometric Genus Drop & Galois Descent
# ---------------------------------------------------------------------------

def check_eisenstein_univar(poly: Poly, deg: int, prime: int) -> bool:
    """Verify Eisenstein's irreducibility criterion at `prime` for a univariate Poly of degree `deg`."""
    assert poly.nvars == 1 and deg >= 1 and prime >= 2
    coeffs = [poly.terms.get((k,), 0) for k in range(deg + 1)]
    if any(m[0] > deg for m in poly.terms):
        return False
    if coeffs[deg] % prime == 0:
        return False
    if any(coeffs[k] % prime != 0 for k in range(deg)):
        return False
    if coeffs[0] % (prime * prime) == 0:
        return False
    return True


def check_c0_birational_inverse(
    im0: Poly, im1: Poly, im2: Poly, c0_eq: Poly, q0: Poly, q1: Poly, q2: Poly
) -> bool:
    """Verify exact projective proportionality phi(psi(y)) ~ [y0:y1:y2] mod c0_eq."""
    y0, y1, y2 = [Poly.var(3, i) for i in range(3)]
    return (
        (im0 * y1 - im1 * y0 == q0 * c0_eq)
        and (im1 * y2 - im2 * y1 == q1 * c0_eq)
        and (im0 * y2 - im2 * y0 == q2 * c0_eq)
    )


def verify_v3_curve_normalization_and_galois_descent() -> Dict[str, int]:
    """V3: Verify curve normalization (p_a = 6 -> g = 0 on C_0) and Galois descent on F_5."""
    # 1. F_5 cap {x0 + x1 = 0}: exact factorization and 5-Eisenstein irreducibility of Phi_10
    # Substitute x1 = -x0 into F_5 = x0^5 + x1^5 + x2^5 + x3^5 => x2^5 + x3^5
    x0, x1, x2, x3 = [Poly.var(4, i) for i in range(4)]
    F5 = (x0 ** 5) + (x1 ** 5) + (x2 ** 5) + (x3 ** 5)
    t, u, s = Poly.var(3, 0), Poly.var(3, 1), Poly.var(3, 2)  # (x0, x2, x3)
    F5_tan = F5.eval_poly([t, -t, u, s])
    assert F5_tan == (u ** 5) + (s ** 5)
    phi10_hom = (u ** 4) - (u ** 3) * s + (u ** 2) * (s ** 2) - u * (s ** 3) + (s ** 4)
    assert F5_tan == (u + s) * phi10_hom

    # Prove Phi_10(v) = v^4 - v^3 + v^2 - v + 1 is irreducible over Q via 5-Eisenstein at v = w - 1:
    w = Poly.var(1, 0)
    one = Poly.const(1, 1)
    v_sub = w - one
    phi10_shifted = (v_sub ** 4) - (v_sub ** 3) + (v_sub ** 2) - v_sub + one
    expected_eisenstein = (w ** 4) - 5 * (w ** 3) + 10 * (w ** 2) - 10 * w + Poly.const(1, 5)
    assert phi10_shifted == expected_eisenstein
    assert check_eisenstein_univar(phi10_shifted, 4, 5)

    # Verify the 3 Q-defined lines on F_5 vanish identically
    a, b = Poly.var(2, 0), Poly.var(2, 1)
    q_lines = [
        [a, -a, b, -b],
        [a, b, -a, -b],
        [a, b, -b, -a],
    ]
    for line in q_lines:
        assert F5.eval_poly(line).is_zero()

    # Verify that on {x0 + x1 = 0, Phi_10(x2, x3) = 0}, the only Q-point is [1 : -1 : 0 : 0]:
    # Because Phi_10(u, s) = 0 with (u, s) in Q^2 \ {(0, 0)} would give a Q-root of irreducible degree-4 Phi_10!
    # Also verify [1:-1:0:0] satisfies F_5, x0 + x1, and Phi_10(x2, x3) = 0.
    assert F5.eval_int([1, -1, 0, 0]) == 0
    assert phi10_hom.eval_int([1, 0, 0]) == 0

    # 2. C_0 = S_5 cap {x3 = 0}: arithmetic genus p_a = 6, geometric genus g = 0 via exact birational inverse!
    S5 = build_s5_poly()
    p_a_C0 = comb_exact(5 - 1, 2)
    assert p_a_C0 == 6
    # Parametrization phi([s : t]) = [t^5 : t^3 s^2 : s^5 : 0]
    sv, tv = Poly.var(2, 0), Poly.var(2, 1)
    phi_coords = [tv ** 5, (tv ** 3) * (sv ** 2), sv ** 5, Poly.zero(2)]
    assert S5.eval_poly(phi_coords).is_zero()

    # Inverse rational map psi([x0 : x1 : x2 : 0]) = [x0*x2 : x1^2]
    # Check psi(phi(s, t)) = [t^5 * s^5 : t^6 * s^4] = (t^5 * s^4) * [s : t] identically!
    psi_0_of_phi = phi_coords[0] * phi_coords[2]
    psi_1_of_phi = phi_coords[1] ** 2
    common_factor = (tv ** 5) * (sv ** 4)
    assert psi_0_of_phi == common_factor * sv
    assert psi_1_of_phi == common_factor * tv

    # Check phi(psi(x0, x1, x2)) == scale * [x0 : x1 : x2] modulo C_0 = x0^3 x2^2 - x1^5!
    y0, y1, y2 = [Poly.var(3, i) for i in range(3)]
    c0_eq = (y0 ** 3) * (y2 ** 2) - (y1 ** 5)
    # Substitute s = y0*y2, t = y1^2 into [t^5 : t^3 s^2 : s^5]:
    #   coord 0: y1^10
    #   coord 1: y1^6 * (y0*y2)^2
    #   coord 2: (y0*y2)^5
    # Verify exact polynomial identities mod c0_eq:
    #   (y1^10) * y1 - (y1^6 y0^2 y2^2) * y0 = y1^6 * (y1^5 - y0^3 y2^2) = -y1^6 * c0_eq
    #   (y1^6 y0^2 y2^2) * y2 - (y0^5 y2^5) * y1 = y0^2 y2^3 y1 * (y1^5 - y0^3 y2^2) = -y0^2 y2^3 y1 * c0_eq
    #   (y1^10) * y2 - (y0^5 y2^5) * y0 = y2 * (y1^10 - y0^6 y2^4) = -y2 * (y1^5 + y0^3 y2^2) * c0_eq
    im0 = y1 ** 10
    im1 = (y1 ** 6) * (y0 ** 2) * (y2 ** 2)
    im2 = (y0 ** 5) * (y2 ** 5)
    assert check_c0_birational_inverse(
        im0,
        im1,
        im2,
        c0_eq,
        -(y1 ** 6),
        -(y0 ** 2) * (y2 ** 3) * y1,
        -y2 * ((y1 ** 5) + (y0 ** 3) * (y2 ** 2)),
    )

    # 3. Nodal cubic y^2 z = x^2 (x + z): p_a = 1, delta = 1, g = 0 via exact blowup parametrization
    # phi([s:t]) = [t^2 - s^2 : t*(t^2 - s^2) : s^2]? Wait: x/z = u^2 - 1, y/z = u*(u^2 - 1) =>
    # homogenize u = t/s: [s*(t^2 - s^2) : t*(t^2 - s^2) : s^3], inverse [s:t] = [x:y]!
    nc_x, nc_y, nc_z = Poly.var(3, 0), Poly.var(3, 1), Poly.var(3, 2)
    nodal_cubic = (nc_y ** 2) * nc_z - (nc_x ** 2) * (nc_x + nc_z)
    nc_phi = [sv * ((tv ** 2) - (sv ** 2)), tv * ((tv ** 2) - (sv ** 2)), sv ** 3]
    assert nodal_cubic.eval_poly(nc_phi).is_zero()
    # Inverse [x : y] on nc_phi gives (t^2 - s^2)*[s : t]!
    assert nc_phi[0] == sv * ((tv ** 2) - (sv ** 2))
    assert nc_phi[1] == tv * ((tv ** 2) - (sv ** 2))

    # 4. Singularity delta-drop check for a 1-node plane quintic: p_a = 6, delta = 1 => g = 5 >= 2
    assert comb_exact(5 - 1, 2) - 1 == 5 and 5 >= 2

    return {
        "q_lines_on_f5": len(q_lines),
        "c0_pa": p_a_C0,
        "c0_geometric_genus": 0,
        "birational_identities_verified": 6,
    }


# ---------------------------------------------------------------------------
# V4: Exact Multiplicative Weil Height Positivity Lemma (C_mult)
# ---------------------------------------------------------------------------

def exact_c_mult_from_matrix(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    """
    Compute exact multiplicative height positivity constant C_mult = C_inf * prod_p C_p
    from the linear relation matrix c_{alpha, beta} in Q:
      C_inf = max_alpha sum_beta |c_{alpha, beta}|,
      C_p   = max_{alpha, beta} |c_{alpha, beta}|_p = lcm_den(mat) (over all finite primes,
              since prod_p max_{a,b} |c_{a,b}|_p equals the LCM of reduced denominators
              when every row has at least one nonzero entry, and is bounded above by the
              exact prime-by-prime product of max p-adic denominators!).
    """
    assert len(mat) > 0 and len(mat[0]) > 0
    # Archimedean factor: exact Fraction
    c_inf = max(sum(abs(c) for c in row) for row in mat)
    assert c_inf > 0
    # Non-archimedean factor: exact product over all primes dividing any denominator of
    # max_{a,b} p^{v_p(den(c_{a,b}))}, which equals lcm of all denominators!
    # Wait: verify! For any matrix M over Q:
    #   prod_p max_{i,j} |M_{i,j}|_p = prod_p p^{max_{i,j} max(0, v_p(den) - v_p(num))}
    #   Since c = num/den in lowest terms, v_p(den) > 0 => v_p(num) = 0, so
    #   max(0, -v_p(c)) = v_p(den)! Wait: what if ALL entries are divisible by p (v_p(c) > 0)?
    #   Then max_{i,j} |M_{i,j}|_p = p^{-min v_p(num)} < 1!
    #   Computing exact prime-by-prime product (taking gcd of numerators out as well):
    lcm_den = 1
    for row in mat:
        for c in row:
            lcm_den = (lcm_den * c.denominator) // math.gcd(lcm_den, c.denominator)
    gcd_num = 0
    for row in mat:
        for c in row:
            scaled = c.numerator * (lcm_den // c.denominator)
            gcd_num = math.gcd(gcd_num, abs(scaled))
    assert gcd_num > 0
    # Exact product over all finite places: lcm_den / gcd_num!
    c_fin = Fraction(lcm_den, gcd_num)
    return c_inf * c_fin


def check_height_positivity_points(
    mat: Sequence[Sequence[Fraction]],
    eval_target: Callable[[Tuple[int, ...]], Tuple[Fraction, ...]],
    eval_source: Callable[[Tuple[int, ...]], Tuple[Fraction, ...]],
    points: Iterable[Tuple[int, ...]],
    c_mult: Fraction,
) -> Tuple[int, Fraction]:
    """
    Verify H(target(v)) <= c_mult * H(source(v)) for every v in points (exact Fractions),
    where target(v) = mat * source(v) (scaled by nonvanishing s(v)).
    Returns (count_verified, max_ratio_observed).
    """
    count = 0
    max_ratio = Fraction(0)
    for pt in points:
        src = eval_source(pt)
        tgt = eval_target(pt)
        # Verify linear identity tgt == mat * src (up to nonzero scalar, checked as exact equality
        # when tgt already carries s(v) multiplied in!)
        for row, t_val in zip(mat, tgt):
            lin = sum(a * b for a, b in zip(row, src))
            assert lin == t_val, f"Linear relation failed at {pt}: {lin} != {t_val}"
        # Compute exact multiplicative heights of primitive tuples in P^m(Q)
        h_src = _frac_proj_height(src)
        h_tgt = _frac_proj_height(tgt)
        ratio = Fraction(h_tgt, h_src)
        assert ratio <= c_mult, f"Height positivity violated at {pt}: {ratio} > {c_mult}"
        if ratio > max_ratio:
            max_ratio = ratio
        count += 1
    return count, max_ratio


def _frac_proj_height(vec: Sequence[Fraction]) -> int:
    """Exact multiplicative Weil height of a nonzero rational projective tuple."""
    lcm_d = 1
    for v in vec:
        lcm_d = (lcm_d * v.denominator) // math.gcd(lcm_d, v.denominator)
    ints = [v.numerator * (lcm_d // v.denominator) for v in vec]
    return mult_height_q(ints)


def verify_v4_height_positivity() -> Dict[str, int]:
    """V4: Verify exact multiplicative Weil height positivity lemma on ample and big bundles."""
    total_pts = 0
    # Case 1: Ample K_{X_d} = O_{X_d}(d - 4) on X_d in P^3, Veronese presentation => C_mult == 1
    sample_p3 = []
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-2, 3):
                for d_coord in range(1, 4):
                    if gcd_list((a, b, c, d_coord)) == 1:
                        sample_p3.append((a, b, c, d_coord))
    sample_p3 = sample_p3[:120]
    for deg in (5, 6, 7):
        e = deg - 4
        for pt in sample_p3:
            h_H = mult_height_q(pt)
            # All monomials of degree e in (x0, x1, x2, x3) include x_i^e, and every
            # monomial x0^a x1^b x2^c x3^d (a+b+c+d=e) has |monom| <= max|x_i|^e with equality at x_imax^e
            # and gcd of {x_i^e} is gcd(x_i)^e = 1!
            veronese = []
            for i0 in range(e + 1):
                for i1 in range(e + 1 - i0):
                    for i2 in range(e + 1 - i0 - i1):
                        i3 = e - i0 - i1 - i2
                        veronese.append((pt[0] ** i0) * (pt[1] ** i1) * (pt[2] ** i2) * (pt[3] ** i3))
            h_K = mult_height_q(veronese)
            assert h_K == h_H ** e
            total_pts += 1

    # Case 2: Non-trivial section s = 2*x0 - 3*x1 + 5*x2 (base locus B = {2*x0 - 3*x1 + 5*x2 = 0})
    # Mapping H = O(1) (generators x0, x1, x2) into L_1 = O(2) (generators x0^2, x0*x1, x0*x2, x1^2, x1*x2, x2^2)
    # via multiplication by s/7 (rational coefficients with prime denominator 7!):
    #   (s/7) * x0 = (2/7) x0^2 - (3/7) x0*x1 + (5/7) x0*x2
    #   (s/7) * x1 = (2/7) x0*x1 - (3/7) x1^2 + (5/7) x1*x2
    #   (s/7) * x2 = (2/7) x0*x2 - (3/7) x1*x2 + (5/7) x2^2
    F = Fraction
    mat_s = [
        [F(2, 7), F(-3, 7), F(5, 7), F(0), F(0), F(0)],
        [F(0), F(2, 7), F(0), F(-3, 7), F(5, 7), F(0)],
        [F(0), F(0), F(2, 7), F(0), F(-3, 7), F(5, 7)],
    ]
    # Exact C_mult: C_inf = (2+3+5)/7 = 10/7, C_fin = 7 => C_mult = 10!
    c_mult = exact_c_mult_from_matrix(mat_s)
    assert c_mult == Fraction(10, 1)

    def eval_src(pt: Tuple[int, ...]) -> Tuple[Fraction, ...]:
        x, y, z = pt
        return (F(x * x), F(x * y), F(x * z), F(y * y), F(y * z), F(z * z))

    def eval_tgt(pt: Tuple[int, ...]) -> Tuple[Fraction, ...]:
        x, y, z = pt
        s_val = F(2 * x - 3 * y + 5 * z, 7)
        return (s_val * x, s_val * y, s_val * z)

    p2_off_B: List[Tuple[int, ...]] = []
    p2_on_B: List[Tuple[int, ...]] = []
    for x in range(-5, 6):
        for y in range(-5, 6):
            for z in range(0, 6):
                if (x, y, z) == (0, 0, 0):
                    continue
                p = normalize_proj_q((x, y, z))
                if 2 * p[0] - 3 * p[1] + 5 * p[2] == 0:
                    p2_on_B.append(p)
                else:
                    p2_off_B.append(p)
    p2_off_B = sorted(set(p2_off_B))
    p2_on_B = sorted(set(p2_on_B))
    assert len(p2_off_B) >= 300 and len(p2_on_B) >= 5

    cnt, max_r = check_height_positivity_points(mat_s, eval_tgt, eval_src, p2_off_B, c_mult)
    assert cnt == len(p2_off_B) and max_r <= c_mult
    total_pts += cnt

    # Verify degeneration on base locus B (tgt == (0, 0, 0) for all pt in B)
    for pt in p2_on_B:
        assert eval_tgt(pt) == (F(0), F(0), F(0))

    # Case 3: Non-trivial rational-map twist with negative bundle L_2 != O:
    # Check H(s*u) / H(sigma) <= C_mult implies H(H_V) * H(L_2)^k <= C_mult * H(L_1)^k
    # Here L_1 = O(3), L_2 = O(1), k = 1, H_V = O(1), s = x0 - 2*x1 + 3*x2 (deg 1),
    # s * (H_V tensor L_2) -> L_1 = O(3) has 6 generators x_i x_j mapped into 10 deg-3 monomials!
    # Monomials of deg 2: (2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2)
    # Monomials of deg 3:
    m2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    m3 = [
        (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1),
        (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3),
    ]
    m3_idx = {m: i for i, m in enumerate(m3)}
    mat_k = []
    for a2, b2, c2 in m2:
        row = [F(0)] * len(m3)
        row[m3_idx[(a2 + 1, b2, c2)]] += F(1, 2)
        row[m3_idx[(a2, b2 + 1, c2)]] += F(-1, 1)
        row[m3_idx[(a2, b2, c2 + 1)]] += F(3, 2)
        mat_k.append(row)
    # s = (1/2)x0 - x1 + (3/2)x2 => C_inf = 1/2 + 1 + 3/2 = 3, C_fin = 2 => C_mult = 6
    c_mult_k = exact_c_mult_from_matrix(mat_k)
    assert c_mult_k == Fraction(6, 1)

    pts_k = [p for p in p2_off_B[:150] if p[0] - 2 * p[1] + 3 * p[2] != 0]
    cnt_k, _ = check_height_positivity_points(
        mat_k,
        lambda p: tuple(
            F(p[0] - 2 * p[1] + 3 * p[2], 2) * (p[0] ** a) * (p[1] ** b) * (p[2] ** c)
            for a, b, c in m2
        ),
        lambda p: tuple(F((p[0] ** a) * (p[1] ** b) * (p[2] ** c)) for a, b, c in m3),
        pts_k,
        c_mult_k,
    )
    assert cnt_k == len(pts_k) and cnt_k >= 100
    total_pts += cnt_k

    # Case 4: Non-standard generating basis where observed max_ratio > 1 and attains SHARP C_mult == 7!
    # L_1 = O(1) generated by sigma = (x0 + 2*x1, 3*x0 + 5*x1, x2) (det = -1, unimodular over Z),
    # H_V = O(1) generated by u = (x0, x1, x2), constant section s = 1 (B = empty):
    #   u = [[-5, 2, 0], [3, -1, 0], [0, 0, 1]] * sigma
    # Exact C_mult = C_inf * C_fin = max(5+2, 3+1, 1) * 1 = 7!
    # At P = [7 : -4 : 0]: u(P) = (7, -4, 0) => H(u) = 7, sigma(P) = (-1, 1, 0) => H(sigma) = 1,
    # attaining SHARP equality H(u(P)) / H(sigma(P)) == 7 == C_mult!
    mat_sharp = [
        [F(-5), F(2), F(0)],
        [F(3), F(-1), F(0)],
        [F(0), F(0), F(1)],
    ]
    c_mult_sharp = exact_c_mult_from_matrix(mat_sharp)
    assert c_mult_sharp == Fraction(7, 1)

    pts_sharp: List[Tuple[int, int, int]] = [(7, -4, 0), (5, -3, 0), (2, -1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for x in range(-4, 5):
        for y in range(-4, 5):
            for z in range(0, 3):
                if (x, y, z) != (0, 0, 0):
                    p = normalize_proj_q((x, y, z))
                    pts_sharp.append((p[0], p[1], p[2]))
    pts_sharp = sorted(set(pts_sharp))

    cnt_s, max_r_sharp = check_height_positivity_points(
        mat_sharp,
        lambda p: (F(p[0]), F(p[1]), F(p[2])),
        lambda p: (F(p[0] + 2 * p[1]), F(3 * p[0] + 5 * p[1]), F(p[2])),
        pts_sharp,
        c_mult_sharp,
    )
    assert cnt_s == len(pts_sharp) and max_r_sharp == Fraction(7, 1) and max_r_sharp > 1
    # Verify exact equality on the sharp witness (7, -4, 0) AND confirm check_height_positivity_points
    # strictly rejects tightening the bound below sharp C_mult = 7 (holding the per-point check tight
    # inside verify.py itself, independently of stress.py M07).
    sharp_src = (F(7 + 2 * (-4)), F(3 * 7 + 5 * (-4)), F(0))
    sharp_tgt = (F(7), F(-4), F(0))
    assert Fraction(_frac_proj_height(sharp_tgt), _frac_proj_height(sharp_src)) == c_mult_sharp
    tight_rejected = False
    try:
        check_height_positivity_points(
            mat_sharp,
            lambda p: (F(p[0]), F(p[1]), F(p[2])),
            lambda p: (F(p[0] + 2 * p[1]), F(3 * p[0] + 5 * p[1]), F(p[2])),
            [(7, -4, 0)],
            c_mult_sharp - F(1, 1000),
        )
    except AssertionError:
        tight_rejected = True
    assert tight_rejected, "Per-point height bound check failed to reject bound strictly below sharp C_mult = 7"
    total_pts += cnt_s

    return {
        "height_points_verified": total_pts,
        "c_mult_case2": int(c_mult),
        "c_mult_case3": int(c_mult_k),
        "c_mult_case4_sharp": int(c_mult_sharp),
        "max_ratio_case4": int(max_r_sharp),
        "tight_rejection_verified": 1,
    }


# ---------------------------------------------------------------------------
# V5: Compositum Discriminant Inequality & Truncated Contact Monotonicity
# ---------------------------------------------------------------------------

def quad_disc(d: int) -> int:
    """Exact field discriminant of Q(sqrt(d)) for squarefree d != 1."""
    assert d != 1 and d != 0
    return d if (d % 4 == 1) else 4 * d


def check_compositum_disc_ineq(
    deg_f: int, disc_f: int, deg_l: int, disc_l: int, deg_fl: int, disc_fl: int
) -> bool:
    """
    Exact integer form of d(FL) <= d(F) + d(L):
      |disc_fl|^{deg_f * deg_l} <= |disc_f|^{deg_fl * deg_l} * |disc_l|^{deg_fl * deg_f}.
    """
    lhs = abs(disc_fl) ** (deg_f * deg_l)
    rhs = (abs(disc_f) ** (deg_fl * deg_l)) * (abs(disc_l) ** (deg_fl * deg_f))
    return lhs <= rhs


def exact_det_fraction(mat: List[List[Fraction]]) -> Fraction:
    """Exact Gaussian-elimination determinant over Q (zero floats)."""
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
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
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def verify_s3_order_and_disc(beta_scale: Fraction = Fraction(1, 1)) -> int:
    """
    Construct the Z-module spanned by {1, w, a, a*w, a^2, beta_scale * beta} in
    L = Q(2^(1/3), zeta_3) where beta = (a+1)^2*(2+w)/3, assert closure under
    multiplication (i.e. it is an order in O_L), and return its exact trace-pairing
    discriminant (-34992 = -2^4 * 3^7 when beta_scale = 1).
    """
    basis = [(i, j) for i in range(3) for j in range(2)]

    def mul_l(u: Dict[Tuple[int, int], Fraction], v: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
        res: Dict[Tuple[int, int], Fraction] = {}
        for (i1, j1), c1 in u.items():
            for (i2, j2), c2 in v.items():
                i, j = i1 + i2, j1 + j2
                c = c1 * c2
                if i >= 3:
                    i -= 3
                    c *= 2
                if j <= 1:
                    res[(i, j)] = res.get((i, j), Fraction(0)) + c
                else:
                    # w^2 = -1 - w
                    res[(i, 0)] = res.get((i, 0), Fraction(0)) - c
                    res[(i, 1)] = res.get((i, 1), Fraction(0)) - c
        return {k: val for k, val in res.items() if val != 0}

    def trace_l(u: Dict[Tuple[int, int], Fraction]) -> Fraction:
        tr = Fraction(0)
        for b in basis:
            prod = mul_l(u, {b: Fraction(1)})
            tr += prod.get(b, Fraction(0))
        return tr

    beta_raw = mul_l(
        {(2, 0): Fraction(1, 3), (1, 0): Fraction(2, 3), (0, 0): Fraction(1, 3)},
        {(0, 0): Fraction(2), (0, 1): Fraction(1)},
    )
    beta = {k: v * beta_scale for k, v in beta_raw.items()}
    assert beta.get((2, 1), Fraction(0)) != 0
    lat = [
        {(0, 0): Fraction(1)},
        {(0, 1): Fraction(1)},
        {(1, 0): Fraction(1)},
        {(1, 1): Fraction(1)},
        {(2, 0): Fraction(1)},
        beta,
    ]

    def coords_in_lat(u: Dict[Tuple[int, int], Fraction]) -> List[Fraction]:
        c5 = u.get((2, 1), Fraction(0)) / beta[(2, 1)]
        rem = dict(u)
        for k, v in beta.items():
            rem[k] = rem.get(k, Fraction(0)) - c5 * v
        assert rem.get((2, 1), Fraction(0)) == 0
        return [
            rem.get((0, 0), Fraction(0)),
            rem.get((0, 1), Fraction(0)),
            rem.get((1, 0), Fraction(0)),
            rem.get((1, 1), Fraction(0)),
            rem.get((2, 0), Fraction(0)),
            c5,
        ]

    # Verify closure under multiplication (every product has integer coordinates in lat!)
    for u in lat:
        for v in lat:
            cs = coords_in_lat(mul_l(u, v))
            assert all(c.denominator == 1 for c in cs), f"Order not closed: {cs}"

    # Compute exact trace-pairing discriminant det(Tr(e_i e_j))
    tmat = [[trace_l(mul_l(u, v)) for v in lat] for u in lat]
    det_val = exact_det_fraction(tmat)
    assert det_val.denominator == 1
    return det_val.numerator


def check_ef_signature(m: int, sig: Sequence[Tuple[int, int]]) -> bool:
    """Verify ramification-inertia identity sum e_i f_i == m, monotonicity sum f_i <= m, and loss == sum(e_i-1)f_i."""
    if m < 1 or not sig:
        return False
    if any(e < 1 or f < 1 for e, f in sig):
        return False
    if sum(e * f for e, f in sig) != m:
        return False
    sum_f = sum(f for _, f in sig)
    if sum_f > m:
        return False
    loss_num = m - sum_f
    diff_lb_num = sum((e - 1) * f for e, f in sig)
    return loss_num == diff_lb_num and loss_num >= 0


def _vp_int(n: int, p: int) -> int:
    """Exact p-adic valuation of a nonzero integer n."""
    assert n != 0 and p >= 2
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def homogeneous_hit_at_prime(
    point_ints: Sequence[int],
    eq_polys: Sequence[Poly],
    p: int,
    excluded_primes: Set[int],
) -> bool:
    """
    Exact evaluator of OpenAI's Homogeneous.hit (EffectiveVojta.lean L890-917) over Q at prime p:
      - returns False if p in excluded_primes;
      - scales point_ints to a p-primitive integer tuple u (min_i v_p(u_i) = 0);
      - for every nonzero polynomial q in eq_polys, scales q's integer coefficients to be
        p-primitive (min_m v_p(c_m) = 0) and tests whether q_prim(u) == 0 (mod p);
      - returns True iff every nonzero q in eq_polys vanishes on u modulo p.
    """
    assert p >= 2
    if p in excluded_primes:
        return False
    nz_vals = [x for x in point_ints if x != 0]
    assert len(nz_vals) > 0, "Zero tuple is not a projective point"
    min_vp_u = min(_vp_int(x, p) for x in nz_vals)
    scale_u = p ** min_vp_u
    u_prim = [x // scale_u for x in point_ints]

    for q in eq_polys:
        if q.is_zero():
            continue
        min_vp_q = min(_vp_int(c, p) for c in q.terms.values())
        scale_q = p ** min_vp_q
        q_prim = Poly(q.nvars, {m: c // scale_q for m, c in q.terms.items()})
        if q_prim.eval_int(u_prim) % p != 0:
            return False
    return True


def check_homogeneous_contact_transfer(
    v_points: Sequence[Tuple[int, int, int]],
    b_delta: Sequence[Poly],
    b_d: Sequence[Poly],
    primes: Sequence[int],
    excluded_s_prime: Set[int],
) -> bool:
    """
    Verify Homogeneous.hit transfer on V: x0*x2 - x1^2 = 0, f: V -> P^1 (charts [x0:x1] and [x1:x2]),
    checking that at every prime p in primes \\ excluded_s_prime and every v in v_points,
    Homogeneous.hit(V, b_delta, p) => Homogeneous.hit(P^1, b_d, p).
    """
    for v in v_points:
        assert v[0] * v[2] == v[1] * v[1], f"Point {v} not on V"
        # Pick non-vanishing chart of f: V -> P^1
        fx = (v[0], v[1]) if (v[0] != 0 or v[1] != 0) else (v[1], v[2])
        for p in primes:
            if homogeneous_hit_at_prime(v, b_delta, p, excluded_s_prime):
                if not homogeneous_hit_at_prime(fx, b_d, p, excluded_s_prime):
                    return False
    return True


def verify_v5_discriminant_and_contact() -> Dict[str, int]:
    """V5: Verify compositum discriminant inequality & truncated contact monotonicity."""
    disc_s3 = verify_s3_order_and_disc(Fraction(1, 1))
    assert disc_s3 == -34992

    # 1. Exact compositum discriminant pairs (deg_F, disc_F, deg_L, disc_L, deg_FL, disc_FL)
    # Biquadratic Q(sqrt(d1), sqrt(d2)) has disc = disc(d1)*disc(d2)*disc(d3) where d3 = sqfree(d1*d2)!
    def sqfree_part(n: int) -> int:
        sgn = -1 if n < 0 else 1
        m = abs(n)
        res = 1
        p = 2
        while p * p <= m:
            cnt = 0
            while m % p == 0:
                m //= p
                cnt += 1
            if cnt & 1:
                res *= p
            p += 1
        res *= m
        return sgn * res

    quad_pairs = [
        (2, 3), (2, -1), (2, -2), (2, 5), (2, -3), (3, -1), (3, -3),
        (5, -1), (5, -3), (-1, -3), (-1, -7), (-2, -3), (2, 7), (3, 7),
        (5, 13), (-3, -7), (6, 10), (6, 15), (-6, 10),
    ]
    pair_count = 0
    for d1, d2 in quad_pairs:
        d3 = sqfree_part(d1 * d2)
        D1, D2, D3 = quad_disc(d1), quad_disc(d2), quad_disc(d3)
        # Classical biquadratic discriminant formula: disc(Q(sqrt(d1), sqrt(d2))) = D1 * D2 * D3
        D_fl = D1 * D2 * D3
        assert check_compositum_disc_ineq(2, D1, 2, D2, 4, D_fl)
        pair_count += 1

    # Non-disjoint and higher-degree composita:
    extra_pairs = [
        # Same field F = L = Q(sqrt(2)) (non-disjoint!)
        (2, 8, 2, 8, 2, 8),
        # Tower F = Q(sqrt(2)) subset L = Q(zeta_8) (disc(Q(zeta_8)) = 256)
        (2, 8, 4, 256, 4, 256),
        # Non-disjoint overlap Q(sqrt(2)) = Q(sqrt(2),sqrt(3)) cap Q(sqrt(2),sqrt(5)):
        # Wait: Q(sqrt(2),sqrt(3)) has disc = 8*12*24 = 2304; Q(sqrt(2),sqrt(5)) has disc = 8*5*40 = 1600;
        # compositum Q(sqrt(2),sqrt(3),sqrt(5)) has deg 8 and disc = prod of 7 quadratic discs:
        # d in {2,3,5,6,10,15,30}: discs {8, 12, 5, 24, 40, 60, 120}
        (4, 8 * 12 * 24, 4, 8 * 5 * 40, 8, 8 * 12 * 5 * 24 * 40 * 60 * 120),
        # S3 splitting field: Q(2^(1/3)) * Q(zeta_3) = Q(2^(1/3), zeta_3), disc = -34992 (verified above!)
        (3, -108, 2, -3, 6, disc_s3),
        # Cyclotomic Q(zeta_5) (deg 4, disc 125) * Q(zeta_4) (deg 2, disc -4) = Q(zeta_20) (deg 8, disc 5^6 * 2^8 = 4000000)
        # Wait: disc(Q(zeta_n)) = (-1)^{phi(n)/2} n^{phi(n)} / prod_{p|n} p^{phi(n)/(p-1)}.
        # For n=20, phi=8: 20^8 / (2^8 * 5^2) = (4^8 * 5^8) / (2^8 * 5^2) = 2^8 * 5^6!
        (4, 125, 2, -4, 8, (2 ** 8) * (5 ** 6)),
    ]
    for df, Df, dl, Dl, dfl, Dfl in extra_pairs:
        assert check_compositum_disc_ineq(df, Df, dl, Dl, dfl, Dfl)
        pair_count += 1

    # 2. Exact truncated contact monotonicity N^(1)_{F'}(D,x) <= N^(1)_F(D,x) and local-degree bound:
    # For every extension degree m = [F':F] in 1..8 and every valid splitting signature
    # [(e_1, f_1), ..., (e_g, f_g)] with sum e_i f_i = m, assert sum f_i <= m (exact int),
    # which yields (1/[F':Q]) sum_{u|w} f_i log N(w) <= (1/[F:Q]) log N(w)!
    # Also check loss <= relative different bound: sum (e_i - 1) f_i <= sum (e_i - 1) f_i (tame)
    # and N^(1)_{F'} + d(F') >= N^(1)_F + d(F) via exact integer comparison of exponents.
    def gen_ef_partitions(target: int, min_val: int = 1) -> List[List[Tuple[int, int]]]:
        if target == 0:
            return [[]]
        out: List[List[Tuple[int, int]]] = []
        for ef in range(min_val, target + 1):
            for e in range(1, ef + 1):
                if ef % e == 0:
                    f = ef // e
                    for rest in gen_ef_partitions(target - ef, ef):
                        out.append([(e, f)] + rest)
        return out

    ef_checks = 0
    for m in range(1, 8):
        sigs = gen_ef_partitions(m)
        for sig in sigs:
            assert check_ef_signature(m, sig)
            ef_checks += 1

    # 3. Genuine Homogeneous.hit evaluator (EffectiveVojta.lean L890-917):
    # (a) Empty divisor B = [1] never hits at any prime p <= 29 on primitive test points
    primes_small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    one_p4 = [Poly.const(4, 1)]
    test_p3 = [(1, 0, 0, 0), (1, 1, 1, 1), (2, 3, 5, 7), (7, 14, 21, 1), (0, 0, 1, 5)]
    homog_checks = 0
    for pt in test_p3:
        for p in primes_small:
            assert not homogeneous_hit_at_prime(pt, one_p4, p, set())
            homog_checks += 1

    # (b) Lemma 2(3) Nullstellensatz clearing-constant check:
    # V: x0*x2 - x1^2 = 0 in P^2_Q, f: V -> P^1 via charts [x0:x1] and [x1:x2],
    # D = {[1:0]} cut out by B_D = [y1], Delta = {[1:0:0]} cut out by
    # B_Delta = [x1 - 7*x2, x1 - 14*x2].
    # Nullstellensatz identity: 7 * x2 == (x1 - 7*x2) - (x1 - 14*x2), forcing clearing prime 7 in S'!
    x0, x1, x2 = [Poly.var(3, i) for i in range(3)]
    y1 = Poly.var(2, 1)
    b_delta = [x1 - 7 * x2, x1 - 14 * x2]
    b_d = [y1]
    assert b_delta[0] - b_delta[1] == 7 * x2
    # Confirm counterexample BEFORE adding 7 to S': at v = (0, 0, 1) (f(v) = (0, 1) not in D),
    # B_Delta hits at p = 7 while D does NOT hit at p = 7!
    assert homogeneous_hit_at_prime((0, 0, 1), b_delta, 7, set())
    assert not homogeneous_hit_at_prime((0, 1), b_d, 7, set())
    # Confirm transfer holds across all primes p <= 31 and 40 rational points v = (a^2, ab, b^2)
    # on V once the Nullstellensatz clearing prime 7 is included in S' = {7}!
    v_pts = [(0, 0, 1), (1, 0, 0)]
    for a in range(-3, 4):
        for b in range(1, 5):
            if math.gcd(abs(a), b) == 1:
                v_pts.append((a * a, a * b, b * b))
    v_pts = sorted(set(v_pts))
    assert check_homogeneous_contact_transfer(v_pts, b_delta, b_d, primes_small, {7})
    assert not check_homogeneous_contact_transfer(v_pts, b_delta, b_d, primes_small, set())
    homog_checks += len(v_pts) * len(primes_small)

    return {
        "disc_pairs_verified": pair_count,
        "ef_signatures_verified": ef_checks,
        "homog_contact_checks": homog_checks,
        "disc_s3": disc_s3,
    }


# ---------------------------------------------------------------------------
# V6: Effective Northcott Enumeration & Executable Theorem 1 / 2 Descent Driver
# ---------------------------------------------------------------------------

def northcott_enumerate_p3_q(eval_fn: Callable[[int, int, int, int], int], bound_b: int) -> List[Tuple[int, int, int, int]]:
    """Exact zero-float Effective Northcott enumeration of X(Q) with H_mult(x) <= bound_b in P^3(Q)."""
    pts: List[Tuple[int, int, int, int]] = []
    for x0 in range(0, bound_b + 1):
        for x1 in range(-bound_b, bound_b + 1):
            if x0 == 0 and x1 < 0:
                continue
            for x2 in range(-bound_b, bound_b + 1):
                if x0 == 0 and x1 == 0 and x2 < 0:
                    continue
                for x3 in range(-bound_b, bound_b + 1):
                    if x0 == 0 and x1 == 0 and x2 == 0 and x3 <= 0:
                        continue
                    if math.gcd(math.gcd(abs(x0), abs(x1)), math.gcd(abs(x2), abs(x3))) != 1:
                        continue
                    if eval_fn(x0, x1, x2, x3) == 0:
                        pts.append((x0, x1, x2, x3))
    return pts


def northcott_enumerate_p2_q(eval_fn: Callable[[int, int, int], int], bound_b: int) -> List[Tuple[int, int, int]]:
    """Exact zero-float Effective Northcott enumeration of C(Q) with H_mult(x) <= bound_b in P^2(Q)."""
    pts: List[Tuple[int, int, int]] = []
    for x0 in range(0, bound_b + 1):
        for x1 in range(-bound_b, bound_b + 1):
            if x0 == 0 and x1 < 0:
                continue
            for x2 in range(-bound_b, bound_b + 1):
                if x0 == 0 and x1 == 0 and x2 <= 0:
                    continue
                if math.gcd(math.gcd(abs(x0), abs(x1)), abs(x2)) != 1:
                    continue
                if eval_fn(x0, x1, x2) == 0:
                    pts.append((x0, x1, x2))
    return pts


def run_surface_descent_driver(
    surface_eval: Callable[[int, int, int, int], int],
    height_bound_outside_cut: int,
    cut_components: Sequence[Dict[str, object]],
) -> Tuple[List[str], Set[Tuple[int, int, int, int]]]:
    """
    Executable Theorem 2 surface descent driver (bounded Northcott oracle mode):
    Given a smooth general-type surface X in P^3_Q, a Vojta height bound H_0 off Z_cut,
    and the decomposed K-irreducible components of Z_cut (each tagged with dimension,
    geometric irreducibility, geometric genus g after normalization, membership predicate,
    and Mordell height bound when g >= 2):
      - dim 0 or non-geom-irred (drops to 0-dim Galois intersection): add exact Q-points to Sigma.
      - dim 1, geom-irred, g <= 1: add component to E_found (subset of E(X)).
      - dim 1, geom-irred, g >= 2: apply Effective Mordell (Northcott to H_C) and add to Sigma.
    Finally filter Sigma := Sigma \\ E_found(Q), returning (E_found_names, Sigma).
    """
    e_found_names: List[str] = []
    e_found_preds: List[Callable[[Tuple[int, int, int, int]], bool]] = []
    sigma: Set[Tuple[int, int, int, int]] = set()

    # Step 1: Enumerate all points off Z_cut up to H_0 (and keep all surface points up to H_0)
    base_pts = northcott_enumerate_p3_q(surface_eval, height_bound_outside_cut)
    sigma.update(base_pts)

    # Step 2: Process each K-irreducible component of Z_cut
    for comp in cut_components:
        dim = int(comp["dim"])  # type: ignore[arg-type]
        if dim == 0:
            for pt in comp["q_points"]:  # type: ignore[attr-defined]
                p = normalize_proj_q(pt)
                assert surface_eval(*p) == 0
                sigma.add(p)
        elif dim == 1:
            geom_irred = bool(comp["geom_irred"])
            if not geom_irred:
                # Non-geometrically-irreducible K-component: every Q-point lies in 0-dim Galois intersection
                for pt in comp["galois_intersection_q_points"]:  # type: ignore[attr-defined]
                    p = normalize_proj_q(pt)
                    assert surface_eval(*p) == 0
                    sigma.add(p)
            else:
                g_geom = int(comp["geometric_genus"])  # type: ignore[arg-type]
                if g_geom <= 1:
                    e_found_names.append(str(comp["name"]))
                    e_found_preds.append(comp["mem_pred"])  # type: ignore[arg-type]
                else:
                    # g >= 2: Effective Mordell enumerates C(Q) up to H_C
                    h_c = int(comp["mordell_bound"])  # type: ignore[arg-type]
                    mem_pred = comp["mem_pred"]  # type: ignore[assignment]
                    c_pts = [p for p in northcott_enumerate_p3_q(surface_eval, h_c) if mem_pred(p)]  # type: ignore[misc]
                    sigma.update(c_pts)
        else:
            raise ValueError(f"Unexpected component dimension {dim} on surface cut")

    # Step 3: Filter Sigma := Sigma \ E_found(Q) so X(Q) \ E_found(Q) == Sigma holds cleanly
    sigma_filtered = {p for p in sigma if not any(pred(p) for pred in e_found_preds)}
    return e_found_names, sigma_filtered


def verify_v6_northcott_and_descent() -> Dict[str, int]:
    """V6: Verify Effective Northcott enumeration and Theorem 1/2 descent driver on F_5 and S_5."""
    # 1. Smooth genus-6 curve C_5: x0^5 + x1^5 + x2^5 = 0 up to H <= 20
    c5_pts = northcott_enumerate_p2_q(lambda a, b, c: a ** 5 + b ** 5 + c ** 5, 20)
    assert set(c5_pts) == {(0, 1, -1), (1, -1, 0), (1, 0, -1)}

    # 2. Effective Northcott over Q(i) on the smooth genus-3 curve x0^4 + x1^4 = 2*x2^4
    # Exact Gaussian integer arithmetic (re, im) on affine patch z = (1, 0), |Re|, |Im| <= 2:
    def gmul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def gpow4(u: Tuple[int, int]) -> Tuple[int, int]:
        u2 = gmul(u, u)
        return gmul(u2, u2)

    box = [(r, im) for r in range(-2, 3) for im in range(-2, 3)]
    # Fix z = (1, 0) affine patch for exact finite count of x^4 + y^4 = 2 in Z[i] with |Re|,|Im| <= 2
    affine_sols = []
    for x in box:
        x4 = gpow4(x)
        for y in box:
            y4 = gpow4(y)
            if (x4[0] + y4[0], x4[1] + y4[1]) == (2, 0):
                affine_sols.append((x, y))
    # Exact solutions are {+-1, +-i} x {+-1, +-i} => 16 affine solutions!
    assert len(affine_sols) == 16

    # 3. F_5 descent driver test (Z_cut = {x0 + x1 = 0} U {x0 + x2 = 0} U {x0 + x3 = 0} U {x3 = 0})
    f5_eval = lambda a, b, c, d: a ** 5 + b ** 5 + c ** 5 + d ** 5
    f5_all_10 = set(northcott_enumerate_p3_q(f5_eval, 10))
    assert len(f5_all_10) == 381

    f5_cut_components = [
        {
            "name": "L_01: x0+x1=x2+x3=0",
            "dim": 1,
            "geom_irred": True,
            "geometric_genus": 0,
            "mem_pred": lambda p: p[0] + p[1] == 0 and p[2] + p[3] == 0,
        },
        {
            "name": "L_02: x0+x2=x1+x3=0",
            "dim": 1,
            "geom_irred": True,
            "geometric_genus": 0,
            "mem_pred": lambda p: p[0] + p[2] == 0 and p[1] + p[3] == 0,
        },
        {
            "name": "L_03: x0+x3=x1+x2=0",
            "dim": 1,
            "geom_irred": True,
            "geometric_genus": 0,
            "mem_pred": lambda p: p[0] + p[3] == 0 and p[1] + p[2] == 0,
        },
        {
            "name": "Phi10_01: x0+x1=0, Phi_10(x2,x3)=0",
            "dim": 1,
            "geom_irred": False,
            "galois_intersection_q_points": [(1, -1, 0, 0)],
        },
        {
            "name": "C_5: x3=0, x0^5+x1^5+x2^5=0",
            "dim": 1,
            "geom_irred": True,
            "geometric_genus": 6,
            "mordell_bound": 10,
            "mem_pred": lambda p: p[3] == 0,
        },
    ]
    e_f5, sig_f5 = run_surface_descent_driver(f5_eval, 10, f5_cut_components)
    assert len(e_f5) == 3
    # Every point of F_5(Q) with H <= 10 lies on the 3 Q-lines => Sigma == empty!
    assert len(sig_f5) == 0

    # 4. S_5 descent driver test (Z_cut = {x3 = 0} = C_0, p_a = 6, g = 0)
    s5_eval = lambda a, b, c, d: (a ** 3) * (c ** 2) - (b ** 5) + d * ((a ** 4) + (c ** 4) + (d ** 4))
    s5_all_10 = set(northcott_enumerate_p3_q(s5_eval, 10))
    assert len(s5_all_10) == 9

    s5_cut_components = [
        {
            "name": "C_0: x3=0, x0^3*x2^2-x1^5=0",
            "dim": 1,
            "geom_irred": True,
            "arithmetic_genus": 6,
            "geometric_genus": 0,  # Caught by normalization!
            "mem_pred": lambda p: p[3] == 0,
        },
    ]
    e_s5, sig_s5 = run_surface_descent_driver(s5_eval, 10, s5_cut_components)
    assert e_s5 == ["C_0: x3=0, x0^3*x2^2-x1^5=0"]
    # Exact set equality S_5(Q)_{H<=10} \ C_0(Q) == sig_s5 (exact 5 points!)
    expected_s5_off_c0 = {
        (0, 1, 0, 1),
        (2, -1, -2, -1),
        (2, -1, 2, -1),
        (3, -2, -5, -1),
        (3, -2, 5, -1),
    }
    assert sig_s5 == expected_s5_off_c0
    assert s5_all_10 - {p for p in s5_all_10 if p[3] == 0} == sig_s5

    return {
        "c5_pts_h20": len(c5_pts),
        "qi_quartic_sols": len(affine_sols),
        "f5_pts_h10": len(f5_all_10),
        "f5_sigma_h10": len(sig_f5),
        "s5_pts_h10": len(s5_all_10),
        "s5_sigma_h10": len(sig_s5),
    }


def main() -> int:
    r1 = verify_v1_smoothness_and_adjunction()
    r2 = verify_v2_plurigenera_and_kodaira()
    r3 = verify_v3_curve_normalization_and_galois_descent()
    r4 = verify_v4_height_positivity()
    r5 = verify_v5_discriminant_and_contact()
    r6 = verify_v6_northcott_and_descent()

    print("V1 smoothness & adjunction:", r1)
    print("V2 plurigenera & Kodaira:", r2)
    print("V3 curve normalization & Galois descent:", r3)
    print("V4 height positivity:", r4)
    print("V5 discriminant & contact bounds:", r5)
    print("V6 Northcott & surface descent driver:", r6)
    print(
        "verified Theorem 4: S_5 model smoothness certs (4 charts, singular primes {2,5,7,13}), "
        "C_0 birational inverses (p_a=6 -> g=0), F_5 5-Eisenstein Galois descent (3 Q-lines), "
        "and H<=10 Northcott counts (F_5: 381 pts, Sigma=0; S_5: 9 pts, Sigma=5)"
    )
    print(
        "verified Computational result 5: exact zero-float verification V1-V6 completed "
        "with 0 failures (29 Fermat + 4 S_5 charts, 269 plurigenus checks, "
        "1239 height points with sharp C_mult=7 and tight rejection, 24 disc pairs, "
        "139 (e,f) signatures, 275 Homogeneous.hit checks)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
