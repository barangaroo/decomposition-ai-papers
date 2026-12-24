"""Exact rational and polynomial verifier for the preprint "Real symmetric tensors of
order d and real border rank at most d+1 have equal ordinary and symmetric border rank".

Pure Python standard library only; exact integer/rational arithmetic (zero floats).
Checks the explicit algebraic, symbolic, and combinatorial identities used in the proof of
Theorem 1 (ordinary real border rank <= d + 1 implies equality with the real-weighted
symmetric border rank, for all orders d >= 3 and all dimensions n >= 1):

  1. Exact 4-cube real Weierstrass limit identity (n = 3, d = 3).
  2. Exact 8x8 skew-symmetric Koszul-Ottaviani (Aronhold) matrix M_8(F):
     - skew-symmetry and rank <= 2 on ordinary rank-1 3x3x3 tensors;
     - exact symbolic Pfaffian identities on contractions of II.2a, II.2b, II.3a, II.3b;
     - calibration on x^3+y^3+z^3, y^2 z - x^3, y(x^2+yz), and xyz.
  3. Exact cubic Hessian determinant identities for the real-splitting obstruction
     (the 3 canonical real-supported length-3 cubics, the det M_8 = 0 boundary
     contractions of II.2a and II.2b, and an additional x z^2 Hessian check).
  4. Exact Petersen graph KG(5, 2) non-2-colorability (all 2^10 = 1024 colorings
     plus explicit 5-cycle) and rank-2 check of d_y^2 T and d_z^2 T on II.2a, II.2b, II.3a.
  5. Exact II.3b (d = 4) 2-slot orthogonal complement W^perp, Brahmagupta-Fibonacci
     real-zero obstruction, and scheme-theoretic elimination determinant.
  6. Exact real-smoothability algebraic checks on all 5 real plane conics
     (Q_1 = x^2+y^2+z^2, Q_2 = y^2-xz, Q_3 = x^2+y^2 regular r-gon identity,
     Q_4 = xy Type (i) & Type (ii) exact Sturm real-root count, Q_5 = x^2 CRT).
  7. Exact Macaulay/Sperner arithmetic for h_2 = 5 (k = 5..30; the weak Lefschetz
     property itself is cited, not checked), exact binary
     real-rank-d decompositions of Re((x+iy)^d), and exact catalecticant ranks
     h_1 = 3, h_2 = 4 and annihilator spaces J of II.2a, II.2b, II.3a, II.3b (d = 4, 5, 6).

Note: this script verifies the explicit polynomial, matrix, Sturm, and combinatorial
identities referenced in Sections 3 and 4 of the paper; the geometric and topological
limit arguments (Hilbert schemes, weak Lefschetz, Grassmann compactness) are proved on paper.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# =============================================================================
# Exact Multivariate Polynomial Ring over Q (pure stdlib)
# =============================================================================

class Poly:
    """Exact multivariate polynomial over Q with fixed variable tuple."""

    __slots__ = ("vars", "terms")

    def __init__(self, vars_tuple, terms=None):
        self.vars = tuple(vars_tuple)
        clean = {}
        if terms:
            for exp, coeff in terms.items():
                c = Fraction(coeff)
                if c != 0:
                    clean[tuple(exp)] = clean.get(tuple(exp), Fraction(0)) + c
            clean = {k: v for k, v in clean.items() if v != 0}
        self.terms = clean

    @classmethod
    def const(cls, vars_tuple, val):
        z = (0,) * len(vars_tuple)
        v = Fraction(val)
        return cls(vars_tuple, {z: v} if v != 0 else {})

    @classmethod
    def var(cls, vars_tuple, name):
        idx = vars_tuple.index(name)
        exp = tuple(1 if i == idx else 0 for i in range(len(vars_tuple)))
        return cls(vars_tuple, {exp: Fraction(1)})

    def is_zero(self):
        return len(self.terms) == 0

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Poly.const(self.vars, other)
        assert isinstance(other, Poly) and self.vars == other.vars
        return self.terms == other.terms

    def __neg__(self):
        return Poly(self.vars, {e: -c for e, c in self.terms.items()})

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Poly.const(self.vars, other)
        assert self.vars == other.vars
        out = dict(self.terms)
        for e, c in other.terms.items():
            nv = out.get(e, Fraction(0)) + c
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
        return Poly(self.vars, out)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Poly.const(self.vars, other)
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            v = Fraction(other)
            if v == 0:
                return Poly(self.vars, {})
            return Poly(self.vars, {e: c * v for e, c in self.terms.items()})
        assert self.vars == other.vars
        out = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                out[e] = out.get(e, Fraction(0)) + c1 * c2
        return Poly(self.vars, out)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        res = Poly.const(self.vars, 1)
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            base = base * base
            k >>= 1
        return res

    def diff(self, var_name, order=1):
        idx = self.vars.index(var_name)
        cur = self.terms
        for _ in range(order):
            nxt = {}
            for e, c in cur.items():
                if e[idx] > 0:
                    ne = list(e)
                    ne[idx] -= 1
                    nxt[tuple(ne)] = c * e[idx]
            cur = nxt
        return Poly(self.vars, cur)

    def subs_zero(self, var_name):
        idx = self.vars.index(var_name)
        return Poly(self.vars, {e: c for e, c in self.terms.items() if e[idx] == 0})

    def coeff_of_var_power(self, var_name, power):
        idx = self.vars.index(var_name)
        out = {}
        for e, c in self.terms.items():
            if e[idx] == power:
                ne = list(e)
                ne[idx] = 0
                out[tuple(ne)] = c
        return Poly(self.vars, out)

    def eval_dict(self, mapping):
        total = Fraction(0)
        vals = [Fraction(mapping[v]) for v in self.vars]
        for e, c in self.terms.items():
            term = c
            for val, power in zip(vals, e):
                if power:
                    term *= val ** power
            total += term
        return total


def poly_vars(names):
    vt = tuple(names)
    return vt, [Poly.var(vt, n) for n in vt]


def exact_det_poly(mat, vars_tuple):
    """Exact Laplace-expansion determinant for small matrices of Poly."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    if n == 3:
        a, b, c = mat[0]
        d, e, f = mat[1]
        g, h, k = mat[2]
        return a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)
    total = Poly.const(vars_tuple, 0)
    for col in range(n):
        entry = mat[0][col]
        if entry.is_zero():
            continue
        minor = [[mat[r][c] for c in range(n) if c != col] for r in range(1, n)]
        sub = exact_det_poly(minor, vars_tuple)
        if col % 2 == 0:
            total = total + entry * sub
        else:
            total = total - entry * sub
    return total


def exact_pfaffian(mat, vars_tuple):
    """Exact recursive Pfaffian of an even-size skew-symmetric matrix of Poly."""
    n = len(mat)
    assert n % 2 == 0
    for i in range(n):
        assert mat[i][i].is_zero(), f"Nonzero diagonal entry at {i}"
        for j in range(i + 1, n):
            assert (mat[i][j] + mat[j][i]).is_zero(), f"Not skew at ({i},{j})"
    if n == 0:
        return Poly.const(vars_tuple, 1)
    if n == 2:
        return mat[0][1]
    total = Poly.const(vars_tuple, 0)
    for j in range(1, n):
        entry = mat[0][j]
        if entry.is_zero():
            continue
        keep = [k for k in range(1, n) if k != j]
        sub = [[mat[r][c] for c in keep] for r in keep]
        pf_sub = exact_pfaffian(sub, vars_tuple)
        if (j - 1) % 2 == 0:
            total = total + entry * pf_sub
        else:
            total = total - entry * pf_sub
    return total


def rational_rref_rank(matrix):
    """Exact rank of a matrix of Fractions via Gaussian elimination."""
    if not matrix or not matrix[0]:
        return 0
    rows = [[Fraction(x) for x in r] for r in matrix]
    nrows, ncols = len(rows), len(rows[0])
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if rows[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = Fraction(1, 1) / rows[rk][c]
        prow = [x * inv for x in rows[rk]]
        rows[rk] = prow
        for r in range(rk + 1, nrows):
            fac = rows[r][c]
            if fac != 0:
                rows[r] = [rows[r][j] - fac * prow[j] for j in range(ncols)]
        rk += 1
    return rk


def rational_det(matrix):
    """Exact determinant of a square matrix of Fractions via Gaussian elimination."""
    n = len(matrix)
    rows = [[Fraction(x) for x in r] for r in matrix]
    sign = 1
    det = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if rows[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
            sign = -sign
        pv = rows[c][c]
        det *= pv
        for r in range(c + 1, n):
            fac = rows[r][c] / pv
            if fac != 0:
                for j in range(c, n):
                    rows[r][j] -= fac * rows[c][j]
    return det * sign


# =============================================================================
# Helper: Exact Re((u + i v)(x + i y)^d) as a Poly
# =============================================================================

def complex_power_re_im(x, y, d):
    """Return exact (Re((x+iy)^d), Im((x+iy)^d)) as Poly objects."""
    vt = x.vars
    re_p = Poly.const(vt, 0)
    im_p = Poly.const(vt, 0)
    for k in range(d + 1):
        term = comb(d, k) * (x ** (d - k)) * (y ** k)
        r = k % 4
        if r == 0:
            re_p = re_p + term
        elif r == 1:
            im_p = im_p + term
        elif r == 2:
            re_p = re_p - term
        else:
            im_p = im_p - term
    return re_p, im_p


def re_weighted_power(u, v, x, y, d):
    """Return exact Re((u + i v)(x + i y)^d) = u Re((x+iy)^d) - v Im((x+iy)^d)."""
    re_p, im_p = complex_power_re_im(x, y, d)
    return u * re_p - v * im_p


# =============================================================================
# Check 1: Real Ternary Cubic 4-Cube Weierstrass Limit (n = 3, d = 3)
# =============================================================================

def verify_weierstrass_cubic_limit(coeff_x3=-6):
    vt, (x, y, z, a, b, eps) = poly_vars(("x", "y", "z", "a", "b", "eps"))
    num = (
        (z + eps * y) ** 3
        + (z - eps * y) ** 3
        - 2 * (z + a * (eps ** 2) * x + b * (eps ** 2) * z) ** 3
        + coeff_x3 * (eps ** 2) * (x ** 3)
    )
    assert num.coeff_of_var_power("eps", 0).is_zero(), "eps^0 term must cancel"
    assert num.coeff_of_var_power("eps", 1).is_zero(), "eps^1 term must cancel"
    assert num.coeff_of_var_power("eps", 3).is_zero(), "eps^3 term must cancel"
    c2 = num.coeff_of_var_power("eps", 2)
    target = 6 * (y ** 2 * z - x ** 3 - a * x * z ** 2 - b * z ** 3)
    assert c2 == target, f"Weierstrass eps^2 mismatch"
    return True


# =============================================================================
# Check 2: 8x8 Skew-Symmetric Koszul-Ottaviani (Aronhold) Matrix M_8(F)
# =============================================================================

SL3_BASIS = [
    [[1, 0, 0], [0, -1, 0], [0, 0, 0]],
    [[0, 0, 0], [0, 1, 0], [0, 0, -1]],
    [[0, 1, 0], [0, 0, 0], [0, 0, 0]],
    [[0, 0, 1], [0, 0, 0], [0, 0, 0]],
    [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
    [[0, 0, 0], [1, 0, 0], [0, 0, 0]],
    [[0, 0, 0], [0, 0, 0], [1, 0, 0]],
    [[0, 0, 0], [0, 0, 0], [0, 1, 0]],
]

LEVI_CIVITA = {
    (0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1,
    (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1,
}


def build_aronhold_m8_poly(F, x_name="x", y_name="y", z_name="z"):
    """Build exact 8x8 skew-symmetric Koszul-Ottaviani matrix M_8(F) over Poly."""
    vt = F.vars
    names = (x_name, y_name, z_name)
    T = [[[None] * 3 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                d3 = F.diff(names[i]).diff(names[j]).diff(names[k])
                T[i][j][k] = Fraction(1, 6) * d3
    # Build 9x9 Koszul matrix M9[(i,a), (j,b)] = sum_k eps_{i,j,k} T[k][a][b]
    M9 = [[Poly.const(vt, 0) for _ in range(9)] for _ in range(9)]
    for i in range(3):
        for a in range(3):
            for j in range(3):
                for b in range(3):
                    s = Poly.const(vt, 0)
                    for k in range(3):
                        e = LEVI_CIVITA.get((i, j, k), 0)
                        if e != 0:
                            s = s + e * T[k][a][b]
                    M9[3 * i + a][3 * j + b] = s
    # Project onto 8x8 sl_3 basis: M8 = B^T M9 B
    B = [[SL3_BASIS[p][i][a] for p in range(8)] for i in range(3) for a in range(3)]
    M8 = [[Poly.const(vt, 0) for _ in range(8)] for _ in range(8)]
    for p in range(8):
        for q in range(8):
            s = Poly.const(vt, 0)
            for r in range(9):
                if B[r][p] == 0:
                    continue
                for c in range(9):
                    if B[c][q] == 0:
                        continue
                    s = s + (B[r][p] * B[c][q]) * M9[r][c]
            M8[p][q] = s
    return M8


def verify_koszul_rank1_bound():
    """Verify exact symbolic rank <= 2 of Koszul flattening K(u o v o w) on ordinary rank-1 tensors."""
    vt, (u0, u1, u2, v0, v1, v2, w0, w1, w2) = poly_vars(
        ("u0", "u1", "u2", "v0", "v1", "v2", "w0", "w1", "w2")
    )
    u, v, w = (u0, u1, u2), (v0, v1, v2), (w0, w1, w2)
    # Build 9x9 K(u o v o w)
    K = [[Poly.const(vt, 0) for _ in range(9)] for _ in range(9)]
    for i in range(3):
        for a in range(3):
            for j in range(3):
                for b in range(3):
                    s = Poly.const(vt, 0)
                    for k in range(3):
                        e = LEVI_CIVITA.get((i, j, k), 0)
                        if e != 0:
                            s = s + e * u[k] * v[a] * w[b]
                    K[3 * i + a][3 * j + b] = s
    # Verify K factors as [u]_x otimes (v w^T) and [u]_x has det = 0 symbolically
    ux = [[Poly.const(vt, 0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                e = LEVI_CIVITA.get((i, j, k), 0)
                if e != 0:
                    ux[i][j] = ux[i][j] + e * u[k]
    assert exact_det_poly(ux, vt).is_zero(), "det([u]_x) must vanish identically"
    for i in range(3):
        for a in range(3):
            for j in range(3):
                for b in range(3):
                    assert K[3 * i + a][3 * j + b] == ux[i][j] * v[a] * w[b]
    # Also check directly that M8 of a sum of 3 concrete non-symmetric rank-1 tensors has det = 0
    # and rank <= 6 over Q
    rng_vecs = [
        ([1, 2, -1], [3, -1, 2], [1, 1, 4]),
        ([2, -3, 1], [1, 4, -2], [-2, 3, 1]),
        ([-1, 1, 5], [2, 0, -3], [4, -1, 2]),
    ]
    M9_num = [[Fraction(0)] * 9 for _ in range(9)]
    for uu, vv, ww in rng_vecs:
        for i in range(3):
            for a in range(3):
                for j in range(3):
                    for b in range(3):
                        s = sum(LEVI_CIVITA.get((i, j, k), 0) * uu[k] * vv[a] * ww[b] for k in range(3))
                        M9_num[3 * i + a][3 * j + b] += s
    B = [[SL3_BASIS[p][i][a] for p in range(8)] for i in range(3) for a in range(3)]
    M8_num = [[sum(B[r][p] * M9_num[r][c] * B[c][q] for r in range(9) for c in range(9)) for q in range(8)] for p in range(8)]
    assert rational_rref_rank(M8_num) <= 6, "M8 of rank-3 ordinary tensor must have rank <= 6"
    assert rational_det(M8_num) == 0, "det M8 of rank-3 ordinary tensor must vanish"
    return True


def verify_aronhold_pfaffian_identities(sign_override=None):
    """Verify exact symbolic Pfaffian identities of M_8 for all 4 contraction cubics & calibrations."""
    vt, (x, y, z, u, v, a, b, d1, d2) = poly_vars(("x", "y", "z", "u", "v", "a", "b", "d1", "d2"))

    # Calibrations
    assert exact_pfaffian(build_aronhold_m8_poly(x ** 3 + y ** 3 + z ** 3), vt).is_zero()
    assert exact_pfaffian(build_aronhold_m8_poly(y ** 2 * z - x ** 3), vt).is_zero()
    assert exact_pfaffian(build_aronhold_m8_poly(y * (x ** 2 + y * z)), vt).is_zero()
    pf_xyz = exact_pfaffian(build_aronhold_m8_poly(x * y * z), vt)
    assert pf_xyz * pf_xyz == Poly.const(vt, Fraction(1, 186624)), "Pf(M8(xyz))^2 mismatch"

    # 1. II.3a contraction: Re((u+iv)(x+iy)^3) + Re((a+ib)(x+iz)^3)
    F_3a = re_weighted_power(u, v, x, y, 3) + re_weighted_power(a, b, x, z, 3)
    pf_3a = exact_pfaffian(build_aronhold_m8_poly(F_3a), vt)
    exp_3a = 3 * (a ** 2 + b ** 2) * (u ** 2 + v ** 2)
    if sign_override == "3a":
        exp_3a = 3 * (a ** 2 - b ** 2) * (u ** 2 + v ** 2)
    assert pf_3a == exp_3a or pf_3a == -exp_3a, "II.3a Pfaffian identity failed"

    # 2. II.3b contraction: Re((u+iv)(x+iy)^3 + (a+ib)(x+iy)^2 z)
    F_3b = re_weighted_power(u, v, x, y, 3) + re_weighted_power(a, b, x, y, 2) * z
    pf_3b = exact_pfaffian(build_aronhold_m8_poly(F_3b), vt)
    exp_3b = Fraction(1, 27) * ((a ** 2 + b ** 2) ** 2)
    assert pf_3b == exp_3b or pf_3b == -exp_3b, "II.3b Pfaffian identity failed"

    # 3. II.2a contraction: Re((u+iv)(x+iy)^3) + d1 z^3 + d2 (x+z)^3
    F_2a = re_weighted_power(u, v, x, y, 3) + d1 * (z ** 3) + d2 * ((x + z) ** 3)
    pf_2a = exact_pfaffian(build_aronhold_m8_poly(F_2a), vt)
    exp_2a = 3 * d1 * d2 * (u ** 2 + v ** 2)
    assert pf_2a == exp_2a or pf_2a == -exp_2a, "II.2a Pfaffian identity failed"

    # 4. II.2b contraction: Re((u+iv)(x+iy)^3) + d1 z^3 + d2 x z^2
    F_2b = re_weighted_power(u, v, x, y, 3) + d1 * (z ** 3) + d2 * x * (z ** 2)
    pf_2b = exact_pfaffian(build_aronhold_m8_poly(F_2b), vt)
    exp_2b = Fraction(1, 3) * (d2 ** 2) * (u ** 2 + v ** 2)
    assert pf_2b == exp_2b or pf_2b == -exp_2b, "II.2b Pfaffian identity failed"

    return (pf_3a, pf_3b, pf_2a, pf_2b)


# =============================================================================
# Check 3: Cubic Hessian Determinant Identities (Real-Splitting Obstruction)
# =============================================================================

def hessian_det_3(F, x_name="x", y_name="y", z_name="z"):
    names = (x_name, y_name, z_name)
    H = [[F.diff(names[i]).diff(names[j]) for j in range(3)] for i in range(3)]
    return exact_det_poly(H, F.vars)


def verify_cubic_hessian_identities(coeff_2b=-72):
    vt, (x, y, z, u, v, c1, c2, c3) = poly_vars(("x", "y", "z", "u", "v", "c1", "c2", "c3"))

    # Canonical concise real-supported length-3 cubics: all Hessians split into 3 real lines
    H1 = hessian_det_3(c1 * x ** 3 + c2 * y ** 3 + c3 * z ** 3)
    assert H1 == 216 * c1 * c2 * c3 * x * y * z
    H2 = hessian_det_3(c1 * x ** 3 + c2 * y ** 3 + c3 * y ** 2 * z)
    assert H2 == -24 * c1 * (c3 ** 2) * x * (y ** 2)
    H3 = hessian_det_3(z * (x ** 2 + y * z))
    assert H3 == -8 * (z ** 3)

    # Boundary contractions of II.2a and II.2b where det M_8 = 0:
    # (a) F = Re((u+iv)(x+iy)^3) + c1 z^3  (II.2a at d2 = 0, r != 0; II.2b at d2 = 0, p != 0)
    Fa = re_weighted_power(u, v, x, y, 3) + c1 * (z ** 3)
    assert hessian_det_3(Fa) == -216 * c1 * (u ** 2 + v ** 2) * z * (x ** 2 + y ** 2)

    # (b) F = Re((u+iv)(x+iy)^3) + c2 (x+z)^3 restricted to z = 0  (II.2a at d1 = 0, p != 0)
    Fb = re_weighted_power(u, v, x, y, 3) + c2 * ((x + z) ** 3)
    assert hessian_det_3(Fb).subs_zero("z") == -216 * c2 * (u ** 2 + v ** 2) * x * (x ** 2 + y ** 2)

    # (c) Additional Hessian real-splitting check: F = Re((u+iv)(x+iy)^3) + c2 x z^2 at z = 0
    Fc = re_weighted_power(u, v, x, y, 3) + c2 * x * (z ** 2)
    assert hessian_det_3(Fc).subs_zero("z") == coeff_2b * c2 * (u ** 2 + v ** 2) * x * (x ** 2 + y ** 2)

    return True


# =============================================================================
# Check 4: Petersen Graph KG(5,2) Non-2-Colorability & Rank-2 Contractions
# =============================================================================

def verify_petersen_and_rank2(n_terms=5):
    pairs = list(combinations(range(1, n_terms + 1), 2))
    edges = [(i, j) for i in range(len(pairs)) for j in range(i + 1, len(pairs))
             if not (set(pairs[i]) & set(pairs[j]))]
    # Check explicit 5-cycle when n_terms == 5
    if n_terms == 5:
        assert len(pairs) == 10 and len(edges) == 15
        cyc = [(1, 2), (3, 4), (1, 5), (2, 3), (4, 5)]
        for k in range(5):
            assert not (set(cyc[k]) & set(cyc[(k + 1) % 5])), "Cycle pairs must be disjoint"

    # Exhaustive check over all 2^|V| two-colorings
    valid_two_colorings = 0
    for mask in range(1 << len(pairs)):
        ok = True
        for i, j in edges:
            if ((mask >> i) & 1) == ((mask >> j) & 1):
                ok = False
                break
        if ok:
            valid_two_colorings += 1
    assert valid_two_colorings == 0, f"Found {valid_two_colorings} proper 2-colorings of KG({n_terms},2)"

    # Exact rank-2 check of d_y^2 T and d_z^2 T for II.2a, II.2b, II.3a at d = 4
    vt, (x, y, z, u, v, a, b, c1, c2) = poly_vars(("x", "y", "z", "u", "v", "a", "b", "c1", "c2"))

    def quad_2x2_det(Q, v1, v2):
        # Symmetric matrix of Q in variables (v1, v2): [[Q_11/2, Q_12/2], [Q_12/2, Q_22/2]]
        # Up to factor 4: Q_11 * Q_22 - Q_12^2
        q11 = Q.diff(v1, 2)
        q12 = Q.diff(v1).diff(v2)
        q22 = Q.diff(v2, 2)
        return q11 * q22 - q12 * q12

    T_2a = re_weighted_power(u, v, x, y, 4) + c1 * (z ** 4) + c2 * ((x + z) ** 4)
    assert quad_2x2_det(T_2a.diff("y", 2), "x", "y") == -576 * (u ** 2 + v ** 2)
    assert quad_2x2_det(T_2a.diff("z", 2), "x", "z") == 576 * c1 * c2
    assert T_2a.diff("y").diff("z").is_zero()

    T_2b = re_weighted_power(u, v, x, y, 4) + c1 * (z ** 4) + c2 * x * (z ** 3)
    assert quad_2x2_det(T_2b.diff("y", 2), "x", "y") == -576 * (u ** 2 + v ** 2)
    assert quad_2x2_det(T_2b.diff("z", 2), "x", "z") == -36 * (c2 ** 2)
    assert T_2b.diff("y").diff("z").is_zero()

    T_3a = re_weighted_power(u, v, x, y, 4) + re_weighted_power(a, b, x, z, 4)
    assert quad_2x2_det(T_3a.diff("y", 2), "x", "y") == -576 * (u ** 2 + v ** 2)
    assert quad_2x2_det(T_3a.diff("z", 2), "x", "z") == -576 * (a ** 2 + b ** 2)
    assert T_3a.diff("y").diff("z").is_zero()

    return True


# =============================================================================
# Check 5: II.3b (d = 4) 2-Slot W^perp & Brahmagupta-Fibonacci & Elimination
# =============================================================================

def verify_ii3b_2slot_obstruction(bf_sign=1):
    vt, (x1, y1, z1, x2, y2, z2) = poly_vars(("x1", "y1", "z1", "x2", "y2", "z2"))

    # Brahmagupta-Fibonacci identity: (x1 y2 - y1 x2)^2 + (x1 x2 + y1 y2)^2 = (x1^2+y1^2)(x2^2+y2^2)
    lhs = (x1 * y2 - y1 * x2) ** 2 + bf_sign * ((x1 * x2 + y1 * y2) ** 2)
    rhs = (x1 ** 2 + y1 ** 2) * (x2 ** 2 + y2 ** 2)
    assert lhs == rhs, "Brahmagupta-Fibonacci identity failed"

    # Verify exact orthogonality of W (dim 4) and W^perp (dim 5) in R^3 \otimes R^3
    # Basis of R^3 \otimes R^3 ordered as (xx, xy, xz, yx, yy, yz, zx, zy, zz)
    W_basis = [
        [1, 0, 0, 0, -1, 0, 0, 0, 0],  # x^2 - y^2
        [0, 1, 0, 1, 0, 0, 0, 0, 0],   # xy + yx
        [0, 0, 1, 0, 0, 0, 1, 0, 0],   # xz + zx
        [0, 0, 0, 0, 0, 1, 0, 1, 0],   # yz + zy
    ]
    W_perp_basis = [
        [0, 1, 0, -1, 0, 0, 0, 0, 0],  # x1 y2 - y1 x2
        [0, 0, 1, 0, 0, 0, -1, 0, 0],  # x1 z2 - z1 x2
        [0, 0, 0, 0, 0, 1, 0, -1, 0],  # y1 z2 - z1 y2
        [1, 0, 0, 0, 1, 0, 0, 0, 0],   # x1 x2 + y1 y2
        [0, 0, 0, 0, 0, 0, 0, 0, 1],   # z1 z2
    ]
    assert rational_rref_rank(W_basis) == 4
    assert rational_rref_rank(W_perp_basis) == 5
    for w in W_basis:
        for p in W_perp_basis:
            assert sum(a * b for a, b in zip(w, p)) == 0, "W not orthogonal to W^perp"

    # Scheme-theoretic elimination in Case B:
    # From x1 z2 - z1 x2 = 0 and y1 z2 - z1 y2 = 0:
    #   (x1 y2 - y1 x2) z1 = y1 (x1 z2 - z1 x2) - x1 (y1 z2 - z1 y2), and the same with index 2.
    e1 = x1 * z2 - z1 * x2
    e2 = y1 * z2 - z1 * y2
    assert y1 * e1 - x1 * e2 == (x1 * y2 - y1 * x2) * z1
    assert y2 * e1 - x2 * e2 == (x1 * y2 - y1 * x2) * z2
    return True


# =============================================================================
# Check 6: Real-Smoothability on All 5 Real Plane Conics (Exact Sturm + Poly)
# =============================================================================

def poly_uni_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_uni_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_uni_trim([p[i] * i for i in range(1, len(p))])


def poly_uni_divmod(a, b):
    a = poly_uni_trim([Fraction(c) for c in a])
    b = poly_uni_trim([Fraction(c) for c in b])
    assert b[-1] != 0
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [Fraction(0)], a
    q = [Fraction(0)] * (da - db + 1)
    rem = list(a)
    for k in range(da - db, -1, -1):
        if len(rem) - 1 < k + db:
            continue
        coeff = rem[k + db] / b[-1]
        q[k] = coeff
        for j in range(db + 1):
            rem[k + j] -= coeff * b[j]
    return poly_uni_trim(q), poly_uni_trim(rem)


def poly_uni_gcd(a, b):
    a = poly_uni_trim([Fraction(c) for c in a])
    b = poly_uni_trim([Fraction(c) for c in b])
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_uni_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a]


def sturm_real_root_count(coeffs):
    """Exact count of distinct real roots of a squarefree polynomial over Q via Sturm's theorem."""
    p0 = poly_uni_trim([Fraction(c) for c in coeffs])
    assert len(p0) >= 2 and p0[-1] != 0
    p1 = poly_uni_deriv(p0)
    g = poly_uni_gcd(p0, p1)
    assert len(g) == 1, "Polynomial is not squarefree"
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, rem = poly_uni_divmod(chain[-2], chain[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        chain.append([-c for c in rem])

    def sign_variations(signs):
        nz = [s for s in signs if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    def sign_at_inf(p, neg=False):
        lc = p[-1]
        deg = len(p) - 1
        s = 1 if lc > 0 else -1
        if neg and (deg % 2 == 1):
            s = -s
        return s

    v_neg = sign_variations([sign_at_inf(p, neg=True) for p in chain])
    v_pos = sign_variations([sign_at_inf(p, neg=False) for p in chain])
    return v_neg - v_pos


def poly_uni_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_uni_trim(res)


def q4_type2_resultant_poly(p, q, lam, t_val, eps_val):
    """Build exact univariate polynomial F(x) = x^q P_t(x) + lam * x^q Q_t(eps / x) of degree p + q."""
    t_val = Fraction(t_val)
    eps_val = Fraction(eps_val)
    lam = Fraction(lam)
    # P_t(x) = x * prod_{i=1}^{p-1} (x - i*t)
    Pt = [Fraction(0), Fraction(1)]
    for i in range(1, p):
        Pt = poly_uni_mul(Pt, [-i * t_val, Fraction(1)])
    # Q_t(y) = y * prod_{j=1}^{q-1} (y - j*t)
    Qt = [Fraction(0), Fraction(1)]
    for j in range(1, q):
        Qt = poly_uni_mul(Qt, [-j * t_val, Fraction(1)])
    assert len(Pt) == p + 1 and len(Qt) == q + 1
    # F(x) = x^q * Pt(x) + lam * sum_{j=0}^q Qt[j] * eps^j * x^{q-j}
    F = [Fraction(0)] * (p + q + 1)
    for i, c in enumerate(Pt):
        F[i + q] += c
    for j, c in enumerate(Qt):
        F[q - j] += lam * c * (eps_val ** j)
    return poly_uni_trim(F)


def verify_five_conics_smoothability(force_wrong_eps_sign=False):
    # Q2 = y^2 - xz: Veronese image (s^2, st, t^2) satisfies Q2 = 0 and has full Vandermonde rank d+1
    for d in (4, 5, 6):
        pts = [(Fraction(k * k), Fraction(k), Fraction(1)) for k in range(d + 1)]
        for vx, vy, vz in pts:
            assert vy * vy - vx * vz == 0
        mons = list(combinations_with_replacement((0, 1, 2), d))
        mat = []
        for vx, vy, vz in pts:
            v = (vx, vy, vz)
            row = []
            for m in mons:
                val = Fraction(1)
                for idx in m:
                    val *= v[idx]
                row.append(val)
            mat.append(row)
        assert rational_rref_rank(mat) == d + 1, f"Q2 Vandermonde rank failed at d={d}"

    # Q3 = x^2 + y^2: exact polynomial identity for odd regular (2m-1)-gon on x^2+y^2 = eps^2:
    # ((x+iy)^m - eps*(x-iy)^{m-1})*(x+iy)^{m-1} == (x+iy)^{2m-1} - eps*(x^2+y^2)^{m-1}
    vt, (x, y, eps) = poly_vars(("x", "y", "eps"))
    for m in (2, 3, 4, 5):
        re_m, im_m = complex_power_re_im(x, y, m)
        re_m1, im_m1 = complex_power_re_im(x, y, m - 1)
        re_2m1, im_2m1 = complex_power_re_im(x, y, 2 * m - 1)
        # (x-iy)^{m-1} = re_m1 - i im_m1
        # A = (re_m - eps*re_m1) + i*(im_m + eps*im_m1)
        A_re = re_m - eps * re_m1
        A_im = im_m + eps * im_m1
        # Product A * (re_m1 + i*im_m1)
        P_re = A_re * re_m1 - A_im * im_m1
        P_im = A_re * im_m1 + A_im * re_m1
        assert P_re == re_2m1 - eps * ((x ** 2 + y ** 2) ** (m - 1)), f"Q3 Re identity failed m={m}"
        assert P_im == im_2m1, f"Q3 Im identity failed m={m}"

    # Q4 = xy Type (i): (0,0) + (i*t, 0) + (0, j*t) gives rank a+b-1 in degree max(a,b)
    for a in range(1, 5):
        for b in range(1, 5):
            r = a + b - 1
            pts = [(Fraction(0), Fraction(0), Fraction(1))]
            pts += [(Fraction(i), Fraction(0), Fraction(1)) for i in range(1, a)]
            pts += [(Fraction(0), Fraction(j), Fraction(1)) for j in range(1, b)]
            assert len(pts) == r
            for vx, vy, _ in pts:
                assert vx * vy == 0
            deg = max(a, b, 4)
            mons = list(combinations_with_replacement((0, 1, 2), deg))
            mat = []
            for v in pts:
                row = []
                for mon in mons:
                    val = Fraction(1)
                    for idx in mon:
                        val *= v[idx]
                    row.append(val)
                mat.append(row)
            assert rational_rref_rank(mat) == r

    # Q4 = xy Type (ii): exact Sturm real-root count for (xy - eps, P_t(x) + lam*Q_t(y))
    # Must have EXACTLY p + q distinct real roots for all 1 <= p, q <= 4 and lam in {1, -1, 2, -3}
    sturm_cases_checked = 0
    for p in range(1, 5):
        for q in range(1, 5):
            for lam in (1, -1, 2, -3):
                t_val = Fraction(1, 10)
                # c1 = P_t'(0) = (-1)^{p-1} (p-1)! t^{p-1}, c2 = lam * (-1)^{q-1} (q-1)! t^{q-1}
                sgn_c1 = 1 if (p - 1) % 2 == 0 else -1
                sgn_c2 = (1 if lam > 0 else -1) * (1 if (q - 1) % 2 == 0 else -1)
                eps_sign = -(sgn_c1 * sgn_c2)
                if force_wrong_eps_sign and p == 1 and q == 1 and lam == 1:
                    eps_sign = -eps_sign
                eps_val = eps_sign * (Fraction(1, 1000) ** 2)
                F = q4_type2_resultant_poly(p, q, lam, t_val, eps_val)
                assert len(F) - 1 == p + q
                nroots = sturm_real_root_count(F)
                assert nroots == p + q, f"Q4 Type(ii) Sturm failed for p={p},q={q},lam={lam}: got {nroots}"
                sturm_cases_checked += 1

    # Q5 = x^2: CRT smoothing for all 0 <= b <= a <= 4 (length r = a+b <= 5 in degree 4)
    # Points: (0, j*t) and (delta, j*t - mu_j*delta) for j=1..b, plus (0, k*t) for k=b+1..a
    for a in range(1, 5):
        for b in range(0, a + 1):
            r = a + b
            if r > 5:
                continue
            pts = []
            t_val = Fraction(1, 5)
            delta = Fraction(1, 100)
            for j in range(1, b + 1):
                mu_j = Fraction(j, 3)  # arbitrary real tangent slope
                pts.append((Fraction(0), j * t_val, Fraction(1)))
                pts.append((delta, j * t_val - mu_j * delta, Fraction(1)))
            for k in range(b + 1, a + 1):
                pts.append((Fraction(0), k * t_val, Fraction(1)))
            assert len(pts) == r
            mons = list(combinations_with_replacement((0, 1, 2), 4))
            mat = []
            for v in pts:
                row = []
                for mon in mons:
                    val = Fraction(1)
                    for idx in mon:
                        val *= v[idx]
                    row.append(val)
                mat.append(row)
            assert rational_rref_rank(mat) == r, f"Q5 CRT rank failed for a={a},b={b}"

    return sturm_cases_checked


# =============================================================================
# Check 7: Exact Macaulay/Sperner Bounds & Binary Re((x+iy)^d) Rank-d Witnesses
# =============================================================================

def macaulay_next(val, deg):
    """Exact Macaulay upper bound ((val)_{(deg)})_1^1."""
    if val == 0:
        return 0
    rem = val
    out = 0
    for i in range(deg, 0, -1):
        if rem == 0:
            break
        # Find largest n_i >= i with comb(n_i, i) <= rem
        n_i = i
        while comb(n_i + 1, i) <= rem:
            n_i += 1
        rem -= comb(n_i, i)
        out += comb(n_i + 1, i + 1)
    assert rem == 0
    return out


def verify_macaulay_wlp_and_normal_forms(sperner_slack=0):
    # Verify h_2 = 5 => Macaulay bound h_j <= 2j+1 for j >= 2 => Sperner <= k + 1 for all k = 5..30
    h = 5
    for j in range(2, 20):
        assert h == 2 * j + 1, f"Macaulay bound mismatch at j={j}: {h}"
        h = macaulay_next(h, j)
    for k in range(5, 31):
        max_h = max([1, 3] + [2 * j + 1 for j in range(2, k // 2 + 1)])
        assert max_h <= k + 1 - sperner_slack, f"Sperner bound failed at k={k}"

    # Verify exact rational real-rank-d decompositions of Re((x+iy)^d) for d = 3, 4, 5, 6
    # Using rational points on unit circle: cos(t), sin(t) via (1-s^2)/(1+s^2), 2s/(1+s^2)
    # For a real binary form g of degree d, g(d/dx, d/dy) Re((x+iy)^d) = d! Re(g(1, i)).
    # With d-1 fixed distinct rational lines, the last line (c x + e y) is determined linearly over Q.
    for d in (3, 4, 5, 6):
        vt, (x, y) = poly_vars(("x", "y"))
        target = re_weighted_power(Poly.const(vt, 1), Poly.const(vt, 0), x, y, d)
        # Pick d-1 distinct integer slopes t_k = 2*k + 1 (k=0..d-2): linear forms (x - t_k y)
        slopes = [2 * k + 1 for k in range(d - 1)]
        h_poly = Poly.const(vt, 1)
        for s in slopes:
            h_poly = h_poly * (x - s * y)
        # Apply operator (x h) and (y h) to target (degree d, so the result is a constant)
        def apply_bin_op(op, form):
            res = Fraction(0)
            for (ex, ey), c in op.terms.items():
                val = form.diff("x", ex).diff("y", ey)
                if not val.is_zero():
                    res += c * val.terms[(0, 0)]
            return res

        L_xh = apply_bin_op(x * h_poly, target)
        L_yh = apply_bin_op(y * h_poly, target)
        assert L_yh != 0 or L_xh != 0
        # Build d distinct real points (a_k, b_k) corresponding to the roots of (L_yh * x - L_xh * y) * h_poly
        # Operator (x - s y) kills (s x + y)^d; operator (L_yh x - L_xh y) kills (L_xh x + L_yh y)^d.
        pts = [(Fraction(s), Fraction(1)) for s in slopes]
        pts.append((L_xh, L_yh))
        # Verify the last point is distinct projectively from the first d-1
        for k in range(d - 1):
            assert pts[k][0] * pts[-1][1] - pts[k][1] * pts[-1][0] != 0
        # Solve linearly for exact rational weights c_1..c_d so sum c_k (a_k x + b_k y)^d == target
        # Monomials x^{d-j} y^j (j=0..d): (d+1) equations in d unknowns.
        A_mat = []
        rhs_vec = []
        for j in range(d + 1):
            row = [Fraction(comb(d, j)) * (a_k ** (d - j)) * (b_k ** j) for (a_k, b_k) in pts]
            A_mat.append(row)
            rhs_vec.append(target.terms.get((d - j, j), Fraction(0)))
        # Solve first d equations and verify ALL d+1 equations.
        aug = [A_mat[r] + [rhs_vec[r]] for r in range(d + 1)]
        assert rational_rref_rank(A_mat) == d
        assert rational_rref_rank(aug) == d, f"Re((x+iy)^{d}) not in span of {d} real powers"

    # Verify exact h_1 = 3, h_2 = 4, and Ann(T)_2 = J for all 4 normal forms at d = 4, 5, 6
    vt3, (x, y, z) = poly_vars(("x", "y", "z"))
    one = Poly.const(vt3, 1)
    two = Poly.const(vt3, 2)
    for d in (4, 5, 6):
        forms = [
            ("II.2a", re_weighted_power(one, two, x, y, d) + z ** d + 3 * (x + z) ** d,
             [y * z, x ** 2 + y ** 2 - x * z]),
            ("II.2b", re_weighted_power(one, two, x, y, d) + z ** d + 3 * x * (z ** (d - 1)),
             [y * z, x ** 2 + y ** 2]),
            ("II.3a", re_weighted_power(one, two, x, y, d) + re_weighted_power(two, one, x, z, d),
             [y * z, x ** 2 + y ** 2 + z ** 2]),
            ("II.3b", re_weighted_power(one, two, x, y, d) + re_weighted_power(two, one, x, y, d - 1) * z,
             [z ** 2, x ** 2 + y ** 2]),
        ]
        mons_1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        mons_2 = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
        mons_d1 = [(i, j, d - 1 - i - j) for i in range(d) for j in range(d - i)]
        mons_d2 = [(i, j, d - 2 - i - j) for i in range(d - 1) for j in range(d - 1 - i)]
        for name, F, gens in forms:
            # h_1
            M1 = []
            for ex, ey, ez in mons_1:
                df = F.diff("x", ex).diff("y", ey).diff("z", ez)
                M1.append([df.terms.get(m, Fraction(0)) for m in mons_d1])
            assert rational_rref_rank(M1) == 3, f"{name} d={d} not concise"
            # h_2
            M2 = []
            for ex, ey, ez in mons_2:
                df = F.diff("x", ex).diff("y", ey).diff("z", ez)
                M2.append([df.terms.get(m, Fraction(0)) for m in mons_d2])
            assert rational_rref_rank(M2) == 4, f"{name} d={d} h2 != 4"
            # Verify both generators of J annihilate F
            for g in gens:
                acc = Poly.const(vt3, 0)
                for (ex, ey, ez), c in g.terms.items():
                    acc = acc + c * F.diff("x", ex).diff("y", ey).diff("z", ez)
                assert acc.is_zero(), f"{name} d={d} generator failed to annihilate F"

    return True


def run_all():
    verify_weierstrass_cubic_limit()
    verify_koszul_rank1_bound()
    verify_aronhold_pfaffian_identities()
    verify_cubic_hessian_identities()
    verify_petersen_and_rank2()
    verify_ii3b_2slot_obstruction()
    sturm_count = verify_five_conics_smoothability()
    verify_macaulay_wlp_and_normal_forms()
    print(
        f"Exact verification complete: Weierstrass limit, Koszul-Ottaviani Pfaffians (4 families + 4 calibrations), "
        f"cubic Hessians (6 identities), Petersen KG(5,2) (1024 colorings), II.3b 2-slot obstruction, "
        f"5-conic smoothability ({sturm_count} exact Sturm checks), Macaulay-Sperner arithmetic (k=5..30), "
        f"and 4 normal forms (d=4,5,6) all verified."
    )


if __name__ == "__main__":
    run_all()
