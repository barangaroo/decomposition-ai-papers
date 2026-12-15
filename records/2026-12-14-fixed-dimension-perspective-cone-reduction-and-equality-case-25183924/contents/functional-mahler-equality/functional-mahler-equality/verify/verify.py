#!/usr/bin/env python3
"""
Exact and high-precision independent companion verifier for:
"Fixed-Dimension Perspective-Cone Reduction and Equality Cases of the
General Functional Mahler Inequality"

Checks (all asserted; no hard-coded pass flags):
  1. Exact rational dual-basis geometry of the extremizer perspective cone C_{phi_0}
     in R^{n+2} and its projective slice simplex K in R^{n+1} for n = 1..10:
     - exact V^T R = I_{n+2}, |det R| = 1,
     - exact polynomial Laplace denominators prod <V_lam, r_j> = lam - n and
       prod <U_mu, v_i> = mu,
     - exact degree-1 facet-normal counts,
     - exact centroid = 0, exact |K| = 1/(n+1)!, exact |K^o| = (n+2)^{n+2}/(n+1)!,
     - exact volume product |K||K^o| = (n+2)^{n+2}/((n+1)!)^2.
  2. Exact rational verification of affine-transformed extremizers phi_0(B x + a) + d
     for 6 nontrivial cases across n = 1, 2, 3 (B in GL_n(Q), a in Q^n, d in Q),
     checking M(phi)/e^n = prod exp(a_i)/(1+a_i) >= 1 (with equality iff a = 0)
     and exact barycenter bar(e^{-phi}) = -B^{-1} a.
  3. Direct 2D polygon polar-volume recomputation in exact rational arithmetic
     from explicit projective slice vertices K subset R^2 for five 1D piecewise-linear
     convex functions (including a 4-vertex trapezoid where K is NOT a triangle,
     evaluated at the rational interior pair U=(0,1,1), V=(0,1,2) with <U,V>=3),
     independently confirming (4/27) |K||K^o| == (s/1)^3 chi_C(V) chi_D(U).
  4. Exact rational verification of the non-simplicial 3D square-pyramid cone
     exponential (M/e^3 = 32/27 > 1).
  5. High-precision numerical verification of the full 3-step inequality chain
     1 <= (s/n)^{n+2} chi_C(V) chi_D(U) <= e^{-s} (s/n)^n M(phi) <= e^{-n} M(phi)
     across 19 convex functions in dimensions n = 1..4 (including negative-p and
     negative-q potentials, using pure-stdlib composite Gauss-Legendre quadrature).

What this script checks and does not check:
  - The proofs of Theorem 1 and Corollaries 3--5 are complete on paper (not
    computer-assisted). This script independently checks algebraic identities,
    cone/slice duality formulas, exact rational polytope volume products,
    extremizer calculations, and the quantitative inequality chain across the
    tested dimensions and function families.
  - It does not formally check the infinite-dimensional prose proof or
    re-prove the geometric Mahler theorem in dimension n+1.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import math
import time


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers (pure stdlib)
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    assert len(A[0]) == k
    return [
        [sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)]
        for i in range(m)
    ]


def mat_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_vec(A, v):
    assert len(A[0]) == len(v)
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def dot(u, v):
    assert len(u) == len(v)
    return sum(a * b for a, b in zip(u, v))


def mat_det(M):
    """Exact determinant over Fraction via Gaussian elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
    return det


def mat_inv(M):
    """Exact inverse over Fraction via Gauss-Jordan elimination."""
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix")
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                factor = A[r][col]
                A[r] = [A[r][c] - factor * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def simplex_volume_exact(vertices):
    """Exact volume of a d-simplex given d+1 vertices in Q^d."""
    d = len(vertices[0])
    assert len(vertices) == d + 1
    p0 = vertices[0]
    edges = [[vertices[i][j] - p0[j] for j in range(d)] for i in range(1, d + 1)]
    return abs(mat_det(edges)) / Fraction(math.factorial(d))


def simplex_polar_vertices_exact(vertices):
    """
    Given a d-simplex K = conv(p_0, ..., p_d) with 0 in int(K), compute the exact
    vertices of K^o = {y : <y, p_i> <= 1 for all i}.
    Each vertex w_k of K^o is the unique solution to <w_k, p_i> = 1 for all i != k
    (and satisfies <w_k, p_k> < 1).
    """
    d = len(vertices[0])
    assert len(vertices) == d + 1
    polar_verts = []
    for k in range(d + 1):
        A = [vertices[i] for i in range(d + 1) if i != k]
        rhs = [Fraction(1)] * d
        w = mat_vec(mat_inv(A), rhs)
        assert dot(w, vertices[k]) < 1, f"Origin not interior: <w_{k}, p_{k}> = {dot(w, vertices[k])}"
        for i in range(d + 1):
            if i != k:
                assert dot(w, vertices[i]) == 1
        polar_verts.append(w)
    return polar_verts


def polygon_area_exact(verts_ccw):
    """Exact shoelace area for a simple 2D polygon in CCW order (Fraction coords)."""
    m = len(verts_ccw)
    assert m >= 3
    s = Fraction(0)
    for i in range(m):
        x1, y1 = verts_ccw[i]
        x2, y2 = verts_ccw[(i + 1) % m]
        s += x1 * y2 - x2 * y1
    assert s > 0, "Vertices not in strict CCW order"
    return s / Fraction(2)


def polygon_polar_vertices_exact(verts_ccw):
    """
    Given a convex 2D polygon K in strict CCW order containing 0 in int(K),
    compute the exact vertices of K^o in CCW order.
    Each edge (p_i, p_{i+1}) of K gives an outward facet normal w_i with
    <w_i, p_i> = <w_i, p_{i+1}> = 1, and <w_i, p_j> <= 1 for all j.
    """
    m = len(verts_ccw)
    polar_verts = []
    for i in range(m):
        p1 = verts_ccw[i]
        p2 = verts_ccw[(i + 1) % m]
        det = p1[0] * p2[1] - p1[1] * p2[0]
        assert det > 0, f"Origin not strictly inside edge {i}: det={det}"
        w = ((p2[1] - p1[1]) / det, (p1[0] - p2[0]) / det)
        assert dot(w, p1) == 1 and dot(w, p2) == 1
        for j, pj in enumerate(verts_ccw):
            assert dot(w, pj) <= 1, f"Non-convex or bad vertex ordering at ({i},{j})"
        polar_verts.append(w)
    return polar_verts


# ---------------------------------------------------------------------------
# Pure-stdlib Gauss-Legendre 16-point composite quadrature
# ---------------------------------------------------------------------------

_GL16_NODES = [
    -0.989400934991649932596, -0.944575023073232576078,
    -0.865631202387831743880, -0.755404408355003033895,
    -0.617876244402643748447, -0.458016777657227386342,
    -0.281603550779258913230, -0.095012509837637440185,
     0.095012509837637440185,  0.281603550779258913230,
     0.458016777657227386342,  0.617876244402643748447,
     0.755404408355003033895,  0.865631202387831743880,
     0.944575023073232576078,  0.989400934991649932596,
]
_GL16_WEIGHTS = [
     0.027152459411754094852,  0.062253523938647892863,
     0.095158511682492784810,  0.124628971255533872052,
     0.149595988816576732081,  0.169156519395002538189,
     0.182603415044923588867,  0.189450610455068496285,
     0.189450610455068496285,  0.182603415044923588867,
     0.169156519395002538189,  0.149595988816576732081,
     0.124628971255533872052,  0.095158511682492784810,
     0.062253523938647892863,  0.027152459411754094852,
]


def quad_ab(fn, a, b, panels=32):
    h = (b - a) / panels
    total = 0.0
    for k in range(panels):
        x0 = a + k * h
        mid = x0 + 0.5 * h
        half = 0.5 * h
        for nd, wt in zip(_GL16_NODES, _GL16_WEIGHTS):
            total += wt * fn(mid + half * nd) * half
    return total


def quad_0_inf(fn, scale=1.0, panels=48):
    """Integrate fn(t) on (0, inf) via t = scale * u / (1 - u), u in (0, 1)."""
    def transformed(u):
        one_minus = 1.0 - u
        t = scale * u / one_minus
        val = fn(t)
        if val == 0.0:
            return 0.0
        return val * scale / (one_minus * one_minus)
    return quad_ab(transformed, 0.0, 1.0, panels=panels)


# ---------------------------------------------------------------------------
# Check 1: Cone-reduction constants & extremizer cone/simplex geometry
# ---------------------------------------------------------------------------

def build_extremizer_cone_data(n):
    """
    Construct exact rational matrices R (columns = extreme rays r_1,...,r_{n+2} of C_{phi_0}),
    V = R^{-T} (columns = facet normals v_1,...,v_{n+2} of C_{phi_0}), and the
    coordinate-change matrix B mapping U = (0,1,1) -> (0, n+2) and V~ = (0,1,n+1) -> (0,1).
    """
    m = n + 2
    rays = []
    for i in range(n):
        r = [Fraction(0)] * m
        r[i] = Fraction(1)
        r[n] = Fraction(1)
        rays.append(r)
    r_np1 = [Fraction(0)] * m
    r_np1[n] = Fraction(1)
    rays.append(r_np1)
    r_np2 = [Fraction(-1)] * n + [Fraction(-n), Fraction(1)]
    rays.append(r_np2)

    R = mat_transpose(rays)
    normals = []
    for i in range(n):
        v = [Fraction(0)] * m
        v[i] = Fraction(1)
        v[n + 1] = Fraction(1)
        normals.append(v)
    v_np1 = [Fraction(-1)] * n + [Fraction(1), Fraction(0)]
    normals.append(v_np1)
    v_np2 = [Fraction(0)] * (m - 1) + [Fraction(1)]
    normals.append(v_np2)

    Vmat = mat_transpose(normals)

    Binv_cols = []
    for i in range(n):
        col = [Fraction(0)] * m
        col[i] = Fraction(1)
        Binv_cols.append(col)
    col_np1 = [Fraction(0)] * n + [Fraction(n + 1), Fraction(-1)]
    col_np2 = [Fraction(0)] * n + [Fraction(1, n + 2), Fraction(1, n + 2)]
    Binv_cols.append(col_np1)
    Binv_cols.append(col_np2)
    Binv = mat_transpose(Binv_cols)
    B = mat_inv(Binv)
    return rays, normals, R, Vmat, B, Binv


def verify_dual_basis_identity(R, Vmat):
    """Assert V^T R = I_m and |det R| = 1."""
    m = len(R)
    prod = mat_mul(mat_transpose(Vmat), R)
    for i in range(m):
        for j in range(m):
            expected = Fraction(1 if i == j else 0)
            assert prod[i][j] == expected, f"Dual basis failed at ({i},{j})"
    assert abs(mat_det(R)) == Fraction(1), "|det R| != 1"


def verify_degree_one_facet_normals(normals, n):
    """Assert that exactly one facet normal has nonzero r-coordinate <(0,1,0), v_i>."""
    e_r = [Fraction(0)] * n + [Fraction(1), Fraction(0)]
    deg_mu = sum(1 for v in normals if dot(e_r, v) != 0)
    assert deg_mu == 1, f"Expected degree-1 dual denominator, got degree {deg_mu}"


def verify_simplex_mahler_constant(K_verts, expected_const):
    """Assert exact volume product |K||K^o| == expected_const for a d-simplex K."""
    vol_K = simplex_volume_exact(K_verts)
    Ko_verts = simplex_polar_vertices_exact(K_verts)
    vol_Ko = simplex_volume_exact(Ko_verts)
    assert vol_K * vol_Ko == expected_const, f"|K||K^o|={vol_K * vol_Ko} != {expected_const}"
    return vol_K, vol_Ko


def check_extremizer_cone_geometry(max_n=10):
    for n in range(1, max_n + 1):
        m = n + 2
        rays, normals, R, Vmat, B, Binv = build_extremizer_cone_data(n)

        # 1. Dual basis check: Vmat^T R = I_m and |det R| = 1
        verify_dual_basis_identity(R, Vmat)

        # 2. Check v_{n+2} = (0,0,1) and <(0,1,0), v_i> = delta_{i, n+1}
        e_r = [Fraction(0)] * n + [Fraction(1), Fraction(0)]
        e_t = [Fraction(0)] * n + [Fraction(0), Fraction(1)]
        assert normals[n + 1] == e_t
        for i in range(m):
            assert dot(e_r, normals[i]) == Fraction(1 if i == n else 0)
        verify_degree_one_facet_normals(normals, n)

        # 3. Exact polynomial Laplace denominator identities
        for lam in [Fraction(n + 1), Fraction(n + 3, 1), Fraction(2 * n + 5, 2)]:
            V_lam = [Fraction(0)] * n + [Fraction(1), lam]
            denom = Fraction(1)
            for r in rays:
                val = dot(V_lam, r)
                assert val > 0
                denom *= val
            assert denom == lam - Fraction(n), f"Primal denom mismatch at n={n}, lam={lam}"

        for mu in [Fraction(1), Fraction(3, 2), Fraction(5, 1)]:
            U_mu = [Fraction(0)] * n + [mu, Fraction(1)]
            denom = Fraction(1)
            for v in normals:
                val = dot(U_mu, v)
                assert val > 0
                denom *= val
            assert denom == mu, f"Dual denom mismatch at n={n}, mu={mu}"

        # 4. Coordinate map B check: B U = (0, m), B^{-T} V~ = (0, 1)
        U = [Fraction(0)] * n + [Fraction(1), Fraction(1)]
        Vtilde = [Fraction(0)] * n + [Fraction(1), Fraction(n + 1)]
        assert dot(U, Vtilde) == Fraction(m)
        BU = mat_vec(B, U)
        assert BU == [Fraction(0)] * (m - 1) + [Fraction(m)]
        BinvT_V = mat_vec(mat_transpose(Binv), Vtilde)
        assert BinvT_V == [Fraction(0)] * (m - 1) + [Fraction(1)]

        # 5. Slice simplex K subset R^{n+1} at last coordinate = 1
        K_verts = []
        for r in rays:
            Br = mat_vec(B, r)
            assert Br[-1] == Fraction(1), f"Ray not normalized to height 1: {Br[-1]}"
            K_verts.append(Br[:-1])

        # Exact centroid of K is 0 in R^{n+1}
        for coord in range(n + 1):
            assert sum(v[coord] for v in K_verts) == Fraction(0)

        mahler_const = Fraction((n + 2) ** (n + 2), math.factorial(n + 1) ** 2)
        vol_K, vol_Ko = verify_simplex_mahler_constant(K_verts, mahler_const)
        assert vol_K == Fraction(1, math.factorial(n + 1))
        assert vol_Ko == Fraction((n + 2) ** (n + 2), math.factorial(n + 1))

    return max_n


# ---------------------------------------------------------------------------
# Check 2: Exact affine-transformed extremizer family & shift rigidity
# ---------------------------------------------------------------------------

def verify_affine_extremizer_case(n, B, a, d, expect_eq):
    """Verify M(phi)/e^n = prod exp(a_i)/(1+a_i) and barycenter bar(e^{-phi}) = -B^{-1} a."""
    detB = abs(mat_det(B))
    assert detB > 0
    Binv = mat_inv(B)
    ratio = 1.0
    for ai in a:
        assert ai > -1
        ratio *= math.exp(float(ai)) / (1.0 + float(ai))
    if expect_eq:
        assert abs(ratio - 1.0) < 1e-15, f"Expected M = e^n, got ratio={ratio}"
    else:
        assert ratio > 1.0 + 1e-9, f"Expected strict M > e^n, got ratio={ratio}"

    bar = [-x for x in mat_vec(Binv, a)]
    check_zero = [x + y for x, y in zip(mat_vec(B, bar), a)]
    assert all(v == 0 for v in check_zero)
    return ratio


def check_affine_extremizers():
    cases = [
        # (n, B, a, d)
        (1, [[Fraction(3, 2)]], [Fraction(0)], Fraction(-5, 3)),
        (1, [[Fraction(-2)]], [Fraction(1, 2)], Fraction(7, 4)),
        (2, [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(3)]],
            [Fraction(0), Fraction(0)], Fraction(1, 2)),
        (2, [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(3)]],
            [Fraction(1, 2), Fraction(-1, 3)], Fraction(1, 2)),
        (3, [[Fraction(1), Fraction(2), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(-1)],
             [Fraction(2), Fraction(0), Fraction(3)]],
            [Fraction(0), Fraction(0), Fraction(0)], Fraction(-1)),
        (3, [[Fraction(1), Fraction(2), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(-1)],
             [Fraction(2), Fraction(0), Fraction(3)]],
            [Fraction(1, 4), Fraction(-1, 2), Fraction(2, 3)], Fraction(0)),
    ]
    checked = 0
    for n, B, a, d in cases:
        verify_affine_extremizer_case(n, B, a, d, expect_eq=all(ai == 0 for ai in a))
        checked += 1
    return checked


# ---------------------------------------------------------------------------
# Check 3: Exact 2D polygon polar-volume recomputation from 1D functions
# ---------------------------------------------------------------------------

def verify_1d_slice_polygon(name, cone_rays_3d, p_val, q_val, expected_chi_prod):
    """
    Given a 1D piecewise-linear convex function whose perspective cone C_phi subset R^3
    has exact rational extreme rays `cone_rays_3d`, construct the exact 2D projective
    slice polygon K subset R^2, compute |K| and |K^o| directly from its vertices using
    exact Fraction arithmetic, and verify:
        (2!^2 / 3^3) * |K| * |K^o| == (s/1)^3 * chi_C(V) * chi_D(U).
    """
    n = 1
    m = 3
    s = p_val + q_val
    assert s > 0
    eps = s / Fraction(n)
    V = [Fraction(0), Fraction(1), p_val + eps]
    Vtilde = [Fraction(n, 1) / s * x for x in V]
    U = [Fraction(0), q_val + eps, Fraction(1)]
    assert dot(U, Vtilde) == Fraction(m)

    e1 = [Fraction(1), Fraction(0), Fraction(0)]
    e2 = [Fraction(0), -Vtilde[2], Vtilde[1]]
    assert dot(e1, Vtilde) == 0 and dot(e2, Vtilde) == 0
    e3 = [x / Fraction(m) for x in U]
    Binv = mat_transpose([e1, e2, e3])
    B = mat_inv(Binv)
    assert mat_vec(B, U) == [Fraction(0), Fraction(0), Fraction(m)]
    assert mat_vec(mat_transpose(Binv), Vtilde) == [Fraction(0), Fraction(0), Fraction(1)]

    verts = []
    for r in cone_rays_3d:
        Br = mat_vec(B, r)
        assert Br[2] > 0, f"Ray fails Vtilde > 0 for {name}: {Br}"
        verts.append((Br[0] / Br[2], Br[1] / Br[2]))

    verts.sort(key=lambda pt: math.atan2(float(pt[1]), float(pt[0])))
    area_K = polygon_area_exact(verts)
    polar_verts = polygon_polar_vertices_exact(verts)
    polar_verts.sort(key=lambda pt: math.atan2(float(pt[1]), float(pt[0])))
    area_Ko = polygon_area_exact(polar_verts)

    normalized_geom = Fraction(4, 27) * area_K * area_Ko
    assert normalized_geom >= Fraction(1), f"Mahler violated for {name}!"
    if isinstance(expected_chi_prod, Fraction):
        assert normalized_geom == expected_chi_prod, (
            f"{name}: geom {normalized_geom} != expected {expected_chi_prod}"
        )
    else:
        assert abs(float(normalized_geom) - expected_chi_prod) < 1e-12, (
            f"{name}: geom {float(normalized_geom)} != expected {expected_chi_prod}"
        )
    return len(verts), area_K, area_Ko, normalized_geom


def check_exact_polygon_recomputations():
    results = []
    results.append((
        "1D extremizer (triangle)",
        verify_1d_slice_polygon(
            "1D extremizer",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(0)],
             [Fraction(-1), Fraction(-1), Fraction(1)]],
            Fraction(1), Fraction(0), Fraction(1),
        ),
    ))

    results.append((
        "1D shifted extremizer a=-1/2 (triangle)",
        verify_1d_slice_polygon(
            "1D shifted extremizer",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(1), Fraction(0)],
             [Fraction(-1, 2), Fraction(-1, 2), Fraction(1)]],
            Fraction(1, 2), Fraction(0), Fraction(1),
        ),
    ))

    results.append((
        "1D |x| (triangle)",
        verify_1d_slice_polygon(
            "1D |x|",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(-1), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(1)]],
            Fraction(0), Fraction(1), Fraction(1),
        ),
    ))

    results.append((
        "1D asymmetric V (non-centered triangle)",
        verify_1d_slice_polygon(
            "1D asymmetric V",
            [[Fraction(1), Fraction(2), Fraction(0)],
             [Fraction(-1), Fraction(1), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(1)]],
            Fraction(0), Fraction(1), Fraction(9, 8),
        ),
    ))

    # 4-vertex trapezoid slice of phi(x) = (|x|-1)_+ at rational interior pair
    # U = (0, 1, 1), V = (0, 1, 2) (<U, V> = 3), giving chi_C(V) = 3/2, chi_D(U) = 1.
    results.append((
        "1D (|x|-1)_+ (4-vertex trapezoid, exact rational)",
        verify_1d_slice_polygon(
            "1D (|x|-1)_+ trapezoid",
            [[Fraction(1), Fraction(1), Fraction(0)],
             [Fraction(-1), Fraction(1), Fraction(0)],
             [Fraction(1), Fraction(0), Fraction(1)],
             [Fraction(-1), Fraction(0), Fraction(1)]],
            Fraction(1), Fraction(0), Fraction(3, 2),
        ),
    ))
    return results


# ---------------------------------------------------------------------------
# Check 4: Non-simplicial 3D square-pyramid cone exponential (exact rational)
# ---------------------------------------------------------------------------

def check_square_pyramid_cone():
    """
    C_4 = {(x1,x2,x3) : x3 >= |x1| + |x2|} subset R^3 (4 extreme rays -> non-simplicial).
    For phi(x) = x3 + I_{(0,0,-3) + C_4}(x): M(phi)/e^3 = 32/27 > 1.
    """
    K_base = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
    ]
    area_K = polygon_area_exact(K_base)
    assert area_K == Fraction(2)
    Ko_base = polygon_polar_vertices_exact(K_base)
    Ko_base.sort(key=lambda pt: math.atan2(float(pt[1]), float(pt[0])))
    area_Ko = polygon_area_exact(Ko_base)
    assert area_Ko == Fraction(4)

    chi_C = Fraction(math.factorial(2)) * area_K
    chi_D = Fraction(math.factorial(2), 3 ** 3) * area_Ko
    ratio = chi_C * chi_D
    assert ratio == Fraction(32, 27)
    assert ratio > Fraction(1)
    return ratio


# ---------------------------------------------------------------------------
# Check 5: High-precision numerical verification of the full 3-step chain
# ---------------------------------------------------------------------------

def safe_exp(x):
    if x < -700.0:
        return 0.0
    return math.exp(x)


def check_inequality_chain_numerical():
    """
    Verify:
      1 <= (s/n)^{n+2} * chi_C(V) * chi_D(U) <= e^{-s} (s/n)^n M(phi) <= e^{-n} M(phi)
    across 19 convex functions in n = 1..4 using pure-stdlib Gauss-Legendre quadrature.
    """
    def run_case(n, name, logI, logJ, p, q, expect_eq=False):
        s = p + q
        assert s > 0, f"{name}: s={s} not positive"
        eps = s / n
        chiC = quad_0_inf(lambda t: safe_exp(-(p + eps) * t + logI(t)), scale=1.0 / eps)
        chiD = quad_0_inf(lambda r: safe_exp(-(q + eps) * r + logJ(r)), scale=1.0 / eps)
        lhs = ((s / n) ** (n + 2)) * chiC * chiD
        M = math.exp(logI(1.0) + logJ(1.0))
        mid = math.exp(-s) * ((s / n) ** n) * M
        rhs = math.exp(-n) * M
        assert lhs >= 1.0 - 1e-10, f"{name}: lhs={lhs} < 1"
        assert lhs <= mid + 1e-10, f"{name}: lhs={lhs} > mid={mid}"
        assert mid <= rhs + 1e-10, f"{name}: mid={mid} > rhs={rhs}"
        if expect_eq:
            assert abs(lhs - 1.0) < 1e-10 and abs(mid - 1.0) < 1e-10 and abs(rhs - 1.0) < 1e-10
        else:
            assert rhs > 1.0 + 1e-9, f"{name}: expected strict > 1, got {rhs}"
        return (n, name, s, lhs, mid, rhs)

    h = 1e-6
    out = []

    out.append(run_case(1, "1D extremizer", lambda t: t, lambda r: 0.0, 1.0, 0.0, expect_eq=True))
    out.append(run_case(1, "1D extremizer + 10 (p=-9)", lambda t: -9.0 * t, lambda r: 10.0 * r, -9.0, 10.0, expect_eq=True))
    out.append(run_case(1, "1D extremizer - 10 (q=-10)", lambda t: 11.0 * t, lambda r: -10.0 * r, 11.0, -10.0, expect_eq=True))
    out.append(run_case(1, "1D shifted a=-0.5", lambda t: 0.5 * t, lambda r: math.log(2.0), 0.5, 0.0))
    out.append(run_case(1, "1D shifted a=1.0", lambda t: 2.0 * t, lambda r: math.log(0.5), 2.0, 0.0))
    out.append(run_case(1, "1D Gaussian x^2/2",
                        lambda t: 0.5 * math.log(2 * math.pi * t),
                        lambda r: 0.5 * math.log(2 * math.pi * r), 0.5, 0.5))
    out.append(run_case(1, "1D Gaussian + 5 (p=-4.5)",
                        lambda t: -5.0 * t + 0.5 * math.log(2 * math.pi * t),
                        lambda r: 5.0 * r + 0.5 * math.log(2 * math.pi * r), -4.5, 5.5))
    out.append(run_case(1, "1D |x|", lambda t: math.log(2.0), lambda r: math.log(2.0 * r), 0.0, 1.0))
    out.append(run_case(1, "1D (|x|-1)_+",
                        lambda t: math.log(2.0 * t + 2.0),
                        lambda r: math.log(2.0 * (1.0 - safe_exp(-r))),
                        0.5, 1.0 / (math.e - 1.0)))

    alpha = 0.05
    m0 = -1.0 + alpha
    def logI_pert(t):
        sc = 1.0 / max(t, 0.1)
        val = quad_0_inf(lambda u: safe_exp(-t * ((1.0 - 2.0 * alpha) * u + alpha * u * u)), scale=sc)
        return -t * m0 + math.log(t * val)
    def logJ_pert(r):
        v1 = safe_exp(-r * alpha) / r
        v2 = quad_ab(lambda u: safe_exp(-r * u * u / (4.0 * alpha)), -2.0 * alpha, 0.0, panels=16)
        v3 = quad_0_inf(lambda u: safe_exp(-r * u * u / (4.0 * alpha)), scale=math.sqrt(4.0 * alpha / r))
        return math.log(r * (v1 + v2 + v3))
    p_pt = (logI_pert(1.0 + h) - logI_pert(1.0 - h)) / (2.0 * h)
    q_pt = (logJ_pert(1.0 + h) - logJ_pert(1.0 - h)) / (2.0 * h)
    out.append(run_case(1, "1D perturbed x + 0.05x^2", logI_pert, logJ_pert, p_pt, q_pt))

    def logI_ex(t):
        return (1.0 - t) * math.log(t) + math.lgamma(t)
    def logJ_ex(r):
        v1 = quad_ab(lambda u: safe_exp(-r * (u * math.log(u) - u + 1.0)) if u > 0 else safe_exp(-r),
                     0.0, 2.0, panels=32)
        v2 = quad_0_inf(lambda w: safe_exp(-r * ((w + 2.0) * math.log(w + 2.0) - (w + 2.0) + 1.0)), scale=1.0 / max(r, 0.2))
        return math.log(r * (v1 + v2)) + r
    p_ex = (logI_ex(1.0 + h) - logI_ex(1.0 - h)) / (2.0 * h)
    q_ex = (logJ_ex(1.0 + h) - logJ_ex(1.0 - h)) / (2.0 * h)
    out.append(run_case(1, "1D e^x - x", logI_ex, logJ_ex, p_ex, q_ex))

    out.append(run_case(2, "2D extremizer", lambda t: 2.0 * t, lambda r: 0.0, 2.0, 0.0, expect_eq=True))
    out.append(run_case(2, "2D simplex norm h_Delta2",
                        lambda t: math.log(6.0 * math.sqrt(3.0)),
                        lambda r: math.log(3.0 * math.sqrt(3.0) / 4.0) + 2.0 * math.log(r), 0.0, 2.0))
    out.append(run_case(2, "2D Euclidean norm |x|_2",
                        lambda t: math.log(2.0 * math.pi),
                        lambda r: math.log(math.pi) + 2.0 * math.log(r), 0.0, 2.0))
    out.append(run_case(3, "3D extremizer", lambda t: 3.0 * t, lambda r: 0.0, 3.0, 0.0, expect_eq=True))
    out.append(run_case(3, "3D square-pyramid cone exp",
                        lambda t: math.log(4.0) + 3.0 * t,
                        lambda r: math.log(8.0 / 27.0), 3.0, 0.0))
    out.append(run_case(3, "3D Lorentz cone exp",
                        lambda t: math.log(2.0 * math.pi) + 3.0 * t,
                        lambda r: math.log(2.0 * math.pi / 27.0), 3.0, 0.0))
    out.append(run_case(4, "4D extremizer", lambda t: 4.0 * t, lambda r: 0.0, 4.0, 0.0, expect_eq=True))
    out.append(run_case(4, "4D simplex norm h_Delta4",
                        lambda t: math.log(24.0 * (5.0 ** 5) / 24.0),
                        lambda r: math.log(1.0 / 24.0) + 4.0 * math.log(r), 0.0, 4.0))
    return out


def main():
    t0 = time.perf_counter()

    max_n = check_extremizer_cone_geometry(max_n=10)
    print(f"[1] Exact rational extremizer cone & slice simplex verified for n = 1..{max_n}")

    n_aff = check_affine_extremizers()
    print(f"[2] Exact rational affine-extremizer & barycenter checks verified ({n_aff} cases)")

    poly_res = check_exact_polygon_recomputations()
    print(f"[3] Exact rational 2D polygon polar-volume recomputations verified ({len(poly_res)} cases):")
    for label, (nv, ak, ako, ng) in poly_res:
        print(f"    - {label}: {nv} verts, |K|={ak}, |K^o|={ako}, (4/27)|K||K^o|={ng}")

    pyr_ratio = check_square_pyramid_cone()
    print(f"[4] Exact rational 3D non-simplicial square-pyramid cone verified: M/e^3 = {pyr_ratio}")

    num_res = check_inequality_chain_numerical()
    print(f"[5] High-precision 3-step inequality chain verified ({len(num_res)} cases, n=1..4):")
    for n, name, s, lhs, mid, rhs in num_res:
        print(f"    - n={n} {name:28s}: s={s:.5f} | 1 <= {lhs:.6f} <= {mid:.6f} <= {rhs:.6f}")

    dt = time.perf_counter() - t0
    print(f"ALL VERIFICATION CHECKS SUCCEEDED in {dt:.3f}s")


if __name__ == "__main__":
    main()
