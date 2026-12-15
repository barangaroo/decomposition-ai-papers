#!/usr/bin/env python3
"""Exact symbolic verifier (SymPy) for algebraic identities, certificates, and
explicit constructions in:
  "Polystability of Rank-Two Tensor Products and All-Rank Exterior-Power Slope
   Bounds for Hermitian Vector Bundles"

Checks performed (exact arithmetic, zero floating point):
  A. Hitchin endomorphism K_theta and quartic invariant J_4 on bigwedge^3 Z^6:
     - Symbolic polynomial identity tr(K_theta) = 0 and K_theta^2 = J_4 * I_6
       in Z[c_0, ..., c_19];
     - Integrality and primitivity (gcd of coefficients = 1) of J_4;
     - Evaluation on Orbit 5 (e123 + e456) and Orbit 4 (e126 + e135 + e234),
       including direct computation of the induced contraction matrix
       (Q^6/V_3)^* -> bigwedge^2 V_3 from c4.
  B. Explicit splitting families over K = Q(sqrt(-5)), K' = K(sqrt(-1)):
     - Ring structure and relative discriminant (1) of O_{K'} = O_K e_1 + O_K e_2;
     - Exact symbolic Gram identity det(H_{E,u}) = 1 for all u = e^t > 0;
     - Exact O_K-module isomorphism and isometry E_u (x) E_v ~= E_{uv} _|_ E_{u/v}
       (n = 2) and E_u (x) Res(A_2 (x) O_{K'}) ~= F_u _|_ F_{u^-1} (n = 4).
  C. Rank-5, rank-3 exterior-square invariant certificate (after Pei 2026):
     - Exact 15x15 integer determinant det(kappa_3(A0)) = -12 != 0;
     - Exact 30x34 Jacobian rank = 30 for the gl_5 (+) gl_3 orbit map on X_3.
  D. Unified weighted-discriminant exponent and Arakelov-degree identities for
     all factorization profiles of degree 1 <= n <= 10 with all d_r >= 1.

What this verifier checks: all finite algebraic identities, determinants,
ranks, and explicit lattice-splitting isometries used in the paper.
What it does NOT check: analytic inequalities, Harder-Narasimhan theory, or
the Chen-Yuan theorem (proved in prose / cited from arXiv:2611.28474v1).
"""

import math
import sys
import time
from itertools import combinations
import sympy as sp


# ---------------------------------------------------------------------------
# A. Hitchin K_theta and J_4 on bigwedge^3 Z^6
# ---------------------------------------------------------------------------

TRIPLES6 = list(combinations(range(6), 3))
TRIPLE6_IDX = {t: i for i, t in enumerate(TRIPLES6)}


def wedge_sign(a, b):
    if set(a) & set(b):
        return 0, None
    lst = list(a) + list(b)
    inv = sum(1 for i in range(len(lst)) for j in range(i + 1, len(lst)) if lst[i] > lst[j])
    return (-1) ** inv, tuple(sorted(lst))


def build_K_theta_sympy(c):
    """Build 6x6 matrix K_theta with entry (b, a) = coeff_{e_0^...^e_5}((e_a ^ theta) ^ (iota_{e_b^*} theta))."""
    K = sp.zeros(6, 6)
    v_forms = []
    w_forms = []
    for a in range(6):
        va = {}
        for idx, t in enumerate(TRIPLES6):
            if c[idx] == 0:
                continue
            s, u = wedge_sign((a,), t)
            if s:
                va[u] = va.get(u, 0) + s * c[idx]
        v_forms.append(va)
    for b in range(6):
        wb = {}
        for idx, t in enumerate(TRIPLES6):
            if c[idx] == 0 or b not in t:
                continue
            pos = t.index(b)
            rem = t[:pos] + t[pos + 1 :]
            s = (-1) ** pos
            wb[rem] = wb.get(rem, 0) + s * c[idx]
        w_forms.append(wb)
    for a in range(6):
        va = v_forms[a]
        for b in range(6):
            wb = w_forms[b]
            total = sp.Integer(0)
            for u, cu in va.items():
                comp = tuple(x for x in range(6) if x not in u)
                if comp in wb:
                    s, _ = wedge_sign(u, comp)
                    total += s * cu * wb[comp]
            K[b, a] = sp.expand(total)
    return K


def check_hitchin_J4(mutate=False):
    # Full symbolic check over Z[c_0, ..., c_19] using Poly over ZZ
    cs = sp.symbols("c0:20")
    K_sym = build_K_theta_sympy(cs)
    # 1. Trace identically 0
    tr_K = sp.expand(K_sym.trace())
    assert tr_K == 0, f"tr(K_theta) != 0: {tr_K}"

    # 2. K_theta^2 = J_4 * I_6 identically as a polynomial identity in Z[c0..c19]
    K2 = K_sym * K_sym
    J4_poly = sp.Poly(sp.expand(K2[0, 0]), *cs, domain=sp.ZZ)
    if mutate:
        J4_poly = sp.Poly(J4_poly.as_expr() + cs[0] ** 4, *cs, domain=sp.ZZ)
    for i in range(6):
        for j in range(6):
            entry = sp.expand(K2[i, j])
            if i == j:
                assert sp.expand(entry - J4_poly.as_expr()) == 0, f"K^2[{i},{i}] != J_4"
            else:
                assert entry == 0, f"K^2[{i},{j}] != 0"

    # 3. Verify J_4 is primitive integral (all coeffs integers, gcd = 1)
    coeffs = [int(v) for v in J4_poly.coeffs()]
    assert len(coeffs) > 0, "J_4 has no nonzero terms"
    g = math.gcd(*coeffs)
    assert g == 1, f"J_4 is not primitive: gcd = {g}"

    # 4. Orbit 5: theta_5 = e012 + e345
    c5 = [0] * 20
    c5[TRIPLE6_IDX[(0, 1, 2)]] = 1
    c5[TRIPLE6_IDX[(3, 4, 5)]] = 1
    K5 = build_K_theta_sympy(c5)
    assert K5 == sp.diag(1, 1, 1, -1, -1, -1), f"Unexpected K5: {K5}"
    j4_5 = int(J4_poly.eval(c5))
    assert j4_5 == 1, f"J_4(e012+e345) = {j4_5} != 1"

    # 5. Orbit 4 (nullcone, support rank 6): theta_4 = e015 + e024 + e123
    c4 = [0] * 20
    c4[TRIPLE6_IDX[(0, 1, 5)]] = 1
    c4[TRIPLE6_IDX[(0, 2, 4)]] = 1
    c4[TRIPLE6_IDX[(1, 2, 3)]] = 1
    K4 = build_K_theta_sympy(c4)
    assert K4 * K4 == sp.zeros(6, 6), "K4^2 != 0"
    assert K4.rank() == 3, f"rank(K4) = {K4.rank()} != 3"
    assert int(J4_poly.eval(c4)) == 0, "J_4(theta_4) != 0"
    # Verify ker(K4) = Im(K4) = span(e0, e1, e2)
    ker_mat = sp.Matrix.hstack(*K4.nullspace())
    im_mat = sp.Matrix.hstack(*K4.columnspace())
    V3_mat = sp.Matrix.vstack(sp.eye(3), sp.zeros(3, 3))
    assert sp.Matrix.hstack(V3_mat, ker_mat).rank() == 3, "ker(K4) != V3"
    assert sp.Matrix.hstack(V3_mat, im_mat).rank() == 3, "Im(K4) != V3"
    # Compute induced map (Q^6/V3)^* -> bigwedge^2 V3 directly from c4:
    # Check theta_4 lies in bigwedge^2 V3 ^ Q^6 (no triple with <= 1 index in {0,1,2})
    for idx, t in enumerate(TRIPLES6):
        if c4[idx] != 0:
            n_in_v3 = sum(1 for x in t if x < 3)
            assert n_in_v3 >= 2, f"theta_4 has term {t} outside bigwedge^2 V3 ^ Q^6"
    # Build 3x3 matrix of b -> iota_{e_b^*} theta_4 (mod bigwedge^3 V3) for b in {3,4,5}
    v3_pairs = [(0, 1), (0, 2), (1, 2)]
    M_iso = sp.zeros(3, 3)
    for col, b in enumerate((3, 4, 5)):
        for idx, t in enumerate(TRIPLES6):
            if c4[idx] != 0 and b in t:
                pos = t.index(b)
                rem = t[:pos] + t[pos + 1 :]
                assert rem in v3_pairs
                M_iso[v3_pairs.index(rem), col] += ((-1) ** pos) * c4[idx]
    assert abs(int(M_iso.det())) == 1, f"Induced contraction det = {M_iso.det()}"
    return len(coeffs)


# ---------------------------------------------------------------------------
# B. Explicit splitting families over K = Q(sqrt(-5)), K' = K(sqrt(-1))
# ---------------------------------------------------------------------------

def check_splitting_examples(mutate=False):
    s5 = sp.sqrt(5)
    I = sp.I
    w = I * s5  # sqrt(-5), generator of O_K = Z[sqrt(-5)]
    e1 = (1 + s5) / 2
    e2 = I

    def to_Q4(expr):
        expr = sp.expand(expr)
        re = sp.re(expr)
        im = sp.im(expr)
        a = sp.simplify(re.subs(s5, 0))
        b = sp.simplify((re - a) / s5)
        c = sp.simplify(im.subs(s5, 0))
        d = sp.simplify((im - c) / s5)
        return sp.Matrix([a, b, c, d])

    # B1. Verify O_{K'} = O_K e1 + O_K e2 is closed under multiplication and contains 1
    B = sp.Matrix.hstack(to_Q4(e1), to_Q4(w * e1), to_Q4(e2), to_Q4(w * e2))
    assert sp.simplify(B.det() - sp.Rational(1, 4)) == 0
    Binv = B.inv()

    def to_OK2(expr):
        v = sp.simplify(Binv * to_Q4(expr))
        for x in v:
            assert x.is_integer, f"Non-integral O_K coordinate: {v}"
        return (v[0] + v[1] * w, v[2] + v[3] * w)

    # Check 1, e1^2, e1*e2, e2^2 lie in O_K e1 + O_K e2
    assert to_OK2(sp.Integer(1)) == (2, w)
    assert to_OK2(e1 * e1) == (3, w)
    assert to_OK2(e1 * e2) == (w, -2)
    assert to_OK2(e2 * e2) == (-2, -w)

    # Check relative discriminant d_{K'/K} = (1):
    # Embeddings w1 (id) and w2 (sigma: s5 -> -s5, I -> -I) fix w = I*s5
    def sigma(expr):
        return sp.expand(expr.subs({s5: -s5, I: -I}))

    assert sp.simplify(sigma(w) - w) == 0
    assert to_OK2(sigma(e1)) == (1, w)
    assert to_OK2(sigma(e2)) == (0, -1)

    # Discriminant matrix of {e1, e2} under (w1, w2):
    D_mat = sp.Matrix([[e1, e2], [sigma(e1), sigma(e2)]])
    disc_rel = sp.simplify(D_mat.det() ** 2)
    assert disc_rel == -1, f"Relative discriminant of basis = {disc_rel} != -1 (unit!)"

    # B2. Symbolic Hermitian metric H_{E,u} for u = e^t > 0:
    # <x, y>_u = u * w1(x) conj(w1(y)) + u^{-1} * w2(x) conj(w2(y))
    u, v = sp.symbols("u v", positive=True)

    def H_E(param):
        es = [e1, e2]
        H = sp.zeros(2, 2)
        for a in range(2):
            for b in range(2):
                val = param * es[a] * sp.conjugate(es[b]) + (1 / param) * sigma(es[a]) * sp.conjugate(sigma(es[b]))
                H[a, b] = sp.simplify(val)
        return H

    Hu = H_E(u)
    Hv = H_E(v)
    assert sp.simplify(Hu.det() - 1) == 0, f"det(H_E(u)) = {Hu.det()} != 1"
    assert sp.simplify(Hu - Hu.H) == sp.zeros(2, 2), "H_E(u) not Hermitian"

    # B3. Exact O_K-linear splitting map Psi: O_{K'} (x)_{O_K} O_{K'} -> O_{K'} (+) O_{K'}
    # sending x (x) y |-> (x*y, x*sigma(y))
    # Basis of domain: (e1(x)e1, e1(x)e2, e2(x)e1, e2(x)e2)
    # Basis of codomain: ((e1,0), (e2,0), (0,e1), (0,e2))
    pairs = [(e1, e1), (e1, e2), (e2, e1), (e2, e2)]
    Psi = sp.zeros(4, 4)
    for col, (x, y) in enumerate(pairs):
        c1, c2 = to_OK2(x * y)
        d1, d2 = to_OK2(x * sigma(y))
        if mutate and col == 0:
            d1 = -d1
        Psi[0, col] = c1
        Psi[1, col] = c2
        Psi[2, col] = d1
        Psi[3, col] = d2

    det_Psi = sp.simplify(Psi.det())
    assert det_Psi in (1, -1), f"det(Psi) = {det_Psi} not a unit +/-1 in O_K"

    # Verify exact isometry: Hu (x) Hv == Psi^H * diag(H_{uv}, H_{u/v}) * Psi
    # (Remember: <z, w>_domain = z^T H_dom conj(w) or z^H H_dom w;
    #  with H[a,b] = <e_a, e_b> linear in first, conj-linear in second:
    #  <sum x_a e_a, sum y_b e_b> = x^T H conj(y), so under matrix Psi (columns = images of basis):
    #  H_dom[a, b] = <Psi e_a, Psi e_b> = (Psi[:,a])^T H_cod conj(Psi[:,b]) = (Psi^T H_cod conj(Psi))[a, b]!)
    H_dom = sp.kronecker_product(Hu, Hv)
    H_cod = sp.diag(H_E(u * v), H_E(u / v))
    diff_2x2 = sp.simplify(H_dom - Psi.T * H_cod * Psi.conjugate())
    assert diff_2x2 == sp.zeros(4, 4), f"2x2 isometry failed: {diff_2x2}"

    # B4. Rank n = 4 example: F = Res_{O_{K'}/O_K}(A_2 (x)_Z O_{K'})
    # As O_K-module, F = O_{K'}^2 with metric on O_{K'}_w1^2 (+) O_{K'}_w2^2 given by
    # (1/sqrt(3)) * [[2,1],[1,2]] on each copy (normalized to det = 1).
    # So H_F(v) = (1/sqrt(3)) * G_{A2} (x) H_E(v) in the O_K-basis (a1*e1, a1*e2, a2*e1, a2*e2)!
    G_A2 = sp.Matrix([[2, 1], [1, 2]]) / sp.sqrt(3)
    assert sp.simplify(G_A2.det() - 1) == 0
    HF_v = sp.kronecker_product(G_A2, Hv)
    assert sp.simplify(HF_v.det() - 1) == 0

    # E_u (x)_{O_K} F = (O_{K'} (x)_{O_K} O_{K'}) (x)_Z A_2
    # Splitting map Psi_4 = Psi (x) I_2 (reordering factors: E (x) (A_2 (x) O_{K'}) -> (F_{uv}) _|_ (F_{u/v}))
    # Explicitly: basis of E (x) F is e_i (x) (a_p (x) e_j) -> map to (a_p (x) e_i*e_j, a_p (x) e_i*sigma(e_j))
    Psi4 = sp.zeros(8, 8)
    dom_basis = [(i, p, j) for i in range(2) for p in range(2) for j in range(2)]
    # codomain basis: (branch in {0,1}, p in {0,1}, k in {0,1}) -> index 4*branch + 2*p + k
    es = [e1, e2]
    for col, (i, p, j) in enumerate(dom_basis):
        c0, c1 = to_OK2(es[i] * es[j])
        d0, d1 = to_OK2(es[i] * sigma(es[j]))
        Psi4[0 + 2 * p + 0, col] = c0
        Psi4[0 + 2 * p + 1, col] = c1
        Psi4[4 + 2 * p + 0, col] = d0
        Psi4[4 + 2 * p + 1, col] = d1

    det_Psi4 = sp.simplify(Psi4.det())
    assert det_Psi4 in (1, -1), f"det(Psi4) = {det_Psi4} not +/-1"
    H_dom4 = sp.kronecker_product(Hu, HF_v)
    H_cod4 = sp.diag(sp.kronecker_product(G_A2, H_E(u * v)), sp.kronecker_product(G_A2, H_E(u / v)))
    diff_2x4 = sp.simplify(H_dom4 - Psi4.T * H_cod4 * Psi4.conjugate())
    assert diff_2x4 == sp.zeros(8, 8), f"2x4 isometry failed: {diff_2x4}"
    return int(det_Psi), int(det_Psi4)


# ---------------------------------------------------------------------------
# C. Rank-5, Rank-3 exterior-square certificate (Pei 2026 C1 & C3(s=3))
# ---------------------------------------------------------------------------

PAIRS5 = list(combinations(range(5), 2))


def vec10_to_skew5(v):
    M = sp.zeros(5, 5)
    for (i, j), val in zip(PAIRS5, v):
        M[i, j] = val
        M[j, i] = -val
    return M


def check_rank5_s3_certificate(mutate=False):
    # Witness A0 = (A1, A2, A3) from Pei (10.5281/zenodo.24708330, Certificate C1)
    v1 = [1, 1, 1, 0, -1, 1, 0, -1, 0, 0]
    v2 = [1, -1, 1, 1, 1, 0, -1, -1, 1, -1]
    v3 = [1, -1, 0, 0, -1, 1, 0, 1, 1, 0]
    if mutate:
        v3 = list(v1)
    As = [vec10_to_skew5(v1), vec10_to_skew5(v2), vec10_to_skew5(v3)]

    # 1. Build 15x15 integer matrix of kappa_3(A): bigwedge^2 Z^3 (x) (Z^5)^* -> Z^3 (x) Z^5
    # Basis of source: (f_a ^ f_b) (x) u_i^* for (a,b) in [(0,1),(0,2),(1,2)], i in 0..4
    # Basis of target: f_c (x) u_l for c in 0..2, l in 0..4
    # Map: (f_a ^ f_b) (x) u_i^* |-> f_b (x) (iota_{u_i^*} A_a) - f_a (x) (iota_{u_i^*} A_b)
    # Note: for A = sum_{p<q} A_{pq} u_p ^ u_q, iota_{u_i^*} A = sum_l A[i, l] u_l!
    f_pairs = [(0, 1), (0, 2), (1, 2)]
    K3 = sp.zeros(15, 15)
    for p_idx, (a, b) in enumerate(f_pairs):
        for i in range(5):
            col = p_idx * 5 + i
            for l in range(5):
                K3[b * 5 + l, col] += As[a][i, l]
                K3[a * 5 + l, col] -= As[b][i, l]

    det_K3 = int(K3.det())
    assert det_K3 != 0, "det(kappa_3(A0)) == 0"
    assert abs(det_K3) == 12, f"|det(kappa_3(A0))| = {abs(det_K3)} != 12"

    # 2. Build 30x34 integer Jacobian of gl_5 (+) gl_3 action at A0 on X_3 = (bigwedge^2 Q^5)^3:
    # (X, Y) |-> (X A_j + A_j X^T - sum_k Y_{kj} A_k)_{j=0..2}
    cols = []
    # gl_5 generators E_{pq} (25)
    for p in range(5):
        for q in range(5):
            E = sp.zeros(5, 5)
            E[p, q] = 1
            vec = []
            for j in range(3):
                dA = E * As[j] + As[j] * E.T
                for r, c in PAIRS5:
                    vec.append(dA[r, c])
            cols.append(vec)
    # gl_3 generators F_{ab} (9)
    for a in range(3):
        for b in range(3):
            vec = []
            for j in range(3):
                dA = -As[a] if j == b else sp.zeros(5, 5)
                for r, c in PAIRS5:
                    vec.append(dA[r, c])
            cols.append(vec)
    J = sp.Matrix(cols).T  # 30 x 34
    assert J.shape == (30, 34)
    rk_J = J.rank()
    assert rk_J == 30, f"Orbit Jacobian rank = {rk_J} != 30"

    # 3. Verify HS norm identity ||kappa_3(A)||_HS^2 = 12 for orthonormal 3-frame:
    # For general skew matrices A_0, A_1, A_2, each entry A_a[i, l] appears in 2 pairs (a, b),
    # and the two terms f_b (x) (A_a[i,:]) and -f_a (x) (A_b[i,:]) land in orthogonal f-summands!
    # Check symbolically on 30 symbols!
    syms = sp.symbols("a0:30")
    As_sym = [vec10_to_skew5(syms[10 * k : 10 * (k + 1)]) for k in range(3)]
    K3_sym = sp.zeros(15, 15)
    for p_idx, (a, b) in enumerate(f_pairs):
        for i in range(5):
            col = p_idx * 5 + i
            for l in range(5):
                K3_sym[b * 5 + l, col] += As_sym[a][i, l]
                K3_sym[a * 5 + l, col] -= As_sym[b][i, l]
    hs2 = sp.expand(sum(K3_sym[r, c] ** 2 for r in range(15) for c in range(15)))
    expected_hs2 = sp.expand(4 * sum(x ** 2 for x in syms))
    assert hs2 == expected_hs2, "HS^2 formula mismatch"
    # On orthonormal frame, sum_{p<q} |A_{a,pq}|^2 = 1 for each a=0,1,2 -> sum(x^2) = 3 -> HS^2 = 4*3 = 12!
    return det_K3, rk_J


# ---------------------------------------------------------------------------
# D. Unified weighted-discriminant identities for Theorem 3 (all profiles 1 <= n <= 10)
# ---------------------------------------------------------------------------

def gen_profiles(n, min_d=1):
    """Generate all distinct unordered multisets of (d_r, m_r) with d_r >= min_d, m_r >= 1, sum d_r * m_r = n."""
    def rec(rem, start_pair):
        if rem == 0:
            yield []
            return
        start_d, start_m = start_pair
        for d in range(start_d, rem + 1):
            m0 = start_m if d == start_d else 1
            for m in range(m0, rem // d + 1):
                for rest in rec(rem - d * m, (d, m)):
                    yield [(d, m)] + rest
    yield from rec(n, (min_d, 1))


def check_weighted_discriminant_identities(mutate=False):
    count = 0
    for n in range(1, 11):
        for prof in gen_profiles(n, min_d=1):
            ds = [d for d, _ in prof]
            ms = [m for _, m in prof]
            d_ge2 = [d - 1 for d in ds if d >= 2]
            L = math.lcm(1, *d_ge2) if d_ge2 else 1
            t = len(prof)
            # Linear factors (d_r == 1): a_r = 2 * L * m_r^2 (exponent of l_r in L_r)
            # Nonlinear factors (d_s >= 2): a_s = L * d_s * m_s^2 / (d_s - 1) (exponent of Delta(g_s))
            a = []
            for d, m in prof:
                if d == 1:
                    val = 2 * L * m * m
                else:
                    num = L * d * m * m
                    assert num % (d - 1) == 0, "Non-integer exponent a_s"
                    val = num // (d - 1)
                if mutate and n == 5 and t == 2 and ds == [2, 3]:
                    val += 1
                assert val > 0
                a.append(val)
            # Check homogeneity degree in every factor h_i equals 2 * L * n * m_i
            for i in range(t):
                self_deg = a[i] if ds[i] == 1 else 2 * (ds[i] - 1) * a[i]
                res_deg = sum(ds[j] * (2 * L * ms[i] * ms[j]) for j in range(t) if j != i)
                assert self_deg + res_deg == 2 * L * n * ms[i], (
                    f"Degree mismatch at n={n}, prof={prof}, i={i}"
                )
            # Check total det(E)-weight equals L * n^2 - L * sum_{d_r=1} m_r^2
            wt_E = sum(ds[s] * (ds[s] - 1) * a[s] for s in range(t) if ds[s] >= 2) + sum(
                ds[i] * ds[j] * (2 * L * ms[i] * ms[j]) for i in range(t) for j in range(i + 1, t)
            )
            sum_lin_m2 = sum(ms[r] ** 2 for r in range(t) if ds[r] == 1)
            assert wt_E == L * n * n - L * sum_lin_m2, f"Weight mismatch: {wt_E}"
            # Check Arakelov degree identity:
            # sum_{d_r=1} a_r * mu(L_r) + wt_E * 2*mu(E) + 2*L*n*(-n*mu(E))
            # = 2*L * sum_{d_r=1} m_r^2 * (mu(L_r) - mu(E))
            coeff_E = 2 * wt_E - 2 * L * n * n
            coeff_L_sum = sum(a[r] for r in range(t) if ds[r] == 1)
            assert coeff_E + coeff_L_sum == 0, "Arakelov degree slope balance failed"
            assert coeff_L_sum == 2 * L * sum_lin_m2
            count += 1
    return count


def main():
    t0 = time.perf_counter()
    if "--mutate" in sys.argv:
        print("Running mutation tests (every check MUST raise AssertionError)...")
        for name, fn in [
            ("Hitchin J_4", check_hitchin_J4),
            ("Q(sqrt(-5)) splitting", check_splitting_examples),
            ("Rank-5 s=3 certificate", check_rank5_s3_certificate),
            ("Weighted discriminant", check_weighted_discriminant_identities),
        ]:
            caught = False
            try:
                fn(mutate=True)
            except AssertionError as exc:
                caught = True
                print(f"  [MUTATION CAUGHT] {name}: {exc}")
            assert caught, f"Mutation test FAILED to catch corruption in {name}!"
        print(f"All 4 mutation tests caught corruption as expected ({time.perf_counter()-t0:.2f}s).")
        return

    n_terms = check_hitchin_J4(mutate=False)
    print(f"[VERIFIED] A. Hitchin K_theta & J_4: tr(K)=0, K^2=J_4*I_6 ({n_terms} terms, gcd=1), Orbit 5 & Orbit 4 checked.")
    d2, d4 = check_splitting_examples(mutate=False)
    print(f"[VERIFIED] B. Q(sqrt(-5)) splitting families: det(H_E(u))=1, det(Psi)={d2}, det(Psi4)={d4}, exact symbolic isometries.")
    det_k3, rk_j = check_rank5_s3_certificate(mutate=False)
    print(f"[VERIFIED] C. Rank-5 s=3 certificate: det(kappa_3)={det_k3}, Jacobian rank={rk_j}/30, ||kappa_3||_HS^2 = 12 verified.")
    n_prof = check_weighted_discriminant_identities(mutate=False)
    print(f"[VERIFIED] D. Unified weighted-discriminant identities: all {n_prof} distinct profiles (d_r >= 1, 1 <= n <= 10) verified.")
    print(f"ALL CHECKS PASSED in {time.perf_counter()-t0:.2f}s (SymPy {sp.__version__}).")


if __name__ == "__main__":
    main()
