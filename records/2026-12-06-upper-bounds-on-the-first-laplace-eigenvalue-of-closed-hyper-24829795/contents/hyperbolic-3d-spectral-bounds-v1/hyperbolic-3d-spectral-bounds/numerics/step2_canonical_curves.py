#!/usr/bin/env python3
"""
Step 2:
1. Parametrize the 6D Teichmuller space of centrally symmetric hyperbolic octagons
   around the Bolza surface:
     v_k = (r_bar + dr_k) * exp(i * (theta0_k + dth_k)),  k = 0, 1, 2, 3
   with sum(dr_k) = 0, sum(dth_k) = 0, and r_bar solved to 1e-15 so sum(alpha_k) = pi.
2. Compute exact 6x6 matrices of A, B, C, J on this 6D tangent space via length-spectrum
   differentials (traces of 24 short closed geodesics in Gamma = <g0, g1, g2, g3>).
3. Extract canonical O_h-equivariant bases for Q_+ = T_2g and Q_- = T_2u.
4. Directly verify J-even (X(+t) = J(X(+t))) and J-odd (X(-t) = J(X(+t))) isometries.
5. Measure the 3 split eigenvalues near lambda_1 along canonical Q_+ and Q_- axes
   to extract c_1, alpha, beta, and the sign of alpha + beta/3!
"""

import numpy as np
from scipy.optimize import brentq
from octagon_mps import (
    OctagonMPSSolver, bolza_v4, build_octagon_geometry,
    polygon_angles, mobius_apply, mobius_inv, rot180_around, hyp_midpoint
)
from identify_bolza_irreps import refine_eigenvalue_vfit

# ============================================================================
# 1. Exact 6D Octagon Parametrization near Bolza
# ============================================================================

THETA0 = np.array([-np.pi/8, np.pi/8, 3*np.pi/8, 5*np.pi/8])
R0 = 2.0 ** (-0.25)

# Orthonormal basis for zero-sum vectors in R^4:
#   u1 = (1, -1, 1, -1)/2     [A = -1]
#   u2 = (1, 1, -1, -1)/2     [C = +1 on dr, C = -1 on dth]
#   u3 = (1, -1, -1, 1)/2     [C = -1 on dr, C = +1 on dth]
U_ZERO_SUM = np.array([
    [ 0.5, -0.5,  0.5, -0.5],
    [ 0.5,  0.5, -0.5, -0.5],
    [ 0.5, -0.5, -0.5,  0.5],
], dtype=np.float64)

def v4_from_coords(q6):
    """
    Map q6 = [qr1, qr2, qr3, qt1, qt2, qt3] in R^6 to 4 complex vertices v4 in D
    satisfying sum_{k=0}^3 alpha_k(v4) = pi to machine precision.
    Uses hyperbolic radial coordinates rho_k = rho_bar + drho_k (with r_k = tanh(rho_k/2))
    so uniform scaling stays strictly inside D!
    """
    drho = q6[:3] @ U_ZERO_SUM  # shape (4,), sum = 0
    dth = q6[3:] @ U_ZERO_SUM   # shape (4,), sum = 0
    thetas = THETA0 + dth
    rho0 = 2.0 * np.arctanh(R0)

    def angle_defect(rho_bar):
        rhos = rho_bar + drho
        rs = np.tanh(0.5 * rhos)
        v4 = rs * np.exp(1j * thetas)
        v = np.concatenate([v4, -v4])
        ang = polygon_angles(v)
        return float(np.sum(ang[:4]) - np.pi)

    # Bracket around rho0 (as rho_bar increases, area increases, so angle sum decreases)
    lo = rho0 - 0.5
    hi = rho0 + 0.5
    while angle_defect(lo) < 0:
        lo -= 0.5
    while angle_defect(hi) > 0:
        hi += 0.5
    rho_star = brentq(angle_defect, lo, hi, xtol=1e-15, rtol=1e-15)
    rs = np.tanh(0.5 * (rho_star + drho))
    v4 = rs * np.exp(1j * thetas)
    return v4


# ============================================================================
# 2. Exact 6x6 O_h Action via Geodesic Length Differentials
# ============================================================================

def word_matrix(g_list, word):
    """Evaluate a word (tuple of ints in {+1,+2,+3,+4,-1,-2,-3,-4}) in PSU(1,1)."""
    M = np.eye(2, dtype=np.complex128)
    ginv = [mobius_inv(x) for x in g_list]
    for s in word:
        if s > 0:
            M = M @ g_list[s - 1]
        else:
            M = M @ ginv[-s - 1]
    return M

def word_length(g_list, word):
    """Hyperbolic translation length 2 * arccosh(|tr(M)| / 2)."""
    M = word_matrix(g_list, word)
    tr = abs(np.real(M[0, 0] + M[1, 1]))
    return 2.0 * np.arccosh(max(1.0, 0.5 * tr))

def factor_in_gamma(M, g_list, max_len=12, tol=1e-9):
    """
    Express M in Gamma = <g0, g1, g2, g3> as a word using greedy Dirichlet reduction
    of M(0) back to 0!
    """
    gens = [(k + 1, g_list[k]) for k in range(4)] + [(-(k + 1), mobius_inv(g_list[k])) for k in range(4)]
    cur = M.copy()
    left_letters = []
    for _ in range(max_len * 3):
        r0 = abs(mobius_apply(cur, 0.0j))
        if r0 < tol:
            break
        best_r = r0
        best_let = None
        best_h = None
        for let, h in gens:
            r2 = abs(mobius_apply(h @ cur, 0.0j))
            if r2 < best_r - 1e-11:
                best_r = r2
                best_let = let
                best_h = h
        if best_let is None:
            break
        left_letters.append(best_let)
        cur = best_h @ cur
    err = min(np.linalg.norm(cur - np.eye(2)), np.linalg.norm(cur + np.eye(2)))
    if err > 1e-7:
        raise RuntimeError(f"Matrix not in Gamma! residual err={err:.3e}, r0={abs(mobius_apply(cur,0j)):.3e}")
    # Since h_k ... h_1 M = +-I, M = h_1^{-1} ... h_k^{-1}
    word = tuple(-let for let in left_letters)
    # Verify
    M_chk = word_matrix(g_list, word)
    chk_err = min(np.linalg.norm(M_chk - M), np.linalg.norm(M_chk + M))
    assert chk_err < 1e-8, f"Factorization check failed: {chk_err}"
    return word

def compute_Oh_on_tangent_space():
    geom0 = build_octagon_geometry(bolza_v4())
    g0 = geom0["g"]
    m0 = geom0["m"]

    # Build generators A, B, C, J on Bolza D
    A_mat = np.array([[np.exp(1j * np.pi / 8), 0.0], [0.0, np.exp(-1j * np.pi / 8)]], dtype=np.complex128)
    B_mat = rot180_around(hyp_midpoint(0.0j, m0[2]))
    A2 = A_mat @ A_mat
    M_J = A2 @ B_mat @ A2 @ B_mat  # J(z) = M_J(conj(z))

    # Build a rich list of closed geodesics (words of length 1, 2, 3 in g0..g3)
    words = []
    # Length 1: 4 generators
    for i in range(1, 5):
        words.append((i,))
    # Length 2: all non-cancelling pairs (i, j) with i != -j
    letters = [1, 2, 3, 4, -1, -2, -3, -4]
    for i in range(1, 5):
        for j in letters:
            if j != -i and j != i:
                words.append((i, j))
    # Length 3: select non-trivial triples
    for i in range(1, 5):
        for j in [1, 2, 3, 4]:
            if j != i:
                for k in [-1, -2, -3, -4]:
                    if k != -j and k != -i:
                        words.append((i, j, k))
    print(f"Using {len(words)} closed geodesics for length-differential tangent identification.")

    # Compute central-difference length Jacobian L (len(words) x 6) at Bolza
    eps_fd = 1e-6
    L = np.zeros((len(words), 6), dtype=np.float64)
    for j in range(6):
        q_p = np.zeros(6); q_p[j] = +eps_fd
        q_m = np.zeros(6); q_m[j] = -eps_fd
        gp = build_octagon_geometry(v4_from_coords(q_p))["g"]
        gm = build_octagon_geometry(v4_from_coords(q_m))["g"]
        for a, w in enumerate(words):
            L[a, j] = (word_length(gp, w) - word_length(gm, w)) / (2.0 * eps_fd)

    sv_L = np.linalg.svd(L, compute_uv=False)
    print(f"Singular values of length Jacobian L: {sv_L}")
    assert sv_L[-1] > 1e-2, "Length Jacobian not full rank 6!"

    # For each h in {A, B, C, J}, compute h_*(w) = h w h^{-1} as a word in Gamma,
    # then compute its length differential L_h (len(words) x 6) at Bolza,
    # and solve L @ M_h = L_h (wait: careful with covariance vs contravariance!).
    # If h: X -> X is an isometry, pullback of metric h*(g_t) has length(w, h*(g_t)) = length(h_*(w), g_t)!
    # Wait: let's check! If X' = h^*(X_t) corresponds to tangent vector M(h) xi, then:
    #   d ell_w (M(h) xi) = d ell_{h_*(w)} (xi)   for all xi in R^6!
    # In matrices: (L @ M(h)) @ xi = L_{h_*} @ xi  ==>  L @ M(h) = L_{h_*} !!
    # Let's check: M(h1 o h2) should equal M(h2) @ M(h1) (pullback is contravariant), or use h^{-1} for covariant!
    # Wait: let's compute conjugate action conj_h(M) = h M h^{-1} (or h conj(M) h^{-1} for antiholomorphic!).
    def conj_mat(M, kind):
        if kind == "A":
            return A_mat @ M @ mobius_inv(A_mat)
        elif kind == "B":
            return B_mat @ M @ mobius_inv(B_mat)
        elif kind == "C":
            return np.conj(M)
        elif kind == "J":
            return M_J @ np.conj(M) @ mobius_inv(M_J)
        raise ValueError(kind)

    # First factor images of the 4 generators g0..g3 under h!
    M_ops = {}
    for kind in ["A", "B", "C", "J"]:
        gen_img = [factor_in_gamma(conj_mat(g0[k], kind), g0) for k in range(4)]
        # Map every word w to its image word h(w)
        words_img = []
        for w in words:
            w_new = []
            for let in w:
                if let > 0:
                    w_new.extend(gen_img[let - 1])
                else:
                    w_new.extend(-x for x in reversed(gen_img[-let - 1]))
            words_img.append(tuple(w_new))

        # Compute length differential of words_img at Bolza
        L_img = np.zeros((len(words), 6), dtype=np.float64)
        for j in range(6):
            q_p = np.zeros(6); q_p[j] = +eps_fd
            q_m = np.zeros(6); q_m[j] = -eps_fd
            gp = build_octagon_geometry(v4_from_coords(q_p))["g"]
            gm = build_octagon_geometry(v4_from_coords(q_m))["g"]
            for a, w in enumerate(words_img):
                L_img[a, j] = (word_length(gp, w) - word_length(gm, w)) / (2.0 * eps_fd)

        # Solve L @ M_h = L_img
        # Wait: L_img[a, j] = d/dt ell_{h(w_a)}(e_j) = (L @ M_h)[a, j] -> M_h = lstsq(L, L_img)
        M_h, _, _, _ = np.linalg.lstsq(L, L_img, rcond=None)
        fit_err = np.linalg.norm(L @ M_h - L_img) / np.linalg.norm(L_img)
        print(f"\nOperator M({kind}) on 6D octagon tangent space (fit_err = {fit_err:.3e}):")
        print(np.round(M_h, 6))
        M_ops[kind] = M_h

    # Verify J^2 = I, J commutes with A, B, C, and eigenvalues of J are (+1 x3, -1 x3)!
    MA, MB, MC, MJ = M_ops["A"], M_ops["B"], M_ops["C"], M_ops["J"]
    print("\n=== Algebraic Verification of M(A), M(B), M(C), M(J) ===")
    print(f"  ||J^2 - I|| = {np.linalg.norm(MJ @ MJ - np.eye(6)):.3e}")
    print(f"  ||[J, A]||  = {np.linalg.norm(MJ @ MA - MA @ MJ):.3e}")
    print(f"  ||[J, B]||  = {np.linalg.norm(MJ @ MB - MB @ MJ):.3e}")
    print(f"  ||[J, C]||  = {np.linalg.norm(MJ @ MC - MC @ MJ):.3e}")
    print(f"  eigvals(J)  = {np.round(np.sort(np.real(np.linalg.eigvals(MJ))), 6)}")
    print(f"  ||A^4 - I|| = {np.linalg.norm(np.linalg.matrix_power(MA, 4) - np.eye(6)):.3e}")
    print(f"  ||B^2 - I|| = {np.linalg.norm(MB @ MB - np.eye(6)):.3e}")
    print(f"  ||C^2 - I|| = {np.linalg.norm(MC @ MC - np.eye(6)):.3e}")

    # Extract exact Q_+ (J=+1) and Q_- (J=-1) bases!
    # Notice: in standard T_2g / T_2u basis (e1, e2, e3) = (yz, zx, xy) of rep_theory_bolza.py:
    # Let's check exact action of A_3, B_3, C_3 on (yz, zx, xy) = (e1, e2, e3):
    #   A_3: (x,y,z) -> (-y, x, z) => (yz, zx, xy) -> (xz, -yz, -xy) = (e2, -e1, -e3)
    #        Wait: matrix of A on T_2g = T_2u (since det(A_3)=+1!):
    #          A_std = [[0, -1, 0], [1, 0, 0], [0, 0, -1]]  (or transpose depending on pullback!)
    #   B_3: (x,y,z) -> (z, -y, x) => (yz, zx, xy) -> (-yx, xz, -zy) = (-e3, +e2, -e1)
    #        B_std = [[0, 0, -1], [0, 1, 0], [-1, 0, 0]]
    #   C_3: (x,y,z) -> (x, -y, z) => (yz, zx, xy) -> (-yz, zx, -xy) = (-e1, +e2, -e3)  [on T_2g!]
    #        Wait: check T_2g vs T_2u for C_3!
    #        On T_2g (J=+1): C_std^+ = diag(-1, +1, -1) (tr = -1!)
    #        On T_2u (J=-1): C_std^- = diag(+1, -1, +1) (tr = +1!)
    # Check! On our 6D coordinates q6 = [qr1, qr2, qr3, qt1, qt2, qt3]:
    #   e3^+ (A=-1, C=-1, J=+1) should be [1, 0, 0, 0, 0, 0]!
    #   e3^- (A=-1, C=+1, J=-1) should be [0, 0, 0, 1, 0, 0]!
    # And then e1^+ = -B(e3^+), e2^+ = A(e1^+) (or -A(e1^+))!
    # Let's construct BOTH canonical bases from e3^+ and e3^- using B and A!!
    e3_plus = np.array([1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    e3_minus = np.array([0.0, 0.0, 0.0, 1.0, 0.0, 0.0])

    # Verify e3_plus in Q_+ and e3_minus in Q_-!
    print(f"\nCheck e3^+ = [1,0,0,0,0,0]: J(e3^+) = {np.round(MJ @ e3_plus, 6)}, A(e3^+) = {np.round(MA @ e3_plus, 6)}, C(e3^+) = {np.round(MC @ e3_plus, 6)}")
    print(f"Check e3^- = [0,0,0,1,0,0]: J(e3^-) = {np.round(MJ @ e3_minus, 6)}, A(e3^-) = {np.round(MA @ e3_minus, 6)}, C(e3^-) = {np.round(MC @ e3_minus, 6)}")

    # Generate full canonical basis of Q_+ and Q_- via O_h action!
    # Since B_std sends e3 -> -e1, define e1 = -MB @ e3, and check e2 = +- MA @ e1!
    e1_plus = -(MB @ e3_plus)
    e2_plus = MA @ e1_plus
    # Check C(e2_plus): on T_2g, C_std^+ = diag(-1, +1, -1), so C(e1^+) = -e1^+, C(e2^+) = +e2^+, C(e3^+) = -e3^+!
    B_plus = np.column_stack([e1_plus, e2_plus, e3_plus])

    e1_minus = -(MB @ e3_minus)
    e2_minus = MA @ e1_minus
    B_minus = np.column_stack([e1_minus, e2_minus, e3_minus])

    print("\nCanonical Q_+ = T_2g basis columns [e1^+, e2^+, e3^+] in q6 coordinates:")
    print(np.round(B_plus, 8))
    print("Check A, B, C, J in Q_+ basis:")
    for name, M in [("A", MA), ("B", MB), ("C", MC), ("J", MJ)]:
        M3 = np.linalg.lstsq(B_plus, M @ B_plus, rcond=None)[0]
        print(f"  {name}|_Q_+ =\n{np.round(M3, 6)}")

    print("\nCanonical Q_- = T_2u basis columns [e1^-, e2^-, e3^-] in q6 coordinates:")
    print(np.round(B_minus, 8))
    print("Check A, B, C, J in Q_- basis:")
    for name, M in [("A", MA), ("B", MB), ("C", MC), ("J", MJ)]:
        M3 = np.linalg.lstsq(B_minus, M @ B_minus, rcond=None)[0]
        print(f"  {name}|_Q_- =\n{np.round(M3, 6)}")

    return B_plus, B_minus, M_ops, words


# ============================================================================
# 3. Direct eigenvalue splitting along canonical Q_+ and Q_- curves!
# ============================================================================

def find_three_eigs_near_lam1(solver, center=3.8388872588422, half_width=0.06, n_grid=121):
    """
    Find all 3 eigenvalues (counting multiplicities) near Bolza's lambda_1 in eps=+1!
    Works robustly whether the 3 eigenvalues are:
      - 3 distinct simple eigenvalues,
      - 1 simple + 1 double eigenvalue, or
      - 1 triple eigenvalue!
    """
    grid = np.linspace(center - half_width, center + half_width, n_grid)
    svs = np.array([solver.tension(l, eps=+1, n_sv=4) for l in grid])
    # Detect local minima of sigma_0 (smallest SV)
    s0 = svs[:, 0]
    cand_brackets = []
    for i in range(1, n_grid - 1):
        if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.3:
            cand_brackets.append((grid[i - 1], grid[i + 1]))

    eigs = []
    for lo, hi in cand_brackets:
        l_star, sv_star = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=lo, lam_hi=hi, sv_idx=0)
        # Count multiplicity by how many singular values are < 1e-10 (vs next gap)
        # Wait: if two eigenvalues are VERY close (e.g. separated by 1e-7 < grid spacing),
        # refine_eigenvalue_vfit finds one, and sigma_1 at l_star will be ~ c * delta_lam (~1e-7 << 1)!
        # Let's check how many SVs are < 1e-9!
        if sv_star[0] < 1e-8:
            # Check if multiplicity > 1 or closely spaced cluster
            mult = 1
            for k in range(1, 3):
                if sv_star[k] < 1e-10:
                    mult += 1
            for _ in range(mult):
                eigs.append((l_star, sv_star[:4]))
    return eigs


def measure_canonical_perturbations(B_plus, B_minus):
    lam0 = 3.8388872588421995

    print("\n" + "=" * 72)
    print("MEASURING CANONICAL Q_+ DIRECTION: v = (0, 0, t) [pure radial (1,-1,1,-1)]")
    print("=" * 72)
    # Note: e3^+ = [1, 0, 0, 0, 0, 0] in q6!
    # Check J-evenness at finite t = 0.05!
    t_chk = 0.05
    v4_p = v4_from_coords(t_chk * B_plus[:, 2])
    v4_m = v4_from_coords(-t_chk * B_plus[:, 2])
    g_p = build_octagon_geometry(v4_p)["g"]
    g_m = build_octagon_geometry(v4_m)["g"]
    # Compare sorted 4 generator lengths at +t vs -t
    lens_p = sorted(word_length(g_p, (k,)) for k in range(1, 5))
    lens_m = sorted(word_length(g_m, (k,)) for k in range(1, 5))
    print(f"Generator lengths at +0.05 (Q_+): {np.round(lens_p, 8)}")
    print(f"Generator lengths at -0.05 (Q_+): {np.round(lens_m, 8)}")

    for t in [0.002, 0.005, 0.01, 0.02]:
        v4 = v4_from_coords(t * B_plus[:, 2])
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44, n_int_rings=4, n_int_ang=28)
        # Expect 3 eigenvalues around lam0 +/- c1*t
        # Scan adaptive window
        hw = max(0.01, 15.0 * abs(t))
        eigs = find_three_eigs_near_lam1(solver, center=lam0, half_width=hw, n_grid=161)
        vals = sorted([e[0] for e in eigs])
        deltas = [val - lam0 for val in vals]
        slopes = [d / t for d in deltas]
        print(f"  t = {t:+.4f}: found {len(vals)} eigs; dlam/t = {[round(s, 10) for s in slopes]}")
        if len(vals) == 3:
            c1_est = 0.5 * (vals[2] - vals[0]) / t
            mid_shift = (vals[1] - lam0) / (t * t)
            avg_shift = (sum(deltas) / 3.0) / (t * t)
            print(f"             |c1_raw| ~ {c1_est:.10f},  mid_dlam/t^2 ~ {mid_shift:.8f},  avg_dlam/t^2 ~ {avg_shift:.8f}")

    print("\n" + "=" * 72)
    print("MEASURING CANONICAL Q_- DIRECTION: w = (0, 0, t) [pure angular (1,-1,1,-1)]")
    print("=" * 72)
    # Check EXACT J-oddness at finite t = 0.05: sorted generator lengths at +t and -t MUST be IDENTICAL!
    v4_qp = v4_from_coords(t_chk * B_minus[:, 2])
    v4_qm = v4_from_coords(-t_chk * B_minus[:, 2])
    g_qp = build_octagon_geometry(v4_qp)["g"]
    g_qm = build_octagon_geometry(v4_qm)["g"]
    lens_qp = sorted(word_length(g_qp, (k,)) for k in range(1, 5))
    lens_qm = sorted(word_length(g_qm, (k,)) for k in range(1, 5))
    print(f"Generator lengths at +0.05 (Q_-): {np.round(lens_qp, 10)}")
    print(f"Generator lengths at -0.05 (Q_-): {np.round(lens_qm, 10)}")
    print(f"Max |L(+t) - L(-t)| (MUST be 0!): {max(abs(a-b) for a,b in zip(lens_qp, lens_qm)):.3e}")

    # Test several t values along w = (0, 0, t)!
    # Expect: 1 doublet (lambda_1 + alpha * t^2) and 1 singlet (lambda_1 + (alpha + beta) * t^2)!
    q_minus_results = []
    for t in [0.005, 0.01, 0.02, 0.04, 0.06]:
        v4 = v4_from_coords(t * B_minus[:, 2])
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44, n_int_rings=4, n_int_ang=28)
        # Scan tightly around lam0!
        hw = max(0.002, 25.0 * t * t)
        # Use finer grid to resolve singlet vs doublet!
        grid = np.linspace(lam0 - hw, lam0 + hw, 201)
        svs = np.array([solver.tension(l, eps=+1, n_sv=4) for l in grid])
        s0 = svs[:, 0]
        # Find local minima of s0
        eigs_info = []
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.2:
                l_star, sv_star = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=grid[i-1], lam_hi=grid[i+1], sv_idx=0)
                mult = sum(1 for k in range(3) if sv_star[k] < 1e-10)
                eigs_info.append((l_star, mult, sv_star[:4]))
        print(f"  t = {t:.4f}:")
        total_m = sum(m for _, m, _ in eigs_info)
        for l_s, m_s, sv_s in eigs_info:
            d_t2 = (l_s - lam0) / (t * t)
            print(f"    lam = {l_s:.15f} (mult={m_s}), dlam/t^2 = {d_t2:+.10f}, SVs={np.array2string(sv_s, precision=2)}")
        if total_m == 3:
            # Extract alpha (doublet) and alpha+beta (singlet)
            alpha_est = [((l_s - lam0) / (t * t)) for l_s, m_s, _ in eigs_info if m_s == 2]
            ab_est = [((l_s - lam0) / (t * t)) for l_s, m_s, _ in eigs_info if m_s == 1]
            if alpha_est and ab_est:
                a_val = alpha_est[0]
                ab_val = ab_est[0]
                b_val = ab_val - a_val
                crit = a_val + b_val / 3.0
                print(f"    ==> alpha_raw = {a_val:+.10f}, beta_raw = {b_val:+.10f},  alpha + beta/3 = {crit:+.10f} !!!")
                q_minus_results.append((t, a_val, b_val, crit))

    # Also test w = (t, t, t)/sqrt(3) in our octagon coordinates!
    print("\n" + "=" * 72)
    print("MEASURING DIAGONAL Q_- DIRECTION: w = (t, t, t)/sqrt(3)")
    print("=" * 72)
    w_diag = (B_minus[:, 0] + B_minus[:, 1] + B_minus[:, 2]) / np.sqrt(3.0)
    for t in [0.01, 0.02, 0.04]:
        v4 = v4_from_coords(t * w_diag)
        solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44, n_int_rings=4, n_int_ang=28)
        hw = max(0.005, 30.0 * t * t)
        grid = np.linspace(lam0 - hw, lam0 + hw, 201)
        svs = np.array([solver.tension(l, eps=+1, n_sv=4) for l in grid])
        s0 = svs[:, 0]
        eigs_info = []
        for i in range(1, len(grid) - 1):
            if s0[i] <= s0[i - 1] and s0[i] <= s0[i + 1] and s0[i] < 0.2:
                l_star, sv_star = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=grid[i-1], lam_hi=grid[i+1], sv_idx=0)
                mult = sum(1 for k in range(3) if sv_star[k] < 1e-10)
                eigs_info.append((l_star, mult, sv_star[:4]))
        print(f"  t = {t:.4f} (diag):")
        weighted_sum = 0.0
        total_m = 0
        for l_s, m_s, sv_s in eigs_info:
            d_t2 = (l_s - lam0) / (t * t)
            weighted_sum += m_s * d_t2
            total_m += m_s
            print(f"    lam = {l_s:.15f} (mult={m_s}), dlam/t^2 = {d_t2:+.10f}, SVs={np.array2string(sv_s, precision=2)}")
        if total_m == 3:
            print(f"    ==> (1/3) tr(H^(2)_diag) = {weighted_sum / 3.0:+.10f}  (MUST MATCH alpha + beta/3 !!)")


def main():
    B_plus, B_minus, M_ops, words = compute_Oh_on_tangent_space()
    measure_canonical_perturbations(B_plus, B_minus)

if __name__ == "__main__":
    main()
