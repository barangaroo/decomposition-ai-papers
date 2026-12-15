#!/usr/bin/env python3
"""
1. High-precision refinement of Bolza lambda_1, lambda_2, lambda_3 (14-15 digits).
2. Exact construction of Aut(X) generators A, B, C, J on the Poincare disk D,
   verified against the deck group Gamma = <g0, g1, g2, g3> and the 6 Weierstrass
   points {0, v, m0, m1, m2, m3}.
3. Exact identification of the O_h irrep of E_{lambda_1} (T1u, T1g, T2u, or T2g)
   and inspection of E_{lambda_2}.
"""

import numpy as np
from scipy.optimize import minimize_scalar
from octagon_mps import (
    OctagonMPSSolver, bolza_v4, build_octagon_geometry,
    mobius_apply, mobius_inv, rot180_around, hyp_midpoint,
    eval_domain_basis
)

def refine_eigenvalue_vfit(solver, eps, lam_lo, lam_hi, sv_idx=0, max_iter=60, tol=1e-15):
    """
    Refine a sharp V-shaped minimum of sigma_{sv_idx}(lam) on [lam_lo, lam_hi]
    to full float64 precision (~1e-15) using safeguarded golden-section + V-intersection.
    """
    def f(l):
        return float(solver.tension(l, eps, n_sv=sv_idx + 1)[sv_idx])

    # First narrow bracket via golden section until width < 1e-4, then alternate V-secant & golden section
    phi = 0.5 * (np.sqrt(5.0) - 1.0)
    a, b = float(lam_lo), float(lam_hi)
    c = b - phi * (b - a)
    d = a + phi * (b - a)
    fc, fd = f(c), f(d)

    for _ in range(max_iter):
        if b - a < tol * max(1.0, abs(a)):
            break
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - phi * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + phi * (b - a)
            fd = f(d)

        # Once narrow enough, attempt symmetric V-cusp intersection on [a, b]
        if (b - a) < 1e-3:
            fa = f(a)
            fb = f(b)
            best_x, best_f = (c, fc) if fc < fd else (d, fd)
            # Only use V-fit if fa, fb are well above best_f (true V bracket!)
            if fa > 5.0 * best_f and fb > 5.0 * best_f and (fa + fb) > 1e-14:
                x_v = (a * fb + b * fa) / (fa + fb)
                if a < x_v < b:
                    fv = f(x_v)
                    if fv < best_f:
                        # Shrink bracket tightly around x_v!
                        rad = max(2.0 * abs(x_v - best_x), 1e-14 * abs(x_v))
                        new_a = max(a, x_v - rad)
                        new_b = min(b, x_v + rad)
                        # Verify minimum stays bracketed
                        if f(new_a) > fv and f(new_b) > fv:
                            a, b = new_a, new_b
                            c = b - phi * (b - a)
                            d = a + phi * (b - a)
                            fc, fd = f(c), f(d)

    l_best = c if fc < fd else d
    return l_best, solver.tension(l_best, eps, n_sv=6)


def eval_eigenfunction(solver, lam, eps, coeff_vec, z_pts, domain="in"):
    """Evaluate eigenfunction on P_in (in D_0) or P_out (in D_v) at complex points z_pts."""
    r_norm = solver.r_norm_in if domain == "in" else solver.r_norm_out
    V, _ = eval_domain_basis(lam, z_pts, np.ones_like(z_pts), solver.M, eps, r_norm)
    nb = V.shape[1]
    c = coeff_vec[:nb] if domain == "in" else coeff_vec[nb:]
    return V @ c


def main():
    v4 = bolza_v4()
    geom = build_octagon_geometry(v4)
    v = geom["v"]
    m = geom["m"]
    g = geom["g"]
    Phi = geom["Phi"]

    # ------------------------------------------------------------------------
    # Part 1: High-precision eigenvalues
    # ------------------------------------------------------------------------
    solver = OctagonMPSSolver(v4, M=80, n_seg_pts=44, n_int_rings=4, n_int_ang=28)
    lam1_su = 3.8388872588421995185866

    lam1, sv1 = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=3.83, lam_hi=3.85)
    print(f"Bolza lambda_1 (eps=+1, mult=3):")
    print(f"  computed: {lam1:.16f}")
    print(f"  S-U 2011: {lam1_su:.16f}")
    print(f"  |diff|  : {abs(lam1 - lam1_su):.3e}")
    print(f"  SVs     : {sv1}")

    lam2, sv2 = refine_eigenvalue_vfit(solver, eps=-1, lam_lo=5.34, lam_hi=5.37)
    print(f"\nBolza lambda_2 (eps=-1, mult=4):")
    print(f"  computed: {lam2:.16f}")
    print(f"  SVs     : {sv2}")

    lam3, sv3 = refine_eigenvalue_vfit(solver, eps=+1, lam_lo=8.20, lam_hi=8.28)
    print(f"\nBolza lambda_3 (eps=+1):")
    print(f"  computed: {lam3:.16f}")
    print(f"  SVs     : {sv3}")

    # ------------------------------------------------------------------------
    # Part 2: Exact O_h symmetry group on the Bolza Poincare disk
    # ------------------------------------------------------------------------
    # The 6 Weierstrass points on X correspond to octahedron vertices in R^3:
    #   0   <-> (0, 0, -1)   [South Pole]
    #   v   <-> (0, 0, +1)   [North Pole]
    #   m0  <-> (+1, 0, 0)   [angle 0]
    #   m1  <-> (0, +1, 0)   [angle pi/4]
    #   m2  <-> (-1, 0, 0)   [angle pi/2]
    #   m3  <-> (0, -1, 0)   [angle 3*pi/4]
    #
    # Generators of Aut(X) on D:
    #   A: z -> exp(i*pi/4) * z   (order 8 in Aut^+, order 4 in O_h; A_3 = [[0,-1,0],[1,0,0],[0,0,1]])
    #   C: z -> conj(z)           (antiholomorphic reflection; fixes 0, v, m0, m2; swaps m1 <-> m3;
    #                              C_3 = diag(1, -1, 1))
    #   B: 180-deg hyperbolic rotation around the midpoint of [0, m2]!
    #      Wait: let's check what 180-deg rotation around p_02 = midpoint(0, m2) does to all 6 Weierstrass points!
    #      Actually, let's check both midpoint(0, m0) and midpoint(0, m2):
    #      In rep_theory_bolza.py: B_3 = [[0, 0, 1], [0, -1, 0], [1, 0, 0]]
    #      B_3 maps:
    #        (0,0,-1) [0]  -> (-1,0,0) [m2]
    #        (-1,0,0) [m2] -> (0,0,-1) [0]
    #        (0,0,+1) [v]  -> (+1,0,0) [m0]
    #        (+1,0,0) [m0] -> (0,0,+1) [v]
    #        (0,+1,0) [m1] -> (0,-1,0) [m3]
    #        (0,-1,0) [m3] -> (0,+1,0) [m1]
    #      Let's test B_mat = rot180_around(hyp_midpoint(0, m[2]))!

    A_mat = np.array([[np.exp(1j * np.pi / 8), 0.0], [0.0, np.exp(-1j * np.pi / 8)]], dtype=np.complex128)
    p_02 = hyp_midpoint(0.0 + 0.0j, m[2])
    B_mat = rot180_around(p_02)

    # Check if B_mat normalizes Gamma = <g0, g1, g2, g3>!
    # Generate all short words in Gamma to verify B g_k B^{-1} in Gamma!
    IOTA = np.array([[1j, 0.0], [0.0, -1j]], dtype=np.complex128)
    # Actually even better: check that B_mat maps the 6 Weierstrass points to Weierstrass points
    # AND maps the lattice Gamma(0) (centers of octagons) to itself? Wait: B(0) = m2 is NOT in Gamma(0)!
    # B maps Gamma(0) to Gamma(m2)! To check B normalizes Gamma, check B g_k B^{-1} sends 0 to Gamma(0)?
    # Better: check B g_k B^{-1} is a word in {g_0^{+-1}, ..., g_3^{+-1}}!
    # We can check directly using the fundamental domain reduction (Dirichlet reduction around 0)!
    gens_gamma = g + [mobius_inv(x) for x in g]
    def reduce_to_fund_dom(z, max_iter=50):
        """Reduce z in D into the fundamental octagon P (smallest |w|) using g_k^{+-1}."""
        w = z
        for _ in range(max_iter):
            best_w = w
            best_r = abs(w)
            improved = False
            for h in gens_gamma:
                w2 = mobius_apply(h, w)
                if abs(w2) < best_r - 1e-12:
                    best_w = w2
                    best_r = abs(w2)
                    improved = True
            w = best_w
            if not improved:
                break
        return w

    def in_gamma(M, tol=1e-9):
        """Check if M in PSU(1,1) is in the deck group Gamma by reducing M(0) to 0 and checking M_red = +-I."""
        w = mobius_apply(M, 0.0 + 0.0j)
        # Track the group element that reduces w to 0
        cur = M.copy()
        for _ in range(50):
            r0 = abs(mobius_apply(cur, 0.0j))
            if r0 < tol:
                break
            best_h = None
            best_r = r0
            for h in gens_gamma:
                r2 = abs(mobius_apply(h @ cur, 0.0j))
                if r2 < best_r - 1e-12:
                    best_r = r2
                    best_h = h
            if best_h is None:
                break
            cur = best_h @ cur
        # Check if cur = +-I (in PSU(1,1))
        err = min(np.linalg.norm(cur - np.eye(2)), np.linalg.norm(cur + np.eye(2)))
        return err < tol, err

    print("\n=== Verifying Aut(X) generators normalize deck group Gamma ===")
    for name, M in [("A", A_mat), ("B", B_mat)]:
        errs = [in_gamma(M @ gk @ mobius_inv(M))[1] for gk in g]
        print(f"  {name}: max norm error of {name} g_k {name}^(-1) in Gamma = {max(errs):.3e}")
        assert max(errs) < 1e-10

    # Check C: z -> conj(z) normalizes Gamma: C g_k C = conj(g_k)
    c_errs = [in_gamma(np.conj(gk))[1] for gk in g]
    print(f"  C: max norm error of C g_k C^(-1) in Gamma = {max(c_errs):.3e}")
    assert max(c_errs) < 1e-10

    # Check B's action on the 6 Weierstrass points (reduced modulo Gamma)!
    weierstrass = [("0", 0.0j), ("v", v[0]), ("m0", m[0]), ("m1", m[1]), ("m2", m[2]), ("m3", m[3])]
    def identify_wpt(z):
        zr = reduce_to_fund_dom(z)
        # Check distance to 0, any v[k], any m[k]
        if abs(zr) < 1e-7:
            return "0"
        if min(abs(zr - vk) for vk in v) < 1e-7:
            return "v"
        for k in range(4):
            if abs(zr - m[k]) < 1e-7 or abs(zr - m[k + 4]) < 1e-7:
                return f"m{k}"
        return f"UNKNOWN({zr})"

    print("\nAction of A, B, C on the 6 Weierstrass points:")
    for name, fn in [
        ("A", lambda z: mobius_apply(A_mat, z)),
        ("B", lambda z: mobius_apply(B_mat, z)),
        ("C", lambda z: np.conj(z)),
    ]:
        mapping = {wname: identify_wpt(fn(wz)) for wname, wz in weierstrass}
        print(f"  {name}: {mapping}")

    # Now construct the EXACT central antipodal involution J in Aut(X)!
    # In O_h: A_3 = [[0,-1,0],[1,0,0],[0,0,1]], B_3 = [[0,0,1],[0,-1,0],[1,0,0]], C_3 = diag(1,-1,1).
    # Check what word in (A_3, B_3, C_3) equals -I_3 = J_3!
    # Look: A_3^2 = diag(-1, -1, 1).
    # B_3 A_3^2 B_3 = diag(1, -1, -1).
    # So (A_3^2) (B_3 A_3^2 B_3) = diag(-1, 1, -1) = -C_3!!
    # THEREFORE:  J = A^2 * B * A^2 * B * C  (in O_h)!
    # Let's check: (-C_3) * C_3 = -I_3!!
    # Let's construct J(z) = M_J(conj(z)) where M_J = A^2 @ B @ A^2 @ B!
    A2 = A_mat @ A_mat
    M_J = A2 @ B_mat @ A2 @ B_mat
    J_fn = lambda z: mobius_apply(M_J, np.conj(z))
    print("\nAction of J = A^2 B A^2 B C on the 6 Weierstrass points:")
    j_map = {wname: identify_wpt(J_fn(wz)) for wname, wz in weierstrass}
    print(f"  J: {j_map}")
    assert j_map == {"0": "v", "v": "0", "m0": "m2", "m2": "m0", "m1": "m3", "m3": "m1"}

    # Check J^2 in Gamma (or J^2 = iota mod Gamma)!
    # J(J(z)) = M_J conj(M_J conj(z)) = (M_J conj(M_J)) z
    J2_mat = M_J @ np.conj(M_J)
    ok_j2, err_j2 = in_gamma(J2_mat)
    ok_j2_iota, err_j2_iota = in_gamma(IOTA @ J2_mat)
    print(f"  J^2 in Gamma? {ok_j2} (err={err_j2:.3e});  J^2 == iota mod Gamma? {ok_j2_iota} (err={err_j2_iota:.3e})")

    # Check how J maps P_in (around 0) to P_out (around v in D_v)!
    # Under Phi[0](J(z)), since J(0) is in Gamma(v), let's find which Phi[k] maps J(0) -> 0!
    J0 = J_fn(0.0j)
    print(f"  J(0) = {J0:.6f} (|J(0)| = {abs(J0):.6f}, vertex |v0| = {abs(v[0]):.6f})")
    # Reduce J(0) to one of v[0..7] to get exact map J_in_to_out: D_0 -> D_v!
    # Find gamma_J in Gamma (if needed) such that gamma_J(J(0)) == v[k] for some k!
    # Wait: let's just check distances of J(0) to v[0..7] or reduce J(0)!
    cur_M = M_J.copy()
    while True:
        z0 = mobius_apply(cur_M, 0.0j)
        # Check if z0 is one of the 8 vertices v[k]
        dists = [abs(z0 - vk) for vk in v]
        if min(dists) < 1e-10:
            k_hit = int(np.argmin(dists))
            break
        # Else reduce closer to 0
        best_h = None
        best_r = abs(z0)
        for h in gens_gamma:
            r2 = abs(mobius_apply(h @ cur_M, 0.0j))
            if r2 < best_r - 1e-12:
                best_r = r2
                best_h = h
        if best_h is None:
            raise RuntimeError(f"Could not reduce J(0)={z0} to vertex!")
        cur_M = best_h @ cur_M
    # Now Phi[k_hit] @ cur_M sends conj(0) -> 0! So it is a PURE ROTATION in D_v!
    J_in_to_out_mat = Phi[k_hit] @ cur_M
    print(f"  J maps D_0 -> D_v via w = ({J_in_to_out_mat[0,0]/J_in_to_out_mat[1,1]:.6f}) * conj(z) (off-diag={abs(J_in_to_out_mat[0,1]):.2e})")

    # ------------------------------------------------------------------------
    # Part 3: Compute exact action of A, B, C, J on E_{lambda_1} (3D)!
    # ------------------------------------------------------------------------
    sv_l1, vecs_l1 = solver.tension(lam1, eps=+1, n_sv=3, return_vecs=True)
    # Use a rich set of interior sample points inside the inscribed disk of P_in (r < 0.7)
    # so we can evaluate phi_i(z) and phi_i(g(z)) with 15-digit accuracy!
    # Note: for g = A, C, g(z) stays inside the same disk in P_in!
    # For g = J, J(z) goes into the inscribed disk of P_out (w = phase * conj(z))!
    # For g = B, let's pick a small disk around 0 (r < 0.3): B(z) lands near m2,
    # wait: m2 is on the boundary of P_in and P_out! Even better: evaluate at points
    # whose B-image lies well INSIDE P_in or P_out (after reducing mod Gamma)!
    rng = np.random.default_rng(12345)
    # Build 60 points well inside P_in (|z| < 0.45)
    r_samp = rng.uniform(0.1, 0.45, size=60)
    th_samp = rng.uniform(0, 2 * np.pi, size=60)
    z_samp = r_samp * np.exp(1j * th_samp)

    def eval_global_eigenfunc(vec, z_arr):
        """
        Evaluate eigenfunction `vec` at ANY points z_arr in D by reducing each point
        into P = P_in U P_out and evaluating in whichever of P_in or P_out has smaller radius!
        """
        vals = np.empty(len(z_arr), dtype=np.float64)
        for idx, z in enumerate(z_arr):
            zr = reduce_to_fund_dom(z)
            # Check radius in P_in (|zr|) vs closest corner T_k (|Phi[k](zr)|)
            r_in = abs(zr)
            best_r = r_in
            best_dom = "in"
            best_pt = zr
            for k in range(8):
                wk = mobius_apply(Phi[k], zr)
                if abs(wk) < best_r:
                    best_r = abs(wk)
                    best_dom = "out"
                    best_pt = wk
            vals[idx] = eval_eigenfunction(solver, lam1, +1, vec, np.array([best_pt]), domain=best_dom)[0]
        return vals

    # Build basis matrix Phi_mat (60 x 3) of the 3 eigenfunctions at z_samp
    Phi_mat = np.column_stack([eval_global_eigenfunc(v_i, z_samp) for v_i in vecs_l1])
    # Orthonormalize on z_samp (or just solve least squares Phi_mat @ M_g = Phi_mat_transformed)
    print("\n=== Exact O_h Action on 3D Eigenspace E_{lambda_1} ===")
    for name, fn in [
        ("A (order 4, det=+1, sgn=-1)", lambda z: mobius_apply(A_mat, z)),
        ("B (order 2, det=+1, sgn=-1)", lambda z: mobius_apply(B_mat, z)),
        ("C (order 2, det=-1, sgn=+1)", lambda z: np.conj(z)),
        ("J (order 2, det=-1, sgn=+1, central)", J_fn),
    ]:
        z_img = np.array([fn(z) for z in z_samp])
        Phi_img = np.column_stack([eval_global_eigenfunc(v_i, z_img) for v_i in vecs_l1])
        # Solve Phi_mat @ M = Phi_img (so pullback g*(phi_j) = sum_i M_{ij} phi_i)
        M, resid, _, _ = np.linalg.lstsq(Phi_mat, Phi_img, rcond=None)
        fit_err = np.linalg.norm(Phi_mat @ M - Phi_img) / np.linalg.norm(Phi_img)
        tr_M = np.trace(M)
        evals_M = np.linalg.eigvals(M)
        print(f"  {name}:")
        print(f"    fit_err = {fit_err:.3e},  trace = {tr_M:+.10f},  evals = {np.round(evals_M, 6)}")

    # Compare traces against all 4 3D irreps of O_h:
    #   From rep_theory_bolza.py:
    #   T1u: tr(A)=+1, tr(B)=-1, tr(C)=+1, tr(J)=-3
    #   T1g: tr(A)=+1, tr(B)=-1, tr(C)=-1, tr(J)=+3
    #   T2u: tr(A)=-1, tr(B)=+1, tr(C)=-1, tr(J)=-3
    #   T2g: tr(A)=-1, tr(B)=+1, tr(C)=+1, tr(J)=+3
    #   (Wait: check C_3 = diag(1,-1,1): det(C_3)=-1, s_3 = -C_3 = diag(-1,1,-1) = 180-deg rot about y-axis!
    #    On cube diags: (1,1,1)->(-1,1,-1) [0->2], (1,-1,-1)->(-1,-1,1) [1->3], etc. -> double transposition -> sgn_O(s_3) = +1!
    #    tr(C_3) = +1. So:
    #      T1u(C) = tr(C_3) = +1
    #      T1g(C) = det(C_3)*tr(C_3) = -1
    #      T2u(C) = sgn(s_3)*tr(C_3) = +1
    #      T2g(C) = sgn(s_3)*det(C_3)*tr(C_3) = -1
    #    Let's print this table cleanly!)
    print("\nReference O_h 3D irrep characters on (A, B, C, J):")
    print("  T1u: tr(A)=+1, tr(B)=-1, tr(C)=+1, tr(J)=-3")
    print("  T1g: tr(A)=+1, tr(B)=-1, tr(C)=-1, tr(J)=+3")
    print("  T2u: tr(A)=-1, tr(B)=+1, tr(C)=+1, tr(J)=-3")
    print("  T2g: tr(A)=-1, tr(B)=+1, tr(C)=-1, tr(J)=+3")


if __name__ == "__main__":
    main()
