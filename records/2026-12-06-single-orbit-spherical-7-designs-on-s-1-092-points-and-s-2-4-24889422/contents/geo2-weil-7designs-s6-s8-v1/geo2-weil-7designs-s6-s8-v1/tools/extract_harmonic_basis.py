#!/usr/bin/env python3
"""
Extract the EXACT symbolic basis of H_4^G, H_6^G, H_8^G restricted to Fix(J)
for p = 5, 13, 17, check whether the basis coefficients live in Q or Q(sqrt(p)),
and display the explicit exact polynomial equations!
"""
from fractions import Fraction
import sympy as sp
from exact_weil_explore import RealWeilRep, mu_2k
from exact_fixJ_invariants import exact_moment_poly_FixJ, monomials_of_degree
from molien_and_structure import molien_weil_exact

def poly_to_sympy(poly_dict, xs, sqrt_p_sym):
    expr = sp.Integer(0)
    for alpha, (a, b) in poly_dict.items():
        c = sp.Rational(a.numerator, a.denominator) + sp.Rational(b.numerator, b.denominator) * sqrt_p_sym
        term = c
        for xi, ei in zip(xs, alpha):
            if ei:
                term *= xi ** ei
        expr += term
    return sp.expand(expr)

def harmonic_projection_from_moments(p, max_deg=6):
    """For a given p, generate enough exact moment polynomials P_y^(deg)(x) on Fix(J)
    and subtract the spherical-average multiple of ||x||^deg (and lower harmonics * ||x||^{2j})
    to obtain the EXACT harmonic invariant basis H_{deg}^G |_{Fix(J)}!

    Even simpler and 100% EXACT:
    Notice that for any y in Fix(J) with ||y||^2 = N_y,
      K_{deg}^G(x, y) = (1/|G|) sum_{g in G} ||x||^{deg} ||y||^{deg} C_{deg}^{(d/2-1)}(<x, g y> / (||x|| ||y||))
    is ALREADY a homogeneous polynomial of degree deg in x that lies PURELY in H_{deg}^G |_{Fix(J)}!!
    Specifically, C_{2k}^{(lam)}(t) = sum_{r=0}^k c_r t^{2r}, so
      ||x||^{2k} ||y||^{2k} C_{2k}^{(lam)}(<x, g y>/(||x|| ||y||))
        = sum_{r=0}^k c_r (||x||^2 ||y||^2)^{k-r} <x, g y>^{2r}!!
    Averaging over g in G gives:
      H_y^{(2k)}(x) = sum_{r=0}^k c_r (||x||^2 ||y||^2)^{k-r} P_y^{(2r)}(x)  in  H_{2k}^G |_{Fix(J)}!!
    """
    rep = RealWeilRep(p)
    d = rep.d
    m = rep.m
    n_vars = m + 1
    xs = sp.symbols(f'x0:{n_vars}')
    r2 = sum(xi**2 for xi in xs)
    s_p = sp.sqrt(p)
    _, harm_dims = molien_weil_exact(p, max_deg=max_deg)

    # Exact Gegenbauer polynomial coefficients C_{2k}^{(lam)}(t) = sum_{r=0}^k c_r t^{2r}
    lam = sp.Rational(d - 2, 2)
    t = sp.Symbol('t')
    geg_polys = {}
    for deg in range(0, max_deg + 1, 2):
        # Standard explicit formula or sympy.gegenbauer
        C_expr = sp.expand(sp.gegenbauer(deg, lam, t))
        poly_t = sp.Poly(C_expr, t)
        coeffs = {}
        for r in range(0, deg // 2 + 1):
            coeffs[2 * r] = poly_t.coeff_monomial(t ** (2 * r))
        geg_polys[deg] = coeffs

    # Choose diverse integer probe vectors y in Z^{m+1}
    probes = [
        [1] + [0]*m,
        [0, 1] + [0]*(m-1),
        [1, 1] + [0]*(m-1),
    ]
    if m >= 2:
        probes += [
            [0, 1, 1] + [0]*(m-2),
            [0, 1, -1] + [0]*(m-2),
            [1, 1, -1] + [0]*(m-2),
            [1, 2, -1] + [0]*(m-2),
        ]
    if m >= 3:
        probes += [
            [1, 1, 2, -1] + [0]*(m-3),
            [0, 1, 2, -3] + [0]*(m-3),
            [2, 1, -1, 3] + [0]*(m-3),
        ]
    if m >= 4:
        probes += [
            [1, 1, 2, -1, 3],
            [0, 1, -2, 3, -1],
        ]

    print(f"\n================ HARMONIC BASIS ON Fix(J) FOR p = {p} (d = {d}, m = {m}) ================")
    basis_by_deg = {}
    for deg in range(4, max_deg + 1, 2):
        target_dim = harm_dims[deg // 2]
        if target_dim == 0:
            print(f"  deg={deg}: dim = 0")
            basis_by_deg[deg] = []
            continue
        monos = monomials_of_degree(n_vars, deg)
        mono_idx = {alpha: i for i, alpha in enumerate(monos)}

        # Build harmonic polynomials H_y^{(deg)}(x) until we hit target_dim independent ones!
        rows = []
        polys = []
        any_sqrt_p = False
        for y in probes:
            ny2 = sum(yi * yi for yi in y)
            # Compute P_y^{(2r)} for r = 0..deg//2
            H_expr = sp.Integer(0)
            for two_r, c_r in geg_polys[deg].items():
                if c_r == 0:
                    continue
                if two_r == 0:
                    P_expr = sp.Integer(1)
                elif two_r == 2:
                    # By irreducibility of rho_p, (1/|G|) sum <x, g y>^2 = (||x||^2 ||y||^2) / d!
                    P_expr = sp.Rational(ny2, d) * r2
                else:
                    p_dict, has_sp = exact_moment_poly_FixJ(rep, y, two_r)
                    if has_sp:
                        any_sqrt_p = True
                    P_expr = poly_to_sympy(p_dict, xs, s_p)
                H_expr += c_r * (r2 * ny2) ** ((deg - two_r) // 2) * P_expr
            H_expr = sp.expand(H_expr)
            if H_expr == 0:
                continue
            # Convert to coefficient vector over Q(sqrt(p))
            poly_obj = sp.Poly(H_expr, *xs)
            vec = [poly_obj.coeff_monomial(alpha) for alpha in monos]
            # Test linear independence by putting into a sympy Matrix and checking rank
            test_M = sp.Matrix(rows + [vec])
            if test_M.rank() > len(rows):
                rows.append(vec)
                polys.append(H_expr)
                print(f"  deg={deg}: probe y={y} -> independent! (rank {len(rows)}/{target_dim}, sqrt_p_seen={any_sqrt_p})")
                if len(rows) == target_dim:
                    break
        assert len(rows) == target_dim, f"Only found {len(rows)}/{target_dim} for p={p}, deg={deg}"
        # Put matrix in RREF to get canonical clean basis over Q(sqrt(p)) (or Q)!
        M = sp.Matrix(rows)
        R, pivots = M.rref()
        clean_basis = []
        basis_needs_sqrt_p = False
        for i in range(target_dim):
            # Clear denominators to make integer/Q(sqrt(p))-integer polynomial
            row_entries = [sp.simplify(R[i, j]) for j in range(len(monos))]
            if any(e.has(s_p) for e in row_entries):
                basis_needs_sqrt_p = True
            # Compute LCM of denominators (after multiplying out if needed)
            denoms = []
            for e in row_entries:
                if e != 0:
                    _, den = sp.fraction(sp.together(e))
                    denoms.append(int(den))
            lcm_d = sp.ilcm(*denoms) if denoms else 1
            scaled = [sp.expand(e * lcm_d) for e in row_entries]
            # Divide by content if purely integer
            if not basis_needs_sqrt_p:
                ints = [int(e) for e in scaled if e != 0]
                g = sp.igcd(*ints) if ints else 1
                scaled = [e // g for e in scaled]
            expr = sp.Integer(0)
            for c, alpha in zip(scaled, monos):
                if c != 0:
                    term = c
                    for xi, ei in zip(xs, alpha):
                        if ei:
                            term *= xi ** ei
                    expr += term
            clean_basis.append(sp.expand(expr))
        print(f"  >>> deg={deg} CANONICAL RREF BASIS FOUND (dim={target_dim}, needs_sqrt(p)={basis_needs_sqrt_p})!")
        for idx, b in enumerate(clean_basis):
            s = str(b)
            print(f"      I_{deg}_{idx+1} (len={len(s)}): {s[:160]}{'...' if len(s)>160 else ''}")
        basis_by_deg[deg] = clean_basis
    return xs, basis_by_deg

if __name__ == "__main__":
    harmonic_projection_from_moments(5, max_deg=6)
    harmonic_projection_from_moments(13, max_deg=8)
    harmonic_projection_from_moments(17, max_deg=6)
