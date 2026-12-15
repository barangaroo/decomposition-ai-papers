"""
Build 100% EXACT RATIONAL polynomial-identity certificates for ALL odd unimodular lattices
of ranks n = 33..51 (with no norm-1 vectors, and N_2 <= n(n+1) from D_r + E_8 strong induction)!

For each rank n in 33..51, on each subinterval [u_lo, u_hi] covering (0, 1/64]:
We select d = K - 1 exact nonnegative slack variables s_1, ..., s_d >= 0 (plus B_0 = 0 when 8 | n)
from {N2_max - N2, N_k (k>=3), B_m (m>=0)}, invert the exact d x d rational linear system over Q,
and obtain the EXACT polynomial identity:
    (1 - Theta_L / theta_3^n) / u = Q_0(u) + sum_{i=1}^d Q_i(u) * s_i,
where:
  - Q_0(u) > 0 for ALL u in [u_lo, u_hi] (strictly > 0 at u_lo, u_hi, and 0 real roots in [u_lo, u_hi] by Sturm!),
  - Q_i(u) >= 0 for ALL u in [u_lo, u_hi] (strictly > 0 on interior, 0 interior roots by Sturm!).

Because this is an EXACT algebraic identity valid for every formal series in the modular form space,
verifying it requires ONLY:
  1. Checking the exact identity: Q_0(u) + sum Q_i(u)*s_i(a) == 2n - sum_{j=2}^K a_j u^{j-1} identically in (u, a_2..a_K)!
  2. Checking positivity of Q_0, Q_1, ..., Q_d on [u_lo, u_hi] by Sturm's theorem!
"""
import sympy as sp
import numpy as np
from scipy.optimize import linprog

def poly_mul_int(a, b, M):
    res = [0]*(M+1)
    for i in range(min(len(a), M+1)):
        if a[i] == 0: continue
        for j in range(min(len(b), M+1-i)):
            res[i+j] += a[i]*b[j]
    return res

def poly_pow_int(a, k, M):
    res = [0]*(M+1)
    res[0] = 1
    base = a[:]
    while k > 0:
        if k & 1: res = poly_mul_int(res, base, M)
        base = poly_mul_int(base, base, M)
        k >>= 1
    return res

M_q = 14
t3 = [0]*(M_q+1)
for k in range(-10, 11):
    if k*k <= M_q: t3[k*k] += 1

M4 = 4 * M_q
t2_4 = [0]*(M4+1); t4_4 = [0]*(M4+1)
for k in range(-10, 11):
    if (2*k+1)**2 <= M4: t2_4[(2*k+1)**2] += 1
    if 4*k*k <= M4: t4_4[4*k*k] += (1 if k % 2 == 0 else -1)
d8_4 = poly_mul_int(poly_pow_int(t2_4, 4, M4), poly_pow_int(t4_4, 4, M4), M4)
d8 = [d8_4[4*k] // 16 for k in range(M_q+1)]

M_x = 12
T_x = [0]*(M_x+1)
a = 0
while a*(a+1)//2 <= M_x:
    T_x[a*(a+1)//2] = 1; a += 1
C_x = [0]*(M_x+1)
for k in range(-10, 11):
    if k*k <= M_x: C_x[k*k] += (1 if k % 2 == 0 else -1)

u = sp.Symbol('u')

def build_exact_forms(n):
    """Return exact rational linear functionals s(a) = c_0 + sum_{j=2}^K c_j a_j for all slacks."""
    K = n // 8
    r8 = n % 8
    basis_L = [poly_mul_int(poly_pow_int(d8, j, M_q), poly_pow_int(t3, n - 8*j, M_q), M_q) for j in range(K+1)]
    basis_S = []
    for j in range(K+1):
        shift = K - j
        p = poly_mul_int(poly_pow_int(T_x, n - 8*j, M_x), poly_pow_int(C_x, 8*j, M_x), M_x)
        coeff = sp.Integer((-1)**j) * sp.Rational(2)**(n - 12*j)
        row = [sp.Integer(0)]*(M_x+1)
        for m in range(M_x+1 - shift):
            row[m + shift] = coeff * sp.Integer(p[m])
        basis_S.append(row)
    
    # Slacks dictionary: name -> (const_term_with_a0=1_a1=-2n, [coeff of a_2, ..., coeff of a_K])
    slacks = {}
    N2_max = n * (n + 1)
    # N2 = basis_L[0][2] - 2n*basis_L[1][2] + a_2
    # S_N2 = N2_max - N2 >= 0
    slacks["N2_gap"] = (sp.Integer(N2_max - (basis_L[0][2] - 2*n*basis_L[1][2])),
                        [sp.Integer(-basis_L[j][2]) for j in range(2, K+1)])
    for k in range(3, 8):
        slacks[f"N_{k}"] = (sp.Integer(basis_L[0][k] - 2*n*basis_L[1][k]),
                            [sp.Integer(basis_L[j][k]) for j in range(2, K+1)])
    for m in range(0, 4):
        c0 = basis_S[0][m] - 2*n*basis_S[1][m]
        cs = [basis_S[j][m] for j in range(2, K+1)]
        if any(x != 0 for x in cs) or c0 != 0:
            slacks[f"B_{m}"] = (c0, cs)
    return K, r8, slacks

def find_active_basis(n, K, r8, slacks, u_pt):
    """Use scipy LP at u_pt to find the optimal active basis of size d = K - 1."""
    d = K - 1
    names = list(slacks.keys())
    A_ub = []; b_ub = []; names_ub = []
    A_eq = []; b_eq = []; names_eq = []
    for nm in names:
        c0, cs = slacks[nm]
        row = [float(x) for x in cs]
        rhs = float(c0)
        sc = max(abs(v) for v in row) if any(row) else 1.0
        if nm == "B_0" and r8 == 0:
            A_eq.append([v/sc for v in row]); b_eq.append(-rhs/sc); names_eq.append(nm)
        else:
            A_ub.append([-v/sc for v in row]); b_ub.append(rhs/sc); names_ub.append(nm)
    c_obj = [-(float(u_pt)**(j-1)) for j in range(2, K+1)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq if A_eq else None, b_eq=b_eq if b_eq else None, bounds=(None, None), method='highs')
    assert res.success, f"LP failed at n={n}, u={u_pt}"
    # Use tight constraints (smallest slack AND nonzero dual marginal)
    slacks_val = res.slack
    margs = np.abs(res.ineqlin.marginals)
    # Sort by: nonzero marginal (> 1e-13) first, then smallest slack
    scored = []
    for i in range(len(names_ub)):
        is_act = 1 if margs[i] > 1e-13 else 0
        scored.append((is_act, -slacks_val[i], margs[i], names_ub[i]))
    scored.sort(reverse=True)
    needed = d - len(names_eq)
    # Pick linearly independent subset of size needed!
    chosen = list(names_eq)
    cur_rows = [[slacks[nm][1][j] for j in range(d)] for nm in chosen]
    for _, _, _, nm in scored:
        if len(chosen) == d: break
        cand_row = [slacks[nm][1][j] for j in range(d)]
        M_test = sp.Matrix(cur_rows + [cand_row])
        if M_test.rank() == len(cur_rows) + 1:
            chosen.append(nm)
            cur_rows.append(cand_row)
    assert len(chosen) == d, f"Could not form full-rank basis at n={n}, u={u_pt}"
    return chosen

def compute_exact_dual_polys(n, K, r8, slacks, basis_names):
    """
    Solve M^T * Q_vec(u) = target_vec(u) where
      target_vec(u) = [-u, -u^2, ..., -u^{K-1}]^T  (the coeffs of a_2..a_K in (1 - P(u))/u = 2n - sum_{j=2}^K a_j u^{j-1}),
      and each basis slack s_i = c0_i + sum_{j=2}^K M_{i, j-2} a_j.
    Then:
      sum_i Q_i(u) * s_i(a) = (sum_i Q_i(u) c0_i) + sum_{j=2}^K (-u^{j-1}) a_j,
    so:
      (1 - P(u)) / u = [2n - sum_i Q_i(u) c0_i] + sum_i Q_i(u) * s_i(a)!!
    Wait: check sign!!
      (1 - P(u)) / u = 2n - a_2 u - a_3 u^2 - ... - a_K u^{K-1}.
      If sum_i Q_i(u) * M_{i, j-2} = -u^{j-1}, then
        sum_i Q_i(u) s_i = sum_i Q_i(u) c0_i - a_2 u - ... - a_K u^{K-1}
        => (1 - P(u))/u = (2n - sum_i Q_i(u) c0_i) + sum_i Q_i(u) s_i!!
    YES!! And if s_i is B_0 == 0 (when r8 == 0), Q_i(u) can have ANY sign because s_i = 0 identically!
    For all inequality slacks s_i >= 0, we need Q_i(u) >= 0 on [u_lo, u_hi]!
    """
    d = K - 1
    M = sp.Matrix([[slacks[nm][1][j] for j in range(d)] for nm in basis_names])
    c0_vec = [slacks[nm][0] for nm in basis_names]
    target = sp.Matrix([-u**(j+1) for j in range(d)])
    Q_vec = M.T.LUsolve(target)
    Q_list = [sp.expand(Q_vec[i]) for i in range(d)]
    Q0 = sp.expand(2*n - sum(Q_list[i] * c0_vec[i] for i in range(d)))
    # Verify exact algebraic identity symbolically!
    a_syms = sp.symbols(f'a2:{K+2}')
    lhs = 2*n - sum(a_syms[j] * u**(j+1) for j in range(d))
    rhs = Q0 + sum(Q_list[i] * (c0_vec[i] + sum(slacks[basis_names[i]][1][j]*a_syms[j] for j in range(d))) for i in range(d))
    assert sp.expand(lhs - rhs) == 0, "Identity check failed!"
    return Q0, Q_list

def check_polys_on_interval(Q0, Q_list, basis_names, r8, u_lo, u_hi):
    """Exact Sturm check: Q0 > 0 on [u_lo, u_hi], and Q_i >= 0 on [u_lo, u_hi] for all non-eq slacks.
    Works for both Rational and exact algebraic CRootOf endpoints!"""
    P0 = sp.Poly(Q0, u)
    # Check Q0 > 0 at midpoint and no real roots in [u_lo, u_hi]
    u_mid = sp.Rational(int((float(u_lo) + float(u_hi))*500000), 1000000)
    if u_mid <= u_lo or u_mid >= u_hi:
        u_mid = (u_lo + u_hi) / 2
    if P0.eval(u_mid) <= 0:
        return False, f"Q0(mid) <= 0"
    rts0 = [rt for rt in sp.real_roots(P0) if u_lo <= rt <= u_hi]
    if rts0:
        return False, f"Q0 root in [{float(u_lo):.6f}, {float(u_hi):.6f}]"
    for nm, Qi in zip(basis_names, Q_list):
        if nm == "B_0" and r8 == 0:
            continue
        expr_red = Qi
        while sp.Poly(expr_red, u).eval(0) == 0 and expr_red != 0:
            expr_red = sp.cancel(expr_red / u)
        P_red = sp.Poly(expr_red, u)
        if P_red.eval(u_mid) <= 0:
            return False, f"{nm}(mid) <= 0 ({float(P_red.eval(u_mid)):.3e})"
        rts = [rt for rt in sp.real_roots(P_red) if u_lo < rt < u_hi]
        if rts:
            return False, f"{nm} interior root at {float(rts[0]):.6f}"
    return True, "OK"

# Automatically find minimal exact partition of [0, 1/64] for EACH rank n = 33..51!
print("=== Building 100% EXACT STURM-CERTIFIED POLYNOMIAL IDENTITIES for ALL ODD ranks n = 33..51 ===")
all_certified = True
for n in range(33, 52):
    K, r8, slacks = build_exact_forms(n)
    u_hi = sp.Rational(1, 64)
    pieces = []
    while u_hi > 0:
        # Probe safely inside the left side of u_hi!
        u_probe = float(u_hi) * (1.0 if u_hi == sp.Rational(1, 64) else 0.995)
        bnames = find_active_basis(n, K, r8, slacks, u_probe)
        Q0, Q_list = compute_exact_dual_polys(n, K, r8, slacks, bnames)
        # Find largest root strictly < u_hi (and > 0) among Q0 and all Q_i (reduced by u^p)!
        max_root = sp.Rational(0)
        for rt in sp.real_roots(sp.Poly(Q0, u)):
            if 0 < rt < u_hi and rt > max_root:
                max_root = rt
        for nm, Qi in zip(bnames, Q_list):
            if nm == "B_0" and r8 == 0: continue
            expr_red = Qi
            while sp.Poly(expr_red, u).eval(0) == 0 and expr_red != 0:
                expr_red = sp.cancel(expr_red / u)
            for rt in sp.real_roots(sp.Poly(expr_red, u)):
                if 0 < rt < u_hi and rt > max_root:
                    max_root = rt
        u_lo = max_root
        ok, msg = check_polys_on_interval(Q0, Q_list, bnames, r8, u_lo, u_hi)
        if not ok:
            # Try probing slightly closer to u_hi (in case another transition happened between 0.995*u_hi and u_hi!)
            fixed = False
            for frac in [0.999, 0.9999, 0.99999]:
                bnames = find_active_basis(n, K, r8, slacks, float(u_hi)*frac)
                Q0, Q_list = compute_exact_dual_polys(n, K, r8, slacks, bnames)
                max_root = sp.Rational(0)
                for rt in sp.real_roots(sp.Poly(Q0, u)):
                    if 0 < rt < u_hi and rt > max_root: max_root = rt
                for nm, Qi in zip(bnames, Q_list):
                    if nm == "B_0" and r8 == 0: continue
                    expr_red = Qi
                    while sp.Poly(expr_red, u).eval(0) == 0 and expr_red != 0:
                        expr_red = sp.cancel(expr_red / u)
                    for rt in sp.real_roots(sp.Poly(expr_red, u)):
                        if 0 < rt < u_hi and rt > max_root: max_root = rt
                u_lo = max_root
                ok, msg = check_polys_on_interval(Q0, Q_list, bnames, r8, u_lo, u_hi)
                if ok:
                    fixed = True
                    break
            if not fixed:
                print(f"  n={n}: FAILED on [{float(u_lo):.6f}, {float(u_hi):.6f}] with {bnames}: {msg}")
                all_certified = False
                break
        pieces.append((u_lo, u_hi, bnames, float(sp.Poly(Q0, u).eval(u_hi))))
        u_hi = u_lo
        if len(pieces) > 10:
            print(f"  n={n}: too many pieces!")
            all_certified = False
            break
    if pieces and u_hi == 0:
        p_str = " | ".join(f"[{float(p[0]):.6f}, {float(p[1]):.6f}]: {p[2]} (Q0={p[3]:.2f})" for p in reversed(pieces))
        print(f"n={n:2d} ({len(pieces)} piece{'s' if len(pieces)>1 else ''}): {p_str}")

print(f"\nALL ODD RANKS 33..51 100% EXACTLY STURM-CERTIFIED OVER Q?! {all_certified}")
