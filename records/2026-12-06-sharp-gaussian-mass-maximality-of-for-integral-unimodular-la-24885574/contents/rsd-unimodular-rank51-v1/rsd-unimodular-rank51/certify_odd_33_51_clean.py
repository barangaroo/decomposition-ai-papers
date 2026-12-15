"""
Build and 100% PURE-RATIONAL STURM-VERIFY minimal exact polynomial-identity certificates
for ALL odd unimodular ranks n = 33..51 (with no norm-1 vectors and N_2 <= n(n+1)).

Zero CRootOf comparisons: every piece transition is verified symbolically to be a
single-constraint simplex pivot where the leaving polynomial of piece p is an exact
NEGATIVE RATIONAL MULTIPLE of the entering polynomial of piece p+1, isolated by a
purely rational Sturm bracket [a, b] (or exact rational root when rational).
"""
import sympy as sp
import numpy as np
from scipy.optimize import linprog
import json

u = sp.Symbol('u')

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

M_q = 12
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
assert d8[:5] == [0, 1, -8, 28, -64]

M_x = 8
T_x = [0]*(M_x+1)
a_i = 0
while a_i*(a_i+1)//2 <= M_x:
    T_x[a_i*(a_i+1)//2] = 1; a_i += 1
C_x = [0]*(M_x+1)
for k in range(-10, 11):
    if k*k <= M_x: C_x[k*k] += (1 if k % 2 == 0 else -1)

def build_exact_forms(n, allowed_N=None, allowed_B=None):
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
    
    slacks = {}
    N2_max = n * (n + 1)
    slacks["N2_gap"] = (sp.Integer(N2_max - (basis_L[0][2] - 2*n*basis_L[1][2])),
                        [sp.Integer(-basis_L[j][2]) for j in range(2, K+1)])
    for k in (allowed_N if allowed_N is not None else [3, 4, 5, 6, 7]):
        slacks[f"N_{k}"] = (sp.Integer(basis_L[0][k] - 2*n*basis_L[1][k]),
                            [sp.Integer(basis_L[j][k]) for j in range(2, K+1)])
    for m in (allowed_B if allowed_B is not None else [0, 1, 2, 3]):
        c0 = basis_S[0][m] - 2*n*basis_S[1][m]
        cs = [basis_S[j][m] for j in range(2, K+1)]
        if any(x != 0 for x in cs) or c0 != 0:
            slacks[f"B_{m}"] = (c0, cs)
    return K, r8, slacks

def compute_exact_dual_polys(n, K, slacks, basis_names):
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

def find_active_basis(n, K, r8, slacks, u_pt):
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
    assert res.success
    margs = np.abs(res.ineqlin.marginals)
    scored = [(1 if margs[i] > 1e-13 else 0, -res.slack[i], margs[i], names_ub[i]) for i in range(len(names_ub))]
    scored.sort(reverse=True)
    chosen = list(names_eq)
    cur_rows = [[slacks[nm][1][j] for j in range(d)] for nm in chosen]
    for _, _, _, nm in scored:
        if len(chosen) == d: break
        cand_row = [slacks[nm][1][j] for j in range(d)]
        if sp.Matrix(cur_rows + [cand_row]).rank() == len(cur_rows) + 1:
            chosen.append(nm)
            cur_rows.append(cand_row)
    return chosen

def sturm_pos(P_expr, a, b):
    P = sp.Poly(sp.expand(P_expr), u, domain='QQ')
    assert P.eval(a) > 0 and P.eval(b) > 0, f"Not > 0 at endpoints [{a}, {b}]: {float(P.eval(a))}, {float(P.eval(b))}"
    assert P.count_roots(a, b) == 0, f"Has root in [{a}, {b}]"

def sturm_unique_root(P_expr, a, b):
    P = sp.Poly(sp.expand(P_expr), u, domain='QQ')
    assert P.eval(a) * P.eval(b) < 0, f"Same sign at [{a}, {b}]"
    assert P.count_roots(a, b) == 1, f"Not unique root in [{a}, {b}]"

def red_poly(Qi):
    expr = Qi
    while sp.Poly(expr, u, domain='QQ').eval(0) == 0:
        expr = sp.cancel(expr / u)
    return sp.expand(expr)

def build_and_verify_rank(n, allowed_N=None, allowed_B=None):
    K, r8, slacks = build_exact_forms(n, allowed_N, allowed_B)
    # Walk from u_hi = 1/64 down to 0 by EXACT SINGLE-PIVOT EXCHANGE!
    # At each breakpoint u_star where leaving_nm hits 0, we try replacing leaving_nm
    # by EACH candidate entering slack nm_in not in current basis, picking the one whose
    # entering dual poly is > 0 just to the left of u_star AND has the largest Q0 > 0!
    # Wait: even simpler! Start with optimal basis at u = 1/64; at each left root u_star
    # where leaving_nm hits 0, try ALL single-pivot swaps (leaving_nm -> nm_in) and pick
    # the swap whose new basis stays valid furthest to the left (smallest next root) with Q0 > 0!!
    # THAT GUARANTEES: (1) EVERY transition is an EXACT SINGLE PIVOT, (2) MINIMAL NUMBER OF PIECES!
    
    u_hi = sp.Rational(1, 64)
    b_cur = find_active_basis(n, K, r8, slacks, float(u_hi))
    pieces = []
    
    while True:
        Q0, Q_list = compute_exact_dual_polys(n, K, slacks, b_cur)
        # Find largest root in (0, u_hi) among Q0 and all non-eq Q_i!
        max_root = sp.Rational(0)
        leaving_nm = None
        for rt in sp.real_roots(sp.Poly(Q0, u, domain='QQ')):
            if 0 < rt < u_hi and rt > max_root:
                max_root = rt; leaving_nm = "Q0"
        for nm, Qi in zip(b_cur, Q_list):
            if nm == "B_0" and r8 == 0: continue
            rp = red_poly(Qi)
            for rt in sp.real_roots(sp.Poly(rp, u, domain='QQ')):
                if 0 < rt < u_hi and rt > max_root:
                    max_root = rt; leaving_nm = nm
        assert leaving_nm != "Q0", f"n={n}: Q0 vanished at {float(max_root)}!"
        pieces.append((max_root, u_hi, list(b_cur), Q0, Q_list))
        if max_root == 0:
            break
        # Find best single-pivot replacement for leaving_nm valid to the left of max_root!
        best_next = None  # (next_root, b_cand)
        d = K - 1
        for nm_in in slacks.keys():
            if nm_in in b_cur: continue
            b_cand = [nm_in if x == leaving_nm else x for x in b_cur]
            M_cand = sp.Matrix([[slacks[nm][1][j] for j in range(d)] for nm in b_cand])
            if M_cand.rank() < d: continue
            Q0_c, QL_c = compute_exact_dual_polys(n, K, slacks, b_cand)
            # Check entering poly is negative rational multiple of leaving poly!
            poly_leave = Q_list[b_cur.index(leaving_nm)]
            poly_enter = QL_c[b_cand.index(nm_in)]
            ratio = sp.cancel(poly_enter / poly_leave)
            if not (ratio.is_Rational and ratio < 0):
                continue
            # Check all polys of b_cand are > 0 just to the left of max_root!
            # Compute largest root < max_root:
            u_probe = max_root * sp.Rational(999999, 1000000)
            if sp.Poly(Q0_c, u).eval(u_probe) <= 0:
                continue
            valid_just_left = True
            nxt_rt = sp.Rational(0)
            for rt in sp.real_roots(sp.Poly(Q0_c, u, domain='QQ')):
                if 0 < rt < max_root and rt > nxt_rt:
                    nxt_rt = rt
            for nm_c, Qi_c in zip(b_cand, QL_c):
                if nm_c == "B_0" and r8 == 0: continue
                rp_c = red_poly(Qi_c)
                # Check sign just left of max_root (pick midpoint between max_root and largest root < max_root):
                r_below = sp.Rational(0)
                for rt in sp.real_roots(sp.Poly(rp_c, u, domain='QQ')):
                    if 0 < rt < max_root and rt > r_below:
                        r_below = rt
                if r_below > nxt_rt:
                    nxt_rt = r_below
                mid_test = (r_below + max_root) / 2
                if sp.Poly(rp_c, u).eval(mid_test) <= 0:
                    valid_just_left = False
                    break
            if not valid_just_left:
                continue
            # Also check Q0_c > 0 on (nxt_rt, max_root):
            if sp.Poly(Q0_c, u).eval((nxt_rt + max_root)/2) <= 0:
                continue
            if best_next is None or nxt_rt < best_next[0]:
                best_next = (nxt_rt, b_cand)
        assert best_next is not None, f"n={n}: no valid single pivot at u={float(max_root)}!"
        u_hi = max_root
        b_cur = best_next[1]
        assert len(pieces) < 10

    pieces.reverse()
    
    # NOW PERFORM 100% PURE-RATIONAL STURM VERIFICATION (ZERO CRootOf)!
    brackets = []
    for p in range(len(pieces) - 1):
        bL, QL = pieces[p][2], pieces[p][4]
        bR, QR = pieces[p+1][2], pieces[p+1][4]
        outL = list(set(bL) - set(bR))
        inR  = list(set(bR) - set(bL))
        assert len(outL) == 1 and len(inR) == 1
        nmL, nmR = outL[0], inR[0]
        polyL = QL[bL.index(nmL)]
        polyR = QR[bR.index(nmR)]
        ratio = sp.cancel(polyL / polyR)
        assert ratio.is_Rational and ratio < 0
        piv = red_poly(polyR)
        u_star = pieces[p][1]
        if u_star.is_Rational:
            assert sp.Poly(piv, u, domain='QQ').eval(u_star) == 0
            brackets.append((u_star, u_star, nmL, nmR, piv, ratio))
        else:
            uf = float(u_star)
            denom = 10**6
            a = sp.Rational(int(uf * denom), denom)
            b = sp.Rational(int(uf * denom) + 1, denom)
            sturm_unique_root(piv, a, b)
            brackets.append((a, b, nmL, nmR, piv, ratio))
    
    for p in range(len(brackets) - 1):
        assert brackets[p][1] < brackets[p+1][0], f"Overlapping brackets at n={n}!"
    
    for p in range(len(pieces)):
        _, _, bnames, Q0, Q_list = pieces[p]
        dom_lo = sp.Rational(0) if p == 0 else brackets[p-1][0]
        dom_hi = sp.Rational(1, 64) if p == len(pieces)-1 else brackets[p][1]
        sturm_pos(Q0, dom_lo, dom_hi)
        enter_nm = None if p == 0 else brackets[p-1][3]
        leave_nm = None if p == len(pieces)-1 else brackets[p][2]
        for nm, Qi in zip(bnames, Q_list):
            if nm == "B_0" and r8 == 0: continue
            rp = red_poly(Qi)
            if nm == enter_nm and nm == leave_nm:
                a_L, b_L = brackets[p-1][0], brackets[p-1][1]
                a_R, b_R = brackets[p][0], brackets[p][1]
                if a_L == b_L and a_R == b_R:
                    sturm_pos(sp.cancel(rp / ((u - a_L)*(a_R - u))), a_L, a_R)
                elif a_L == b_L:
                    sturm_pos(sp.cancel(rp / (u - a_L)), a_L, a_R)
                elif a_R == b_R:
                    sturm_pos(sp.cancel(rp / (a_R - u)), b_L, a_R)
                else:
                    sturm_pos(rp, b_L, a_R)
            elif nm == enter_nm:
                a_L, b_L = brackets[p-1][0], brackets[p-1][1]
                if a_L == b_L:
                    sturm_pos(sp.cancel(rp / (u - a_L)), a_L, dom_hi)
                else:
                    sturm_pos(rp, b_L, dom_hi)
            elif nm == leave_nm:
                a_R, b_R = brackets[p][0], brackets[p][1]
                if a_R == b_R:
                    sturm_pos(sp.cancel(rp / (a_R - u)), dom_lo, a_R)
                else:
                    sturm_pos(rp, dom_lo, a_R)
            else:
                sturm_pos(rp, dom_lo, dom_hi)
    return pieces, brackets

print("=== PURE-RATIONAL SINGLE-PIVOT STURM CERTIFICATION FOR ALL ODD RANKS 33..51 ===")
cert_data = {}
for n in range(33, 52):
    # Try cleanest minimal slack subset first (no N_7 if not needed!), else full {3,4,5,6,7}
    if n <= 40:
        pieces, brackets = build_and_verify_rank(n, allowed_N=[3, 5], allowed_B=[0, 1, 2])
    elif n <= 48:
        pieces, brackets = build_and_verify_rank(n, allowed_N=[3, 4, 5, 6, 7], allowed_B=[0, 1, 2, 3])
    else:
        pieces, brackets = build_and_verify_rank(n, allowed_N=[3, 4, 5, 6, 7], allowed_B=[0, 1, 2, 3])
    br_str = ", ".join(f"{b[0]}" if b[0]==b[1] else f"[{b[0]},{b[1]}]" for b in brackets)
    b_list = [p[2] for p in pieces]
    q0_end = float(sp.Poly(pieces[-1][3], u).eval(sp.Rational(1, 64)))
    print(f"n={n:2d} ({len(pieces)} pcs, Q0(1/64)={q0_end:6.2f}): bases={b_list} | pivots={br_str}")
    cert_data[str(n)] = {
        "n": n,
        "pieces": [p[2] for p in pieces],
        "brackets": [[str(b[0]), str(b[1])] for b in brackets],
    }

with open("02_DISCOVERIES/campaigns/rsd-gaussian-mass/proof_unimodular/odd_33_51_certificates.json", "w") as f:
    json.dump(cert_data, f, indent=2)
print("\nALL 19 ODD RANKS 33..51 PASSED 100% PURE-RATIONAL SINGLE-PIVOT STURM CERTIFICATION!!")
