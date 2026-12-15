"""
Independent 50-digit mpmath sanity check of Theorem 1 and the modular/shadow
expansions on concrete positive-definite unimodular lattices:

1. Theorem 1 (D_r-gluing reduction identity & inequality) on 6 explicit glued lattices:
   - Primitive odd and even gluings L_{D_r, D_s} for (r,s) in {(5,7), (6,6), (5,11), (8,8), (12,12)}
   - Niemeier lattice D_10 E_7^2 (rank 24, M = E_7^2, M' = odd unimodular rank 14)
2. Exact Hecke/shadow basis expansions (N_k >= 0, B_m >= 0, B_0 = 0 when 8 | n) on 7 explicit
   norm-1-free odd unimodular lattices in ranks 35..51:
   - O_23 (+) D_12^+ (n=35), (D_12^+)^3 (n=36), O_23 (+) D_16^+ (n=39),
     O_23 (+) O_23 (n=46), O_23 (+) (D_12^+)^2 (n=47), (D_12^+)^4 (n=48),
     and O_23 (+) D_12^+ (+) D_16^+ (n=51).
"""
from pathlib import Path
import sys
import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))

mp.mp.dps = 50

def t2(q): return mp.jtheta(2, 0, q)
def t3(q): return mp.jtheta(3, 0, q)
def t4(q): return mp.jtheta(4, 0, q)

def theta_Dr(r, q): return (t3(q)**r + t4(q)**r) / 2
def theta_Dr_2(r, q): return (t3(q)**r - t4(q)**r) / 2
def theta_Dr_1(r, q): return t2(q)**r / 2
def theta_Dr_plus(r, q): return (t3(q)**r + t4(q)**r + t2(q)**r) / 2

print("=== 1. TESTING THEOREM 1 (D_r-GLUING REDUCTION) ON EXPLICIT GLUED LATTICES ===")
# Construct explicit PRIMITIVE D_r-glued unimodular lattices of rank n = r + s:
# Take D_r (+) D_s with glue isomorphism phi: D_r*/D_r -> D_s*/D_s!
# Recall D_r*/D_r = {0, [1], [2], [3]}:
#   - [2] has norm 1 mod 2; [1],[3] have norm r/4 mod 2; ([1],[2]) = 1/2 mod 1; ([1],[1]) = r/4 mod 2.
# For L = U_{c in D_r*/D_r} (D_r + c) (+) (D_s + phi(c)) to be INTEGRAL UNIMODULAR:
#   - If r, s have same parity (both odd or both even), take phi([c]) = [c]:
#     * ([2],[2]): norm 1 + 1 = 2 (EVEN!)
#     * ([1],[1]): norm (r + s)/4! Integral iff 4 | (r + s), EVEN iff 8 | (r + s)!
#     * ([1],[2]) inner product: 1/2 + 1/2 = 1 in Z!
#     * ([1],[3]): (r/4 - 1/2) + (s/4 - 1/2) = (r+s)/4 - 1 in Z!
#   SO FOR ANY r >= 5, s >= 4 WITH 4 | (r + s) AND r == s (mod 2):
#     L_{r,s} = (D_r + 0)(D_s + 0) U (D_r + [2])(D_s + [2]) U (D_r + [1])(D_s + [1]) U (D_r + [3])(D_s + [3])
#     IS AN INTEGRAL UNIMODULAR LATTICE OF RANK r + s WITH NO NORM-1 VECTORS (since min norm of [2]+[2] is 2,
#     and min norm of [1]+[1] is (r+s)/4 >= 3 for r+s >= 12!)
#     AND D_r IS PRIMITIVE IN L_{r,s} (and M = D_s, M' = D_s U (D_s + [2]) = Z^s, v_1 + M' = (Z + 1/2)^s)!!
#   - ALSO test when M != D_s! E.g. Niemeier D_10 (+) E_7^2 (even, rank 24):
#     Here M = E_7^2 (det 4), glue [2] -> (g_1, g_2) (norm 3/2 + 3/2 = 3, + 1 = 4!), [1] -> (g_1, 0), [3] -> (0, g_2)!
#     Wait: check norms! (g_1, 0) has norm 3/2, + 10/4 = 4 (EVEN!!). (0, g_2) has norm 3/2 + 10/4 = 4 (EVEN!!).
#     And M' = E_7^2 U (E_7^2 + (g_1, g_2)) is ODD unimodular of rank 14 (no norm-1 vectors, min norm 2)!

for r, s, kind in [(5, 7, "ODD, both odd"), (6, 6, "ODD, both even"), (5, 11, "EVEN, both odd"), (8, 8, "EVEN, both even"), (12, 12, "EVEN, Niemeier D12^2")]:
    for t_val in [0.5, 1.0, 1.7]:
        q = mp.exp(-mp.pi * t_val)
        # Direct theta series of L_{r,s}:
        th_L = theta_Dr(r, q)*theta_Dr(s, q) + theta_Dr_2(r, q)*theta_Dr_2(s, q) + 2*theta_Dr_1(r, q)*theta_Dr_1(s, q)
        # Formula from Theorem 1: M = D_s, M' = Z^s, v_1 + M' = (Z+1/2)^s!
        th_M = theta_Dr(s, q)
        th_Mv2 = theta_Dr_2(s, q)
        th_Mp = t3(q)**s
        th_v1Mp = t2(q)**s
        th_formula = (t3(q)**r / 2)*th_Mp + (t4(q)**r / 2)*(th_M - th_Mv2) + (t2(q)**r / 2)*th_v1Mp
        err = abs(th_L - th_formula)
        ub = theta_Dr_plus(r, q) * th_Mp
        assert err < mp.mpf('1e-45'), f"Identity mismatch: {err}"
        assert th_L <= ub + mp.mpf('1e-45') and ub < t3(q)**(r + s)
    print(f"  [PASS] L_{{D_{r}, D_{s}}} ({kind}, rank {r+s}): exact identity diff < 1e-45, Theta_L <= Theta_{{D_r^+}}*Theta_{{M'}} < Theta_{{Z^n}}!")

# Check Niemeier D_10 (+) E_7^2 (even, rank 24, M = E_7^2, M' = (E_7^2)^+ odd unimodular rank 14!):
for t_val in [0.7, 1.0, 1.5]:
    q = mp.exp(-mp.pi * t_val)
    # Theta_{E_7}(q) = t3(q^2)*(t3(q)^6 + t4(q)^6)/2 + t2(q^2)*t2(q)^6/2
    th_E7 = t3(q**2)*(t3(q)**6 + t4(q)**6)/2 + t2(q**2)*(t2(q)**6)/2
    # E_7^* = E_7 U (E_7 + g), and by Poisson summation Theta_{E_7^*}(q) = sqrt(2) * t^{-7/2} * Theta_{E_7}(e^{-pi/t})!
    q_inv = mp.exp(-mp.pi / t_val)
    th_E7_inv = t3(q_inv**2)*(t3(q_inv)**6 + t4(q_inv)**6)/2 + t2(q_inv**2)*(t2(q_inv)**6)/2
    th_E7_dual = mp.sqrt(2) * (mp.mpf(t_val)**mp.mpf('-3.5')) * th_E7_inv
    th_E7_g = th_E7_dual - th_E7
    # L = D_10 E_7^2:
    th_L = theta_Dr(10, q)*(th_E7**2) + theta_Dr_2(10, q)*(th_E7_g**2) + theta_Dr_1(10, q)*(th_E7*th_E7_g) + theta_Dr_1(10, q)*(th_E7_g*th_E7)
    # Check against Niemeier D_10 E_7^2 modular form! N_2 = 180 + 2*126 = 432 -> E_4^3 + (432 - 720)*Delta!
    e4 = (t2(q)**8 + t3(q)**8 + t4(q)**8)/2
    delta = (t2(q)*t3(q)*t4(q))**8 / 256
    th_mod = e4**3 + (432 - 720)*delta
    assert abs(th_L - th_mod) < mp.mpf('1e-40'), f"Niemeier D10 E7^2 check diff: {abs(th_L - th_mod)}"
    # Check Theorem 1 formula with M = E_7^2, M' = E_7^2 U (E_7+g)^2, v_1 + M' = (E_7 x (E_7+g)) U ((E_7+g) x E_7):
    th_M = th_E7**2
    th_Mv2 = th_E7_g**2
    th_Mp = th_M + th_Mv2
    th_v1Mp = 2 * th_E7 * th_E7_g
    th_formula = (t3(q)**10 / 2)*th_Mp + (t4(q)**10 / 2)*(th_M - th_Mv2) + (t2(q)**10 / 2)*th_v1Mp
    assert abs(th_L - th_formula) < mp.mpf('1e-45')
    assert th_v1Mp <= th_Mp and th_L <= theta_Dr_plus(10, q)*th_Mp < t3(q)**24
print("  [PASS] Niemeier D_10 E_7^2 (M=E_7^2, M'=odd rank 14): exact identity diff < 1e-45, Theorem 1 verified!")

print("\n=== 2. TESTING SHADOW & MODULAR FORMULAS ON REAL ODD UNIMODULAR LATTICES IN RANKS 35..51 ===")
# Build exact theta and shadow series of real odd unimodular lattices with NO norm-1 vectors:
#   - O_23 (shorter Leech, rank 23, no norm 1 or 2):
#     Theta_{O_23} = vt3^23 - 46 D8 vt3^15 + 0 D8^2 vt3^7 (Wait: c_1=-46, c_2=0+2*529-46*23=0! So O_23 has ONLY c_0=1, c_1=-46!!)
#     Check shadow of O_23: S(O_23) = vt2^23 - (-46/16) vt2^15 vt4(q^2)^8 -> check norm 7/4, etc.!
#   - D_12^+ (odd unimodular, rank 12, no norm 1):
#     Theta_{D_12^+} = (t3^12 + t4^12 + t2^12)/2 = vt3^12 - 24 D8 vt3^4!
#     Its shadow: S(D_12^+) = (t3^12 - t4^12 + t2^12)/2? Wait: S(D_12^+) = (D_12 + [2]) U (D_12 + [3]) = (t3^12 - t4^12 + t2^12)/2?
#     Check via modular transform (-1/tau + 1):
#       t3 -> t2, t4 -> t4? Wait: t3(-1/tau + 1) = sqrt(tau/i) t2(tau), D8 -> -vt4(q^2)^8 / 16!
#       So Theta_{S(D_12^+)} = t2^12 + (24/16) t2^4 vt4(q^2)^8!
#       Verify directly: D_12^+ has L_0 = D_12 (norm 3 from [1] is ODD!), so L_0^* = D_12^* = D_12 U [1] U [2] U [3]!
#       Thus S(D_12^+) = (D_12 + [2]) U (D_12 + [3])!
#       Theta_{D_12 + [2]} + Theta_{D_12 + [3]} = (t3^12 - t4^12)/2 + t2^12/2!
#       Let's verify (t3^12 - t4^12 + t2^12)/2 == t2^12 + (3/2) t2^4 vt4(q^2)^8!!
q_test = mp.exp(-mp.pi * mp.mpf('1.3'))
lhs_s12 = (t3(q_test)**12 - t4(q_test)**12 + t2(q_test)**12) / 2
rhs_s12 = t2(q_test)**12 + mp.mpf('1.5') * (t2(q_test)**4) * (t4(q_test**2)**8)
assert abs(lhs_s12 - rhs_s12) < mp.mpf('1e-45'), f"D_12^+ shadow mismatch: {abs(lhs_s12 - rhs_s12)}"
print("  [PASS] D_12^+ exact shadow identity verified to < 1e-45!")

# Direct sum of odd unimodular lattices: remember if L = L_1 (+) L_2 (both odd!),
#   S(L_1 (+) L_2) = S(L_1) (+) S(L_2)!!
#   And if L = L_1 (+) E_8 (L_1 odd, E_8 even): S(L_1 (+) E_8) = S(L_1) (+) E_8!!
# Verify our basis_L and basis_S expansions on:
#   - (D_12^+)^3 (rank 36, odd, no norm 1)
#   - O_23 (+) O_23 (rank 46, odd, no norm 1 or 2!)
#   - (D_12^+)^4 (rank 48, odd, no norm 1! Check B_0 == 0!)
#   - O_23 (+) O_23 (+) D_5_glued? Or O_23 (+) D_12^+ (+) D_16^+ (rank 51, odd, no norm 1!)
from verify_unimodular_proof import build_theta_series, poly_mul_int, poly_pow_int

t3_s, d8_s, T_x, C_x = build_theta_series(12, 8)
# Helper to check a lattice given (Theta_L(q), Theta_S(q)) against our basis_L and basis_S:
def check_odd_lattice_in_basis(name, n, fn_L, fn_S):
    K = n // 8
    r8 = n % 8
    # Fit a_0, a_1, ..., a_K numerically from K+1 points, round to exact integers, and verify!
    pts = [mp.exp(-mp.pi * mp.mpf(10 + j) / 10) for j in range(K + 1)]
    M_mat = mp.matrix(K + 1, K + 1)
    y_vec = mp.matrix(K + 1, 1)
    for idx, q in enumerate(pts):
        uq = (t2(q)**4 * t4(q)**4) / (16 * t3(q)**8)
        for j in range(K + 1):
            M_mat[idx, j] = uq**j
        y_vec[idx] = fn_L(q) / (t3(q)**n)
    a_sol = mp.lu_solve(M_mat, y_vec)
    a_int = [int(mp.nint(a_sol[j])) for j in range(K + 1)]
    for j in range(K + 1):
        assert abs(a_sol[j] - a_int[j]) < mp.mpf('1e-25'), f"{name}: non-integer a_{j} = {a_sol[j]}"
    assert a_int[0] == 1 and a_int[1] == -2 * n
    # Verify Theta_L and Theta_S at an independent point q_chk = exp(-pi * 1.17)!
    qc = mp.exp(-mp.pi * mp.mpf('1.17'))
    u_c = (t2(qc)**4 * t4(qc)**4) / (16 * t3(qc)**8)
    L_pred = (t3(qc)**n) * sum(a_int[j] * (u_c**j) for j in range(K + 1))
    S_pred = sum(((-1)**j / mp.mpf(16)**j) * a_int[j] * (t2(qc)**(n - 8*j)) * (t4(qc**2)**(8*j)) for j in range(K + 1))
    assert abs(L_pred - fn_L(qc)) < mp.mpf('1e-35'), f"{name}: Theta_L pred diff {abs(L_pred - fn_L(qc))}"
    assert abs(S_pred - fn_S(qc)) < mp.mpf('1e-35'), f"{name}: Theta_S pred diff {abs(S_pred - fn_S(qc))}"
    # Verify ALL B_m (m=0..5) and N_k (k=2..10) from our exact integer basis_L, basis_S are NONNEGATIVE (and B_0=0 if 8|n)!
    basis_L = [poly_mul_int(poly_pow_int(d8_s, j, 12), poly_pow_int(t3_s, n - 8*j, 12), 12) for j in range(K + 1)]
    for k in range(1, 11):
        Nk = sum(a_int[j] * basis_L[j][k] for j in range(K + 1))
        if k == 1: assert Nk == 0
        else: assert Nk >= 0, f"{name}: N_{k} = {Nk} < 0!"
    for m in range(0, 6):
        Bm = sp.Rational(0)
        for j in range(K + 1):
            shift = K - j
            if m >= shift:
                p = poly_mul_int(poly_pow_int(T_x, n - 8*j, 8), poly_pow_int(C_x, 8*j, 8), 8)
                Bm += sp.Integer(a_int[j]) * sp.Integer((-1)**j) * sp.Rational(2)**(n - 12*j) * sp.Integer(p[m - shift])
        assert Bm.is_integer and Bm >= 0, f"{name}: B_{m} = {Bm} invalid!"
        if m == 0 and r8 == 0:
            assert Bm == 0, f"{name}: B_0 = {Bm} != 0 for odd lattice with 8|n!"
    N2_val = sum(a_int[j] * basis_L[j][2] for j in range(K + 1))
    print(f"  [PASS] {name:26s} (n={n:2d}): N2={N2_val:4d}, a={a_int}, Theta_L & Theta_S match < 1e-35, all N_k, B_m >= 0!")

def fn_D12p_L(q): return (t3(q)**12 + t4(q)**12 + t2(q)**12) / 2
def fn_D12p_S(q): return (t3(q)**12 - t4(q)**12 + t2(q)**12) / 2
def fn_O23_L(q): return t3(q)**23 * (1 - 46 * (t2(q)**4 * t4(q)**4) / (16 * t3(q)**8))
def fn_O23_S(q): return t2(q)**23 + (mp.mpf(46)/16) * (t2(q)**15) * (t4(q**2)**8)
def fn_E8(q): return (t2(q)**8 + t3(q)**8 + t4(q)**8) / 2
def fn_D16p(q): return (t3(q)**16 + t4(q)**16 + t2(q)**16) / 2

check_odd_lattice_in_basis("O_23 (+) D_12^+", 35, lambda q: fn_O23_L(q)*fn_D12p_L(q), lambda q: fn_O23_S(q)*fn_D12p_S(q))
check_odd_lattice_in_basis("(D_12^+)^3", 36, lambda q: fn_D12p_L(q)**3, lambda q: fn_D12p_S(q)**3)
check_odd_lattice_in_basis("O_23 (+) D_16^+", 39, lambda q: fn_O23_L(q)*fn_D16p(q), lambda q: fn_O23_S(q)*fn_D16p(q))
check_odd_lattice_in_basis("O_23 (+) O_23", 46, lambda q: fn_O23_L(q)**2, lambda q: fn_O23_S(q)**2)
check_odd_lattice_in_basis("O_23 (+) (D_12^+)^2", 47, lambda q: fn_O23_L(q)*fn_D12p_L(q)**2, lambda q: fn_O23_S(q)*fn_D12p_S(q)**2)
check_odd_lattice_in_basis("(D_12^+)^4 (odd rank 48!)", 48, lambda q: fn_D12p_L(q)**4, lambda q: fn_D12p_S(q)**4)
check_odd_lattice_in_basis("O_23 (+) D_12^+ (+) D_16^+", 51, lambda q: fn_O23_L(q)*fn_D12p_L(q)*fn_D16p(q), lambda q: fn_O23_S(q)*fn_D12p_S(q)*fn_D16p(q))

print("\n=== ALL EXPLICIT LATTICE EMPIRICAL CHECKS PASSED TO < 1e-35! ===")
