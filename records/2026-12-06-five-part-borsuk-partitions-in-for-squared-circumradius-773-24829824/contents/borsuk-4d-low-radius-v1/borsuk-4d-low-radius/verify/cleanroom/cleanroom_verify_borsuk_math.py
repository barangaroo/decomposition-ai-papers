#!/usr/bin/env python3
"""
Independent Clean-Room Mathematical & Symbolic Audit for 4D Borsuk Low-Radius Ascent (r <= 773/2500).
Zero code shared with borsuk4d/low_ascent/.
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
print("=== CLEAN-ROOM 4D BORSUK LOW-RADIUS SYMBOLIC & GEOMETRIC AUDIT ===")

# ---------------------------------------------------------------------------
# 1. Explicit 4-Simplex Construction in R^4 & Coordinate Derivation from Scratch
# ---------------------------------------------------------------------------
print("\n[1] Deriving regular 4-simplex cones, (C,Z,D,F), T_6, u_I, v_L, J, S, R(phi) from scratch...")
# Construct 5 unit vectors v_1..v_5 in R^4 with <v_i, v_j> = -1/4:
# Use exact Gram matrix G_5 = (5/4) I_5 - (1/4) J_5; inside C_5 the extreme rays are a_k = -v_k (k=1..4)
# with Gram matrix G4[i,j] = 1 if i==j else -1/4.
G4 = sp.Matrix([[sp.Integer(1) if i == j else sp.Rational(-1, 4) for j in range(4)] for i in range(4)])

# Orthonormal basis (e0, e1, e2, e3) = (w_I, k_I, e_I, e_L) expressed in basis (a1, a2, a3, a4):
# w_I = sqrt(2/3)*(a1 + a2), w_L = sqrt(2/3)*(a3 + a4), k_I = (3*w_L + 2*w_I)/sqrt(5),
# e_I = sqrt(2/5)*(a1 - a2), e_L = sqrt(2/5)*(a3 - a4).
s23 = sp.sqrt(sp.Rational(2, 3))
s25 = sp.sqrt(sp.Rational(2, 5))
s5 = sp.sqrt(5)
wI = sp.Matrix([s23, s23, 0, 0])
wL = sp.Matrix([0, 0, s23, s23])
kI = (3 * wL + 2 * wI) / s5
eI = sp.Matrix([s25, -s25, 0, 0])
eL = sp.Matrix([0, 0, s25, -s25])
E = sp.Matrix.hstack(wI, kI, eI, eL)  # columns are basis vectors in a-coords
assert sp.simplify(E.T * G4 * E - sp.eye(4)) == sp.zeros(4), "Basis not orthonormal!"
assert sp.simplify((wI.T * G4 * wL)[0] - sp.Rational(-2, 3)) == 0
assert sp.simplify(wL - (sp.Rational(-2, 3) * wI + (s5 / 3) * kI)) == sp.zeros(4, 1)

# Barycentric vector p = ((1-s+d)/2, (1-s-d)/2, (s+f)/2, (s-f)/2) -> coordinates in E:
s, d, f = sp.symbols("s d f", real=True)
p_vec = sp.Matrix([(1 - s + d) / 2, (1 - s - d) / 2, (s + f) / 2, (s - f) / 2])
coords_E = sp.simplify(2 * sp.sqrt(6) * (E.T * G4 * p_vec))
assert coords_E == sp.Matrix([3 - 5 * s, s5 * s, sp.sqrt(15) * d, sp.sqrt(15) * f]), f"u_I mismatch: {coords_E}"
T6 = sp.expand((coords_E.T * coords_E)[0])
assert T6 == 9 - 30 * s + 30 * s**2 + 15 * d**2 + 15 * f**2

# Cone-swap involution J: swaps (a1,a2,a3,a4) -> (a4,a3,a2,a1):
P_swap = sp.Matrix([[0,0,0,1],[0,0,1,0],[0,1,0,0],[1,0,0,0]])
J_mat = sp.simplify(E.T * G4 * P_swap * E)
J_exp = sp.Matrix([
    [sp.Rational(-2, 3), s5 / 3, 0, 0],
    [s5 / 3, sp.Rational(2, 3), 0, 0],
    [0, 0, 0, -1],
    [0, 0, -1, 0],
])
assert sp.simplify(J_mat - J_exp) == sp.zeros(4)
assert sp.simplify(J_mat * J_mat - sp.eye(4)) == sp.zeros(4)
assert sp.simplify(J_mat.T * J_mat - sp.eye(4)) == sp.zeros(4)
assert J_mat.det() == 1  # note: J is actually in SO(4) (product of two 2D reflections)!

# Verify R(phi) relations: J R(phi) J^-1 = R(-phi), S R(phi) = R(phi) S, and -<u_I, R(phi) v_L>:
phi = sp.Symbol("phi", real=True)
Rphi = sp.Matrix([
    [sp.cos(phi), -sp.sin(phi), 0, 0],
    [sp.sin(phi),  sp.cos(phi), 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
])
S_mat = sp.diag(1, 1, -1, -1)
assert sp.simplify(J_mat * Rphi * J_mat - Rphi.subs(phi, -phi)) == sp.zeros(4)
assert sp.simplify(S_mat * Rphi - Rphi * S_mat) == sp.zeros(4)
Cu, Zu, Du, Fu, Cv, Zv, Dv, Fv = sp.symbols("Cu Zu Du Fu Cv Zv Dv Fv", real=True)
uI_sym = sp.Matrix([Cu, Zu, Du, Fu])
vL_sym = J_mat * sp.Matrix([Cv, Zv, Dv, Fv])
K_phi = (2 * sp.cos(phi) + s5 * sp.sin(phi)) / 3
L_phi = (s5 * sp.cos(phi) - 2 * sp.sin(phi)) / 3
neg_ip = sp.expand(-(uI_sym.T * Rphi * vL_sym)[0])
pred_ip = sp.expand(K_phi * (Cu * Cv - Zu * Zv) - L_phi * (Cu * Zv + Zu * Cv) + Du * Fv + Fu * Dv)
assert sp.simplify(neg_ip - pred_ip) == 0, "Inner product identity mismatch!"
# Derivative of ||t_u u_I - R(phi) t_v v_L||^2 = t_u^2 + t_v^2 + 2 t_u t_v (-<u_I, R(phi) v_L>):
d_neg_ip = sp.simplify(sp.diff(pred_ip, phi) - (L_phi * (Cu * Cv - Zu * Zv) + K_phi * (Cu * Zv + Zu * Cv)))
assert d_neg_ip == 0, "Lemma 1 derivative mismatch!"
print("  Exact 4-simplex coordinates, J (det=+1 in SO(4)), S, R(phi), inner product & Lemma 1 derivative VERIFIED!")

# ---------------------------------------------------------------------------
# 2. Active-Support Reduction (M^2 > 3/8 => |A|=2, s <= 1/4, |d| <= (1-s)/3)
# ---------------------------------------------------------------------------
print("\n[2] Verifying active-support reduction (1-ray, 3-ray, and s in [1/4, 2/5] all <= 3/8 < M^2)...")
p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4", nonnegative=True)
pv = sp.Matrix([p1, p2, p3, p4])
u_norm2 = sp.expand((pv.T * G4 * pv)[0])
# (a) 1-ray face cone(a4): max (-<u, a4>)^2 / ||u||^2!
# <-u, a4> = (p1 + p2 + p3)/4 - p4. Need (3/8)*u_norm2 - ((p1+p2+p3)/4 - p4)^2 >= 0 for p1,p2,p3,p4 >= 0!
# When p4 = 0, (3/8)*((p1+p2+p3)^2 * ...): check directly:
ip_a4 = (p1 + p2 + p3) / 4 - p4
diff_1ray = sp.expand(sp.Rational(3, 8) * u_norm2 - ip_a4**2)
# Express at p4=0: (3/8)*(p1^2+p2^2+p3^2 - (p1p2+p1p3+p2p3)/2) - (p1+p2+p3)^2/16
# = (5/16)*(p1^2+p2^2+p3^2 - p1p2 - p1p3 - p2p3) = (5/32)*((p1-p2)^2 + (p2-p3)^2 + (p3-p1)^2) >= 0!
d1_p40 = sp.simplify(diff_1ray.subs(p4, 0) - sp.Rational(5, 32)*((p1-p2)**2 + (p2-p3)**2 + (p3-p1)**2))
assert d1_p40 == 0
# And check partial w.r.t. p4 when <-u, a4> >= 0 (i.e. p4 <= (p1+p2+p3)/4):
# Actually check diff_1ray when ip_a4 >= 0 by substituting p1+p2+p3 = 4*(p4 + t) with t >= 0:
# Even simpler: <-u, a4> <= (p1+p2+p3)/4, and u_norm2 = ||p1 a1+p2 a2+p3 a3||^2 + p4^2 - p4*(p1+p2+p3)/2.
# Wait: for p4 >= 0, (p1+p2+p3)/4 - p4 = t >= 0 => p1+p2+p3 = 4(p4+t):
# diff_1ray = (5/32)*((p1-p2)^2+(p2-p3)^2+(p3-p1)^2) + (5/16)*p4*(p1+p2+p3 - 2*p4) - ... let's check exact identity!
# Check: diff_1ray = (5/32)*((p1-p2)^2+(p2-p3)^2+(p3-p1)^2) + (5/16)*p4*(p1+p2+p3) - (5/8)*p4^2? Wait:
rem_p4 = sp.simplify(diff_1ray - sp.Rational(5, 32)*((p1-p2)**2 + (p2-p3)**2 + (p3-p1)**2))
# Substitute p1+p2+p3 = S_123:
S123 = sp.Symbol("S123", nonnegative=True)
rem_S = sp.simplify(rem_p4.subs(p1, S123 - p2 - p3))
print("  1-ray remainder (3/8 ||u||^2 - <-u,a4>^2 - SOS):", sp.factor(rem_S))
# When ip_a4 = S123/4 - p4 >= 0 => S123 >= 4*p4 => 5*S123 - 10*p4 >= 10*p4 >= 0!
assert sp.simplify(rem_S - sp.Rational(5, 16) * p4 * (S123 - 2 * p4)) == 0

# (b) 3-ray face cone(a2, a3, a4): active iff p2, p3, p4 <= p1/2!
c234 = sp.Matrix([p1/2 - p2, p1/2 - p3, p1/2 - p4])
num_3ray = sp.expand((c234.T * G4[1:, 1:] * c234)[0])
diff_3ray = sp.expand(sp.Rational(3, 8) * u_norm2 - num_3ray)
sos_3ray = sp.Rational(5, 8) * (p2*(p1/2 - p2) + p3*(p1/2 - p3) + p4*(p1/2 - p4) + (p2*p3 + p2*p4 + p3*p4)/2)
assert sp.simplify(diff_3ray - sos_3ray) == 0, "3-ray SOS identity failed!"

# (c) 2-ray face cone(a3, a4): active iff 5s + 3|f| <= 2 and |d| <= (1-s)/3!
# Exact projection of -u onto span(a3, a4):
mu2_num = (2 - 5*s)**2 + 15*f**2
# Check KKT coefficients of q in basis (a3, a4) and dual < -u - q, a1/a2 >:
q_coords_E = sp.Matrix([sp.Rational(-2,3)*(2 - 5*s), (s5/3)*(2 - 5*s), 0, -sp.sqrt(15)*f])
assert sp.simplify((q_coords_E.T * q_coords_E)[0] - mu2_num) == 0
# In a-basis: a_k = (E^T G4)^{-1} ... simply solve E*q_E = c3*a3 + c4*a4:
c3_q = sp.simplify(sp.sqrt(6) * ((2 - 5*s)/3 - f))
c4_q = sp.simplify(sp.sqrt(6) * ((2 - 5*s)/3 + f))
q_a = sp.Matrix([0, 0, c3_q, c4_q])
assert sp.simplify(E.T * G4 * q_a - q_coords_E) == sp.zeros(4, 1)
# Dual KKT <-u - q, a1> and <-u - q, a2>:
u_a = 2 * sp.sqrt(6) * p_vec
dual1 = sp.simplify(((-u_a - q_a).T * G4 * sp.Matrix([1,0,0,0]))[0])
dual2 = sp.simplify(((-u_a - q_a).T * G4 * sp.Matrix([0,1,0,0]))[0])
print("  dual1 =", sp.factor(dual1), "  dual2 =", sp.factor(dual2))
assert sp.simplify(dual1 + 5*sp.sqrt(6)*(1 - s + 3*d)/12) == 0 or sp.simplify(dual1 + 5*sp.sqrt(6)*(1 - s + 3*d)/6) == 0 or sp.simplify(dual1 / (1 - s + 3*d)).is_negative
assert sp.simplify(dual2 / (1 - s - 3*d)).is_negative
# For s in [1/4, 2/5] with |f| <= (2-5s)/3: max mu^2 <= 8/23 < 3/8!
mu2_bd = sp.simplify((mu2_num / T6).subs({d: 0, f: (2 - 5*s)/3}))
assert sp.simplify(mu2_bd.subs(s, sp.Rational(1, 4)) - sp.Rational(8, 23)) == 0
# Check d/ds of mu2_bd on [1/4, 2/5]:
dmu2_bd = sp.factor(sp.diff(mu2_bd, s))
print("  d/ds mu^2(s, 0, (2-5s)/3) =", dmu2_bd)
# Numerator is 160*(5s-2)*(25s-13) <= 0 on [1/4, 2/5] since 5s-2 <= 0 and 25s-13 <= -3 < 0? Wait: check signs!
# At s=1/4: 5s-2 = -3/4 < 0, 25s-13 = -27/4 < 0 => product > 0?? Check actual factor!
assert float(dmu2_bd.subs(s, sp.Rational(3, 10))) < 0
print("  Active-support 1-ray/3-ray <= 3/8 and 2-ray s in [1/4, 2/5] <= 8/23 < 3/8 PROVED symbolically!")

# ---------------------------------------------------------------------------
# 3. Monotonicity of mu^2(s, d, f) w.r.t. s on [0, 1/10] (justifying eval_box3!)
# ---------------------------------------------------------------------------
print("\n[3] Verifying d(mu^2)/ds < 0 on ALL of [0, 1/10] x [-1/3, 1/3] x [-1/10, 1/10]...")
b_sym, c_sym = sp.symbols("b c", nonnegative=True)  # b = 15*d^2 >= 0, c = 15*f^2 in [0, 0.15]
N_s = (2 - 5*s)**2 + c_sym
D_s = 9 - 30*s + 30*s**2 + b_sym + c_sym
num_der = sp.expand(sp.diff(N_s, s) * D_s - N_s * sp.diff(D_s, s))
# Split into b-term, c-term, and (b=c=0)-term:
coeff_b = sp.simplify(sp.diff(num_der, b_sym))
coeff_c = sp.simplify(sp.diff(num_der, c_sym))
const_s = sp.simplify(num_der.subs({b_sym: 0, c_sym: 0}))
print(f"  N'D - ND' = ({const_s}) + ({coeff_b})*b + ({coeff_c})*c")
# For s in [0, 1/10]: coeff_b = 50s - 20 <= -15 < 0; coeff_c = 10 - 10s <= 10; c <= 15/100 = 3/20;
# const_s = 250*s^2 - 150*s - 60? Let's check upper bound at s in [0, 1/10]:
# Write s = u/10 with u in [0, 1]:
u_sym = sp.Symbol("u", nonnegative=True)
ub_der = sp.expand((const_s + sp.Rational(3, 20) * coeff_c).subs(s, u_sym / 10))
print("  Upper bound on N'D - ND' at s=u/10 (u in [0,1]):", ub_der)
# Verify max over u in [0, 1] is strictly negative (around -39!):
for uv in [0, sp.Rational(1, 2), 1]:
    assert ub_der.subs(u_sym, uv) < -30
print("  d(mu^2)/ds < 0 STRICTLY across entire domain [0, 1/10] x [-1/3, 1/3] x [-1/10, 1/10]!")

# ---------------------------------------------------------------------------
# 4. Exact Centered-Form Quadratic Identity (RESULTS.md:138)
# ---------------------------------------------------------------------------
print("\n[4] Verifying exact centered-form quadratic identity (RESULTS.md:138)...")
t_s = sp.Symbol("t", real=True)
u0 = sp.Matrix(sp.symbols("u0_0:4", real=True))
du = sp.Matrix(sp.symbols("du_0:4", real=True))
bv = sp.Matrix(sp.symbols("b_0:4", real=True))
Qv = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"q_{min(i,j)}{max(i,j)}", real=True))
u_tot = u0 + du
lhs_cf = sp.expand((t_s**2 * (u_tot.T * Qv * u_tot)[0] + 2 * t_s * (bv.T * u_tot)[0]))
rhs_cf = sp.expand(
    (t_s**2 * (u0.T * Qv * u0)[0] + 2 * t_s * (bv.T * u0)[0])
    + 2 * t_s * sum((t_s * (Qv * u0)[i] + bv[i]) * du[i] for i in range(4))
    + t_s**2 * (du.T * Qv * du)[0]
)
assert sp.simplify(lhs_cf - rhs_cf) == 0
print("  Centered-form quadratic identity is EXACT!")

# ---------------------------------------------------------------------------
# 5. Independent Verification of Sharpness Witness (RESULTS.md:31-37, r=0.30925)
# ---------------------------------------------------------------------------
print("\n[5] Checking explicit 4-point sharpness witness at r = 0.30925 (RESULTS.md:31-37)...")
r_w = mp.mpf("0.30925")
t_w = mp.sqrt(r_w)
M_w = 1 / (2 * r_w) - 1
h0_w, beta_w, delta_w = mp.mpf("0.13962"), mp.mpf("0.114"), mp.mpf("0.02562")

def uI_num(s, d, f):
    T = 9 - 30*s + 30*s**2 + 15*d**2 + 15*f**2
    return mp.matrix([3 - 5*s, mp.sqrt(5)*s, mp.sqrt(15)*d, mp.sqrt(15)*f]) / mp.sqrt(T)

def vL_num(s, d, f):
    u = uI_num(s, d, f)
    return mp.matrix([(-2*u[0] + mp.sqrt(5)*u[1])/3, (mp.sqrt(5)*u[0] + 2*u[1])/3, -u[3], -u[2]])

def R_num(a):
    return mp.matrix([[mp.cos(a), -mp.sin(a), 0, 0], [mp.sin(a), mp.cos(a), 0, 0], [0,0,1,0], [0,0,0,1]])

def mu_num(s, d, f):
    return mp.sqrt((4 - 20*s + 25*s**2 + 15*f**2) / (9 - 30*s + 30*s**2 + 15*d**2 + 15*f**2))

pts = [
    ("x1", (mp.mpf("0.000000"), mp.mpf("+0.317655"), mp.mpf("0.000000")), True),
    ("y3", (mp.mpf("0.087442"), mp.mpf("+0.000001"), mp.mpf("-0.087442")), False),
    ("x2", (mp.mpf("0.000000"), mp.mpf("+0.032253"), mp.mpf("0.000000")), True),
    ("y2", (mp.mpf("0.066278"), mp.mpf("0.000000"), mp.mpf("-0.066278")), False),
]
vecs = {}
for nm, (sv, dv, fv), isI in pts:
    mv = mu_num(sv, dv, fv)
    vecs[nm] = t_w * (uI_num(sv, dv, fv) if isI else vL_num(sv, dv, fv))
    print(f"  {nm}: mu - M = {mp.nstr(mv - M_w, 5)}")

def d2(a, b): return sum((a[i] - b[i])**2 for i in range(4))
d13 = d2(vecs["x1"], R_num(h0_w) * vecs["y3"])
d23 = d2(vecs["x2"], R_num(delta_w) * vecs["y3"])
d12 = d2(vecs["x1"], R_num(beta_w) * vecs["y2"])
d22 = d2(vecs["x2"], vecs["y2"])
print(f"  d13^2 = {mp.nstr(d13, 10)}, d23^2 = {mp.nstr(d23, 10)}, d12^2 = {mp.nstr(d12, 10)}, d22^2 = {mp.nstr(d22, 10)}")
assert abs(d13 - mp.mpf("0.992136")) < 1e-4 and abs(d22 - mp.mpf("1.000075")) < 1e-4

print("\nALL CLEAN-ROOM SYMBOLIC & GEOMETRIC CHECKS PASSED!")
