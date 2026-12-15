"""Calibration: the clean-room library must reproduce published constants of
OpenAI Family 385 Papers 1 and 4 before it is trusted to audit new covers.
Every check asserts.  Run: python3 verify/calib_paper.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from exactlib import lt_q, gt_q, LL, F, C_P, D_plus, C0_all, Phi, R_of, integral_I, gain, B_of

n_checks = 0
def check(cond, msg):
    global n_checks
    assert cond, msg
    n_checks += 1
    print("ok  ", msg)

# --- Paper 1, Sec 4.2: profiles a_D = 2*1[1,2)+1[2,5), a_X = 2*1[1,4)
aD = [(1, 2, 2), (2, 5, 1)]
aX = [(1, 4, 2)]
check(R_of(aD) == Fr(13, 10), "R_D = 13/10 (Paper 1 eq. Fprofiles)")
check(R_of(aX) == Fr(3, 2), "R_X = 3/2")
c0D = C0_all(aD); c0X = C0_all(aX)
check(c0D == LL.log(2) * Fr(13, 20) + LL.log(3) * Fr(4, 15), "sum C_p^0 on D = 13/20 log2 + 4/15 log3")
check(c0X == LL.log(2) + LL.log(3) * Fr(1, 3), "sum C_p^0 on X = log2 + 1/3 log3")
PD = Phi(aD) * 156
PX = Phi(aX) * 18
expD = LL.log(2) * 132 - LL.log(3) * 137 + LL.log(5) * 90 + LL.log(7) * 21 - LL.gamma0() * 69
expX = LL.log(2) * 69 - LL.log(3) * 7 - LL.log(5) * 15 - LL.gamma0() * 9
check(PD == expD, f"156 Phi_D exact closed form ({PD})")
check(PX == expX, f"18 Phi_X exact closed form ({PX})")
check(lt_q(Phi(aD), Fr(-256040, 10**6)), f"Phi_D < -.256040  ({Phi(aD).iv()})")
check(lt_q(Phi(aX), Fr(-31891, 10**5)), f"Phi_X < -.31891  ({Phi(aX).iv()})")

# --- Paper 4, Sec 3.4 table: K_eps(T) for order 2 on [1,T)
table = {2: (-0.8588, -1.1986), 3: (-0.8521, -1.3753), 4: (-0.6378, -1.2803)}
for T, (kp, km) in table.items():
    a = [(1, T, 2)]
    ell = 1 - Fr(1, T)
    for eps, ref in ((1, kp), (-1, km)):
        K = (C_P(a) + D_plus(a) * eps + C0_all(a)) / (2 * ell)
        check(lt_q(K, ref) and gt_q(K, Fr(str(ref)) - Fr(1, 10**4)), f"K_{eps:+d}({T}) in ({ref-1e-4:.4f},{ref}) : {K.iv()}")

# --- Paper 4 Example 2.5 (ex:E1pivot): t=p^2, w=log p, c=2, d=1
a = [(1, 2, 2), (2, 3, 1)]
check(integral_I(a, 1, 2, 1) == LL.const(Fr(5, 6)) - LL.log(Fr(3, 2)) / 2,
      "Paper 4 Example 2.5: G_v/log p = 5/6 - (1/2)log(3/2)")

# --- Paper 1 Sec 3.2 flag heights with Gram (2/sqrt3)[[1,1/2],[1/2,1]]
S0 = LL.log(2) / 2 - LL.log(3) / 4
S1 = S0 + LL.log(3) / 2
check(lt_q(S0, 0.071921) and lt_q(S1, 0.621227), "S_0 < .071921, S_1 < .621227")
# heights of the six primitive representatives: (1/2) log(x G x^T)
def hrow(x0, x1):
    q = Fr(x0 * x0 + x0 * x1 + x1 * x1)          # x G x^T * sqrt3/2
    return LL.log(q) / 2 + LL.log(2) / 2 - LL.log(3) / 4
for r in [(0, 1), (1, -1), (1, 0)]:
    check(hrow(*r) == S0, f"short flag {r} has height S_0")
for r in [(2, -1), (1, 1), (1, -2)]:
    check(hrow(*r) == S1, f"long flag {r} has height S_1")

# --- Paper 1 eq. (weightcheck): gains at a single mark (lower bounds)
rows = [  # cover, c, d, w0, w1, gain0, gain1
    ("D", Fr(3, 2), Fr(1, 2), Fr(47, 100), Fr(36, 100), 0.299692, 0.126089),
    ("D", Fr(2), Fr(1), Fr(77, 100), Fr(58, 100), 0.487962, 0.204498),
    ("D", Fr(1), Fr(1), Fr(50, 100), Fr(34, 100), 0.293492, 0.107545),
    ("X", Fr(3), Fr(2), Fr(136, 100), Fr(104, 100), 0.819006, 0.382145),
    ("X", Fr(4), Fr(3), Fr(187, 100), Fr(142, 100), 1.157454, 0.559256),
    ("X", Fr(1), Fr(1), Fr(48, 100), Fr(37, 100), 0.309777, 0.155309),
]
for cov, c, d, w0, w1, g0, g1 in rows:
    prof = aD if cov == "D" else aX
    for w, S, g in ((w0, S0, g0), (w1, S1, g1)):
        G = gain(prof, w, c, d, S)
        check(gt_q(G, g) and lt_q(G, Fr(str(g)) + Fr(1, 10**5)), f"{cov} c={c} d={d} w={w}: gain {G.iv()} > {g}")

print(f"calib_paper: {n_checks} checks passed")
