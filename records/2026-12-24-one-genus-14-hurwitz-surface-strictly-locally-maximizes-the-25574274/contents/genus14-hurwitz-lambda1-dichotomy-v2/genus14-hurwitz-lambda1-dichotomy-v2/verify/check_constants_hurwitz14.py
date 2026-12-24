#!/usr/bin/env python3
"""Regression pins (version 2). Reads the printed output of the main verifier (verify_hurwitz14_dichotomy.py) and asserts
that every pinned line equals the version 2 output.  The pinned constants (eigenvalue enclosures, residuals, Rayleigh
bounds, quadratic-differential bounds, splitting constants, cone slope, second-order constants and the error budget of
Theorem 5(b)) are computed from the per-cell quadrature of the C certifier, and they depend on its mixed Lagrange-remainder
term: removing that term from the C certifier changes them (towards the version 1 values) and this script then fails.
The main verifier contains no per-cell rule of its own (its independent Python evaluation covers 24 point values of
integrands), so there is no mixed term in the Python code to remove.
This is a regression check on printed numbers, not an independent proof of the rule: it shows that the programs still
compute what the version 2 derivation prescribes, not that the derivation is right.  Usage: check_constants_hurwitz14.py <main_verifier_output>"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
text = open(sys.argv[1]).read()
PINS = [
    'X1 eig 12_c1  (d=12): lam in [0.9097654, 0.9106422], eps <= 4.3833e-4, beta <= 0.910302',
    'X1 eig 12_c5  (d=12): lam in [1.5881607, 1.5895723], eps <= 7.0578e-4, beta <= 1.589089',
    'X1 eig 14_k2  (d=14): lam in [3.1532455, 3.1569216], eps <= 1.8380e-3, beta <= 3.155828',
    'X1 eig 12_c3  (d=12): lam in [3.7850730, 3.7887682], eps <= 1.8476e-3, beta <= 3.787815',
    'X1 eig 14_k3  (d=14): lam in [4.1993585, 4.2029002], eps <= 1.7708e-3, beta <= 4.202182',
    'X1 eig 13-    (d=13): lam in [6.4819212, 6.4883012], eps <= 3.1900e-3, beta <= 6.487921',
    'X1 eig 14_k1  (d=14): lam in [7.8315506, 7.8449952], eps <= 6.7223e-3, beta <= 7.842635',
    'X1 eig 14_k4  (d=14): lam in [7.8412491, 7.8549084], eps <= 6.8297e-3, beta <= 7.852580',
    'Exact m_1(X1) = 12 (12_c1), lam_1 in [0.9097654, 0.9106422], d_gap >= 0.677956.',
    'X1 eigenfunction bounds: Delta_0 <= 9.1444e-4, Delta_1 <= 8.2496e-4',
    'X1 QD  13-    (d=13): ||mu - mu0||_inf <= 3.1757e-5, ||mu||_inf <= 0.284420',
    'X1 QD  14_k2  (d=14): ||mu - mu0||_inf <= 8.4462e-5, ||mu||_inf <= 0.294558',
    'X1 QD  14_k4  (d=14): ||mu - mu0||_inf <= 8.4462e-5, ||mu||_inf <= 0.294558',
    'X1 QD  12_c5  (d=12): ||mu - mu0||_inf <= 3.2915e-5, ||mu||_inf <= 0.272498',
    'X1 QD  13+    (d=13): ||mu - mu0||_inf <= 3.1757e-5, ||mu||_inf <= 0.284420',
    'X1 QD  12_c2  (d=12): ||mu - mu0||_inf <= 3.2915e-5, ||mu||_inf <= 0.272498',
    '13-   : |c_AB| in [0.1410506, 0.1598471]  (E_ent <= 9.5327e-4)',
    '14_k2 : |c_AB| in [0.1482880, 0.1571677]  (E_ent <= 1.0811e-3)',
    '14_k4 : |c_AB| in [0.2632986, 0.2725145]  (E_ent <= 1.0811e-3)',
    '12_c5 : |c_AB| in [0.0660977, 0.0744002]  (E_ent <= 9.1784e-4)',
    '[PASS] Thm 4A: 53D linear cone lambda_min(M(v)) <= -0.0057530 ||v||_2 < 0!',
    '13+   : T1 <= +0.0111684, |T2| <= 1.2493e-5, Tres <= -0.0117691 ==> tau <= -0.0005882 < 0!',
    '12_c2 : T1 <= +0.0111683, |T2| <= 1.2430e-5, Tres <= -0.0118925 ==> tau <= -0.0007118 < 0!',
    'X3 eig 7_a-   (d= 7): lam in [0.7467653, 0.7473788], eps <= 3.0669e-4, beta <= 0.747144',
    'X3 eig 14_1+  (d=14): lam in [1.4164533, 1.4178661], eps <= 7.0631e-4, beta <= 1.417353',
    'Exact m_1(X3) = 7 (7_a-), lam_1 in [0.7467653, 0.7473788], d_gap >= 0.669381, d_gap(PDE channels) >= 0.724006.',
    'X3 eigenfunction bounds: Delta_0 <= 6.4803e-4, Delta_1 <= 5.5247e-4 (proj_H1 <= 5.4528e-4)',
    'X3 QD  13+    (d=13): ||mu - mu0||_inf <= 3.0419e-5, ||mu||_inf <= 0.285353',
    'X3 QD  14_1+  (d=14): ||mu - mu0||_inf <= 3.2147e-5, ||mu||_inf <= 0.294705',
    'X3 QD  12_3+  (d=12): ||mu - mu0||_inf <= 3.0687e-5, ||mu||_inf <= 0.272131',
    '13+   : |c_AB| in [0.1661929, 0.1731550] > 0',
    '14_1+ : |c_AB| in [0.0519945, 0.0548510] > 0',
    'main <f0,psi0>/84       <= 0.0072178',
    'f_glue*psi + f0*dpsi/84 <= 8.1530e-5',
    '2|r_pert(psi)|/84       <= 1.9825e-5',
    '|<r_PDE,psi>|/84        <= 2.2040e-4',
    '||r||^2_{A^-1}/84       <= 2.2083e-5',
    '==> X3 T1 >= +0.0091300, |T2| <= 8.0541e-6, Tres >= -0.0075616',
    '==> X3 CERTIFIED tau(12_3+) >= +0.0015604 > 0!!',
    '[PASS] Thm 2A (X1 heat trace @ t=1.20): Z_ub <= 7.459439, rem <= 0.654567 -> lam_other(d>=12) >= 2.42390, lam_other(all) >= 2.16521 > lam_2 >= 1.588160 > lam_1!',
    '[PASS] Thm 2B (X3 heat trace @ t=1.15): Z_ub <= 7.994112, rem <= 1.288936 -> lam_other(d>=7) >= 1.47138, lam_other(all) >= 1.47138 > lam_2 >= 1.416453 > lam_1!',
]
missing = [p for p in PINS if p not in text]
for p in PINS:
    if p in text:
        print(f"  [PIN OK] {p}")
for p in missing:
    print(f"  [PIN MISSING] {p}")
assert not missing, f"{len(missing)} regression pin(s) missing: {missing[0]}"
print(f"REGRESSION PINS PASSED: {len(PINS)} printed lines equal the version 2 output")
