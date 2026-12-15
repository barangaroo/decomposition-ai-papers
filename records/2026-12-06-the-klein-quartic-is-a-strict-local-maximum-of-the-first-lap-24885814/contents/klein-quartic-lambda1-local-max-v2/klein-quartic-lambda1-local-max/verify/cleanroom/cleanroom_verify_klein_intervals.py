#!/usr/bin/env python3
"""
Independent Clean-Room 45-Digit Gauss-Legendre Quadrature, Pointwise Equivariance,
Overlap Spot-Check, and Corrected 6D Vector L^infty Check for Klein Quartic X_3.
Zero code shared with the author verifier in verify/.
"""
import json
import os
import subprocess
import tempfile
import mpmath as mp

mp.mp.dps = 45
# Package layout: the author certifier lives in ../ (verify/), the witness in ../../data/.
KLEIN_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
CERT_PATH = os.path.join(KLEIN_DIR, "..", "data", "klein_certificates.json")

with open(CERT_PATH) as f:
    cert = json.load(f)

print("=== CLEAN-ROOM KLEIN QUARTIC 45-DIGIT QUADRATURE, EQUIVARIANCE & OVERLAP CHECK ===")

# ---------------------------------------------------------------------------
# 1. Exact Constants & Closed-Form Irrep Generators (Independent Construction)
# ---------------------------------------------------------------------------
eta = 2 * mp.cos(2 * mp.pi / 7)
c_pi7 = mp.cos(mp.pi / 7)
s_pi7 = mp.sin(mp.pi / 7)
t_pi7 = s_pi7 / c_pi7
rm = mp.sqrt(1 - 4 * s_pi7**2)
cs = [mp.cos(2 * mp.pi * k / 7) for k in range(7)]
sn = [mp.sin(2 * mp.pi * k / 7) for k in range(7)]

# Build F7, P1, P2, P3 and R_k for 8+, 7+, 6+, 6-:
F7 = mp.zeros(7, 7)
for j in range(7):
    F7[0, j] = 1 / mp.sqrt(7)
for k in (1, 2, 3):
    for j in range(7):
        F7[2 * k - 1, j] = mp.sqrt(mp.mpf(2) / 7) * cs[(k * j) % 7]
        F7[2 * k, j] = mp.sqrt(mp.mpf(2) / 7) * sn[(k * j) % 7]

def pmat(p):
    M = mp.zeros(8, 8)
    for j, i in enumerate(p):
        M[i, j] = 1
    return M

P1 = pmat([0, 6, 5, 4, 3, 2, 1, 7])
P2 = pmat([1, 0, 6, 5, 4, 3, 2, 7])
P3 = pmat([7, 1, 4, 5, 2, 3, 6, 0])

Q7 = mp.zeros(7, 8)
for j in range(7): Q7[0, j] = 1 / mp.sqrt(56)
Q7[0, 7] = -7 / mp.sqrt(56)
for r in range(1, 7):
    for j in range(7): Q7[r, j] = F7[r, j]
R_7p = [Q7 * P * Q7.T for P in (P1, P2, P3)]

# 8+:
W8 = mp.zeros(8, 8)
for j in range(7):
    W8[j, 0] = 1 / mp.sqrt(14)
    W8[j, 1] = mp.j / mp.sqrt(14)
W8[7, 0] = 1 / mp.sqrt(2)
W8[7, 1] = -mp.j / mp.sqrt(2)
for k in (1, 2, 3):
    ak = (6 * cs[k] + 1) / (2 * mp.sqrt(7))
    bk = mp.sqrt(3) * (cs[(3 * k) % 7] - cs[(2 * k) % 7]) / mp.sqrt(7)
    phase = mp.sqrt(ak + mp.j * bk)
    for j in range(7):
        W8[j, 2 * k] = phase * F7[2 * k - 1, j]
        W8[j, 2 * k + 1] = phase * F7[2 * k, j]

R3m = P3.copy()
z3 = mp.exp(2 * mp.pi * mp.j / 3)
R3m[2, 4] = mp.conj(z3); R3m[4, 2] = z3
R3m[3, 5] = z3;          R3m[5, 3] = mp.conj(z3)
R_8p = []
for M in (P1, P2, R3m):
    C = W8.H * M * W8
    assert max(abs(mp.im(C[i, j])) for i in range(8) for j in range(8)) < mp.mpf("1e-40")
    R_8p.append(mp.matrix([[mp.re(C[i, j]) for j in range(8)] for i in range(8)]))

# 6+ and 6-:
a3, b3, c3s = -2 * sn[2] / mp.sqrt(7), -2 * sn[1] / mp.sqrt(7), 2 * sn[3] / mp.sqrt(7)
S3 = mp.matrix([[a3, b3, c3s], [b3, c3s, a3], [c3s, a3, b3]])
prs = [(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]
S6 = mp.zeros(6, 6)
for r, (i, j) in enumerate(prs):
    for c, (k, l) in enumerate(prs):
        if i == j and k == l: S6[r, c] = S3[i, k] * S3[j, l]
        elif i == j or k == l: S6[r, c] = mp.sqrt(2) * S3[i, k] * S3[j, l]
        else: S6[r, c] = S3[i, k] * S3[j, l] + S3[i, l] * S3[j, k]
U6 = mp.zeros(6, 6)
for idx, (a, b) in enumerate([(2, 3), (0, 4), (5, 1)]):
    U6[a, 2*idx] = 1/mp.sqrt(2);      U6[b, 2*idx] = 1/mp.sqrt(2)
    U6[a, 2*idx+1] = mp.j/mp.sqrt(2); U6[b, 2*idx+1] = -mp.j/mp.sqrt(2)
S6c = U6.H * S6 * U6
assert max(abs(mp.im(S6c[i, j])) for i in range(6) for j in range(6)) < mp.mpf("1e-40")
S6r = mp.matrix([[mp.re(S6c[i, j]) for j in range(6)] for i in range(6)])
R1_6p = mp.diag([1, -1, 1, -1, 1, -1])
T_6p = mp.zeros(6, 6)
for idx, k in enumerate((1, 2, 3)):
    T_6p[2*idx, 2*idx] = cs[k];   T_6p[2*idx, 2*idx+1] = -sn[k]
    T_6p[2*idx+1, 2*idx] = sn[k]; T_6p[2*idx+1, 2*idx+1] = cs[k]
R_6p = [R1_6p, T_6p * R1_6p, R1_6p * S6r]
J6 = mp.zeros(6, 6)
for k in range(3): J6[2*k, 2*k+1] = -1; J6[2*k+1, 2*k] = 1
R_6m = [-J6 * R * J6.T for R in R_6p]

# Build 336-element group and G-invariant W+, W- independently (different seed to verify uniqueness up to scalar!):
def npgl(a, b, c, d):
    a, b, c, d = a % 7, b % 7, c % 7, d % 7
    for x in (a, b, c, d):
        if x:
            inv = pow(x, 5, 7)
            return ((a*inv)%7, (b*inv)%7, (c*inv)%7, (d*inv)%7)
def pmul(A, B):
    return npgl(A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])

R_G = [npgl(1,0,0,6), npgl(1,6,0,6), npgl(0,1,1,0)]
ID = (1,0,0,1)
def build_grp(Rmats):
    d = Rmats[0].rows
    gm = {ID: mp.eye(d)}
    q = [ID]
    while q:
        g = q.pop(0)
        for rg, rm_ in zip(R_G, Rmats):
            h = pmul(g, rg)
            M = gm[g] * rm_
            if h not in gm:
                gm[h] = M; q.append(h)
            else:
                assert max(abs(M[i,j]-gm[h][i,j]) for i in range(d) for j in range(d)) < mp.mpf("1e-35")
    assert len(gm) == 336
    return gm

G8 = build_grp(R_8p)
G7 = build_grp(R_7p)
G6p = build_grp(R_6p)
G6m = build_grp(R_6m)

def avg_tensor(Gq, seed_triples):
    W = [mp.zeros(8, 8) for _ in range(6)]
    for g in G8:
        Me, Mq = G8[g], Gq[g]
        for (a0, i0, j0) in seed_triples:
            for a in range(6):
                mqa = Mq[a, a0]
                if mqa == 0: continue
                for i in range(8):
                    for j in range(8):
                        W[a][i, j] += mqa * Me[i, i0] * Me[j, j0]
    W = [(W[a] + W[a].T) / (2 * 336) for a in range(6)]
    # Check Schur bilinear identity tr(W[a]*W[b]) = (||W||_F^2 / 6) delta_{ab}:
    n2 = sum(W[a][i, j]**2 for a in range(6) for i in range(8) for j in range(8))
    for a in range(6):
        assert abs(sum(W[a][i, i] for i in range(8))) < mp.mpf("1e-38")
        for b in range(6):
            ip = sum(W[a][i, j] * W[b][i, j] for i in range(8) for j in range(8))
            tgt = n2 / 6 if a == b else 0
            assert abs(ip - tgt) < mp.mpf("1e-38")
    return W, mp.sqrt(n2)

# Use a COMPLETELY DIFFERENT seed (a=2, i=1, j=4) & (a=0, i=0, j=2) to confirm 1D uniqueness!
Wp, nwp = avg_tensor(G6p, [(0, 0, 2), (0, 1, 2), (0, 2, 4)])
Wm, nwm = avg_tensor(G6m, [(0, 0, 2), (0, 1, 2), (0, 2, 4)])
Wp_alt, nwp_alt = avg_tensor(G6p, [(2, 1, 4), (4, 3, 6)])
Wm_alt, nwm_alt = avg_tensor(G6m, [(2, 1, 4), (4, 3, 6)])
# Verify collinearity (1D Hom space!):
ip_p = sum(Wp[a][i, j] * Wp_alt[a][i, j] for a in range(6) for i in range(8) for j in range(8))
ip_m = sum(Wm[a][i, j] * Wm_alt[a][i, j] for a in range(6) for i in range(8) for j in range(8))
assert abs(abs(ip_p) / (nwp * nwp_alt) - 1) < mp.mpf("1e-38")
assert abs(abs(ip_m) / (nwm * nwm_alt) - 1) < mp.mpf("1e-38")
print(f"[1] 336-element Cayley reps, Schur tr(Wa Wb)=(||W||^2/6)delta_ab, and 1D uniqueness of W+/W- verified to <1e-38!")
print(f"    ||W+||_F = {mp.nstr(nwp, 10)}, ||W-||_F = {mp.nstr(nwm, 10)}")

# ---------------------------------------------------------------------------
# 2. Direct Raw Complex Evaluation & Pointwise D_7 / G-Invariance Checks
# ---------------------------------------------------------------------------
N_rad = cert["N_rad"]
lam1 = mp.mpf(cert["rep8p"]["lam"])
lam2 = mp.mpf(cert["rep7p"]["lam"])

def rad_coeffs(lam, m):
    a = [mp.mpf(1)]
    for n in range(N_rad + 1):
        ap = a[n - 1] if n >= 1 else mp.mpf(0)
        a.append(((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
    return a

a8 = [rad_coeffs(lam1, md[2]) for md in cert["rep8p"]["modes"]]
c8 = [mp.mpf(s) for s in cert["rep8p"]["coeffs"]]
a7 = [rad_coeffs(lam2, md[2]) for md in cert["rep7p"]["modes"]]
c7 = [mp.mpf(s) for s in cert["rep7p"]["coeffs"]]
cQ = [mp.mpf(s) for s in cert["Q_plus"]["coeffs"]]

def eval_rad_and_p(a, u):
    r0 = mp.mpf(0); r1 = mp.mpf(0)
    for n in range(N_rad, -1, -1):
        r1 = r1 * u + r0
        r0 = r0 * u + a[n]
    return r0, r1

def eval_eig_and_dz(z, d, modes, coeffs, a_list):
    u = abs(z)**2
    vals = [mp.mpf(0)] * d
    dzs = [mp.mpc(0)] * d
    for (kind, pos, m, sgn), c, a in zip(modes, coeffs, a_list):
        R, Rp = eval_rad_and_p(a, u)
        zm = z**m
        f = R * zm
        dzf = Rp * mp.conj(z) * zm + (m * R * (z**(m - 1)) if m >= 1 else 0)
        dzfb = Rp * (mp.conj(z)**(m + 1))
        vals[pos] += c * mp.re(f)
        dzs[pos] += c * (dzf + dzfb) / 2
        if kind == "pair":
            sc = c * sgn
            vals[pos + 1] += sc * mp.im(f)
            dzs[pos + 1] += sc * (-mp.j) * (dzf - dzfb) / 2
    return vals, dzs

def eval_Qp(z):
    q = [mp.mpc(0)] * 6
    for (pos, n, sgn), c in zip(cert["Q_plus"]["modes"], cQ):
        zn = z**n
        q[pos] += c * zn
        q[pos + 1] += c * mp.j * sgn * zn
    return q

# Check pointwise D_7 equivariance at generic point z0 under r1(z)=conj(z) and r2(z)=exp(2pi i/7)*conj(z)!
z0 = mp.mpc("0.21", "0.07")
w7 = mp.exp(2 * mp.pi * mp.j / 7)
for r_idx, (r_fn, d_rbar_dz) in enumerate([(lambda z: mp.conj(z), mp.mpc(1)),
                                           (lambda z: w7 * mp.conj(z), mp.conj(w7))]):
    zr = r_fn(z0)
    v8, _ = eval_eig_and_dz(z0, 8, cert["rep8p"]["modes"], c8, a8)
    v8r, _ = eval_eig_and_dz(zr, 8, cert["rep8p"]["modes"], c8, a8)
    v8_exp = R_8p[r_idx] * mp.matrix(v8)
    assert max(abs(v8r[k] - v8_exp[k]) for k in range(8)) < mp.mpf("1e-42")
    v7, _ = eval_eig_and_dz(z0, 7, cert["rep7p"]["modes"], c7, a7)
    v7r, _ = eval_eig_and_dz(zr, 7, cert["rep7p"]["modes"], c7, a7)
    v7_exp = R_7p[r_idx] * mp.matrix(v7)
    assert max(abs(v7r[k] - v7_exp[k]) for k in range(7)) < mp.mpf("1e-42")
    q0 = eval_Qp(z0)
    qr = [mp.conj(val) * (d_rbar_dz**2) for val in eval_Qp(zr)]
    q_exp = R_6p[r_idx] * mp.matrix(q0)
    assert max(abs(qr[k] - q_exp[k]) for k in range(6)) < mp.mpf("1e-42")
print("[2] Pointwise D_7 equivariance of rep8p, rep7p & Q_+ under r_1 and r_2 verified to <1e-42!")

# Check pointwise invariance of I_+ and I_- densities under r_1, r_2, r_3!
def densities_at(z):
    rho = 4 / (1 - abs(z)**2)**2
    _, dz8 = eval_eig_and_dz(z, 8, cert["rep8p"]["modes"], c8, a8)
    qp = eval_Qp(z)
    mup = [mp.conj(qp[a]) / rho for a in range(6)]
    mum = [mp.mpc(0)] * 6
    for k in range(3):
        mum[2*k] = mp.j * mup[2*k+1]
        mum[2*k+1] = -mp.j * mup[2*k]
    dp = sum(Wp[a][i, j] * mp.re(mup[a] * dz8[i] * dz8[j]) for a in range(6) for i in range(8) for j in range(8))
    dm = sum(Wm[a][i, j] * mp.re(mum[a] * dz8[i] * dz8[j]) for a in range(6) for i in range(8) for j in range(8))
    return -8 * dp, -8 * dm

dp0, dm0 = densities_at(z0)
# For r_k anti-holomorphic, density*dxdy transforms by |dr_k/dzbar|^2:
for name, z_img, jac in [
    ("r1", mp.conj(z0), mp.mpf(1)),
    ("r2", w7 * mp.conj(z0), mp.mpf(1)),
    ("r3", (rm - mp.conj(z0)) / (1 - rm * mp.conj(z0)), ((1 - rm**2) / abs(1 - rm * mp.conj(z0))**2)**2),
]:
    dpi, dmi = densities_at(z_img)
    tol = mp.mpf("1e-40") if name != "r3" else mp.mpf("1e-12")
    assert abs(dpi * jac - dp0) < tol and abs(dmi * jac - dm0) < tol, f"Invariance fail {name}: {dpi*jac-dp0}, {dmi*jac-dm0}"
print("    Pointwise r_1, r_2 (<1e-40) and r_3 (<1e-12) invariance of I_+ and I_- densities verified!")

# ---------------------------------------------------------------------------
# 3. Independent 20x20 Gauss-Legendre 45-Digit Quadrature vs C99 Intervals
# ---------------------------------------------------------------------------
print("\n[3] Running 20x20 Gauss-Legendre 45-digit quadrature on T_{2,3,7}...")
def gl_nodes_weights(n):
    # Compute n-point Gauss-Legendre on [0, 1] via Newton on P_n(x):
    xs, ws = [], []
    for k in range(1, n + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(15):
            p0, p1 = mp.mpf(1), x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / dp
        w = 2 / ((1 - x * x) * dp * dp)
        xs.append((x + 1) / 2)
        ws.append(w / 2)
    return xs, ws

xs, ws = gl_nodes_weights(20)
area_T = mp.mpf(0)
tots = [mp.mpf(0)] * 6
q2_rho2_max_gl = mp.mpf(0)

for s, ws_ in zip(xs, ws):
    m = s * t_pi7
    q2 = 1 + m * m
    xmax = (1 - mp.sqrt(1 - rm * rm * q2)) / (rm * q2)
    for v, wv_ in zip(xs, ws):
        w = ws_ * wv_
        x = v * xmax
        y = m * x
        z = mp.mpc(x, y)
        jac_dxdy_T = t_pi7 * v * xmax * xmax
        rho = 4 / (1 - x * x - y * y)**2
        area_T += w * jac_dxdy_T * rho
        jac_dxdy = 336 * jac_dxdy_T
        jac_dA = jac_dxdy * rho

        p8, dz8 = eval_eig_and_dz(z, 8, cert["rep8p"]["modes"], c8, a8)
        u7, _ = eval_eig_and_dz(z, 7, cert["rep7p"]["modes"], c7, a7)
        qp = eval_Qp(z)
        mup = [mp.conj(qp[a]) / rho for a in range(6)]
        mum = [mp.mpc(0)] * 6
        for k in range(3):
            mum[2*k] = mp.j * mup[2*k+1]
            mum[2*k+1] = -mp.j * mup[2*k]

        phi2 = sum(p8[k]**2 for k in range(8))
        dzp2 = sum(abs(dz8[k])**2 for k in range(8))
        u7_2 = sum(u7[k]**2 for k in range(7))
        q2_sum = sum(abs(qp[a])**2 for a in range(6))
        q2_r2 = q2_sum / (rho * rho)
        if q2_r2 > q2_rho2_max_gl: q2_rho2_max_gl = q2_r2
        dp = -8 * sum(Wp[a][i, j] * mp.re(mup[a] * dz8[i] * dz8[j]) for a in range(6) for i in range(8) for j in range(8))
        dm = -8 * sum(Wm[a][i, j] * mp.re(mum[a] * dz8[i] * dz8[j]) for a in range(6) for i in range(8) for j in range(8))

        tots[0] += w * phi2 * jac_dA
        tots[1] += w * 4 * dzp2 * jac_dxdy
        tots[2] += w * u7_2 * jac_dA
        tots[3] += w * (q2_sum / rho) * jac_dxdy
        tots[4] += w * dp * jac_dxdy
        tots[5] += w * dm * jac_dxdy

assert abs(area_T - mp.pi / 42) < mp.mpf("1e-22"), f"Area(T) mismatch: {area_T - mp.pi/42}"
rq_8p = tots[1] / tots[0]
norm_phi0 = mp.sqrt(tots[0] / 8)
norm_Q0 = mp.sqrt(tots[3] / 6)
cp_gl = abs(tots[4] / (norm_Q0 * norm_phi0**2)) / (mp.sqrt(6) * nwp)
cm_gl = abs(tots[5] / (norm_Q0 * norm_phi0**2)) / (mp.sqrt(6) * nwm)
print(f"  Area(T) = pi/42 verified to {mp.nstr(abs(area_T - mp.pi/42), 4)}")
print(f"  Rayleigh quotient 8+ = {mp.nstr(rq_8p, 14)} (cert lam1 = {mp.nstr(lam1, 14)})")
print(f"  GL |c_+^AB| = {mp.nstr(cp_gl, 12)}, |c_-^AB| = {mp.nstr(cm_gl, 12)}")
print(f"  GL Q2_rho2_max = {mp.nstr(q2_rho2_max_gl, 10)}, mu0_norm_inf = {mp.nstr(mp.sqrt(q2_rho2_max_gl)/norm_Q0, 10)}")

# Verify against author's reported bounds:
assert mp.mpf("0.860051488") < cp_gl < mp.mpf("0.87841348")
assert mp.mpf("1.9614069") < cm_gl < mp.mpf("1.97868622")
assert mp.mpf("2.67742388") < rq_8p < mp.mpf("2.67844194")

# ---------------------------------------------------------------------------
# 4. 108 Interior Overlap Spot-Checks on Half-Lens L_+ vs C99 Jet3 Bounds
# ---------------------------------------------------------------------------
print("\n[4] Spot-checking 108 interior points on half-lens L_+ vs C99 Jet3 bounds...")
tau_out = mp.mpf("0.14")
rt = mp.sqrt(tau_out)
xmin = (rm - rt) / (1 - rm * rt)
ymax = mp.sqrt(tau_out - xmin * xmin)
max_d8, max_g8, max_d7, max_g7, max_mu = 0, 0, 0, 0, 0
pts = 0
for ix in range(1, 18):
    x = xmin + (rt - xmin) * ix / 18
    for iy in range(1, 12):
        y = ymax * iy / 12
        z = mp.mpc(x, y)
        if abs(z)**2 > tau_out: continue
        if abs((z - rm) / (1 - rm * z))**2 > tau_out: continue
        pts += 1
        zr = (rm - mp.conj(z)) / (1 - rm * mp.conj(z))
        rho = 4 / (1 - abs(z)**2)**2
        # Chain rule for dz(phi(r3(z))): since r3 is antiholomorphic,
        # d/dz (phi(r3(z))) = conj((d_w phi)(r3(z))) * d/dz (conj(r3(z))),
        # where conj(r3(z)) = (rm - z)/(1 - rm*z), d/dz = -(1 - rm^2)/(1 - rm*z)^2!
        dr3bar_dz = -(1 - rm**2) / (1 - rm * z)**2
        v8, dz8 = eval_eig_and_dz(z, 8, cert["rep8p"]["modes"], c8, a8)
        v8r, dz8r = eval_eig_and_dz(zr, 8, cert["rep8p"]["modes"], c8, a8)
        D8 = R_8p[2] * mp.matrix(v8r) - mp.matrix(v8)
        dzD8 = R_8p[2] * mp.matrix([mp.conj(w) * dr3bar_dz for w in dz8r]) - mp.matrix(dz8)
        d8n = mp.sqrt(sum(abs(D8[k])**2 for k in range(8)))
        # |grad_0 D|_0 = (1-|z|^2) * |d_z D| (since |d_z f| = (1/2)*sqrt(rho)*|grad_0 f|_0 = |grad_0 f|_0/(1-|z|^2))
        g8n = (1 - abs(z)**2) * mp.sqrt(sum(abs(dzD8[k])**2 for k in range(8)))
        max_d8 = max(max_d8, d8n); max_g8 = max(max_g8, g8n)

        v7, dz7 = eval_eig_and_dz(z, 7, cert["rep7p"]["modes"], c7, a7)
        v7r, dz7r = eval_eig_and_dz(zr, 7, cert["rep7p"]["modes"], c7, a7)
        D7 = R_7p[2] * mp.matrix(v7r) - mp.matrix(v7)
        dzD7 = R_7p[2] * mp.matrix([mp.conj(w) * dr3bar_dz for w in dz7r]) - mp.matrix(dz7)
        max_d7 = max(max_d7, mp.sqrt(sum(abs(D7[k])**2 for k in range(7))))
        max_g7 = max(max_g7, (1 - abs(z)**2) * mp.sqrt(sum(abs(dzD7[k])**2 for k in range(7))))

        qp = eval_Qp(z); qpr = eval_Qp(zr)
        pull = [mp.conj(qpr[a]) * (dr3bar_dz**2) for a in range(6)]
        dQ = mp.matrix(pull) - R_6p[2] * mp.matrix(qp)
        mu_ov = mp.sqrt(sum(abs(dQ[a])**2 for a in range(6))) / rho
        max_mu = max(max_mu, mu_ov)

assert pts >= 80
assert max_d8 < mp.mpf("1.0537e-8") and max_g8 < mp.mpf("9.2259e-7")
assert max_d7 < mp.mpf("9.8562e-9") and max_g7 < mp.mpf("9.2182e-7")
assert max_mu < mp.mpf("3.7253e-9")
print(f"  Checked {pts} interior L_+ points: ALL strictly below C99 Jet3 bounds!")
print(f"    rep8p: ||D||={mp.nstr(max_d8,4)} <= 1.05e-8, ||grad D||={mp.nstr(max_g8,4)} <= 9.23e-7")
print(f"    rep7p: ||D||={mp.nstr(max_d7,4)} <= 9.86e-9, ||grad D||={mp.nstr(max_g7,4)} <= 9.22e-7")
print(f"    Q_+:   ||mu_ov||={mp.nstr(max_mu,4)} <= 3.73e-9")

# ---------------------------------------------------------------------------
# 5. Check Impact of Fixing Missing sqrt(6) Factor in Theorem 3 (6-Vector L^infty)
# ---------------------------------------------------------------------------
print("\n[5] Computing exact corrected 6-vector L^infty bound (independent 6-vector computation)...")
grad_chi_sum = mp.mpf("22.497")
dmu_ov_c99 = mp.mpf("3.7253e-9")
eps_dbar_vec = mp.sqrt(8 * mp.pi) / 2 * grad_chi_sum * dmu_ov_c99   # FULL 6-vector L^2 norm (no /6!)
err_q_vec = mp.sqrt(2) * eps_dbar_vec
r0 = mp.mpf(3) / 20
R0 = mp.tanh(r0 / 2)
area_r0 = 2 * mp.pi * (mp.cosh(r0) - 1)
C_cmv = 1 / (2 * mp.sqrt(mp.pi) * R0 * (1 - R0**2))
err_mu_vec_unnorm = C_cmv * (mp.sqrt(area_r0) * dmu_ov_c99 + err_q_vec)
dnorm_Q_comp = (err_q_vec / mp.sqrt(6)) + mp.sqrt(8 * mp.pi / 6) * dmu_ov_c99
norm_Q_lo = norm_Q0 - dnorm_Q_comp
mu0_max_unnorm = mp.sqrt(q2_rho2_max_gl)
Delta_mu_6D = (err_mu_vec_unnorm + mu0_max_unnorm * dnorm_Q_comp / norm_Q0) / norm_Q_lo
mu_exact_max_X3 = mu0_max_unnorm / norm_Q0 + Delta_mu_6D
print(f"  Corrected 6-vector ||mu - mu_poly||_{{L^inf(X_3\\partial; C^6)}} <= {mp.nstr(Delta_mu_6D, 7)} (vs single-component 0.00016387)")
print(f"  Corrected ||mu_a||_{{L^inf(X_3)}} <= {mp.nstr(mu_exact_max_X3, 7)} (vs single-component 0.490541)")

# Re-evaluate Theorem 4 with corrected Delta_mu_6D:
Delta1_phi = mp.mpf("0.00056066")
lam1_hi = mp.mpf("2.67844194")
E_entry_corr = 2 * Delta_mu_6D * lam1_hi + 2 * (mu0_max_unnorm / norm_Q0) * Delta1_phi * (mp.sqrt(lam1_hi) + mp.sqrt(rq_8p))
l1_wp = sum(abs(Wp[a][i, j]) for a in range(6) for i in range(8) for j in range(8))
l1_wm = sum(abs(Wm[a][i, j]) for a in range(6) for i in range(8) for j in range(8))
cp_lo_corr = cp_gl - (l1_wp * E_entry_corr) / (mp.sqrt(6) * nwp)
cm_lo_corr = cm_gl - (l1_wm * E_entry_corr) / (mp.sqrt(6) * nwm)
slope_corr = min(cp_lo_corr, cm_lo_corr) / mp.sqrt(56)
print(f"  With corrected Delta_mu_6D: E_entry <= {mp.nstr(E_entry_corr, 6)}, |c_+^AB| >= {mp.nstr(cp_lo_corr, 8)}, |c_-^AB| >= {mp.nstr(cm_lo_corr, 8)}, slope <= -{mp.nstr(slope_corr, 8)}")
assert cp_lo_corr > mp.mpf("0.84") and cm_lo_corr > mp.mpf("1.94") and slope_corr > mp.mpf("0.11")

# ---------------------------------------------------------------------------
# 6. Direct C99 Binary Tamper Test: Confirm certify_klein_core Rejects Bad D_7 Mode!
# ---------------------------------------------------------------------------
print("\n[6] Direct C99 binary tamper check (bad D_7 mode -> exit 99)...")
c99_bin = os.path.join(KLEIN_DIR, "certify_klein_core")
assert os.path.exists(c99_bin), "certify_klein_core not built: run verify/run_klein.sh (main verifier first)"
if os.path.exists(c99_bin):
    bad_txt = "28 20 30 10/100 14/100\n2.6779 1\n0 0 1 1 1.0\n"
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write(bad_txt)
        tpath = tf.name
    try:
        p = subprocess.run([c99_bin, tpath, "4", "4", "4", "2"], capture_output=True, text=True)
        assert p.returncode == 99 and "D7 congruence failed" in p.stderr, f"C99 failed to reject bad D7 mode: rc={p.returncode}, err={p.stderr}"
        print(f"  C99 binary directly rejected bad D_7 mode (exit {p.returncode}): {p.stderr.strip()}")
    finally:
        os.remove(tpath)

print("\nALL CLEAN-ROOM 45-DIGIT QUADRATURE, EQUIVARIANCE & OVERLAP CHECKS PASSED!")
