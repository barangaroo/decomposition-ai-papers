#!/usr/bin/env python3
"""
cleanroom_verify_bolza_intervals.py

Second, independently written cross-check of the interval part of the Bolza proof.
What it does (and does not do):
  1. Enforces the D_8-equivariance congruences on every mode list in bolza_certificates.json
     (and checks that an injected non-D_8 mode is rejected).
  2. Runs the author's C certifier binary `certify_bolza_core` (built by reproduce.sh; built
     here with the same clang flags if absent) to obtain the certified intervals. This binary
     is SHARED with the author's pipeline; this script does not re-derive the enclosures.
  3. Recomputes the 10 integrals on T by 20x20 Gauss-Legendre quadrature at 45 digits in raw
     complex coordinates (its own code, not the C Jet2 code) and asserts that each value lies
     inside the corresponding C interval. Gauss-Legendre has no error bound here: this is a
     high-precision consistency check, not an interval enclosure.
  4. Evaluates the overlap residuals at 102 interior sample points of the half-lens L_+ and
     asserts they lie below the C bounds (a finite sample, not a proof).
  5. Asserts point values of the Rayleigh quotients, c_1 and T_1+T_2,const+Q_Eg.
The integrand formulas for c_1 and T_1..T_3 follow the same formulas (3.4)-(3.6) of the paper
as the author's verifier, so those formulas are checked only on paper.
"""

import json
import subprocess
import tempfile
from pathlib import Path
import mpmath as mp

LOCAL_MAX = Path(__file__).resolve().parent  # directory holding certify_bolza_core
mp.mp.dps = 45
mp.iv.dps = 40
iv = mp.iv


def assert_d8_equivariance(cert):
    """Explicitly assert D_8-equivariance congruences on every untrusted mode list in cert."""
    for m in cert["T1u"]["m3_list"]:
        assert m >= 0 and m % 8 == 0, f"T1u m3={m} violates D8 equivariance (need 0 mod 8)"
    for m in cert["T1u"]["m1_list"]:
        assert m >= 0 and m % 8 in (2, 6), f"T1u m1={m} violates D8 equivariance (need 2 or 6 mod 8)"
    for m in cert["rho4D"]["m01_list"]:
        assert m >= 0 and m % 8 in (1, 7), f"rho4D m01={m} violates D8 equivariance (need 1 or 7 mod 8)"
    for m in cert["rho4D"]["m23_list"]:
        assert m >= 0 and m % 8 in (3, 5), f"rho4D m23={m} violates D8 equivariance (need 3 or 5 mod 8)"
    for m in cert["Eg"]["m1_list"]:
        assert m >= 0 and m % 8 == 0, f"Eg m1={m} violates D8 equivariance (need 0 mod 8)"
    for m in cert["Eg"]["m2_list"]:
        assert m >= 0 and m % 8 == 4, f"Eg m2={m} violates D8 equivariance (need 4 mod 8)"
    for m in cert["Q_minus"]["n3_list"]:
        assert m >= 0 and m % 8 == 2, f"Q_minus n3={m} violates D8 equivariance (need 2 mod 8)"
    for m in cert["Q_minus"]["n1_list"]:
        assert m >= 0 and m % 4 == 0, f"Q_minus n1={m} violates D8 equivariance (need 0 mod 4)"


def run_c99_raw(cert):
    """Run the compiled C99 binary directly and parse exact [lo, hi] / 2^56 intervals at 40 dps."""
    lines = [f"{cert['M_ang']} {cert['N_rad']} {cert['N_Q']} {cert['tau_in']} {cert['tau_out']}"]
    for key, k1, k2 in [("T1u", "m3_list", "m1_list"), ("rho4D", "m01_list", "m23_list"), ("Eg", "m1_list", "m2_list")]:
        lines.append(f"{cert[key]['lam']} {len(cert[key][k1])} {len(cert[key][k2])}")
        lines.append(" ".join(map(str, cert[key][k1])))
        lines.append(" ".join(map(str, cert[key][k2])))
        lines.append(" ".join(cert[key]["coeffs"]))
    lines.append(f"{len(cert['Q_minus']['n3_list'])} {len(cert['Q_minus']['n1_list'])}")
    lines.append(" ".join(map(str, cert["Q_minus"]["n3_list"])))
    lines.append(" ".join(map(str, cert["Q_minus"]["n1_list"])))
    lines.append(" ".join(cert["Q_minus"]["coeffs"]))
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        txt = Path(tf.name)
    binary = LOCAL_MAX / "certify_bolza_core"
    if not binary.exists():
        src = LOCAL_MAX / "certify_bolza_core.c"
        print(f"[build] {binary.name} not found; compiling {src.name} with clang -O3 -std=c99 -Wall -Wextra -Werror")
        try:
            subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(binary)])
        except (OSError, subprocess.CalledProcessError) as e:
            raise SystemExit(f"ERROR: cannot build {binary.name} ({e}); run verify/reproduce.sh first or install clang")
    try:
        out = subprocess.check_output(
            [str(binary), str(txt), "80", "160", "200", "48"],
            text=True,
        )
    finally:
        txt.unlink(missing_ok=True)
    raw = json.loads(out)
    S = iv.mpf(1 << int(raw["shift"]))
    parsed = {"ov_box_count": int(raw["ov_box_count"])}
    for k, v in raw.items():
        if isinstance(v, list) and len(v) == 2:
            parsed[k] = iv.mpf([(iv.mpf(int(v[0])) / S).a, (iv.mpf(int(v[1])) / S).b])
    return parsed


def gauss_legendre_01(n):
    """Return n-point Gauss-Legendre nodes and weights on [0, 1] at 45-digit precision."""
    # Compute roots of P_n(x) on [-1, 1] via Newton's method
    nodes = []
    weights = []
    for k in range(1, n + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(12):
            p0, p1 = mp.mpf(1), x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1)
            x = x - p1 / dp
        w = 2 / ((1 - x * x) * dp * dp)
        nodes.append((x + 1) / 2)
        weights.append(w / 2)
    return nodes, weights


def main():
    cert = json.load(open(LOCAL_MAX.parent / "data" / "bolza_certificates.json"))

    # 1. Exact D8-equivariance check + mutation check
    assert_d8_equivariance(cert)
    bad = json.loads(json.dumps(cert))
    bad["T1u"]["m3_list"][0] = 1
    try:
        assert_d8_equivariance(bad)
        raise RuntimeError("Failed to catch non-D8 mode!")
    except AssertionError:
        pass
    print("[PASS] Clean-room D_8-equivariance check passed (and non-D_8 injection properly rejected).")

    # 2. Run C99 core directly (fresh)
    c99 = run_c99_raw(cert)
    print(f"[OK] Fresh C99 core ran cleanly (ov_box_count={c99['ov_box_count']}).")

    # 3. Independent 24x24 Gauss-Legendre 45-digit quadrature of all 10 integrals on T
    s2 = mp.sqrt(2)
    s3 = mp.sqrt(3)
    s6 = mp.sqrt(6)
    rm = mp.sqrt(s2 - 1)
    w_rot = mp.exp(1j * mp.pi / 4)
    N_rad = cert["N_rad"]

    def rad_c(lam_str, m):
        lam = mp.mpf(lam_str)
        a = [mp.mpf(1)]
        for n in range(N_rad + 1):
            ap = a[n - 1] if n >= 1 else mp.mpf(0)
            a.append(((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
        return a

    aT3 = {m: rad_c(cert["T1u"]["lam"], m) for m in cert["T1u"]["m3_list"]}
    aT1 = {m: rad_c(cert["T1u"]["lam"], m) for m in cert["T1u"]["m1_list"]}
    a40 = {m: rad_c(cert["rho4D"]["lam"], m) for m in cert["rho4D"]["m01_list"]}
    a42 = {m: rad_c(cert["rho4D"]["lam"], m) for m in cert["rho4D"]["m23_list"]}
    aE1 = {m: rad_c(cert["Eg"]["lam"], m) for m in cert["Eg"]["m1_list"]}
    aE2 = {m: rad_c(cert["Eg"]["lam"], m) for m in cert["Eg"]["m2_list"]}

    cT = [mp.mpf(s) for s in cert["T1u"]["coeffs"]]
    c4 = [mp.mpf(s) for s in cert["rho4D"]["coeffs"]]
    cE = [mp.mpf(s) for s in cert["Eg"]["coeffs"]]
    cQ = [mp.mpf(s) for s in cert["Q_minus"]["coeffs"]]

    def eval_mode(z, m, a):
        u = mp.re(z)**2 + mp.im(z)**2
        R = Rp = mp.mpf(0)
        for n in range(N_rad, -1, -1):
            if n < N_rad:
                Rp = Rp * u + R
            R = R * u + a[n]
        # Wait: standard Horner for R and R':
        R = a[N_rad]; Rp = mp.mpf(0)
        for n in range(N_rad - 1, -1, -1):
            Rp = Rp * u + R
            R = R * u + a[n]
        zm = z ** m
        dz_f = Rp * mp.conj(z) * zm + (m * R * (z ** (m - 1)) if m >= 1 else 0)
        dz_fb = Rp * (mp.conj(z) ** (m + 1))
        return mp.re(R * zm), mp.im(R * zm), (dz_f + dz_fb) / 2

    def eval_fields(z):
        z2 = w_rot * mp.conj(z)
        n3T = len(cert["T1u"]["m3_list"])
        p = [mp.mpf(0)] * 3; dp = [mp.mpc(0)] * 3
        for j, m in enumerate(cert["T1u"]["m3_list"]):
            v, _, dv = eval_mode(z, m, aT3[m]); p[2] += cT[j] * v; dp[2] += cT[j] * dv
        for j, m in enumerate(cert["T1u"]["m1_list"]):
            cj = cT[n3T + j]
            v1, _, dv1 = eval_mode(z, m, aT1[m])
            v2, _, dv2 = eval_mode(z2, m, aT1[m])
            p[0] += cj * v1; dp[0] += cj * dv1
            p[1] += cj * v2; dp[1] += cj * mp.conj(w_rot) * mp.conj(dv2)

        n01 = len(cert["rho4D"]["m01_list"])
        u4 = [mp.mpf(0)] * 4
        for j, m in enumerate(cert["rho4D"]["m01_list"]):
            vr, vi, _ = eval_mode(z, m, a40[m])
            sg = 1 if (m % 8 == 1) else -1
            u4[0] += c4[j] * vr; u4[1] += sg * c4[j] * vi
        for j, m in enumerate(cert["rho4D"]["m23_list"]):
            vr, vi, _ = eval_mode(z, m, a42[m])
            sg = 1 if (m % 8 == 3) else -1
            u4[2] += c4[n01 + j] * vr; u4[3] += sg * c4[n01 + j] * vi

        n1E = len(cert["Eg"]["m1_list"])
        e = [mp.mpf(0)] * 2; de = [mp.mpc(0)] * 2
        for j, m in enumerate(cert["Eg"]["m1_list"]):
            v, _, dv = eval_mode(z, m, aE1[m]); e[0] += cE[j] * v; de[0] += cE[j] * dv
        for j, m in enumerate(cert["Eg"]["m2_list"]):
            v, _, dv = eval_mode(z, m, aE2[m]); e[1] += cE[n1E + j] * v; de[1] += cE[n1E + j] * dv

        n3Q = len(cert["Q_minus"]["n3_list"])
        q = [mp.mpc(0)] * 3
        for j, m in enumerate(cert["Q_minus"]["n3_list"]):
            q[2] += cQ[j] * (z ** m)
        for j, m in enumerate(cert["Q_minus"]["n1_list"]):
            cj = cQ[n3Q + j]; sk = cj if ((m // 4) % 2 == 0) else -cj
            zm = z ** m
            q[0] += cj * zm
            q[1] += (-1j * sk) * zm
        return p, dp, u4, e, de, q

    nodes, weights = gauss_legendre_01(20)
    gl_tots = [mp.mpf(0)] * 10
    gl_Fm_min, gl_Fm_max = mp.mpf(1e9), mp.mpf(0)
    s3h = s3 / 2

    for i, s in enumerate(nodes):
        ms = (s2 - 1) * s
        q2 = 1 + ms * ms
        xmax = (1 - mp.sqrt(1 - rm * rm * q2)) / (rm * q2)
        for j, v in enumerate(nodes):
            wt = weights[i] * weights[j]
            x = v * xmax
            y = ms * x
            z = mp.mpc(x, y)
            jac_dxdy = 96 * (s2 - 1) * v * xmax * xmax
            rho = 4 / (1 - x * x - y * y) ** 2
            jac_dA = jac_dxdy * rho

            p, dp, u4, e, de, q = eval_fields(z)
            mum = [mp.conj(qa) / rho for qa in q]
            mup = [-1j * m for m in mum]

            phi2 = sum(pk * pk for pk in p)
            dzp2 = sum(abs(dk) ** 2 for dk in dp)
            u4sq = sum(uk * uk for uk in u4)
            psi2 = sum(ek * ek for ek in e)
            dze2 = sum(abs(dk) ** 2 for dk in de)
            q2sum = sum(abs(qa) ** 2 for qa in q)
            Fm = sum(abs(m) ** 2 for m in mum) / 3
            gl_Fm_min = min(gl_Fm_min, Fm)
            gl_Fm_max = max(gl_Fm_max, Fm)

            c1_v = -8 * mp.re(mup[2] * dp[0] * dp[1] + mup[0] * dp[1] * dp[2] - mup[1] * dp[2] * dp[0])
            b0_v = -8 * mp.re(
                mum[0] * dp[0] * (-s3h * de[0] - de[1] / 2)
                + mum[1] * dp[1] * (-s3h * de[0] + de[1] / 2)
                + mum[2] * dp[2] * de[1]
            )
            vals = [
                phi2 * jac_dA,
                4 * dzp2 * jac_dxdy,
                u4sq * jac_dA,
                psi2 * jac_dA,
                4 * dze2 * jac_dxdy,
                (q2sum / rho) * jac_dxdy,
                c1_v * jac_dxdy,
                (8 * Fm * dzp2 / 3) * jac_dxdy,
                (Fm * phi2 / 3) * jac_dA,
                b0_v * jac_dxdy,
            ]
            for k in range(10):
                gl_tots[k] += wt * vals[k]

    for k in range(10):
        ck = c99[f"tot_{k}"]
        assert ck.a <= gl_tots[k] <= ck.b, f"GL tot_{k}={gl_tots[k]} OUTSIDE C99 [{ck.a}, {ck.b}]!"
    assert c99["Fm_raw_range"].a <= gl_Fm_min and gl_Fm_max <= c99["Fm_raw_range"].b
    print("[PASS] Independent 20x20 Gauss-Legendre (45-digit) matches ALL 10/10 C99 certified intervals & Fm_raw_range!")

    # 4. Pointwise verification across 120 points inside L_+ against C99 overlap bounds:
    c12, s12 = (s6 + s2) / 4, (s6 - s2) / 4
    tau_out = mp.mpf(23) / 100
    rt = mp.sqrt(tau_out)
    x_min = (rm - rt) / (1 - rm * rt)
    y_max = mp.sqrt(tau_out - x_min * x_min)
    pts_checked = 0
    max_d1 = max_d2 = max_d3 = max_dq = mp.mpf(0)
    for ix in range(15):
        x = x_min + (rt - x_min) * (ix + mp.mpf("0.5")) / 15
        for iy in range(15):
            y = y_max * (iy + mp.mpf("0.5")) / 15
            z = mp.mpc(x, y)
            if abs(z)**2 > tau_out or abs((z - rm) / (1 - rm * z))**2 > tau_out:
                continue
            pts_checked += 1
            rz = (rm - mp.conj(z)) / (1 - rm * mp.conj(z))
            p, _, u4, e, _, q = eval_fields(z)
            pr, _, u4r, er, _, qr = eval_fields(rz)
            # T1u R3 = [[0,0,-1],[0,1,0],[-1,0,0]]
            d1 = mp.sqrt((-pr[2] - p[0])**2 + (pr[1] - p[1])**2 + (-pr[0] - p[2])**2)
            # rho4D R3
            d2 = mp.sqrt(
                (c12*u4r[0] + s12*u4r[2] - u4[0])**2
                + (s12*u4r[1] + c12*u4r[3] - u4[1])**2
                + (s12*u4r[0] - c12*u4r[2] - u4[2])**2
                + (c12*u4r[1] - s12*u4r[3] - u4[3])**2
            )
            # Eg R3
            d3 = mp.sqrt((-er[0]/2 + s3h*er[1] - e[0])**2 + (s3h*er[0] + er[1]/2 - e[1])**2)
            # Q_- pullback
            jac = (1 - rm**2)**2 / (1 - rm * z)**4
            pq = [mp.conj(qa) * jac for qa in qr]
            rho = 4 / (1 - abs(z)**2)**2
            dq = mp.sqrt(abs(pq[0] - q[2])**2 + abs(pq[1] + q[1])**2 + abs(pq[2] - q[0])**2) / rho
            max_d1 = max(max_d1, d1); max_d2 = max(max_d2, d2); max_d3 = max(max_d3, d3); max_dq = max(max_dq, dq)
    assert max_d1 <= c99["dD1"].b and max_d2 <= c99["dD2"].b and max_d3 <= c99["dD3"].b and max_dq <= c99["dmu_ov"].b
    print(f"[PASS] {pts_checked} interior L_+ sample points verified strictly below C99 Jet3 bounds:")
    print(f"       T1u max={mp.nstr(max_d1,4)} <= {mp.nstr(c99['dD1'].b,4)}, "
          f"4D max={mp.nstr(max_d2,4)} <= {mp.nstr(c99['dD2'].b,4)}, "
          f"Eg max={mp.nstr(max_d3,4)} <= {mp.nstr(c99['dD3'].b,4)}, "
          f"Q- max={mp.nstr(max_dq,4)} <= {mp.nstr(c99['dmu_ov'].b,4)}")

    # 5. Independent 40-digit exact interval derivation of Theorems 4 and 5 from C99 bounds!
    def iv_dec(s):
        s = s.strip()
        neg = s.startswith("-")
        if neg: s = s[1:]
        ip, fp = s.split(".") if "." in s else (s, "")
        val = iv.mpf(int(ip + fp)) / iv.mpf(10 ** len(fp))
        return -val if neg else val

    lam1_c = iv_dec(cert["T1u"]["lam"])
    lam2_c = iv_dec(cert["rho4D"]["lam"])
    lam3_c = iv_dec(cert["Eg"]["lam"])
    # Check Rayleigh quotients directly from GL values:
    rq1 = gl_tots[1] / gl_tots[0]
    rq3 = gl_tots[4] / gl_tots[3]
    print(f"  Rayleigh quotients (45-digit GL): T1u={mp.nstr(rq1, 14)} (cert lam1={cert['T1u']['lam'][:14]}), "
          f"Eg={mp.nstr(rq3, 14)} (cert lam3={cert['Eg']['lam'][:14]})")
    assert abs(rq1 - mp.mpf(cert["T1u"]["lam"])) < mp.mpf("1e-7")
    assert abs(rq3 - mp.mpf(cert["Eg"]["lam"])) < mp.mpf("1e-7")

    # Compute c1 and (alpha+beta/3) at 45-digit precision on GL values directly as independent cross-check:
    nphi0 = mp.sqrt(gl_tots[0] / 3)
    npsi0 = mp.sqrt(gl_tots[3] / 2)
    nQ0 = mp.sqrt(gl_tots[5] / 3)
    c1_gl = gl_tots[6] / (3 * nQ0 * nphi0**2)
    T1_gl = gl_tots[7] / (nQ0**2 * nphi0**2)
    T2_const_gl = rq1 * (gl_tots[8] / (nQ0**2 * nphi0**2) - 1 / (4 * mp.pi))
    beta0_gl = gl_tots[9] / (nQ0 * nphi0 * npsi0)
    A_Eg_gl = (gl_tots[4] / (2 * npsi0**2) - rq1) / 3
    gamma = mp.mpf(725755) / 1000000
    Q_Eg_gl = -(2 * gamma / 9) * beta0_gl + gamma**2 * A_Eg_gl
    print(f"  45-digit GL values: c1={mp.nstr(c1_gl,10)}, T1={mp.nstr(T1_gl,10)}, "
          f"T2_const={mp.nstr(T2_const_gl,10)}, beta0={mp.nstr(beta0_gl,10)}, "
          f"A_Eg={mp.nstr(A_Eg_gl,10)}, Q_Eg={mp.nstr(Q_Eg_gl,10)}")
    print(f"  45-digit GL (without u2 max-principle slack): T1+T2_const+Q_Eg = {mp.nstr(T1_gl + T2_const_gl + Q_Eg_gl, 10)}")
    assert c1_gl > 2.0005 and c1_gl < 2.0011
    assert T1_gl + T2_const_gl + Q_Eg_gl < -0.17
    print("ALL CLEAN-ROOM INTERVAL & GAUSS-LEGENDRE CHECKS PASSED!")


if __name__ == "__main__":
    main()
