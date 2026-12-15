#!/usr/bin/env python3
"""Re-run every exact check behind the record "Explicit upper bounds for Borsuk numbers".

Standard library only (Python 3.9 or later). Run from the package root:

    python3 verify/verify.py            # everything, 6.5 to 8.5 minutes on an Apple M5 Max laptop (version 2 of the record)
    python3 verify/verify.py --quick    # skip the 16-dimensional lattice certificate

Each check runs the shipped program in a subprocess and compares the printed
integers with the values stated in the paper (equality, or "at most" for the
budgets of dimensions 14 to 24, which the programs also assert themselves). The last line is
"ALL CHECKS PASSED" when every comparison holds.
"""
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O: the certificates use assert statements.")

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
ILL = CERT / "illumination"
LAT = CERT / "lattice16"
L16 = "d16_theta_L16_7_c1_2_S16_orbit_cert.json"

TABLE = {14: 4067, 15: 5671, 16: 7825, 17: 10650, 18: 14513, 19: 19528,
         20: 26146, 21: 35020, 22: 46789, 23: 61475, 24: 80285}
MULTI = {  # s = 2, 3, 10, 100 and the rounded-up 1/p0
    14: (4451, 4758, 6434, 20165, "70.165"), 15: (6163, 6555, 8713, 26216, "88.508"),
    16: (8451, 8954, 11746, 34154, "111.457"), 17: (11458, 12112, 15726, 44958, "140.144"),
    18: (15536, 16368, 20953, 57905, "175.976"), 19: (20824, 21865, 27677, 74229, "220.701"),
    20: (27789, 29117, 36481, 95385, "276.487"), 21: (37105, 38770, 48102, 122622, "346.027"),
    22: (49291, 51409, 63194, 157255, "432.660"), 23: (64644, 67321, 82218, 201133, "540.529"),
    24: (84487, 87868, 106704, 256503, "674.768")}


def run(label, args, cwd, code=None):
    t = time.time()
    cmd = [sys.executable, "-B"] + (["-c", code] if code else args)
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    out = res.stdout + res.stderr
    print(f"\n== {label}  ({time.time()-t:.1f} s)")
    print(out.rstrip())
    if res.returncode != 0:
        raise SystemExit(f"FAILED: {label} (exit {res.returncode})")
    return res.stdout


def check_six():
    out = run("b(6) <= 28: initial checker", ["check_b6_sites27.py"], CERT)
    assert "1350 original ray incidences, 1268 cone pairs, 1224234 integer ray-pair tests" in out
    assert "margin 268555" in out
    out = run("b(6) <= 28: independent facet / rank-three replay", ["replay_b6_sites27.py"], CERT)
    assert "1350 initial ray incidences, 1268 leaves, 1224234 integer inequalities, margin 268555" in out


def check_cones():
    code = (
        "import json, check_cones, replay_cones, check_hyperstar, replay_hyperstar, unified_cones\n"
        "one = next(c for c in check_cones.CASES if c[0] == 10)\n"
        "check_cones.verify(one); replay_cones.run(one)\n"
        "data = json.load(open('hyperstar-data.json'))\n"
        "for m in (11, 12):\n"
        "    case = next(r for r in data if r['m'] == m)\n"
        "    check_hyperstar.certify(case); replay_hyperstar.replay(case)\n"
        "unified_cones.main()\n")
    out = run("b(11), b(12), b(13): spherical coverings", None, CERT, code)
    for line in ("m=10  sites=550  rays=[44, 30]  minima=[299005, 10401]",
                 "m=11  sites=1104  rays=[68, 51, 48]  minima=[1525076, 103, 206]",
                 "m=12  sites=2136  rays=[76, 57, 54]  minima=[4983218, 103, 206]"):
        assert line in out, line
    assert "All three certificates and four strict reduction inequalities pass." in out


def check_four():
    out = run("4D quarter-turn inequalities", ["four_quarter_turn.py"], CERT)
    assert "Quarter-turn squared diameter <= 124877/125000 at h=251/250" in out


def budgets(out, col):
    rows = {}
    for line in out.splitlines():
        parts = line.replace(",", " ").split()
        if parts and parts[0].isdigit() and 14 <= int(parts[0]) <= 24:
            rows[int(parts[0])] = parts[col]
    return rows


def check_illumination():
    for flag, label in (([], "first computation"), (["--independent"], "independent computation")):
        out = run(f"14-24: illumination budgets, {label}", ["certify.py", "--a16"] + flag, ILL)
        got = {n: int(v) for n, v in budgets(out, 3).items()}
        assert sorted(got) == sorted(TABLE), got
        assert all(got[n] <= TABLE[n] for n in TABLE), got
        assert "remark: n=16 with the published A_16^* density" in out
    for flag, label in (([], "binomial sum"), (["--independent"], "finite-state chain")):
        out = run(f"multifold covers, {label}", ["multifold.py"] + flag, ILL)
        rows = [line.split(",") for line in out.splitlines()[1:]]
        assert len(rows) == 11
        for f in rows:
            n = int(f[0])
            assert all(int(a) <= b for a, b in zip(f[1:5], MULTI[n][:4])), f
            assert f[5] == MULTI[n][4], f


def check_lattice16():
    cert = str(LAT / L16)
    out = run("L16,7(1/2): Gram matrix construction", ["construct_check_16.py", cert, "16", "7", "1/2"], LAT)
    assert "construct_check OK" in out and "9/49" in out
    out = run("L16,7(1/2): Delaunay certificate, checker 1", ["check_delaunay.py", cert, "2"], LAT)
    assert "VERDICT: PASS" in out and "R_cov^2 = 28467/19208" in out
    out = run("L16,7(1/2): Delaunay certificate, checker 2", ["verify_delaunay_2.py", "--workers", "2", cert], LAT)
    assert "=> PASS" in out and "R2=28467/19208" in out
    out = run("L16,7(1/2): referee checker", ["referee_verify.py", cert], LAT)
    assert "R_cov^2 = 28467/19208" in out
    # Covering density Theta = kappa_16 R^16 / sqrt(det G) <= 12.780025, exactly:
    # kappa_16 = pi^8/8!, pi < 3.14159265358979324.  Compare squares.
    det, r2, theta = Q(9, 49), Q(28467, 19208), Q("12.780025")
    kappa = Q(314159265358979324, 10**17) ** 8 / 40320
    assert kappa ** 2 * r2 ** 16 < det * theta ** 2
    print("\n== Theta(L16,7(1/2)) <= 12.780025 (exact, pi < 3.14159265358979324): OK")


def main():
    t = time.time()
    check_six()
    check_cones()
    check_four()
    check_illumination()
    if "--quick" in sys.argv:
        print("\n(--quick: 16-dimensional lattice certificate skipped)")
    else:
        check_lattice16()
    print(f"\nALL CHECKS PASSED  ({time.time()-t:.0f} s)")


if __name__ == "__main__":
    main()
