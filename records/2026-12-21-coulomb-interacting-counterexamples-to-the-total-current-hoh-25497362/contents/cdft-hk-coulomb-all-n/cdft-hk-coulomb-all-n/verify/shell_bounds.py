#!/usr/bin/env python3
"""Exact rational checks of the elementary inequalities of Sections 4 and 5 that involve only the
constants of the reference pair (plateau V_inf in [9/20, 11/20], e_g in [-3/5, -2/5], e_f = 0,
Sigma_* = 1/5). Every verdict comes from an assert; the script refuses to run under python -O.

  S1  epsilon_0 = min(V_inf, Sigma_*)/8 = 1/40 and min(epsilon_0, |e_g|)/8 = 1/320 for all admissible V_inf, e_g
  S2  ball spectrum: (7/8) e_g <= -0.35; gap (1/10) - (1/320) = 31/320
  S3  thin well (Lemma bump): rho = 1/20, gamma_max = 1/(8 rho^2) = 50, 4 gamma_max rho^2 = 1/2,
      upper bound for the lowest energy from a trial function: V_inf + (1/16 - 15/128)/(16 rho^2) = V_inf - 2800/2048 < 0, since 2800/2048 > 11/20
  S4  shell spacing (eq. spacing): with tau_k = eps0 + k/(K^3 L^2), Lambda_L = tau_K + 1/(2K^2L^2):
      tau_K - tau_1 < 1/(K^2 L^2) and tau_j + 2/(j^2 L^2) >= tau_1 + 2/(K^2 L^2) >= Lambda_L + 1/(2 K^2 L^2)
      for 1 <= j <= K <= 300 (scaled by L^2, so the statement is independent of L);
      all gaps between consecutive numbers among tau_1 < ... < tau_K < Lambda_L are >= gamma_L = 1/(4 K^3 L^2)
  S5  tau_k <= 3/80 when L^2 >= 80; kappa_-^2 = 9/20 - 3/80 >= 0.64^2
  S6  escape threshold: V_inf - e_out - 1/80 >= 9/20 - 1/25 - 1/80 = 0.3975 > 3/8
Usage: python3 shell_bounds.py [--mutate]
"""
import sys
from fractions import Fraction as F

if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O")


def run(p):
    out = []
    vlo, vhi, eglo, eghi, sig = p["vlo"], p["vhi"], p["eglo"], p["eghi"], p["sigma"]
    # S1
    for V in (vlo, vhi):
        eps0 = min(V, sig) / 8
        assert eps0 == F(1, 40), "S1: eps0 = %s" % eps0
        for eg in (eglo, eghi):
            assert min(eps0, -eg) / 8 == F(1, 320), "S1: 1/320"
    out.append("S1 eps0 = 1/40, min(eps0,|e_g|)/8 = 1/320")
    # S2
    assert F(7, 8) * eghi <= F(-35, 100), "S2: (7/8) e_g"
    assert sig / 2 - F(1, 320) == F(31, 320), "S2: gap"
    out.append("S2 (7/8)e_g <= -0.35, gap 31/320")
    # S3
    rho = p["rho"]
    gmax = 1 / (8 * rho ** 2)
    trial = (F(1, 16) - F(15, 128)) / (16 * rho ** 2)
    assert trial == -F(7, 2048) / rho ** 2, "S3: trial identity"
    assert -trial > vhi, "S3: trial bound does not certify binding below 0"
    assert gmax == 50 and 4 * gmax * rho ** 2 == F(1, 2), "S3: gamma_max"
    out.append("S3 2800/2048 > 11/20")
    # S4 (scaled by L^2)
    nK = 0
    npairs = [0]
    for K in range(1, p["Kmax"] + 1):
        nK += 1
        tau = [F(k, K ** 3) for k in range(1, K + 1)]       # tau_k - eps0, times L^2
        lam = tau[-1] + F(1, 2 * K ** 2)
        assert tau[-1] - tau[0] < F(1, K ** 2), "S4: K=%d spread" % K
        for j in range(1, K + 1):
            npairs[0] += 1
            lhs = tau[j - 1] + F(p["cent"], j ** 2)
            assert lhs >= tau[0] + F(p["cent"], K ** 2) >= lam + F(1, 2 * K ** 2), "S4: K=%d j=%d" % (K, j)
        levels = tau + [lam]
        assert min(b - a for a, b in zip(levels, levels[1:])) >= F(1, 4 * K ** 3), "S4: K=%d gaps" % K
    assert nK == 300, "S4: only K <= %d checked" % nK
    assert npairs[0] == 300 * 301 // 2, "S4: only %d (K, j) pairs checked" % npairs[0]
    out.append("S4 shell spacing for K <= %d" % nK)
    # S5
    assert F(1, 40) * F(3, 2) == F(3, 80) and F(1, 40) + F(1, 80) == F(3, 80), "S5"
    assert vlo - F(3, 80) >= F(64, 100) ** 2, "S5: kappa_-"
    out.append("S5 kappa_-^2 >= 0.64^2")
    # S6
    assert vlo - F(1, 25) - F(1, 80) == F(3975, 10000) and F(3975, 10000) > F(3, 8), "S6"
    out.append("S6 escape margin 0.3975 > 3/8")
    return out


BASE = {"vlo": F(9, 20), "vhi": F(11, 20), "eglo": F(-3, 5), "eghi": F(-2, 5), "sigma": F(1, 5),
        "rho": F(1, 20), "Kmax": 300, "cent": 2}
MUTANTS = [
    ("well width 1/10 (thin-well trial bound no longer certifies binding)", {"rho": F(1, 10)}, "S3"),
    ("centrifugal coefficient 1 instead of l(l+1) = 2", {"cent": 1}, "S4"),
    ("plateau 3/20 (eps0 changes)", {"vlo": F(3, 20)}, "S1"),
]


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        for name, change, tag in MUTANTS:
            q = dict(BASE)
            q.update(change)
            try:
                run(q)
            except AssertionError as exc:
                assert str(exc).startswith(tag), (name, str(exc))
                print("rejected: %s -> %s" % (name, exc))
                continue
            raise AssertionError("mutant passed: " + name)
        print("shell_bounds --mutate: %d mutated inputs rejected" % len(MUTANTS))
        return 0
    lines = run(BASE)
    for l in lines:
        print(l)
    print("shell_bounds: all assertions held (%d checks)" % len(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
