"""Part B: Taylor-truncated functional Psi_T = -sum_{k=1}^T s_k^2/k + 2 alpha C,
rigorous decimal intervals.  One run at (Tmax, P) gives Psi_T for all T<=Tmax.

usage: python3.12 -I partB.py Tmax P [alpha_num alpha_den]
"""
import sys, os, json, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import ivl


def main():
    Tmax = int(sys.argv[1]); P = int(sys.argv[2])
    alpha = Fraction(int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) >= 5 else ivl.ALPHA_V2
    S = 10 ** P
    t0 = time.time()
    slo, shi, _, _ = ivl.side_moments(alpha, P, Tmax)
    t1 = time.time()
    wlo, whi = ivl.squares(slo, shi, P)
    Clo, Chi, tail = ivl.correction(20000)
    # partial sums at scale S*L where we keep exact via integer floor/ceil per term
    # (term w/k rounded outward at scale 10^P; error <= Tmax ulps, negligible)
    acc_lo = 0; acc_hi = 0
    report = {}
    first_neg = None
    checkpoints = set([64, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 2560, 3072, 4096, 5120, Tmax])
    for k in range(1, Tmax + 1):
        acc_lo += wlo[k] // k
        acc_hi += ivl.cdiv(whi[k], k)
        hi = -Fraction(acc_lo, S) + 2 * alpha * Chi   # rigorous upper bound on Psi_k
        lo = -Fraction(acc_hi, S) + 2 * alpha * Clo   # rigorous lower bound on Psi_k
        if first_neg is None and hi < 0:
            first_neg = k
        if k in checkpoints:
            report[k] = {"Psi_lo": "%.12e" % float(lo), "Psi_hi": "%.12e" % float(hi),
                         "sign": "+" if lo > 0 else ("-" if hi < 0 else "?"),
                         "s_k": "%.6e" % (slo[k] / S),
                         "width_s_k_log10": (len(str(shi[k] - slo[k])) - 1 - P) if shi[k] > slo[k] else None}
    out = {"alpha": str(alpha), "Tmax": Tmax, "P_digits": P,
           "time_side_moments_s": round(t1 - t0, 1),
           "first_T_with_rigorous_Psi_T_lt_0": first_neg,
           "C_interval": ["%.20e" % float(Clo), "%.20e" % float(Chi)],
           "rows": report}
    fn = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                      "partB_T%d_P%d_%d_%d.json" % (Tmax, P, alpha.numerator, alpha.denominator))
    with open(fn, "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
