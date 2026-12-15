"""Exact multiple-coverage bounds from independent rotated illuminating frames (version 2).

Uses the inputs of certify.py (published densities; L_{16,7}(1/2) at n = 16).
Default mode: series caps, Riemann lens, one binomial sum. --independent:
trigonometric caps, slicing lens, forward finite-state chain with outward
rounding. Each mode asserts that every bound is at most the stated table value.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise SystemExit("run without -O: the checks use assert statements")

C = runpy.run_path(str(Path(__file__).resolve().with_name("certify.py")))
# Number N of rotated frames for s = 2, 3, 10, 100.
BATCHES = [
    [293, 313, 423, 1335], [381, 405, 537, 1627], [492, 521, 682, 1996],
    [334, 353, 457, 1314], [428, 451, 576, 1599], [544, 571, 722, 1942],
    [690, 723, 905, 2372], [878, 917, 1137, 2904], [1107, 1155, 1420, 3556],
    [1390, 1448, 1769, 4347], [1751, 1821, 2211, 5318],
]
STATED = {  # s = 2, 3, 10, 100 and 1/p0 rounded up at the third decimal
    14: (4451, 4758, 6434, 20165, "70.165"), 15: (6163, 6555, 8713, 26216, "88.508"),
    16: (8451, 8954, 11746, 34154, "111.457"), 17: (11458, 12112, 15726, 44958, "140.144"),
    18: (15536, 16368, 20953, 57905, "175.976"), 19: (20824, 21865, 27677, 74229, "220.701"),
    20: (27789, 29117, 36481, 95385, "276.487"), 21: (37105, 38770, 48102, 122622, "346.027"),
    22: (49291, 51409, 63194, 157255, "432.660"), 23: (64644, 67321, 82218, 201133, "540.529"),
    24: (84487, 87868, 106704, 256503, "674.768")}
DEN = 10**9


def shortfall(N, H, k, M):
    A, B = H, DEN-H
    numerator = sum((k-j)*comb(N, j)*A**j*B**(k-1-j) for j in range(k))
    return M*numerator*B**(N-k+1)//(DEN**N)


def markov(N, H, k, M):
    A, B = H, DEN-H
    unit = 10**100
    states = [unit]+[0]*(k-1)
    for _ in range(N):
        states = [(B*states[j]+(A*states[j-1] if j else 0)+DEN-1)//DEN for j in range(k)]
    return M*sum((k-j)*v for j, v in enumerate(states))//unit


def run(independent):
    pi = C["pi_bounds"]()
    print("n,s=2,s=3,s=10,s=100,1/p0<=")
    for (n, e, zt, theta, kind, _), counts in zip(C["ROWS"], BATCHES):
        eps = Q(e, 100000)
        z = Q(zt, 100000)
        t2 = (1+eps)**2
        a2 = 1-Q(n-1, 2*n)*t2
        cap = (lambda x: C["cap_trig"](n, x, pi)) if independent else (lambda x: C["cap_series"](n, x))
        p = cap(4*a2/(4*a2+t2))[0]
        assert z <= 1-a2 and cap(1-z)[0]+cap(a2)[0] >= 2*p
        k = n+1 if kind == "s" else 2*n
        g = -Q(1, n) if kind == "s" else Q(0)
        pairs = comb(k, 2) if kind == "s" else 2*n*(n-1)
        ell = C["lens_check"](n, z, g) if independent else C["lens_upper"](n, z, g)
        hit = (DEN*(k*p-pairs*ell)).__floor__()
        assert 0 < hit < DEN
        M = (Q(theta)*((1/eps+1)**n-(1/eps-1)**n)).__floor__()
        out = []
        for m, N in zip([2, 3, 10, 100], counts):
            D = (markov if independent else shortfall)(N, hit, m, M)
            # At most m deficits per patch; while D > m(n+1) at least n+2
            # distinct patches lack a light and one light repairs two.
            out.append(k*N+min(D, (D+m*(n+1))//2))
        cap0 = cap(Q(2*(n+1), 3*n+2))[0]
        milli = (1000/cap0).__ceil__()
        slope = f"{milli//1000}.{milli % 1000:03}"
        print(n, *out, slope, sep=",", flush=True)
        assert all(a <= b for a, b in zip(out, STATED[n][:4])), (n, out, STATED[n])
        assert slope == STATED[n][4], (n, slope)


if __name__ == "__main__":
    run("--independent" in sys.argv)
