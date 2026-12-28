"""Independent replay via finite polynomial integration and products of integers."""
import argparse
from fractions import Fraction as Q
from math import comb, prod

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def integrate(s, t):
    # Integral of x^s (1-x)^t on [0,1] by binomial expansion.
    return sum(Q((-1)**i * comb(t, i), s + i + 1) for i in range(t+1))


def factorial(k):
    assert k >= 0
    return prod(range(2, k+1))


def moment(k, r):
    # r-th moment of the sum of k independent rate-one exponentials.
    # r=-1 from a Laplace integral, r=0,1 by total mass and additivity.
    if r == -1:
        assert k > 1
        return Q(1, k-1)
    return k if r else 1


def check_kernels(n, k, off_center):
    # In the variable x=1/m with L=m+c, differentiating B and A
    # at 0 gives quadratic polynomials times exp(-t). Interpolate by
    # checking t=0,2,5. Work with the original split normalizers.
    c = Q(n, 2) if off_center else Q(n+1, 2)
    for t in [0, 2, 5]:
        b0prime = k*c - Q(k*(k+1), 2)
        a0prime = k*c - Q(k*(2*n+1-k), 2)
        bprime = t*(c+1) - Q(t*t, 2) - c - b0prime
        aprime = t*(c-n-2) + Q(t*t, 2) + (n+1-c) - a0prime
        assert aprime == -bprime, "paired derivative mismatch"


def replay(opt, record=None):
    # record (optional dict) receives the cases actually covered, for stress.py
    checked = set()
    lifts = set()
    inverse = 0
    inv_values = []
    lift_list = []
    for q in range(2 if opt.base else 13):
        for p in range((2 if opt.base else 13)-q):
            n = p+q
            if n == 0:
                continue
            check_kernels(n, p, opt.off_center)
            for m in range(1, 9):
                # x=t/L in the first integral, x=t/(t+L) in the second.
                # The powers of L divide out. No closed beta integral.
                primal = m * integrate(p, m-1) / factorial(p)
                polar = (m+n+1) * integrate(q, m+n-q) / factorial(q)
                assert primal * prod(range(m+1, m+p+1)) == 1
                assert polar * prod(range(m+p+1, m+n+1)) == 1
                assert primal * polar * prod(range(m+1, m+n+1)) == 1
                lifts.add((p, q, m))
                lift_list.append((p, q, m))
            # Conditional primal density of t/L is (p+1)x^p.
            # Conditional polar law is a ratio of independent gamma sums.
            k = p + (1 if opt.mutate else 2)
            for r in [1, 0, -1]:
                if p+r >= 0:
                    ave = moment(k, r) * Q(p+1, p+1+r)
                    assert ave == moment(p+1, r), "averaged primal order"
                    inverse += r == -1
                    if r == -1:
                        inv_values.append((p, q, "primal", ave))
                if q+r >= 0:
                    ratio = moment(k, r) * moment(p+2, -r)
                    assert ratio == (Q(p+2, p+1) if r else 1), "random dilation"
                    # Confirm the r-th moment of the ratio (r = -1, 0, 1) by the
                    # transformed beta integral; only these moments are checked.
                    direct = integrate(q+r, p+1-r) / integrate(q, p+1)
                    assert direct == moment(q+1, r) * moment(p+2, -r)
                    inverse += 2 * (r == -1)
                    if r == -1:
                        inv_values += [(p, q, "ratio", ratio), (p, q, "direct", direct)]
            if q == 0:
                assert moment(k, -1)/integrate(0, p+1) == 1+Q(1, p+1)
            # After multiplying the polar kernel by (1+t)^(n+3),
            # its limiting coefficient before the power L^(p+2).
            assert Q(factorial(q), 1) / integrate(q, p+1) > 0
            checked.add((p, q))
    if record is not None:
        record.update(splits=set(checked), lifts=set(lifts), inverse=inverse, inverse_values=inv_values,
                      lift_list=lift_list)
    assert len(lifts) == 8*len(checked)
    assert len(checked) == (2 if opt.base else 90)
    return len(checked), len(lifts)


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    for name in ("--base", "--mutate", "--off-center"):
        a.add_argument(name, action="store_true")
    n, m = replay(a.parse_args())
    print(f"Polynomial integration and gamma ratios checked for {n} splits and {m} lifts.")
