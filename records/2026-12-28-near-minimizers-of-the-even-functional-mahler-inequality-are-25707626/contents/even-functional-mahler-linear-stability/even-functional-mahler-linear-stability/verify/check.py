"""Exact checks of the centered kernels and the one-coordinate mixture."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial as fac

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def beta(a, b):
    assert a > 0 and b > 0
    return F(fac(a - 1) * fac(b - 1), fac(a + b - 1))


def gamma_moment(a, r):
    return F(fac(a + r - 1), fac(a - 1))


def run(short, wrong_shape, wrong_center, record=None):
    # record (optional dict) receives the cases actually covered, for stress.py
    total = lifts = inverse = 0
    cases, split_set, inv_values, lift_list = set(), set(), [], []
    for n in range(1, 2 if short else 13):
        for p in range(n + 1):
            q = n - p
            kappa = F(n if wrong_center else n + 1, 2)
            # Pointwise first derivative in 1/L after each kernel is
            # divided by exp(-t). Coefficients in ascending powers of t.
            for k in (p, q):
                b = [-kappa + sum(i - kappa for i in range(1, k + 1)),
                     kappa + 1, F(-1, 2)]
                a = [n + 1 - kappa + sum(i - kappa for i in range(n-k+1, n+1)),
                     -(n + 2 - kappa), F(1, 2)]
                assert all(x + y == 0 for x, y in zip(b, a)), "first derivatives"
            for m in range(1, 9):
                d = m + n
                L = m + kappa
                b0 = m * L**p * beta(p+1, m) / fac(p)
                a0 = (d+1) * L**q * beta(q+1, d+1-q) / fac(q)
                assert fac(d) * b0 * a0 == fac(m) * L**n
                lifts += 1
                cases.add((p, q, m))
                lift_list.append((p, q, m))
            # m = 1. Integrate the two kernels against t^(k+r)/k!
            # and the gamma law of L, allowing the negative first moment.
            shape = p + (1 if wrong_shape else 2)
            for r in [-1, 0, 1]:
                if p+r >= 0 and shape+r > 0:
                    b = F(p+1, p+1+r) * gamma_moment(shape, r)
                    assert b == gamma_moment(p+1, r), "primal mixture"
                    inverse += r == -1
                    if r == -1:
                        inv_values.append((p, q, "primal", b))
                if q+r >= 0 and shape+r > 0:
                    a = F(fac(n+2), fac(p+1)*fac(q)) * beta(q+r+1, p+2-r)
                    a *= gamma_moment(shape, r)
                    ref = gamma_moment(q+1, r)
                    assert a == ref * (F(p+2, p+1) if r else 1), "dual mixture"
                    if r:
                        assert a > ref
                    inverse += r == -1
                    if r == -1:
                        inv_values.append((p, q, "dual", a))
            if not q:
                atom = (n+2) * gamma_moment(shape, -1)
                assert atom == F(p+2, p+1) > 1
            # Ratio of polar kernel to the tail weight at infinity.
            assert F(fac(n+2), fac(p+1)) * gamma_moment(shape, p+2) > 0
            total += 1
            split_set.add((p, q))
    if record is not None:
        record.update(splits=split_set, lifts=cases, inverse=inverse, inverse_values=inv_values,
                      lift_list=lift_list)
    assert (total, lifts) == ((2, 16) if short else (90, 720))
    return total, lifts


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--off-center", action="store_true")
    opt = parser.parse_args()
    splits, lifts = run(opt.base, opt.mutate, opt.off_center)
    print(f"Centered kernels and gamma mixtures for {splits} splits. {lifts} exact lift products.")
