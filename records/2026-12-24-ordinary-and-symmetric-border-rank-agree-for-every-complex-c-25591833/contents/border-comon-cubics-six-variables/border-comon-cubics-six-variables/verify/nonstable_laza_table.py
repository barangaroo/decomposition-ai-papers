"""Weight-zero monomials of the six destabilizing one-parameter subgroups of
Laza's Table 1 (arXiv:0704.3256v2, p. 5), compared with the families (2.1)-(2.4).

For each weight vector w (sum zero) we list the cubic monomials in x0..x5 of
weight 0 and check that their span is the indicated family, described by its
monomial support:
  alpha (2.1): x0*Q(x2..x5) + x1*Q'(x2..x5)            (S1; S2 after relabelling)
  beta  (2.2): x0 x4^2, x0 x5 {x2,x3}, x1^2 x5, x1 x4 {x2,x3}, binary cubics in x2,x3
  gamma (2.3): x0*Q(x3,x4,x5) + {x1^2,x1x2,x2^2}*{x3,x4,x5}   (S4; S5 after relabelling)
  delta (2.4): x0*Q(x4,x5) + cubics in x1,x2,x3
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
from itertools import combinations_with_replacement as cwr

MONOS = list(cwr(range(6), 3))


def zero_weight(w):
    assert sum(w) == 0
    return {m for m in MONOS if sum(w[i] for i in m) == 0}


def mono_set(gen):
    return {tuple(sorted(m)) for m in gen}


def alpha(lin, quad):  # lin: 2 variables, quad: 4 variables
    return mono_set((l,) + q for l in lin for q in cwr(quad, 2))


def gamma(x0, bin2, tern):
    return mono_set([(x0,) + q for q in cwr(tern, 2)] +
                    [b + (t,) for b in cwr(bin2, 2) for t in tern])


BETA = mono_set([(0, 4, 4), (0, 5, 2), (0, 5, 3), (1, 1, 5), (1, 4, 2), (1, 4, 3)] +
                list(cwr((2, 3), 3)))
DELTA = mono_set([(0,) + q for q in cwr((4, 5), 2)] + list(cwr((1, 2, 3), 3)))

TABLE = {
    "S1": ((2, 2, -1, -1, -1, -1), alpha((0, 1), (2, 3, 4, 5))),
    "S2": ((1, 1, 1, 1, -2, -2), alpha((4, 5), (0, 1, 2, 3))),
    "S3": ((2, 1, 0, 0, -1, -2), BETA),
    "S4": ((4, 1, 1, -2, -2, -2), gamma(0, (1, 2), (3, 4, 5))),
    "S5": ((2, 2, 2, -1, -1, -4), gamma(5, (3, 4), (0, 1, 2))),
    "S6": ((2, 0, 0, 0, -1, -1), DELTA),
}


def main():
    for name, (w, fam) in TABLE.items():
        z = zero_weight(w)
        assert z == fam, (name, sorted(z ^ fam))
        print(f"ok: {name} weights {w}: {len(z)} weight-zero monomials = the expected family")
    print("ALL ASSERTIONS HOLD")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
