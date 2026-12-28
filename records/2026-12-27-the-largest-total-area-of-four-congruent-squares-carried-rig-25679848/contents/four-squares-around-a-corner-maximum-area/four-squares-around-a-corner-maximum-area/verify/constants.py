"""12 exact numerical checks in all about W = 4(sqrt2 - 1) and d = W - 1: those used in Sections 1 to 4,
including the comparison M_4 > M_3, which follows from the values in Table 1.

All are decided exactly in Q(sqrt2).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
from qsqrt2 import F, SQ2, W, D


def q(p, r):
    return F(Fraction(p, r))


def facts(w=W, d=None):
    d = w - 1 if d is None else d
    inv = SQ2 / 2                                   # 1/sqrt2
    out = [
        ("4 - W = sqrt2 W", (4 - w) == SQ2 * w),
        ("1 < W < 2", F(1) < w < F(2)),
        ("0 < d < 0.66 < 1/sqrt2", F(0) < d < q(66, 100) < inv),
        ("1 - d^2 > 9/16", 1 - d * d > q(9, 16)),
        ("(9/4 - d)/sqrt2 > d", (q(9, 4) - d) * inv > d),
        ("(9/4 - d)/sqrt2 + 1/2 + 1/(2 sqrt2) > W", (q(9, 4) - d) * inv + q(1, 2) + inv / 2 > w),
        ("lambda = d satisfies lambda + 1 >= W", d + 1 >= w),
        ("lambda = 1/sqrt2 satisfies lambda + 1 >= W", inv + 1 >= w),
        ("d <= 1/sqrt2 (both cuts at most cos v)", d <= inv),
        ("sqrt2 < W", SQ2 < w),
        ("4/W^2 = (3 + 2 sqrt2)/4", F(4) / (w * w) == q(3, 4) + SQ2 / 2),
        ("(3 + 2 sqrt2)/4 > (36 + 24 sqrt2)/49", q(3, 4) + SQ2 / 2 > q(36, 49) + q(24, 49) * SQ2),
    ]
    return out


def main():
    res = facts()
    for name, ok in res:
        assert ok, name
        print("holds:", name)
    print(f"CONSTANTS OK: {len(res)} exact facts about W = 4(sqrt2-1) and d = W-1")


if __name__ == "__main__":
    main()
