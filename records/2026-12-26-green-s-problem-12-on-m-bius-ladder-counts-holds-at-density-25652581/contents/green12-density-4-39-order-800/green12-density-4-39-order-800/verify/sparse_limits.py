"""Limits of the sparse method (Section 3.1 of the paper), with the three-row test held fixed.

Asserts: at orders 789-800 the 2/19 density cutoff would leave 345 sparse pairs, of which the
fixed test fails at exactly 14, each with an explicit rational point where the test
polynomial is negative; all 14 lie in 4/39 <= m/N < 2/19. At (800, 82) the continuous mean
bound in place of the integer bound (3.3) makes the test fail. At (801, 80) the same three
rows fail. These are failures of this test, not counterexamples to Green's inequality.
"""
import sys
from fractions import Fraction as Q

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")

from sparse_bernstein import ROWS, coefficients, lower_mean
from sparse_sturm import test


def residual(n, m, z):
    row = int(n > 10*m) + int(n > 11*m)
    return sum(c*z**i for i, c in enumerate(coefficients(n, m, row)))


def main():
    old = {(n, m) for n in range(789, 801) for m in range(1, n+1)
           if 19*m < 2*n and m**5 > n**3}
    new = {(n, m) for n, m in old if 39*m < 4*n}
    failed = {(n, m) for n, m in old if not test(n, m)}
    assert (len(old), len(new)) == (345, 319)
    assert failed == ({(n, 83) for n in range(789, 801)} | {(799, 84), (800, 84)})
    assert failed <= old - new
    # A negative witness for each of the 14 failures of this particular test.
    for n, m in failed:
        assert residual(n, m, Q(53 if m == 83 else 51, 512)) < 0, (n, m)
    n, m = 800, 82
    exact = residual(n, m, Q(7, 64))
    relaxed = 1 + (Q(n, m)-1)**2 / (n-1)
    assert exact > 0 > exact + ROWS[0][2]*(relaxed - lower_mean(n, m))
    # The same three rows do not automatically extend one order further.
    assert residual(801, 80, Q(13, 128)) < 0
    print("Orders 789–800 at 2/19: 345 pairs, 14 failures of the fixed test, all covered at 4/39.")


if __name__ == "__main__":
    main()
