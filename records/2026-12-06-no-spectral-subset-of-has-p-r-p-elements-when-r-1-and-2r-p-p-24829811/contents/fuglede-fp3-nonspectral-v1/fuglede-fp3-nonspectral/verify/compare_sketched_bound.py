"""Compare the bound sketched in Malikiosis, arXiv:2212.13592v1, Section 6, equation (6.1),
   p (p - 3(p-1)/(sqrt(3p-5) + 1)) < |A| < p^2,  i.e.  r < 3(p-1)/(sqrt(3p-5)+1)  for |A| = (p-r)p,
with the exclusion ranges of Theorem 1 (with Lemma 5, and with Lemmas 5 and 6) and Theorem 2,
for the 171 primes of Computational result 5, and assert the statements and the small table
in the paper.  Uses the exact functions of verify_all.py (imported, not re-run); integer
arithmetic only.  r is scanned up to the same r_scan(p) as verify_all.py.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_all as V  # noqa: E402


def sketched_excludes(p, r):
    """r < 3(p-1)/(sqrt(3p-5)+1)  <=>  3(p-1) - r > 0 and r^2 (3p-5) < (3(p-1) - r)^2."""
    a = 3 * (p - 1) - r
    return a > 0 and r * r * (3 * p - 5) < a * a


def main():
    primes = [n for n in range(5, 1010) if V.is_prime(n)] + [5003, 10007, 100003, 1000003]
    assert len(primes) == 171
    rows = {}
    for p in primes:
        r_scan = min(p - 2, V.ceil_sqrt(p * V.ceil_sqrt(p)) + 5)
        r61 = r1 = r15 = r2 = 0
        for r in range(1, r_scan + 1):
            rm = min(r, p - r)
            d_re = V.exact_d_root_exact(p, rm)
            d_w = V.exact_d_weil(p, rm, 47, 10)
            if sketched_excludes(p, r):
                r61 = r
            if V.theorem1_excludes(p, r, d_re):
                r1 = r
            if V.theorem1_excludes(p, r, max(d_re, d_w)):
                r15 = r
            if V.theorem2_hypothesis(p, r):
                r2 = r
        # the sketched range is an interval inside the scan
        assert all(sketched_excludes(p, r) for r in range(1, r61 + 1))
        assert not sketched_excludes(p, r61 + 1) and r61 < r_scan
        rows[p] = (r61, r1, r15, r2)
    assert [p for p in primes if rows[p][0] > max(rows[p][1], rows[p][2])] == [5, 7]
    assert [p for p in primes if rows[p][0] == rows[p][1] == rows[p][2]] == [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    assert all(rows[p][1] > rows[p][0] and rows[p][2] > rows[p][0] for p in primes if p >= 47)
    assert all(rows[p][3] > rows[p][0] for p in primes if p >= 101)
    assert [p for p in primes if rows[p][3] > rows[p][0] and p < 101] == [83]
    # the small table printed in the paper
    table = {5: (2, 1, 1), 7: (3, 2, 2), 13: (5, 5, 5), 43: (10, 10, 10), 47: (10, 11, 11),
             101: (16, 19, 19), 1009: (54, 83, 120), 1000003: (1731, 7999, 28647)}
    for p, v in table.items():
        assert rows[p][:3] == v, (p, rows[p], v)
    print("[OK] Sketched bound (6.1) of arXiv:2212.13592v1 vs Theorem 1: larger at p = 5, 7; equal for 11 <= p <= 43;"
          f" smaller for all {sum(1 for p in primes if p >= 47)} tested primes p >= 47; Theorem 2 alone exceeds it at p = 83 and for all tested p >= 101;"
          f" paper table ({len(table)} rows) matches.")


if __name__ == "__main__":
    main()
