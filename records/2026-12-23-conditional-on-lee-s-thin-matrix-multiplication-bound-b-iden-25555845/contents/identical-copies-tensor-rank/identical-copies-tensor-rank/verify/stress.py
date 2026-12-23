"""Try to break the eight checking programs: mutations, boundary cases and the -O refusal.

Every check below asserts. The mutated programs are written to a temporary directory;
the originals are never edited. No saved results are read.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generic_independent import det, dot, projector  # noqa: E402

PROGRAMS = [
    "excess.py", "excess_independent.py", "generic.py", "generic_independent.py",
    "prescribed_rank.py", "prescribed_rank_independent.py",
    "subset_identity.py", "subset_independent.py",
]


def run(path, *args, optimized=False, cwd=HERE):
    cmd = [sys.executable, "-B", *(["-O"] if optimized else []), str(path), *args]
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=120)


def must_fail(path, args, message):
    r = run(HERE / path, *args)
    assert r.returncode != 0 and message in r.stdout + r.stderr, (path, args, r.stderr[-400:])


def optimized_refusals():
    count = 0
    for name in PROGRAMS + ["stress.py"]:
        r = run(HERE / name, optimized=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, name
        count += 1
    return count


def flag_mutations():
    """Built-in negative controls of the programs themselves."""
    cases = [
        ("prescribed_rank.py", ["--mutate"], "AssertionError: reciprocal shifts"),
        ("excess.py", ["--mutate"], "AssertionError"),
        ("subset_identity.py", ["--mutate"], "subset cancellation mismatch"),
        ("subset_independent.py", ["--drop"], "missing tagged slice"),
        ("generic.py", ["--mutate"], "insufficient pair-loss budget"),
        ("generic_independent.py", ["--wrong"], "failed determinant budget"),
    ]
    for name, args, message in cases:
        must_fail(name, args, message)
    return len(cases)


EDITS = [
    # Theorem 6: constants, cycles, auxiliary sizes, grid identity, auxiliary pair, slice adjoining.
    ("prescribed_rank.py", "80, 560, 3300", "80, 560, 3320"),
    ("prescribed_rank.py", "def cycles(n, step=1)", "def cycles(n, step=0)"),
    ("prescribed_rank.py", "400, 112", "400, 101"),
    ("prescribed_rank.py", "2*p*(2*a+n)", "2*p*(2*a+n-1)"),
    ("prescribed_rank.py", "5*n*(n-14)", "5*n*(n-12)"),
    ("prescribed_rank_independent.py", "n+2)**2", "n+4)**2"),
    ("prescribed_rank_independent.py", "got[j+n, j, side, token] -= 1", "got[j+n, j, side, token] += 1"),
    ("prescribed_rank_independent.py", "((j-1) % n, i)", "((j+1) % n, i)"),
    ("prescribed_rank_independent.py", "X, Y = unit + A, A + unit", "X, Y = unit + A, A[::-1] + unit"),
    ("prescribed_rank_independent.py", "3, 4) else", "3,) else"),
    ("prescribed_rank_independent.py", "6 - freq == t", "6 - freq < t"),
    ("prescribed_rank_independent.py", "== best+1", "== best+2"),
    # Theorem 7: leading shift, sizes, shifts, permutation scheme.
    ("excess.py", "(identity, a, b, c)", "(0, a, b, c)"),
    ("excess.py", "p, h = 8*n*B**3", "p, h = 7*n*B**3"),
    ("excess.py", "(B+64)*e-1", "(B+60)*e-1"),
    ("excess.py", "8*B*B*i+i*i", "8*B*B*i"),
    ("excess.py", "(2*index)", "(0*index)"),
    ("excess_independent.py", "maps[i][inv[j][u]]", "maps[j][inv[i][u]]"),
    ("excess_independent.py", "maps[k][pt]]-=1", "maps[k][pt]]+=1"),
    ("excess_independent.py", "return b ^ (((x ^ y)+shift)%13), b", "return (x^y), b"),
    ("excess_independent.py", "masks=[0,3,5]", "masks=[0,3,3]"),
    ("excess_independent.py", "p=8*b**3*n", "p=6*b**3*n"),
    ("excess_independent.py", "2**(6*len(group))", "2**(5*len(group))"),
    # Lemma 14 and the symmetrization identity (3.1).
    ("subset_identity.py", "actual[(a,b,I),(i,a),(j,b),(i,(I-{i})|{j})]-=1",
     "actual[(a,b,I),(i,a),(j,b),(j,(I-{i})|{j})]-=1"),
    ("subset_identity.py", "out[abc]+=(-1)**(3-u)", "out[abc]+=(-1)**(2-u)"),
    ("subset_independent.py", "if mask>>i&1:", "if not mask>>i&1:"),
    # Proposition 16 and Theorem 5.
    ("generic.py", "assert 1-3*(1-F(8,9))==F(2,3)", "assert 1-3*(1-F(7,9))==F(2,3)"),
    ("generic_independent.py", "assert budget(small,k)>=q*q*budget(full,k)",
     "assert budget(small,k)>=q*budget(full,k)"),
]


def edit_mutations():
    with TemporaryDirectory() as directory:
        for name, old, new in EDITS:
            body = (HERE / name).read_text()
            assert body.count(old) == 1, (name, old)
            target = Path(directory) / name
            target.write_text(body.replace(old, new))
            r = run(target, cwd=directory)
            assert r.returncode != 0 and "AssertionError" in r.stderr, (name, old, r.stderr[-400:])
    return len(EDITS)


def supremum_check(c):
    """g(n)/(310 n^2) = 1/c - 39/(620 n) + 1/(155 n^2) for even n, with c = 1240.

    For n >= 1 the correction 39/(620 n) - 1/(155 n^2) = (39 n - 4)/(620 n^2) is positive and
    tends to 0, so 1/1240 is the supremum and is not attained. Checked in exact arithmetic:
    the closed form for every even n in [80, 20000], strict increase, the sign of 39n - 4,
    and closeness to 1/c at n = 20000.
    """
    g = lambda n: n * (n - 78) // 4 + 2  # noqa: E731
    top = F(1, c)
    ratios = []
    for n in range(80, 20001, 2):
        r = F(g(n), 310 * n * n)
        assert r == top - F(39, 620 * n) + F(1, 155 * n * n)
        assert 39 * n - 4 > 0 and r < top
        ratios.append(r)
    assert all(x < y for x, y in zip(ratios, ratios[1:]))
    assert top - ratios[-1] < F(1, 10 ** 5)


def scalar_boundaries():
    """Boundary cases of the inequalities used in Sections 4, 5 and 7."""
    # Subset-list size (4.2): p + (k-p)/(p+1) <= 2 sqrt(k) at p = floor(sqrt k), for 2 <= k <= 10^5.
    for k in range(2, 100001):
        p = isqrt(k)
        assert (p * (p + 1) + k - p) ** 2 <= 4 * k * (p + 1) ** 2
    # The constant 2 cannot be lowered to 1.99: at k = 10^6 even the best p gives more.
    k = 10 ** 6
    assert min(F(p * (p + 1) + k - p, p + 1) for p in range(k)) > F(199, 100) * 1000
    # Rectangular case of Theorem 4(b): with p = floor(sqrt(ky/z)), p z + (k-p) y/(p+1) <= 2 sqrt(kyz).
    for k in range(2, 70):
        for y, z in product(range(1, 9), range(1, 41)):
            if not y <= z < k * y:
                continue
            a = isqrt(k * y // z)
            assert 1 <= a <= isqrt(k)
            assert (a * z * (a + 1) + (k - a) * y) ** 2 <= 4 * k * y * z * (a + 1) ** 2
            assert comb(k, a) <= comb(k, isqrt(k))
    # The two regimes of F_k meet at z = ky.
    for k in range(2, 100):
        for y in range(1, 30):
            for z in (y, k * y - 1, k * y, k * y + 1, 15 * k * y):
                a = min((k * y) ** 2, k * y * z)
                assert (a == (k * y) ** 2) == (z >= k * y)
    # Constants of Proposition 16 and Theorem 4(a): 3 + sqrt(162) < 16, and 1 - 3/9 = 2/3.
    assert F(51, 4) ** 2 >= 162 and 3 + F(51, 4) < 16
    assert 1 - 3 * (1 - F(8, 9)) == F(2, 3)
    # Three nearly parallel lines cover a direction that is lost in the limit; the trace bound survives.
    for n in (1, 2, 8, 10 ** 5, 10 ** 50):
        p3 = [projector([v]) for v in ((n, 0, 0), (n, 1, 0), (n, 0, 1))]
        J = projector([(0, 0, 1)])
        d = 1 - sum(dot(J, q) for q in p3)
        assert 0 < d < 1
        assert d * d <= 2 * sum(dot(p3[i], p3[j]) for i in range(3) for j in range(i))
    assert det([[1, 0], [0, 0]]) == 0
    # Theorem 6 threshold: n = 80 is the least even n >= 80 and 155*80^2 = 992000; g(80) = 42, g(78) = 2.
    g = lambda n: n * (n - 78) // 4 + 2  # noqa: E731
    assert 155 * 80 ** 2 == 992000 and g(80) == 42 and g(78) == 2
    assert 2 * 992000 - 42 == 1983958
    # Unconditional two-copy bound 1 - 1/1240 (Section 10): the supremum of g(n)/(310 n^2) over even n >= 80.
    supremum_check(1240)
    try:
        supremum_check(1241)  # mutation: a wrong supremum must be rejected
    except AssertionError:
        pass
    else:
        raise AssertionError("supremum check accepted 1/1241")
    # Second sentence of Theorem 7(1): at e = 2^192, B = 2^8 and 146 e^(23/24) = 146 * 2^184.
    e = 2 ** 192
    B = 2 ** (192 // 24)
    assert B ** 24 == e and 73 * e // B == 73 * 2 ** 184 and 2 * 73 == 146
    return 1


def main():
    refusals = optimized_refusals()
    flags = flag_mutations()
    edits = edit_mutations()
    scalar_boundaries()
    print(f"Rejected {flags + edits} mutations ({flags} built-in controls, {edits} source edits).")
    print(f"Refused -O in all {refusals} programs; boundary cases and closed form (supremum 1/1240) checked.")


if __name__ == "__main__":
    main()
