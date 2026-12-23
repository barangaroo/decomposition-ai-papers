"""Separate calculations using polynomial remainders and linear systems."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement, permutations
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
import check


OLD = (1, 4, 11, 16, 20, 21, 23, 25, 26)
NEW = (2, 5, 8)
PENCIL = (
    ((0, 1, 0), (1, 0, 0), (0, 0, 0)),
    ((0, 0, 1), (0, 1, 0), (1, 0, 0)),
)


def cyclotomic():
    """Reduce the 28 Fourier summands at each entry modulo Phi_28."""
    phi = [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
    def reduce_at_root(poly):
        poly = poly[:]
        while len(poly) > 12:
            for i, c in enumerate(phi):
                poly[len(poly) - 13 + i] -= poly[-1] * c
            assert poly.pop() == 0
        return poly

    assert reduce_at_root([-1] + [0] * 27 + [1]) == [0] * 12
    rem = {}
    n = nonzero = 0
    labels = OLD + NEW + (0,)
    order = (0,) * 9 + (3,) * 3 + (1,)
    for g in range(28):
        denominator = 2 if g == 0 else (6 if g in (7, 10) else 0)
        for r, i in enumerate(labels):
            for c, j in enumerate(labels):
                # -g in the first vector can be represented by 28-g.
                power = i + j + 28 - g
                if power not in rem:
                    terms = [0] * (27 * power + 1)
                    for k in range(28):
                        terms[k * power] += 1
                    rem[power] = reduce_at_root(terms)
                coef = rem[power]
                assert not any(coef[1:])
                degree = order[r] + order[c] - denominator
                if degree < 0:
                    assert coef[0] == 0
                value = coef[0] if degree == 0 else 0
                if g == 0:
                    target = int(r == c == 12)
                elif g in (7, 10):
                    target = PENCIL[int(g == 10)][r-9][c-9] if 9 <= r < 12 and 9 <= c < 12 else 0
                else:
                    target = int(r < 9 and c < 9 and i + j in (g, g + 28))
                assert value == 28 * target
                n += 1
                nonzero += bool(value)
    assert (n, nonzero) == check.frequency() == (4732, 87)


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [a % p for a in row]
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i in pivots:
                v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
            else:
                inv = pow(v[i], p - 2, p)
                pivots[i] = [a * inv % p for a in v]
                break
    return len(pivots)


def chart():
    """Use all equalities between entries, independently of Table 7."""
    groups = {}
    for i, j in combinations_with_replacement(range(9), 2):
        groups.setdefault((OLD[i] + OLD[j]) % 28, []).append((i, j))
    assert len(groups) == 25
    for mask in range(1, 511):
        # Every nonempty proper support fails a product equality.
        assert any(len({((mask >> i) & 1) * ((mask >> j) & 1) for i, j in group}) == 2
                   for group in groups.values())
    equations = []
    for pairs in groups.values():
        i, j = pairs[0]
        for k, l in pairs[1:]:
            equations.append([(t == i) + (t == j) - (t == k) - (t == l) for t in range(1, 9)])
    assert rank(equations, 29) == rank(equations, 113) == 8
    # Direct signed permutation expansion on another eight-row minor.
    tests = [[2 * int(i == t) - int(k == t) - int(j == t) for t in OLD[1:]]
             for i, k, j in [(1,4,26), (4,11,25), (11,1,21), (16,11,21),
                             (21,16,26), (23,20,26), (25,1,21), (26,1,23)]]
    value = 0
    for perm in permutations(range(8)):
        term = 1
        for i, j in enumerate(perm):
            term *= tests[i][j]
            if not term:
                break
            if sum(t > j for t in perm[:i]) % 2:
                term *= -1
        value += term
    assert abs(value) == check.points() == 28


def finite(p):
    assert p > 2 and all(p % i for i in range(2, p)) and (p - 1) % 28 == 0
    omega = next(i for i in range(2, p) if pow(i, 28, p) == 1
                 and pow(i, 14, p) != 1 and pow(i, 4, p) != 1)
    for a, b in [(1, 0)] + [(k, 1) for k in range(p)]:
        assert rank([[a * u + b * v for u, v in zip(l, r)]
                     for l, r in zip(*PENCIL)], p) == (3 if b else 2)
    characters = [[pow(omega, i*j, p) for j in range(28)] for i in range(28)]
    # Vanishing in the quotient by H is tested by an explicit basis of
    # its annihilator. The two rows vanish at the deleted sample.
    for missing in range(28):
        def restrict(i):
            return [value for j, value in enumerate(characters[i]) if j != missing]
        b = [restrict(i) for i in OLD]
        h = [restrict(i) for i in range(1, 28) if i not in (7, 10)]
        assert rank(b, p) == 9 and rank(h, p) == 25
        assert rank(h + [[1] * 27], p) == 26
        dual = [[(characters[k][missing] * a - 1) % p for a in restrict(-k)]
                for k in (7, 10)]
        assert rank(dual, p) == 2
        assert all(sum(x * y for x, y in zip(row, f)) % p == 0 for row in dual for f in h)
        constraints = [[(x * y) % p for x, y in zip(row, f)] for row in dual for f in b]
        assert rank(constraints, p) == 17
        candidates = b + [[1] * 27]
        assert rank(candidates, p) == 10
        assert all(sum(x * y for x, y in zip(row, f)) % p == 0
                   for row in constraints for f in candidates)


def failures():
    cases = [
        lambda: check.frequency(b=OLD[1:]),
        lambda: check.frequency(b=OLD[:-1] + (22,)),
        lambda: check.frequency(u=(2, 5, 6)),
        lambda: check.frequency(z=(7, 11)),
        lambda: check.frequency(exponents=(0, 1, 1)),
        lambda: check.frequency(targets=(0, 7, 2)),
        lambda: check.frequency(targets=(0, 6, 1)),
        lambda: check.points(pairs=((1, 1),) + check.PAIRS[1:]),
        lambda: check.points(powers=check.POWERS[:-1] + (2,)),
        lambda: check.multiplier(omitted=(0, 6, 10)),
        lambda: finite(57),
    ]
    assert len(cases) == 11
    for action in cases:
        try:
            action()
        except AssertionError:
            continue
        raise AssertionError("A mutation escaped")
    for module in ["stress", "check"]:
        for args in ([module + ".py"], ["-c", "import " + module]):
            run = subprocess.run([sys.executable, "-B", "-O"] + args, capture_output=True,
                                 text=True, cwd=Path(__file__).resolve().parent)
            assert run.returncode and "Verification requires assertions" in run.stderr


if __name__ == "__main__":
    assert OLD == check.B and NEW == check.U
    assert check.determinant([[0, 1], [1, 0]]) == -1
    assert check.determinant([[1, 1], [1, 1]]) == 0
    assert rank([[0]], 29) == 0
    cyclotomic()
    chart()
    for prime in (29, 113):
        finite(prime)
    print("Checked the cyclotomic sums, 510 proper nonempty supports and all 56 puncture systems.")
    failures()
    print("Rejected 11 mutations and checked optimized execution and import refusal.")
