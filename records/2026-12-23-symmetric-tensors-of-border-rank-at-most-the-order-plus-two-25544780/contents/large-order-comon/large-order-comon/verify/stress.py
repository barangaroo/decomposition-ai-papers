"""Independent tangent spans, control matrices and fault injection."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import defaultdict
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
import check

PRIME = 103


def columns(d, points):
    n = len(points[0])
    for x in points:
        f = {(0,) * n: 1}
        for _ in range(d - 1):
            g = defaultdict(int)
            for alpha, a in f.items():
                for j, c in enumerate(x):
                    beta = list(alpha)
                    beta[j] += 1
                    g[tuple(beta)] += a * c
            f = g
        # For each coordinate variable, multiply by that variable.
        for j in range(n):
            yield {alpha[:j] + (alpha[j] + 1,) + alpha[j + 1:]: a
                   for alpha, a in f.items() if a % PRIME}


def dimension(d, points):
    assert points and 0 < d < PRIME
    basis = {}
    for column in columns(d, points):
        while column:
            lead = max(column)
            if lead not in basis:
                inv = pow(column[lead], PRIME - 2, PRIME)
                basis[lead] = {a: b * inv % PRIME for a, b in column.items()}
                break
            factor = column[lead]
            for a, b in basis[lead].items():
                column[a] = (column.get(a, 0) - factor * b) % PRIME
                if not column[a]:
                    del column[a]
    return len(basis)


def rejects(action):
    try:
        action()
    except AssertionError:
        return
    raise AssertionError("Mutation escaped detection")


def main():
    assert all(PRIME % i for i in range(2, PRIME))
    tri = [(1, 1, 1), (0, 1, 0), (1, 0, 0), (0, 0, 1)]
    four = [x + (0,) for x in tri[1:]] + [(0, 0, 0, 1), (1, 1, 1, 1)]
    cusp = [(1, i, i * i * i) for i in reversed(range(6))] + [(0, 0, 1)]
    cases = list(check.configurations())
    assert len(cases) == 3
    for (n, d, points), target in zip(cases, ((3, 3, tri), (4, 3, four), (3, 5, cusp))):
        assert (n, d) == target[:2] and sorted(points) == sorted(target[2])
    assert [dimension(3, tri), dimension(3, four), dimension(5, cusp)] == [10, 20, 21]
    assert dimension(3, [(1, 0)] * 4) == 2
    assert dimension(3, [(1, 0), (0, 1)]) == 4
    assert dimension(5, cusp[:-1]) == 18
    assert dimension(3, four[:-1]) == 16
    assert check.rank([], 101) == 0
    assert check.rank([[0], [101]], 101) == 0
    assert check.rank([[0, 2, 0], [3, 4, 1]], 101) == 2
    # Some cubics singular at the four coordinate points have an additional
    # singular point. Test the configuration with a fifth point on a coordinate line.
    mutations = [
        lambda: check.certify(4, 3, four[:-1] + [four[0]]),
        lambda: check.certify(3, 5, cusp[:-1]),
        lambda: check.certify(3, 5, cusp[:-1] + [(0, 0, 0)]),
        lambda: check.certify(3, 3, tri, 121),
        lambda: check.certify(4, 3, four[:-1] + [(0, 0, 1, 1)]),
        lambda: check.certify(3, 5, cusp[:-1] + [(1, 1)]),
        lambda: check.certify(3, 5, cusp, 5),
    ]
    assert len(mutations) == 7
    for action in mutations:
        rejects(action)
    for module in ("check", "stress"):
        for command in ([module + ".py"], ["-c", "import " + module]):
            run = subprocess.run([sys.executable, "-B", "-O"] + command,
                                 capture_output=True, text=True,
                                 cwd=Path(__file__).resolve().parent)
            assert run.returncode != 0 and "Verification requires assertions" in run.stderr
    print("The tangent ranks modulo 103 are 10, 20 and 21.")
    print("Rejected 7 mutations and checked optimized execution and import refusal.")


if __name__ == "__main__":
    main()
