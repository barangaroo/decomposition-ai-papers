"""Independent integer construction, column elimination and failure tests."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement as tuples
from math import gcd
from pathlib import Path
from subprocess import run
import sys

prime = 1013


def sequence(start, size):
    out = []
    while len(out) < size:
        start = (1664525 * start + 1013904223) & 0xffffffff
        out.append((start // 65536) % 97 - 48)
    return out


def identity(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def distinct(points):
    for i, a in enumerate(points):
        assert any(x % prime for x in a)
        for b in points[i+1:]:
            assert len(a) == len(b)
            assert any((x*v - y*u) % prime for x, u in zip(a, b) for y, v in zip(a, b))


def integer_frame(n, count):
    """Multiply scaled reflection matrices over the integers, then reduce."""
    m = count - n
    data = sequence(2, (n + 2) * m)
    h = identity(m)
    factor = 1
    for step in range(n + 2):
        v = data[m * step:m * (step + 1)]
        d = sum(a*a for a in v)
        factor *= d
        change = [[d * int(j == k) - 2*v[j]*v[k] for k in range(m)]
                  for j in range(m)]
        h = [[sum(a*b for a, b in zip(row, col)) for col in zip(*h)] for row in change]
    for j, col in enumerate(zip(*h)):
        for k, other in enumerate(zip(*h)):
            assert sum(a*b for a, b in zip(col, other)) == (j == k) * factor**2
    assert gcd(factor, prime) == 1
    inv = pow(factor, -1, prime)
    result = identity(n) + [[x * inv % prime for x in row[:n]] for row in h]
    distinct(result)
    return result


def independent(columns):
    """Insert sparse columns by last nonzero coordinate."""
    pivots = {}
    for x in columns:
        v = {i: a % prime for i, a in x.items() if a % prime}
        while v:
            i = max(v)
            f = v[i]
            if i not in pivots:
                inv = pow(f, -1, prime)
                pivots[i] = {j: (a * inv) % prime for j, a in v.items()}
                break
            for k, y in pivots[i].items():
                z = (v.get(k, 0) - f*y) % prime
                if z:
                    v[k] = z
                else:
                    v.pop(k, None)
    return len(pivots)


def tangents(points, old=0):
    """Project the cubics p squared times a variable modulo cubics on the old space."""
    n = len(points[0])
    pairs = list(tuples(range(n), 2))
    for p in points[::-1]:
        for k in reversed(range(n)):
            yield {tuple(sorted((i, j, k))): (2 - (i == j)) * p[i] * p[j]
                   for i, j in pairs if max(j, k) >= old}


def tests():
    result = {}
    extra = []
    for n, count in enumerate([4, 6, 8, 10, 12, 15, 16, 20, 23], start=2):
        p = integer_frame(n, count)
        result[n] = independent(tangents(p))
        if n > 7:
            w = n + 3
            seq = sequence(42, w*w)
            joined = [x + [0]*3 for x in p] + [seq[j:j+w] for j in range(0, w*w, w)]
            extra.append(independent(tangents(joined, n)))
    assert list(result.values()) == [4, 10, 20, 35, 56, 84, 120, 165, 220]
    assert extra == [166, 199, 235]
    # The relation among the squares makes one point redundant for the
    # derivative matrix. Its removal loses the isotropy certificate.
    assert independent(tangents(integer_frame(8, 16)[:-1])) == 120
    assert independent(tangents(integer_frame(8, 16)[:-2])) < 120
    return result, extra


def solve_square(a, rhs):
    """Eliminate from the last variable downward with a check in the original system."""
    n = len(a)
    work = [r[:] + [b] for r, b in zip(a, rhs)]
    for j in reversed(range(n)):
        assert work[j][j] % prime
        scale = pow(work[j][j], -1, prime)
        work[j] = [x * scale % prime for x in work[j]]
        for i in range(n):
            if i != j:
                work[i] = [(x - work[i][j] * y) % prime for x, y in zip(work[i], work[j])]
    answer = [r[-1] for r in work]
    for row, b in zip(a, rhs):
        assert (sum(x*y for x, y in zip(row, answer)) - b) % prime == 0
    return answer


def independent_products():
    """Reduce pairs by matching each nonsquare to a combination of squares."""
    n = 6
    v = range(n)
    f = dict(zip(tuples(v, 3), sequence(123, 56)))

    def tensor(x, y, z):
        return f[tuple(sorted((x, y, z)))]

    square = [[tensor(j, j, k) for j in v] for k in v]
    q = []
    for i in v:
        for j in range(i):
            co = solve_square(square, [tensor(i, j, k) for k in v])
            g = {(s, s): -a for s, a in enumerate(co)}
            g[j, i] = 1
            q.append(g)
    assert len(q) == 15
    basis = []
    for i, g in enumerate(q):
        for h in q[:i+1]:
            row = {}
            for a, x in g.items():
                for b, y in h.items():
                    m = tuple(sorted(a + b))
                    row[m] = row.get(m, 0) + x * y
            basis.append(row)
    assert independent(basis) == 120
    multiples = ({tuple(sorted((j,) + m)): c for m, c in z.items()}
                  for z in reversed(basis) for j in v)
    assert independent(multiples) == 252
    assert 1 + 6 + 21 + 56 + 126 - 120 == 90 < 14 * 7
    return True


def rotated_frame(check):
    """An orthogonal change within pairs preserves the Gram test but loses rank."""
    q = check.frame(6)[6:]
    left = []
    for i in range(0, 6, 2):
        for a, b in [(3, 4), (-4, 3)]:
            left.append([((a*x + b*y) * pow(5, -1, check.P)) % check.P
                         for x, y in zip(q[i], q[i+1])])
    columns = list(zip(*left))
    assert [[check.dot(x, y) for y in columns] for x in columns] == identity(6)
    return left + q


def reject(test, *args):
    try:
        test(*args)
    except AssertionError:
        return 1
    raise AssertionError("corrupt input accepted")


def negative_tests():
    """Import the primary implementation only to attack its input checks."""
    sys.dont_write_bytecode = True
    import check
    count = 0
    x = check.frame(8)
    count += reject(check.check_frame, x[:-1], 8)
    x[-1][0] = (x[-1][0]+1) % check.P
    count += reject(check.check_frame, x, 8)
    words = list(tuples(range(8), 3))
    count += reject(check.cubic_rank, check.frame(8)[:8], words)
    fermat = {m: int(m[0] == m[-1]) for m in tuples(range(6), 3)}
    count += reject(check.products, fermat)
    missing = {m: 0 for m in fermat}
    count += reject(check.products, missing)
    count += reject(distinct, [(1, 2), (507, 1)])
    rotated = rotated_frame(check)
    count += reject(check.check_frame, rotated, 6)
    try:
        check.cubic_rank(rotated, list(tuples(range(6), 3)))
    except AssertionError as err:
        assert err.args == ((48, 56),)
    else:
        raise AssertionError("the gradient matrix for the rotated frame should have rank 48")
    dropped = [v + [0]*3 for v in check.frame(8)] + [[0]*11 for _ in range(11)]
    residual = [m for m in tuples(range(11), 3) if m[-1] >= 8]
    assert len(residual) == 166
    count += reject(check.cubic_rank, dropped, residual)
    assert count == 8
    for path in ("check.py", "stress.py"):
        proc = run([sys.executable, "-B", "-O", str(Path(__file__).with_name(path))],
                   capture_output=True, text=True, timeout=10)
        assert proc.returncode != 0 and "requires assertions" in proc.stderr
    return count


def main():
    assert all(prime % i for i in range(2, prime))
    tested, residual = tests()
    assert len(tested) == 9 and len(residual) == 3
    assert independent_products()
    assert negative_tests() == 8
    print("Prime 1013. Nine full cubic systems, three residual systems and both product ranks confirmed.")
    print("Eight corruptions rejected by stress.py. Seven for check.py modulo 1009 and one for distinct modulo 1013.")
    print("Modulo 1009 the gradient matrix of the rotated frame has rank 48 instead of 56.")
    print("Both optimized executions refused.")


if __name__ == "__main__":
    main()
