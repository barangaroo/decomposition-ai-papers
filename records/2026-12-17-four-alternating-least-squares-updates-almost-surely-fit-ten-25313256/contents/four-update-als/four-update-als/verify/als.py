"""Exact full-mode ALS using Python's standard library.

The tensor is supplied as slices T[k][i][j]. Each of the three factors
is a list of columns. A call takes only T, the rank parameter and an
input-independent start. No true component or matrix pencil is required.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from random import SystemRandom

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


class Singular(ValueError):
    """The proposed design columns were dependent."""


@dataclass(frozen=True)
class Frames:
    first: list
    second: list
    g: list
    h: list


@dataclass(frozen=True)
class Step:
    mode: int
    bases: list
    retain: tuple = ()


@dataclass(frozen=True)
class Run:
    factors: tuple
    history: list
    exact: bool
    fallback: int
    basic_solves: int


def dot(x, y):
    return sum((a * b for a, b in zip(x, y) if a and b), Q(0))


def add(x, y, b=1):
    return [u + b * v for u, v in zip(x, y)]


def transpose(a):
    return [list(x) for x in zip(*a)]


def gram(a):
    return [[dot(x, y) for y in a] for x in a]


def linear(a, b):
    """Solve a square system with a matrix right-hand side."""
    n = len(a)
    z = [row[:] + rhs[:] for row, rhs in zip(a, b)]
    for j in range(n):
        p = next((i for i in range(j, n) if z[i][j]), None)
        if p is None:
            raise Singular("dependent basis")
        z[p], z[j] = z[j], z[p]
        pivot = Q(z[j][j])
        z[j] = [x / pivot for x in z[j]]
        for i in range(n):
            if i != j and z[i][j]:
                z[i] = add(z[i], z[j], -z[i][j])
    return [row[n:] for row in z]


def independent(a):
    """Lexicographic column basis by forward elimination."""
    a = [row[:] for row in a]
    chosen = []
    for j in range(len(a[0])):
        i = len(chosen)
        p = next((s for s in range(i, len(a)) if a[s][j]), None)
        if p is None:
            continue
        a[p], a[i] = a[i], a[p]
        for s in range(i + 1, len(a)):
            if a[s][j]:
                a[s] = add(a[s], a[i], -Q(a[s][j]) / a[i][j])
        chosen.append(j)
    return chosen


def standard(n, j):
    return [Q(i == j) for i in range(n)]


def coordinate(n, r, bits=None):
    """Three independent coins choose the first two frames and the slice order."""
    if not 1 <= r <= n or n < 2:
        raise ValueError("need 1 <= r <= n and n >= 2")
    if bits is None:
        rng = SystemRandom()
        bits = [rng.getrandbits(1) for _ in range(3)]
    if len(bits) != 3 or any(b not in (0, 1) for b in bits):
        raise ValueError("expected three bits")

    def axes(bit):
        return [standard(n, i + (n - r) * bit) for i in range(r)]

    return Frames(axes(bits[0]), axes(bits[1]), standard(n, bits[2]), standard(n, 1 - bits[2]))


def dual(cols):
    """Return the columns of the dual frame, keeping column-list storage."""
    return linear(gram(cols), cols)


def grid(n, r, rng=None):
    """Use the finite-grid initializer for a fixed tensor."""
    rng = SystemRandom() if rng is None else rng
    initial = coordinate(n, r, (rng.getrandbits(1), 0, 0))
    bits = (56 * r * r - 1).bit_length()

    def draw(d):
        return [[Q(1 + rng.getrandbits(bits)) for _ in range(n)] for _ in range(d)]

    omega, gamma = draw(r), draw(2)
    try:
        return Frames(initial.first, dual(omega), *dual(gamma))
    except Singular:
        return initial


def groups(r, count):
    return [list(range(r * i, r * (i + 1))) for i in range(count)]


def schedule(r, frames, method="four"):
    """Each basis row is a slot index or a sparse linear combination of slots."""
    if method not in ("four", "plain"):
        raise ValueError("expected four or plain")
    count = 6 if method == "four" else 4
    m = 2 * r - 1
    width = count * r + m
    marks = list(range(count * r, width))
    nodes = {j: Q(i, m + 1) for i, j in enumerate(marks, 1)}
    g, h = frames.g, frames.h
    tags = [h] * ((count - 2) * r) + [g] * r + [add(g, h)] * r
    x = frames.first * count + [frames.first[0]] * m
    y = frames.second * count + [frames.second[0]] * m
    if method == "four":
        u, v, a, b, j, k = groups(r, 6)
        tags += [h] * m

        def mixed(p, q):
            out = []
            for i in marks:
                t = nodes[i]
                pairs = [{l: 1 - t, s: t} for l, s in zip(p[1:], q[1:])]
                out.append((1, [i] + pairs + j))
            return out

        first = [(2, u + j), (2, v + k), (2, a + j), (2, b + j)]
        first += [(1, [i] + w[1:] + j) for i in marks for w in (a, b)]
        second = [(1, a + j), (1, b + k)] + mixed(u, v)
        steps = [Step(0, first), Step(1, second), Step(0, mixed(a, b))]
    else:
        p, q, j, k = groups(r, 4)
        tags += [add(g, h, nodes[i]) for i in marks]
        initial = [(1, a + [i] + b[1:]) for a in (p, q) for b in (j, k)
                   for i in [j[0], k[0]] + marks]

        def ordinary(t, s, weight=Q(1)):
            return [(weight * (1 - t) / 2, p + j), (weight * t / 2, p + k),
                    (weight * (1 - s) / 2, q + j), (weight * s / 2, q + k)]

        s = Q(1, 2)
        steps = [Step(0, initial), Step(1, initial), Step(0, ordinary(s, s))]
        for i in marks:
            t = nodes[i]
            steps.append(Step(1, ordinary(t, s), tuple(marks)))
            other = tuple(d for d in marks if d != i)
            for mode, a in enumerate((p, q)):
                plus = [(Q(1, 4), [i] + a[1:] + j)]
                steps.append(Step(mode, ordinary(t, t, Q(3, 4)) + plus, other))
            s = t
            if i != marks[-1]:
                steps.append(Step(0, ordinary(s, s), tuple(marks)))
    steps.append(Step(2, [(1, marks)]))
    return (x, y, tags), steps


def unfold(tensor, mode):
    """Rows contain the mode fibers indexed by the other two coordinates."""
    n = range(len(tensor))
    if mode == 0:
        return [[tensor[k][i][j] for i in n] for j in n for k in n]
    if mode == 1:
        return [[tensor[k][i][j] for j in n] for i in n for k in n]
    return [[tensor[k][i][j] for k in n] for i in n for j in n]


def normal_data(tensor, factors, mode):
    """Gram matrix and cross-products of the complete mode design."""
    y, z = (factors[i] for i in range(3) if i != mode)
    gy, gz = gram(y), gram(z)
    matrix = [[a * b for a, b in zip(u, v)] for u, v in zip(gy, gz)]
    rows = transpose(unfold(tensor, mode))
    rhs = []
    for u, v in zip(y, z):
        design = [a * b for a in u for b in v]
        rhs.append([dot(design, row) for row in rows])
    return matrix, rhs


def basic(matrix, rhs, support):
    """Normal-equation solve on the selected columns, lifted to all slots."""
    rows = [{s: Q(1)} if isinstance(s, int) else s for s in support]
    n = len(rhs[0])
    out = [[Q(0)] * n for _ in matrix]
    if not rows:
        return out
    small = [[sum(x * y * matrix[i][j] for i, x in l.items() for j, y in r.items())
              for r in rows] for l in rows]
    data = [[sum(x * rhs[i][j] for i, x in l.items()) for j in range(n)] for l in rows]
    for row, solution in zip(rows, linear(small, data)):
        for slot, weight in row.items():
            out[slot] = add(out[slot], solution, weight)
    return out


def normal(matrix, rhs, proposed):
    """All columns, including zeros and retained columns, enter this check."""
    cols = transpose(proposed)
    return all(dot(row, v) == target for row, data in zip(matrix, rhs)
               for v, target in zip(cols, data))


def update(tensor, factors, step):
    mode = step.mode
    matrix, rhs = normal_data(tensor, factors, mode)
    pivots = independent(matrix)
    first = [[Q(0)] * len(tensor) for _ in matrix]
    reduced = [row[:] for row in rhs]
    for j in step.retain:
        first[j] = factors[mode][j]
        for row, data in enumerate(reduced):
            reduced[row] = add(data, first[j], -matrix[row][j])
    scale = Q(sum(w for w, _ in step.bases))
    assert scale > 0 and all(w > 0 for w, _ in step.bases)
    count = 0
    try:
        for weight, support in step.bases:
            if mode != 2 and len(pivots) != len(support):
                raise Singular("the support does not span")
            lifted = basic(matrix, reduced, support)
            count += 1
            assert mode == 2 or normal(matrix, reduced, lifted)
            first = [add(col, term, weight / scale) for col, term in zip(first, lifted)]
        new = tuple(first if i == mode else old for i, old in enumerate(factors))
        if mode == 2 and not reproduces(tensor, new):
            raise Singular("last basis cannot fit every slice")
        assert normal(matrix, rhs, first)
        return new, False, count
    except Singular:
        fallback = basic(matrix, rhs, pivots)
        assert normal(matrix, rhs, fallback)
        return tuple(fallback if i == mode else old for i, old in enumerate(factors)), True, count


def reproduces(tensor, factors):
    x, y, z = factors
    if not len(x) == len(y) == len(z):
        return False
    n = range(len(tensor))
    return all(sum(a[i] * b[j] * c[k] for a, b, c in zip(x, y, z)
                   if a[i] and b[j] and c[k]) == tensor[k][i][j]
               for k in n for i in n for j in n)


def fit(tensor, r, frames=None, method="four", trace=False):
    """Run the specified schedule once. A positive fallback index flags an exception."""
    n = len(tensor)
    if not 1 <= r <= n or n < 2:
        raise ValueError("need 1 <= r <= n and n >= 2")
    if any(len(s) != n or any(len(row) != n for row in s) for s in tensor):
        raise ValueError("expected a cubic array")
    if any(not isinstance(x, (int, Q)) for s in tensor for row in s for x in row):
        raise TypeError("expected exact integer or Fraction tensor entries")
    frames = coordinate(n, r) if frames is None else frames
    if len(frames.first) != r or len(frames.second) != r:
        raise ValueError("wrong number of initial frame columns")
    vectors = frames.first + frames.second + [frames.g, frames.h]
    if any(len(v) != n or any(not isinstance(x, (int, Q)) for x in v) for v in vectors):
        raise ValueError("expected exact length-n initial columns")
    factors, steps = schedule(r, frames, method)
    history = [factors] if trace else []
    count, fallback = 0, 0
    for number, step in enumerate(steps, 1):
        factors, failed, solves = update(tensor, factors, step)
        count += solves
        if trace:
            history.append(factors)
        if failed:
            fallback = number
            break
    return Run(factors, history, reproduces(tensor, factors), fallback, count)
