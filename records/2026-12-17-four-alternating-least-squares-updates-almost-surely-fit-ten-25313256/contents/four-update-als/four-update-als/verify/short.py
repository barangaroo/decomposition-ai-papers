"""Three full-mode updates with a residual-dependent first tie.

The solver takes tensor entries T[k][i][j], a rank parameter and an
optional coordinate choice. It uses no generating factors. This is an
exact reference implementation for small examples. The simultaneous
linear system in the first tie is deliberately explicit.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from random import SystemRandom

import als

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


@dataclass(frozen=True)
class Start:
    anchor: int
    g: int
    h: int
    first: int = 0


@dataclass(frozen=True)
class Result:
    history: list
    fallback: int
    exact: bool

    @property
    def factors(self):
        return self.history[-1]


def initial(n, r, start):
    if not 1 <= r <= n:
        raise ValueError("need 1 <= r <= n")
    if start is None:
        bit = SystemRandom().getrandbits
        g = bit(1) if n > 1 else 0
        start = Start((n-1)*bit(1), g, 1-g if n > 1 else 0, (n-1)*bit(1))
    if any(j not in range(n) for j in (start.anchor, start.g, start.h, start.first)):
        raise ValueError("bad coordinate index")
    if r > 1 and start.g == start.h:
        raise ValueError("slice indices must differ")
    m = 2*r-1
    nodes = [Q(i, m+1) for i in range(1, m+1)]
    x = [als.standard(n, start.first)]*m
    y = [als.standard(n, start.anchor)]*m
    g, h = als.standard(n, start.g), als.standard(n, start.h)
    z = [g] if r == 1 else [als.add(g, h, t) for t in nodes]
    return (x, y, z), nodes, start


def unique(rows, rhs, width):
    """Solve an overdetermined system. Require existence and uniqueness."""
    assert len(rows) == len(rhs) and all(len(row) == width for row in rows)
    pivots = als.independent(als.transpose(rows))
    if len(pivots) != width:
        raise als.Singular("dependent selection system")
    vec = als.linear([rows[j] for j in pivots], [[rhs[j]] for j in pivots])
    answer = [item[0] for item in vec]
    if any(als.dot(row, answer) != y for row, y in zip(rows, rhs)):
        raise als.Singular("incompatible selection system")
    return answer


def select(tensor, r, nodes, start, primary):
    """Impose the normal-equation fit and zero secondary error simultaneously."""
    n, m = len(tensor), len(nodes)
    g, h, a = start.g, start.h, start.anchor
    # The first least-squares fit has support on the two selected columns.
    fitted = [[sum(col[i] * t**j for col, t in zip(primary, nodes)) for i in range(n)]
              for j in range(2)]
    assert fitted == [[tensor[k][i][a] for i in range(n)] for k in (g, h)]
    residual = [[Q(row[j]) - (fitted[b][i] if j == a else 0) for j in range(n)]
                for b, k in enumerate((g, h)) for i, row in enumerate(tensor[k])]
    if n == r:
        for row, val in zip(residual, fitted[0]+fitted[1]):
            row.append(val)
    cols = als.independent(residual)
    rank = len(cols)
    # Unknowns are the n*m entries of X, then one column of L for
    # each adjacent pair of powers. R has been reduced to a column basis.
    width = n*m + (m-1)*rank
    rows, rhs = [], []
    powers = [[t**j for t in nodes] for j in range(m)]

    def equation(i, power):
        row = [Q(0)]*width
        row[m*i:m*(i+1)] = powers[power]
        return row

    for j in (0, 1):
        for i in range(n):
            rows.append(equation(i, j))
            rhs.append(fitted[j][i])
    for j in range(m-1):
        for s, col in enumerate(residual):
            row = equation(s % n, j + s//n)
            for l, idx in enumerate(cols):
                row[n*m+j*rank+l] = -col[idx]
            rows.append(row)
            rhs.append(Q(0))
    sol = unique(rows, rhs, width)
    return [[sol[m*i+j] for i in range(n)] for j in range(m)]


def fit(tensor, r, start=None):
    n = len(tensor)
    if any(len(s) != n or any(len(row) != n for row in s) for s in tensor):
        raise ValueError("expected a cubic tensor")
    if any(not isinstance(x, (int, Q)) for s in tensor for row in s for x in row):
        raise TypeError("supply integers or fractions")
    factors, nodes, start = initial(n, r, start)
    history = [factors]
    for mode in range(3):
        gram, rhs = als.normal_data(tensor, factors, mode)
        pivots = als.independent(gram)
        ordinary = als.basic(gram, rhs, pivots)
        assert als.normal(gram, rhs, ordinary)
        try:
            if r == 1:
                selected = ordinary
            elif mode == 0:
                selected = select(tensor, r, nodes, start, ordinary)
            elif mode == 1:
                space = [{i: t**j for i, t in enumerate(nodes)} for j in range(r)]
                selected = als.basic(gram, rhs, space)
                x, _, _ = factors
                for power, k in enumerate((start.g, start.h)):
                    for i in range(n):
                        for j in range(n):
                            if sum(u[i]*v[j]*t**power for u, v, t in zip(x, selected, nodes)) != tensor[k][i][j]:
                                raise als.Singular("the two slices do not fit")
            else:
                selected = ordinary
                if len(pivots) != len(nodes) or not als.reproduces(tensor, (*factors[:2], selected)):
                    raise als.Singular("final design failed")
            assert als.normal(gram, rhs, selected)
        except als.Singular:
            state = tuple(ordinary if j == mode else old for j, old in enumerate(factors))
            history.append(state)
            return Result(history, mode+1, als.reproduces(tensor, state))
        factors = tuple(selected if j == mode else old for j, old in enumerate(factors))
        history.append(factors)
    return Result(history, 0, als.reproduces(tensor, factors))
