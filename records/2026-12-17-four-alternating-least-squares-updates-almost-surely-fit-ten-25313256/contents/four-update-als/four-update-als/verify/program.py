"""Generate the fixed register program for the total four-step variant.

All decisions while building the program use dimensions and tape only.
Inputs are numbered from 0 to n**3 - 1, in order T[k][i][j]. Results
are numbered in order of execution. Negative indices name constants.
The only scalar test at evaluation is the one in the total reciprocal.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from operator import add, mul, sub

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def paired(*rows):
    assert rows and all(len(row) == len(rows[0]) for row in rows)
    return zip(*rows)


def transpose(a):
    return [list(row) for row in paired(*a)]


def reciprocal(a):
    return Q(1) / a if a else Q(0)


@dataclass(frozen=True)
class Program:
    n: int
    r: int
    tape: tuple
    constants: tuple
    code: tuple
    outputs: tuple
    # Intermediate pins for independent checks of the three corrections.
    proposals: tuple

    def validate(self):
        bottom = -len(self.constants)
        assert all(isinstance(q, Q) for q in self.constants)
        for pc, (op, a, b) in enumerate(self.code, self.n**3):
            assert op in ("+", "-", "*", "/")
            assert bottom <= a < pc and bottom <= b < pc
            assert op != "/" or a == b
        assert len(self.outputs) == 4 and len(self.proposals) == 3
        for block in self.outputs + self.proposals:
            assert len(block) == 8*self.r - 1
            for col in block:
                assert len(col) == self.n
                assert all(bottom <= a < self.n**3 + len(self.code) for a in col)

    def cost(self):
        return sum(1 + (op == "/") for op, _, _ in self.code)

    def evaluate(self, tensor, intermediate=False):
        self.validate()
        assert len(tensor) == self.n
        assert all(len(a) == self.n and all(len(u) == self.n for u in a) for a in tensor)
        assert all(isinstance(v, (int, Q)) for a in tensor for u in a for v in u)
        reg = [Q(v) for a in tensor for u in a for v in u]
        const = self.constants
        binary = {"+": add, "-": sub, "*": mul}

        def at(i):
            return const[-1-i] if i < 0 else reg[i]

        for op, a, b in self.code:
            reg.append(reciprocal(at(a)) if op == "/" else binary[op](at(a), at(b)))
        pins = self.outputs + self.proposals if intermediate else self.outputs
        return tuple([[at(i) for i in col] for col in block] for block in pins)


class Builder:
    """Row-major matrices of register indices. Literals are rational."""

    def __init__(self, size):
        self.size = size
        self.code = []
        self.constants = {}
        self.zero, self.one = self.q(0), self.q(1)

    def q(self, x):
        assert isinstance(x, (int, Q))
        return self.constants.setdefault(Q(x), -(len(self.constants) + 1))

    def gate(self, op, a, b):
        self.code.append((op, a, b))
        return self.size + len(self.code) - 1

    def inv(self, a):
        return self.gate("/", a, a)

    def minus(self, a, b):
        return self.gate("-", a, b)

    def times(self, a, b):
        return self.gate("*", a, b)

    def total(self, v):
        s = self.zero
        for x in v:
            s = self.gate("+", s, x)
        return s

    def dot(self, v, w):
        return self.total(self.times(x, y) for x, y in paired(v, w))

    def matrix(self, a, b):
        cols = transpose(b)
        return [[self.dot(u, v) for v in cols] for u in a]

    def apply(self, a, x):
        return [self.dot(u, x) for u in a]

    def scale(self, c, a):
        return [[self.times(c, x) for x in u] for u in a]

    def combine(self, a, b, op="+"):
        return [[self.gate(op, x, y) for x, y in paired(u, v)]
                for u, v in paired(a, b)]

    def scan(self, y):
        """Return F for the orthogonal projector Y F Y^t."""
        cols = transpose(y)
        w = range(len(cols))
        f = [[self.zero for _ in w] for _ in w]
        for i, col in enumerate(cols):
            z = self.apply(f, self.apply(cols, col))
            x = [self.minus(self.q(i == j), z[j]) for j in w]
            v = self.apply(y, x)
            inv = self.inv(self.dot(v, v))
            outer = [[self.times(a, b) for b in x] for a in x]
            f = self.combine(f, self.scale(inv, outer))
        return f

    def inverse(self, y):
        """Ordinary Gram inverse if nonsingular. Return zero otherwise."""
        f = self.scan(y)
        test = self.matrix(self.matrix(transpose(y), y), f)
        error = [[self.minus(val, self.q(i == j)) for j, val in enumerate(row)]
                 for i, row in enumerate(test)]
        defect = self.total(self.dot(row, row) for row in error)
        keep = self.minus(self.one, self.times(defect, self.inv(defect)))
        return self.scale(keep, f)

    def solve(self, t, y):
        return self.matrix(self.matrix(t, y), self.inverse(y))

    def product(self, a, b):
        return [[self.times(x, y) for x, y in paired(u, v)] for u in a for v in b]

    def complete(self, t, a, b, x):
        design = self.product(a, b)
        f = self.scan(design)
        rem = self.combine(t, self.matrix(x, transpose(design)), "-")
        return self.combine(x, self.matrix(self.matrix(rem, design), f))

    def mix(self, t, a, b, marks, scale, r):
        n = len(t)
        nodes = [Q(j, 2*r) for j in range(1, 2*r)]
        sol = []
        for node, mark in paired(nodes, transpose(marks)):
            design = self.combine(self.scale(self.q(1-node), a), self.scale(self.q(node), b))
            for row, val in paired(design, mark):
                row[0] = val
            sol.append(self.solve(t, design))
        new = self.scale(self.q(scale), [[x[i][0] for x in sol] for i in range(n)])

        def part(coefs):
            pieces = [self.scale(self.q(scale*c), [[self.zero] + row[1:] for row in x])
                      for x, c in paired(sol, coefs)]
            return [[self.total(d[i][j] for d in pieces) for j in range(r)] for i in range(n)]

        return part([1-v for v in nodes]), part(nodes), new


def build(n, r, tape):
    """Construct all gates without a tensor argument, then freeze their addresses."""
    if not 1 <= r <= n or n < 2 or len(tape) != 3 or any(i not in (0, 1) for i in tape):
        raise ValueError("expected n >= max(2,r), r >= 1 and three bits")
    c = Builder(n**3)
    m = 2*r - 1
    scale, a, b = Q(1, m+4), Q(1, m+2), Q(1, m)
    d = range(n)
    g, h = tape[2], 1 - tape[2]
    w = (n-r)*tape[1]
    t = [[[k*n*n + i*n + j for j in d] for i in d] for k in d]
    gcol = [row[w:w+r] for row in t[g]]
    hcol = [row[w:w+r] for row in t[h]]
    xg = c.scale(c.q((m+3)*scale), gcol)
    xk = c.scale(c.q(scale), gcol)
    xu = c.scale(c.q(scale), hcol)
    xv = c.scale(c.q(scale), c.combine(hcol, gcol, "-"))
    xr = c.scale(c.q(scale), [[c.times(x, c.q(1 if j == 0 else 1 + Q(m, 2)))
                                for j, x in enumerate(row)] for row in hcol])
    xm = [[row[0]] * m for row in xu]

    def pack(*blocks):
        return [[val for mat in blocks for val in mat[i]] for i in d]

    def split(x):
        return [[row[j*r:(j+1)*r] for row in x] for j in range(6)] + [[row[6*r:] for row in x]]

    first = pack(xu, xv, xr, xr, xg, xk, xm)
    tags = [[c.q(i == h)]*(4*r) + [c.q(i == g)]*r + [c.q(i in (g, h))]*r +
            [c.q(i == h)]*m for i in d]
    gt, ht = transpose(t[g]), transpose(t[h])
    yu, yv, ym = c.mix(ht, xu, xv, xm, a, r)
    yr = c.scale(c.q(a), c.solve(ht, xr))
    ys = c.scale(c.q(a), c.solve(c.combine(ht, gt, "-"), xr))
    yg = c.scale(c.q((m+1)*a), c.solve(gt, xg))
    yk = c.scale(c.q(a), c.solve(gt, xk))
    propose_y = pack(yu, yv, yr, ys, yg, yk, ym)
    second = c.complete([[t[k][i][j] for i in d for k in d] for j in d], first, tags, propose_y)
    _, _, yr, ys, yg, _, ym = split(second)
    xr, xs, xm = c.mix(t[h], yr, ys, ym, b, r)
    xg = c.solve(t[g], yg)
    zero = [[c.zero]*r for _ in d]
    propose_x = pack(zero, zero, xr, xs, xg, zero, xm)
    third = c.complete([[t[k][i][j] for j in d for k in d] for i in d], second, tags, propose_x)
    xm = split(third)[-1]
    unfolded = [[v for row in mat for v in row] for mat in t]
    zm = c.solve(unfolded, c.product(xm, ym))
    propose_z = pack(*([zero]*6), zm)
    fourth = c.complete(unfolded, third, second, propose_z)

    def pins(*matrices):
        return tuple(tuple(tuple(col) for col in transpose(mat)) for mat in matrices)

    return Program(n, r, tuple(tape), tuple(c.constants), tuple(c.code),
                   pins(first, second, third, fourth), pins(propose_y, propose_x, propose_z))
