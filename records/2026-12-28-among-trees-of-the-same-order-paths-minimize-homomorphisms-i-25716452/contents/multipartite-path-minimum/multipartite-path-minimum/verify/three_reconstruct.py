"""Second sign checker. FLINT fraction field on the sorted gaps from the start.

Use values at +1 and -1, actual gluing operations, and a zero-gain boundary
for the exterior. This program does not read any data from signs.py.
"""
import sys
from itertools import product
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

field = fmpz_mpoly_ctx.get(("x", "y"))
x, y = field.gens()
one = field.constant(1)


class F:
    """Reduced rational functions of x and y, with positive leading denominator."""

    def __init__(self, n, d=one):
        n = field.constant(n) if type(n) is int else n
        d = field.constant(d) if type(d) is int else d
        assert d
        g = n.gcd(d)
        if d.coeffs()[0] < 0:
            g = -g
        self.n = n//g
        self.d = d//g

    def __add__(self, b):
        if type(b) is int:
            return F(self.n+b*self.d, self.d)
        return F(self.n*b.d+b.n*self.d, self.d*b.d)

    __radd__ = __add__

    def __neg__(self):
        return F(-self.n, self.d)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return (-self)+b

    def __mul__(self, b):
        if type(b) is int:
            return F(self.n*b, self.d)
        return F(self.n*b.n, self.d*b.d)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int:
            return F(self.n, self.d*b)
        return F(self.n*b.d, self.d*b.n)

    def __rtruediv__(self, b):
        return F(self.d*b, self.n)


large, small = F(1+x), F(1, 1+x+y)
B = large+1/large
mu = ((B+2)/2, (B-2)/2)
N = B*(B-small)-2
count = 0
terms = 0
named = {}


def check(q, label):
    global count, terms
    assert min(q.d.coeffs()) > 0 and q.d(0, 0) > 0, q.d
    assert not q.n or min(q.n.coeffs()) > 0, q.n
    count += 1
    terms += len(q.n.coeffs())
    # Named coverage: tests, nonzero coefficients, identically zero entries, and the exact value of every
    # tested rational function at x=2, y=3, in order.
    c, n, z, vals = named.get(label, (0, 0, 0, []))
    named[label] = (c + 1, n + len(q.n.coeffs()), z + (not q.n), vals + [(int(q.n(2, 3)), int(q.d(2, 3)))])


def fingerprint(values):
    import hashlib
    return hashlib.sha256(repr(values).encode()).hexdigest()[:16]


EXPECTED = {
    "terminal base": (18, 352, 7, "46c9b49d3dd86418"),
    "terminal merge": (27, 1312, 0, "bf2dd6887f14a7e0"),
    "short double arms": (2, 82, 0, "ad9c148df7977c0e"),
    "two edges": (90, 2957, 0, "e1b6f90e81be4418"),
}


def agree(q, z):
    assert not (q-z).n


def glue(*vectors):
    from math import prod
    return tuple(prod(c) for c in zip(*vectors))


def join(V):
    h, pos, neg = V
    return mu[0]*pos+mu[1]*neg, small*h+pos, small*h-neg


def weight(*vectors):
    h, a, b = glue(*vectors)
    return h*small+mu[0]*a+mu[1]*b


def triple(h, p, q):
    return F(0)+h, F(0)+p+q, F(0)+p-q


def dual(V):
    # Fulfil the two test equalities at the singleton and the h ray.
    H, P, Q = V
    v = (mu[0]*P+mu[1]*Q)/B
    slope = (H-v)/(B-small-2/B)
    a = H-slope*B
    Z = tuple(N*(a+slope*r) for r in P1)
    agree(Z[0], N*H)
    agree(weight(Z), N*weight(V))
    return Z


unit = triple(1, 1, 0)
P1 = join(unit)
P2 = join(P1)
P3 = join(P2)
P4 = join(P3)
E = triple(1, 0, 0)
basis = [E, unit, triple(B-small, 0, 1)]
for V in [E, triple(0, 1, 0), triple(0, 0, 1)]:
    for a, b, c in zip(join(join(join(V))), join(V), V):
        agree(a, (1+B*small)*b+2*small*c)


def first():
    for Y in (unit, P1, P2):
        for U in (unit, P1, P2):
            check(weight(Y, dual(join(U)))-N*weight(Y, join(U)), "terminal base")
        for I, J, T, rest in ((P1, P1, P2, unit),
                               (P1, P2, P3, unit), (P2, P2, P4, P2)):
            check(weight(Y, dual(join(glue(I, J))))-N*weight(Y, join(T)), "terminal base")
            for A in basis:
                first = dual(join(glue(A, rest, I, J)))
                second = dual(join(glue(A, rest, T)))
                check(weight(Y, first)-weight(Y, second), "terminal merge")
    for U in (glue(P2, P2), glue(P2, P2, P2)):
        H, P, Q = join(U)
        check(B*H-mu[0]*P-mu[1]*Q, "short double arms")


def second(mutate):
    def test(arm, A, eta, mid, i):
        # E=1. The two extremes have y-component respectively 0 and 1/2.
        R = triple(eta, (1-mid)/B, mid/2)
        # Determine the h value by equality in the exterior threshold,
        # independently of the expanded transfer inequality.
        def margin(X):
            H, P, Q = glue(R, join(X))
            return small*H-(B*(P+Q)/4+(P-Q)/2)
        Y = triple(0, int(i == 1), int(i == 2))
        boundary = -margin(Y)/margin(E)
        X = triple(boundary, int(i == 1), int(i == 2))
        agree(margin(X), F(0))
        before = weight(join(X), R, join(glue(A, arm)))
        after = weight(join(glue(X, arm)), R, join(A))
        return (before-after)*2/(small*(arm[1]-arm[2]))

    for arm, required in ((P1, P1), (P2, P1), (P2, glue(P2, P2, P2))):
        for T, eta in product(basis, (F(0), 1/B)):
            for i in (1, 2):
                vals = [test(arm, glue(T, required), eta, F(j, 4), i)
                        for j in range(5)]
                check(vals[0], "two edges")
                check(vals[4], "two edges")
                if i == 2:
                    for j in (1, 2, 3):
                        agree(4*vals[j], (4-j)*vals[0]+j*vals[4])
                else:
                    middle = (4*vals[2]-vals[0]-vals[4])/2
                    for j in (1, 3):
                        agree(16*vals[j], (4-j)**2*vals[0]+2*j*(4-j)*middle+j*j*vals[4])
                    check(-middle if mutate else middle, "two edges")


def extra():
    # Two opposite length-two arms. Evaluate the two rewired trees directly.
    rays = [unit, triple(B/2, 0, 1), E]
    for U, V in product(rays, repeat=2):
        old = weight(glue(P2, U), join(glue(P2, V)))
        alt = weight(glue(P4, U), join(V))+weight(U, join(glue(P4, V)))
        check((2*old-alt)/small, "extra")


if __name__ == "__main__":
    first()
    assert count == 47
    print("terminal evaluations", count, "nonzero coefficients", terms)
    second("--mutate" in sys.argv)
    assert count == 137
    got = {k: (c, n, z, fingerprint(v)) for k, (c, n, z, v) in named.items()}
    assert got == EXPECTED, got
    for k, (c, n, z, _) in got.items():
        print(k, "tests", c, "nonzero coefficients", n, "identically zero", z)
    print("all sign tests", count, "nonzero coefficients", terms)
    extra()
    assert count == 146
    print("additional gluing checks", count-137)
