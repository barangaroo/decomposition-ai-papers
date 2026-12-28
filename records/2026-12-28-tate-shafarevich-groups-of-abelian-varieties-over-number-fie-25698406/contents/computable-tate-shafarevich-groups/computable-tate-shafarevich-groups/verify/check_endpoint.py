"""Independent inequalities for all admissible real parameters, via real closed fields.

No imports of the proposed algorithm or first test. The proofs are elementary
polynomial implications, also written out in Appendix E of the paper.
"""

from z3 import And, Not, Q, Reals, SolverFor, sat, unsat

if not __debug__:
    raise SystemExit("Assertions required. Refusing -O.")


def prove(name, premises, conclusion, expected=unsat):
    solver = SolverFor("QF_NRA")
    solver.set(timeout=5000)
    solver.add(*premises, Not(conclusion))
    result = solver.check()
    assert result == expected, (name, result, solver.model() if result == sat else "")
    print(name, "counterexample" if result == sat else "proved")


g, a, c, b, j, mesh = Reals("g a c b j mesh")
scale = [g >= 1, a == 1000 * (g + 1), c == 10000 * a, b == 10 * c, j * g == 1]
prove(
    "arithmetic and transfer exponents",
    scale,
    And(
        a > 600 * g + 204,
        201 - 2 * b < 0,
        1 + 2 * 30001 - 2 * b < -b / 2,
        a + c - b / 2 < 0,
        c - 2 * b + 200 * a < 0,
        200 * a - c / 2 < -1000 * a,
        20 * a > 2 * 8 * a,
        80 * a > 2 * 21 * a,
        180 * a > 2 * 80 * a,
        17 * a - 21 * a < 0,
    ),
)
# Squaring d_F costs twice its exponent. The old 1/g^2 term is retained.
budget = Q(3, 5) - Q(9, 50) * j
transport = And(
    mesh - j * j / 200 - j / 100 >= Q(7, 200) * j,
    2 * mesh < budget,
    2 * mesh + Q(3, 5) - Q(2, 5) * j < budget,
    budget + Q(2, 5) - 1 < -j / 6,
)
prove("coarse budget", scale + [20 * mesh == j], transport)
prove("corrupted mesh", scale + [8 * mesh == j], transport, sat)

# Packing count comparison after substituting x=1/P.
x, y = Reals("x y")
prove(
    "finite packing",
    [x > 0, 100 * x <= 1],
    And(
        1 + 2 * x**2 < (1 - x) ** 2 * (1 + 3 * x),
        (2 + 10 * x) * (1 - x) > 2 * (1 + x**2) * (1 + 3 * x),
        4 * x**2 + 2 * (1 + 3 * x) * (1 + x) * (1 + 2 * x**2) < 2 + 10 * x,
    ),
)
# U is inverse signal. I=|I| and w=sqrt(k). A positive lower bound
# on P gives a charge penalty of at most 2/P.
u, k, w, f, size, p = Reals("u k w f size p")
prove(
    "signal",
    [w >= 1, k == w**2, f >= 1, size >= 1, u == 25 * f * size * k, p >= 16 * u],
    p * (9 * u - 200 * f * size * w) >= 400 * f * size * w * u,
)
# Scale each cost term by R. x=R*P^(-1/(6g)), y=R*L^(-1/8),
# z=R/P. Replacing R*P^-100 by z and the conditioned exponent
# by -1/(6g) is monotone for P >= 1.
bc, bs, z = Reals("bc bs z")
prove(
    "weighted step budget",
    [
        bc >= 1,
        bs >= 1,
        size >= 1,
        x > 0,
        32 * (bc + 1) * x <= 1,
        y > 0,
        (bs + 1) * y <= 1,
        z > 0,
        z < 1,
    ],
    (32 * bc * x + z) * 5 * size + bs * y + size * z < 20 * size,
)
# Multiply the terminal inequality by U. Variables record the normalized
# terms, avoiding divisions and transcendental functions.
root, tail, fee, rankroot, cutoff, r, eps = Reals("root tail fee rankroot cutoff r eps")
prove(
    "terminal slack",
    [
        u >= 1,
        k >= 1,
        rankroot > 0,
        rankroot**2 > 64 * u**2,
        root * rankroot <= 2 * u,
        cutoff > 32 * k * u,
        tail * cutoff <= 4 * k * u,
        r == 32 * u * k * cutoff,
        eps >= 0,
        eps * r < 4,
        fee == u * k * cutoff * eps,
    ],
    1 - root - tail - fee > Q(1, 2),
)
d, p3 = Reals("d p3")
prove(
    "incompatible increments",
    [g >= 1, k >= 1, u >= 1, p3 > 400 * g * k * u, d * p3 <= 1],
    d * 400 * g * k * u < 1,
)
