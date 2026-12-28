"""Conditional BSD calibration over Q and two real quadratic fields with SageMath."""

import argparse
from itertools import product
from math import factorial

if not __debug__:
    raise SystemExit("Checks require assertions. Refusing optimized Python.")

from sage.all import (
    AA,
    QQ,
    ZZ,
    EllipticCurve,
    PolynomialRing,
    QuadraticField,
    RealBallField,
    matrix,
)

R = RealBallField(160)
X = PolynomialRing(QQ, "X").gen()

# A fixed capture of the points from PARI 2.19.1 ellrank. It may return other
# points in other builds or runs. The first six models are those of ../ranks.gp.
# Entries give model, points, expected index in the free part, expected order.
CASES = {
    "11a1": ([0, -1, 1, -10, -20], [], 1, 1),
    "37a1": ([0, 0, 1, -1, 0], [(-1, 0)], 3, 1),
    "389a1": ([0, 1, 1, -2, 0], [(-2, 0), (4, 8)], 3, 1),
    "5077a1": ([0, 0, 1, -7, 6], [(-3, 0), (-1, 3), (11, 35)], 3, 1),
    "234446a1": ([1, -1, 0, -79, 289], [(-10, 7), (-9, 19), (-8, 23), (0, 17)], 3, 1),
    "E34": ([0, 0, 0, -(34**2), 0], [(-16, 120), (-2, 48)], 1, 1),
    "571a1": ([0, -1, 1, -929, -10595], [], 1, 4),
    "D7": ([0, 0, 0, 0, -7], [(2, 1)], 1, 1),
    "E1": ([0, 0, 0, -1, 0], [], 1, 1),
    "E1513": ([0, 0, 0, -(1513**2), 0], [(-1225, 31080), (-1088, 34680)], 1, 4),
    "E110057": (
        [0, 0, 0, -(110057**2), 0],
        [(QQ(-2598544) / 25, QQ(1457865396) / 125), (QQ(69239041) / 625, QQ(65826732036) / 15625)],
        1,
        25,
    ),
}

# Replacing the first point by the displayed point produces a basis. The
# coefficient vector gives the original first point in this replacement basis.
REPAIRS = {
    "37a1": ((0, -1), [3]),
    "389a1": ((0, -1), [3, -1]),
    "5077a1": ((2, 0), [-3, -1, 1]),
    "234446a1": ((8, 7), [-3, 1, -1, 1]),
}


def central_coefficient(curve, rank):
    """Enclose L^(r)(1)/r! for a modular E/Q of known rank r, assuming BSD."""
    assert curve.root_number() == (-1) ** rank
    c = 2 * R.pi() / R(curve.conductor()).sqrt()
    # Rank two allows a shorter cutoff thanks to the z^(-2) tail.
    cutoff = 11 if rank == 2 else 24
    zmax = cutoff + 2
    m = ZZ((cutoff / c).upper().ceil())
    assert c * m < zmax
    # Coefficients of log Gamma(1+x), with the linear term added below.
    zeta = [None, None] + [(-1) ** j * R(j).zeta() for j in range(2, rank + 1)]
    # A polynomial over Arb avoids a Python loop over terms at every n.
    k = 72 if rank == 2 else 110
    lower = [R((-1) ** j) / (factorial(j) * (j + 1) ** (rank + 1)) for j in range(k + 1)]
    remainder = R(zmax) ** (k + 1) / factorial(k + 1) / (k + 2) ** (rank + 1)
    assert remainder < R("1e-20")
    polynomial = PolynomialRing(R, "z")(lower)
    euler = R.euler_constant()
    total = R(0)
    for n, a in enumerate(curve.anlist(m, python_ints=True)):
        if not n or not a:
            continue
        z = c * n
        # [x^r] Gamma(1+x) z^(-x). The recurrence is from differentiating exp.
        gamma = [R(1)]
        linear = -z.log() - euler
        for j in range(1, rank + 1):
            coeff = linear * gamma[j - 1]
            for i in range(2, j + 1):
                coeff += zeta[i] * gamma[j - i]
            gamma.append(coeff / j)
        integral = gamma[rank] / z - (-1) ** rank * polynomial(z).add_error(remainder)
        total += a * integral
    z = c * (m + 1)
    tail = 4 * (-z).exp() / (z**rank * (1 - (-c).exp()))
    return (2 * c * total).add_error(tail)


def period(curve):
    """Total real Néron period on the given minimal equation, both components."""
    b2, b4, b6, _ = curve.b_invariants()
    roots = (4 * X**3 + b2 * X**2 + 2 * b4 * X + b6).roots(AA, multiplicities=False)
    if len(roots) == 3:
        a, b, d = sorted(map(R, roots))
        return 2 * R.pi() / (d - a).sqrt().agm((d - b).sqrt())
    assert len(roots) == 1
    e = R(roots[0])
    rho = (3 * e**2 + b2 * e / 2 + R(b4) / 2).sqrt()
    return R.pi() / rho.sqrt().agm(((rho + 3 * e / 2 + R(b2) / 8) / 2).sqrt())


def duplication_bound(curve):
    """Bound |h(x(2P)) - 4h(x(P))| by clearing two Bézout identities."""
    b2, b4, b6, b8 = curve.b_invariants()
    f = X**4 - b4 * X**2 - 2 * b6 * X - b8
    g = 4 * X**3 + b2 * X**2 + 2 * b4 * X + b6
    a = matrix(QQ, [list((h * X**i).padded_list(8)) for h in (f, g) for i in range(4)])
    inverse = a.inverse()
    den = inverse.denominator()
    rows = [den * inverse[i] for i in (0, 7)]
    for d, row in zip((0, 7), rows):
        assert all(u in ZZ for u in row)
        assert sum(row[i] * X ** (i % 4) * (f if i < 4 else g) for i in range(8)) == den * X**d
    return R(max(sum(map(abs, row)) for row in [f.list(), g.list(), *rows])).log()


def regulator(curve, basis, steps=7):
    """Bound the Gram determinant by exact doublings and a telescoping error."""
    if not basis:
        return R(1)
    scale = 4**steps
    error = duplication_bound(curve) / (3 * scale)

    def height(p):
        x = (2**steps * p)[0]
        return (R(max(abs(x.numerator()), x.denominator())).log() / scale).add_error(error)

    n = len(basis)
    gram = matrix(R, n, n)
    for i, p in enumerate(basis):
        gram[i, i] = height(p)
        for j in range(i):
            gram[i, j] = gram[j, i] = (height(p + basis[j]) - gram[i, i] - gram[j, j]) / 2
    result = gram.det()
    assert result > 0
    return result


def unique_positive_integer(x):
    lo, hi = x.lower().ceil(), x.upper().floor()
    if lo != hi or lo <= 0:
        raise ArithmeticError(f"No unique positive integer in {x}")
    return ZZ(lo)


def covers(curve, p, q):
    """Test the three diagonal intersections against E/2E in this field."""
    d = 1513
    torsion = [curve(0), curve(0, 0), curve(d, 0), curve(-d, 0)]
    triples = [(17, 1, 17), (1, 17, 17), (17, 17, 1)]
    solutions = set()
    for i, j, t in product((0, 1), (0, 1), torsion):
        point = i * p + j * q + t
        if point.is_zero():
            delta = [curve.base_field()(1)] * 3
        else:
            x = point[0]
            delta = [x + d, x, x - d]
            if 0 in delta:
                k = delta.index(0)
                delta[k] = delta[(k + 1) % 3] * delta[(k + 2) % 3]
        for b in triples:
            if all((v * r).is_square() for v, r in zip(delta, b)):
                solutions.add(b)
    return solutions


def quadratic_check(d, coords, lead, reg, omega):
    """Check the norm index, an explicit new generator and the BSD quotient over K."""
    K = QuadraticField(d, "a")
    twist = EllipticCurve(K, [-(d**2), 0])
    p, q = [twist(xy) for xy in coords]
    torsion = [twist(0), twist(0, 0), twist(d, 0), twist(-d, 0)]
    kernel = []
    for i, j, t in product((0, 1), (0, 1), torsion):
        point = i * p + j * q + t
        halves = point.division_points(2)
        if halves:
            assert len(halves) == 4 and all(2 * h == point for h in halves)
            kernel.append((i, j, t))
    assert kernel == [(0, 0, twist(0)), (1, 0, twist(-d if d == 1513 else 0, 0))]
    u = K.gen()
    base = EllipticCurve(QQ, [-1, 0])
    curve = base.change_ring(K)
    assert base.rank(proof=True, algorithm="pari", use_database=False) == 0
    assert base.torsion_order() == curve.torsion_order() == 4
    assert base.tamagawa_product() == 2 and curve.tamagawa_product() == 4
    assert K.discriminant() == d and curve.is_global_minimal_model()
    if d == 1513:
        b = curve((37 - u) / 2, 117 - 3 * u)
    else:
        b = curve((1352 - 5 * u) / 961, (260 * u - 70304) / 29791)
    x, y, _ = p + kernel[1][2]
    assert 2 * b == curve(x / d, y / (d * u))
    conjugate = curve(b[0].galois_conjugate(), b[1].galois_conjugate())
    assert b + conjugate == curve(-1 if d == 1513 else 0, 0)
    if d == 1513:
        assert covers(twist, twist(d * b[0], d * u * b[1]), q) == {(17, 17, 1)}
        x1, x2, x3, w = 117 * u / 17, 83 * u / 17, 89, 20
        assert 17 * x1**2 - 17 * x2**2 == 17 * x2**2 - x3**2 == d * w**2
    # The field-summed height doubles on the twist. Divide by the square
    # of the lattice index to use the basis containing b.
    reg_k = 2**2 * reg / len(kernel) ** 2
    omega_k = period(base) ** 2 / R(K.discriminant()).sqrt()
    assert omega_k.overlaps(period(base) * omega)
    lead_k = central_coefficient(base, 0) * lead
    quotient = lead_k * curve.torsion_order() ** 2 / (omega_k * reg_k * curve.tamagawa_product())
    result = unique_positive_integer(quotient)
    print(f"Q(sqrt({d}))  lattice index {len(kernel)}  BSD quotient {quotient}  integer {result}")
    return result


def check(label, mutate=False):
    model, coords, index, order = CASES[label]
    curve = EllipticCurve(model)
    assert curve.is_global_minimal_model()
    points = [curve(xy) for xy in coords]
    rank = curve.rank(proof=True, algorithm="pari", use_database=False)
    assert rank == len(points)
    basis, observed, _ = curve.saturation(points) if points else ([], 1, None)
    assert observed == index, (observed, basis)
    if rank > 1:
        reduced, transform = curve.lll_reduce(basis)
        assert abs(transform.det()) == 1
        assert all(
            sum((transform[i, j] * basis[i] for i in range(rank)), curve.zero()) == reduced[j]
            for j in range(rank)
        )
        basis = reduced
    reg = regulator(curve, basis, steps=8 if rank == 4 else 7)
    lead = central_coefficient(curve, rank)
    omega = period(curve)
    normalized = lead * curve.torsion_order() ** 2 / (omega * curve.tamagawa_product())
    quotient = normalized / reg
    answer = unique_positive_integer(quotient)
    assert answer == order
    if index > 1:
        first, row = REPAIRS[label]
        repaired = [curve(first), *points[1:]]
        assert abs(row[0]) == observed
        assert points[0] == sum((k * p for k, p in zip(row, repaired)), curve.zero())
        raw = regulator(curve, points)
        assert raw.overlaps(index**2 * reg)
        assert normalized / raw < 1
    if label in ("E1513", "E110057"):
        assert curve.tamagawa_product() == 32 and curve.torsion_order() == 4
        assert quadratic_check(ZZ(label[1:]), coords, lead, reg, omega) == answer
    if label == "E1513":
        assert not covers(curve, *points)
        bad = [2 * points[0], points[1]]
        bad_reg = regulator(curve, bad)
        assert bad_reg.overlaps(4 * reg)
        wrong = unique_positive_integer(normalized / bad_reg)
        assert wrong == 1
        if mutate:
            assert wrong == answer, "Ignoring index two changes the inferred order from 4 to 1"
        assert curve.saturation(bad)[1] == 2
    if label == "D7":
        assert 2 * points[0] == curve(32, -181)
        assert 181**2 + 7 == 2**15
    print(
        f"{label:9} rank {rank}  index {index}  L*/(BSD factors) {quotient}  integer {answer}",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mutate", action="store_true", help="deliberately accept an unsaturated basis"
    )
    parser.add_argument("--curve", choices=CASES)
    args = parser.parse_args()
    if args.mutate and args.curve not in (None, "E1513"):
        parser.error("--mutate uses E1513")
    names = ["E1513"] if args.mutate else [args.curve] if args.curve else CASES
    for name in names:
        check(name, args.mutate)
