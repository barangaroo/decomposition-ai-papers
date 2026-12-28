"""Second check by polynomial and square-class linear algebra in Sage."""

from sage.all import GF, QQ, ZZ, EllipticCurve, PolynomialRing, QQbar, matrix

if not __debug__:
    raise SystemExit("Run without -O.")

F = GF(2)
P = PolynomialRing(QQ, "z")
z = P.gen()


def k2(q):
    v = q.valuation(2)
    a = ZZ((q * QQ(2) ** (-v)).numerator() * (q * QQ(2) ** (-v)).denominator()) % 8
    return [v % 2, a in (3, 7), a in (3, 5)]


def check(n, xs, expected):
    n = ZZ(n)
    d = 2 * n
    f = 6 * (z**2 + 4 * d) * (z**2 + d) * (z**2 - 2 * d)
    assert f.is_squarefree() and f.degree() == 6
    a, b = (z**2 + d) / 6, -(z**2 + 4 * d) / (3 * z**2)
    assert f == 1296 * (a**3 - n**2 * a)
    assert 4 * f == 81 * z**6 * (b**3 - b)
    assert a.derivative() * 36 == 12 * z
    assert b.derivative() * (-9 * z**3 / 2) == -12 * d
    # Label the two pairs of fibres by the values of the maps on branch points.
    branches = f.roots(QQbar, multiplicities=False)
    assert len(branches) == 6
    assert sorted((ZZ(a(w)), ZZ(b(w))) for w in branches) == [
        (-n, 0),
        (-n, 0),
        (0, 1),
        (0, 1),
        (n, -1),
        (n, -1),
    ]
    # Independent point counts over F_q and F_{q^2}.
    for q in (5, 7, 11, 13, 19, 23):
        if n % q == 0:
            continue
        for degree in (1, 2):
            k = GF(q**degree, name="w")
            c = 2 * int(k(6).is_square())
            g = f.change_ring(k)
            assert g.is_squarefree()
            for x in k:
                y = g(x)
                c += 1 if not y else 2 * int(y.is_square())
            assert (
                c
                == sum(EllipticCurve(k, [-(m**2), 0]).cardinality() for m in (n, ZZ(1)))
                - k.cardinality()
                - 1
            )
    primes = [2] + n.prime_divisors()
    assert n % 8 == 1 and n.is_squarefree()
    ts = []
    infinite, two, odd = [], [], []
    for m, labels, points in ((n, (-n, 0, n), xs), (1, (0, 1, -1), [])):
        E = EllipticCurve(QQ, [-(m**2), 0])
        for x in list(labels) + points + [QQ(1) / 4]:
            t = [QQ(x - r) for r in labels]
            if 0 in t:
                j = t.index(0)
                t[j] = t[(j + 1) % 3] * t[(j + 2) % 3]
            if x == QQ(1) / 4:
                assert not any(k2(t[0] * t[1] * t[2]))
            else:
                assert E.lift_x(QQ(x))[0] == x
                ts.append(
                    [
                        j
                        for h in t[:2]
                        for j in [h < 0] + [h.valuation(p) % 2 for p in primes]
                    ]
                )
                infinite.append([h < 0 for h in t[:2]])
                if m == n and x in labels:
                    odd.append(t[:2])
            two.append(k2(t[0]) + k2(t[1]))
    assert matrix(F, two).rank() == 6
    assert matrix(F, infinite).rank() == 2
    for p in primes[1:]:
        assert matrix(F, [[x.valuation(p) % 2 for x in row] for row in odd]).rank() == 2
    dim = 2 * (1 + len(primes)) - matrix(F, ts).rank()
    assert 2**dim == expected
    print("n =", n, "rank of local 2-adic image = 6, global quotient dimension =", dim)


check(1, [], 1)
check(1513, [-1225, -1088], 4)
check(110057, [QQ(-2598544) / 25, QQ(69239041) / 625], 4)
