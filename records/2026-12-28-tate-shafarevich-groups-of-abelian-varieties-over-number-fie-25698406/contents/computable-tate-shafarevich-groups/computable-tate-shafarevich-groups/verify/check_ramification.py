"""Independent global calculation in Sage, using maximal orders."""

from sage.all import QQ, NumberField, PolynomialRing, pari

if not __debug__:
    raise SystemExit("Refusing -O.")

x = PolynomialRing(QQ, "x").gen()
for base in (True, False):
    polynomial = x**2 + x + 1
    for n in () if base else (36, 45):
        options = pari(polynomial).polcompositum(pari(x**3 - n))
        assert len(options) == 1
        polynomial = x.parent()(options[0])
    assert polynomial.is_irreducible()
    H = NumberField(polynomial, "a")
    assert H.degree() == (2 if base else 18)
    assert abs(H.discriminant()) == (3 if base else 2**12 * 3**33 * 5**12)
    for q, e in zip((2, 3, 5, 7), (1, 2, 1, 1) if base else (3, 6, 3, 1)):
        assert {P.ramification_index() for P in H.primes_above(q)} == {e}
    print(H.degree(), H.discriminant().factor())
