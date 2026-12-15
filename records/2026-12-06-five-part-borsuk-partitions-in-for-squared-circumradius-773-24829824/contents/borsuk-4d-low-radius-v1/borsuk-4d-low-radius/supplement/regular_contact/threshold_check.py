"""Exact finite arithmetic for the sharp scaled regular-contact ball cutoff."""
from fractions import Fraction as F


def box_vertex(upper, lower):
    k = min(4, (5*lower) // (lower+upper))
    fifth = (4-k)*lower - k*upper
    assert -lower <= fifth <= upper
    return k, k*upper**2 + (4-k)*lower**2 + fifth**2


def verify():
    def polynomial(r):
        return 100*r*r - 185*r + 49

    a, z = F(32,100), F(321,1000)
    assert polynomial(a) > 0 > polynomial(z)
    assert 4*z*F(19,10)**2 < 5 < 4*a*2**2
    # At r*, the squared equality for L(r*,3/10) = 3/4
    # expands to this exact multiple of the characteristic polynomial.
    for r in (0, 1, 2):
        assert 5*(F(7,10)-r)**2 - 4*r*F(3,4)**2 == polynomial(r)/F(20)
    for q, sign in [(F(24,100),1), (F(245,1000),-1)]:
        upper = 5*q-1
        for slope in (F(19,10), F(2)):
            lower = F(3,4)+slope*(F(3,10)-q)
            assert sign*(lower-4*upper) > 0
    assert 20*F(225,1000)**2 < 25*F(24,100)/4
    assert box_vertex(F(1,2),F(3,4))[1] == 25*F(3,10)/4
    upper = 5*z-1
    for slope in (F(19,10), F(2)):
        lower = F(3,4)+slope*(F(3,10)-z)
        assert upper < lower < F(711,1000)
    k, value = box_vertex(upper,F(711,1000))
    assert k == 2 and value < 25*z/4

    bins = [(712,2,125736), (662,2,200236), (614,2,172024), (567,2,47366),
            (522,1,197392), (478,1,531892), (436,1,774048), (394,1,938668)]
    for j, (rounded, expected_k, margin) in enumerate(bins,32):
        q = F(j,100)
        lower = F(rounded,1000)
        assert 4*q*lower**2 >= 5*(1-2*q)**2
        k, value = box_vertex(5*F(j+1,100)-1, lower)
        assert k == expected_k and (25*q/4-value)*10**6 == margin > 0
    # sqrt(3/10) > .5465 gives ||y||² < .21 and 1/sqrt(3/10)-1 < .83.
    bound = F(5465,10000)
    assert bound**2 < F(3,10)
    assert (1-bound)**2 < F(21,100) and 1/bound-1 < F(83,100)
    assert F(321,5000) * F(83,100)**2 < (F(3,4)-F(21,100)-z)**2
    print("Passed the support switches, all eight exact margins, and the obstruction checks.")


if __name__ == "__main__":
    verify()
