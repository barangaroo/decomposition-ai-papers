"""Test every unit twist up to precision 5³ and representative larger precisions."""
from build_f5 import schemes


def tensor_check(terms, twist, modulus):
    """Check all input monomial products with polynomial wraparound."""
    assert len(terms) == 14
    for i in range(7):
        for j in range(7):
            output = [sum(a[i]*a[j]*w[k] for a,w in terms) % modulus for k in range(7)]
            expected = [0]*7
            expected[(i+j) % 7] = (1 if i+j < 7 else twist) % modulus
            assert output == expected


def packed_check(terms, twist, modulus):
    """Encode the symbolic three-way tensor with enough bits to preclude carries."""
    width = (14*(modulus-1)**3).bit_length()
    mask = (1 << width)-1

    def form(a, stride):
        return sum(v << (i*stride*width) for i,v in enumerate(a))

    tensor = sum(form(a,1)*form(a,7)*form(w,49) for a,w in terms)
    for k in range(7):
        for j in range(7):
            for i in range(7):
                expected = int(i+j==k) + twist*int(i+j==k+7)
                assert (tensor & mask) % modulus == expected % modulus
                tensor >>= width
    assert tensor == 0


if __name__ == '__main__':
    for h in [1,2,3,6,12]:
        modulus = 5**h
        twists = ([v for v in range(modulus) if v%5] if h <= 3 else
                  [1,2,modulus-1,modulus-3,5**(h-1)+1,5**(h-1)+2])
        formulas = schemes(h, twists)
        for twist, terms in formulas.items():
            tensor_check(terms, twist, modulus)
            packed_check(terms, twist, modulus)
        print(f"h={h}: both tensor checks passed for {len(twists)} unit twists")
