#!/usr/bin/env python3
"""Independent check of the length-13 bilinear algorithm for F_{5^6} over F_5.

Reads a JSON file with m (coefficients of t^0..t^6), forms a[r], b[r] (coordinates in the basis
1, t, ..., t^5) and vectors c[r]. Checks, exactly modulo 5:
  1. m is monic of degree 6 and irreducible over F_5 (no factor of degree 1, 2 or 3: every
     monic polynomial of degree <= 3 is tried by long division);
  2. there are 13 terms, a[r] = b[r] for all r (symmetric algorithm);
  3. for all 36 pairs of basis vectors (t^i, t^j): sum_r a[r]_i b[r]_j c[r] = t^(i+j) mod m.
By bilinearity, 3 proves x*y = sum_r a[r](x) b[r](y) c[r] for all x, y in F_{5^6}.
Exits with status 1 on any failure. Shares no code with build_rank13.py.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import itertools, json, sys

P = 5
def reduce_mod(coeffs, mod):
    c = [v % P for v in coeffs]
    d = len(mod) - 1
    for k in range(len(c) - 1, d - 1, -1):
        q = c[k]
        if q:
            for i in range(d + 1):
                c[k - d + i] = (c[k - d + i] - q * mod[i]) % P
    return c[:d] + [0] * max(0, d - len(c))

def main(path):
    J = json.load(open(path))
    m = J["m"]; a = J["a"]; b = J["b"]; c = J["c"]
    assert len(m) == 7 and m[6] % P == 1, "m must be monic of degree 6"
    for deg in (1, 2, 3):
        for low in itertools.product(range(P), repeat=deg):
            g = list(low) + [1]
            assert any(reduce_mod(m, g)), f"m has a factor {g}"
    assert len(a) == len(b) == len(c) == 13, "expected 13 terms"
    assert all(len(v) == 6 for v in a + b + c)
    assert a == b, "algorithm is not symmetric"
    for i in range(6):
        for j in range(6):
            lhs = [sum(a[r][i] * b[r][j] * c[r][k] for r in range(13)) % P for k in range(6)]
            mono = [0] * (i + j) + [1]
            rhs = reduce_mod(mono, m) if i + j >= 6 else mono + [0] * (6 - len(mono))
            assert lhs == rhs, f"basis product t^{i} t^{j} wrong: {lhs} != {rhs}"
    print("OK: m irreducible; 13 symmetric terms; all 36 basis products of F_{5^6} reproduced exactly")

if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except AssertionError as e:
        print("FAIL:", e); sys.exit(1)
