"""Independent exact check of the two statements added in version 2.

1. Proposition (explicit symmetric algorithm): the 13 triples (a_r, b_r, c_r) in
   data/f5_6_upper/rank13_f5_6.json satisfy, for all x, y in F_{5^6} = F_5[t]/(m(t)),
       x * y = sum_r a_r(x) b_r(y) c_r ,
   with a_r = b_r (symmetric). By bilinearity it suffices to check the 36 products of
   basis elements t^i * t^j (0 <= i, j <= 5). We also check that m is irreducible over F_5,
   that the curve y^2 = x^3 + 3x has 10 rational points over F_5, that the point P lies on
   the curve and that x(P) generates F_{5^6}, and that the point R lies on the curve over F_25
   and is not defined over F_5.

2. Corollary (binary polynomial product): multiplication in F_{2^8} is the product of two
   binary polynomials of degree <= 7 followed by reduction modulo an irreducible octic m.
   So any decomposition of the polynomial product of length R yields one of F_{2^8} of the
   same length, and rank(P_8) >= mu_2(8) >= 22. The program checks the two facts the
   argument uses on concrete data: m = x^8+x^4+x^3+x+1 is irreducible over F_2, and the
   reduction of a decomposition of the polynomial product (Karatsuba, length 27, built here)
   is a decomposition of multiplication in F_{2^8}, verified on all 64 basis products.

Written from the statements in the paper only; shares no code with the programs that built
the algorithm. Pure Python standard library, exact integer arithmetic.
"""
import json
import os
import sys

if not __debug__:
    sys.exit("Verification requires assertions: do not run with python -O")

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "..", "data", "f5_6_upper", "rank13_f5_6.json")


# ---------- polynomials over F_p as coefficient lists (index = degree) ----------
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pmul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return trim(out)


def pmod(a, m, p):
    a = trim([x % p for x in a])
    m = trim(m)
    inv = pow(m[-1], p - 2, p)
    while len(a) >= len(m):
        c = a[-1] * inv % p
        s = len(a) - len(m)
        for k, y in enumerate(m):
            a[s + k] = (a[s + k] - c * y) % p
        a = trim(a)
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def ppow_mod(a, e, m, p):
    r = [1]
    base = pmod(a, m, p)
    while e:
        if e & 1:
            r = pmod(pmul(r, base, p), m, p)
        base = pmod(pmul(base, base, p), m, p)
        e >>= 1
    return r


def pgcd(a, b, p):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, pmod(a, b, p)
    return a


def irreducible(m, p):
    """Rabin test: m of degree n is irreducible over F_p iff x^(p^n) = x mod m and
    gcd(x^(p^(n/r)) - x, m) = 1 for every prime r | n."""
    n = len(trim(m)) - 1
    x = [0, 1]
    if ppow_mod(x, p ** n, m, p) != pmod(x, m, p):
        return False
    primes = [r for r in range(2, n + 1) if n % r == 0 and all(r % s for s in range(2, r))]
    for r in primes:
        h = padd(ppow_mod(x, p ** (n // r), m, p), [0, p - 1], p)
        if len(pgcd(h, m, p)) != 1:
            return False
    return True


def vec(poly, n):
    poly = list(poly) + [0] * n
    return poly[:n]


# ---------- part 1: the symmetric length-13 algorithm for F_{5^6} ----------
def check_f56(D, verbose=True, expect_m=True):
    p = 5
    m = [int(v) for v in json.loads(D["m"])] if isinstance(D["m"], str) else D["m"]
    A = json.loads(D["a"]) if isinstance(D["a"], str) else D["a"]
    B = json.loads(D["b"]) if isinstance(D["b"], str) else D["b"]
    C = json.loads(D["c"]) if isinstance(D["c"], str) else D["c"]
    n = 6
    assert len(m) == n + 1 and m[-1] % p == 1, "m must be monic of degree 6"
    if expect_m:
        assert m == [1, 0, 0, 0, 1, 1, 1], "m should be t^6+t^5+t^4+1 as stated in the paper"
    assert irreducible(m, p), "m is not irreducible over F_5"
    R = len(A)
    assert R == 13 and len(B) == 13 and len(C) == 13, "expected 13 terms"
    assert all(len(v) == n for v in A + B + C), "vectors must have length 6"
    assert all(0 <= x < p for v in A + B + C for x in v) and all(0 <= x < p for x in m), "entries must lie in 0..4"
    assert A == B, "algorithm is not symmetric"
    bad = 0
    for i in range(n):
        for j in range(n):
            ei = [1 if k == i else 0 for k in range(n)]
            ej = [1 if k == j else 0 for k in range(n)]
            prod = vec(pmod([0] * (i + j) + [1], m, p), n)
            got = [0] * n
            for r in range(R):
                s = (sum(A[r][k] * ei[k] for k in range(n)) * sum(B[r][k] * ej[k] for k in range(n))) % p
                if s:
                    got = [(g + s * c) % p for g, c in zip(got, C[r])]
            if got != prod:
                bad += 1
    assert bad == 0, f"{bad} of 36 basis products wrong"
    if verbose:
        print("PASS m(t)=t^6+t^5+t^4+1 irreducible over F_5; 13 symmetric terms; all 36 basis products correct")
    return m, A, C


def check_curve(D, m):
    p = 5
    a_coef = D["curve"]["a"]
    b_coef = D["curve"]["b"]
    assert (a_coef, b_coef) == (3, 0)
    pts = 1 + sum(1 for x in range(p) for y in range(p) if (y * y - x ** 3 - a_coef * x - b_coef) % p == 0)
    assert pts == 10, f"E(F_5) has {pts} points, expected 10"
    Px = json.loads(D["P_x"]) if isinstance(D["P_x"], str) else D["P_x"]
    Py = json.loads(D["P_y"]) if isinstance(D["P_y"], str) else D["P_y"]
    lhs = pmod(pmul(Py, Py, p), m, p)
    rhs = padd(pmod(pmul(pmul(Px, Px, p), Px, p), m, p), pmod(pmul([a_coef], Px, p), m, p), p)
    rhs = padd(rhs, [b_coef], p)
    assert lhs == rhs, "P is not on E over F_{5^6}"
    # x(P) generates F_{5^6}: its minimal polynomial has degree 6, i.e. x(P)^(5^k) != x(P) for k = 1, 2, 3
    for k in (1, 2, 3):
        assert ppow_mod(Px, 5 ** k, m, p) != pmod(Px, m, p), f"x(P) lies in F_(5^{k})"
    # R over F_25 = F_5[s]/(s^2 - 2)
    s2 = [3, 0, 1]  # s^2 - 2 = s^2 + 3
    assert irreducible(s2, p)
    Rx, Ry = D["R"]["x"], D["R"]["y"]
    l2 = pmod(pmul(Ry, Ry, p), s2, p)
    r2 = padd(pmod(pmul(pmul(Rx, Rx, p), Rx, p), s2, p), pmod(pmul([a_coef], Rx, p), s2, p), p)
    assert l2 == r2, "R is not on E over F_25"
    assert len(trim(Rx)) == 2 or len(trim(Ry)) == 2, "R is defined over F_5"
    print("PASS E: y^2=x^3+3x has 10 points over F_5; P on E with x(P) of degree 6; R on E of degree 2")


def random_products(m, A, C, trials=2000, seed=12345):
    p, n = 5, 6
    st = seed
    for _ in range(trials):
        xs = []
        for _k in range(2 * n):
            st = (st * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            xs.append((st >> 33) % p)
        x, y = xs[:n], xs[n:]
        want = vec(pmod(pmul(x, y, p), m, p), n)
        got = [0] * n
        for r in range(len(A)):
            s = (sum(A[r][k] * x[k] for k in range(n)) * sum(A[r][k] * y[k] for k in range(n))) % p
            got = [(g + s * c) % p for g, c in zip(got, C[r])]
        assert got == want
    print(f"PASS {trials} random products in F_(5^6) agree with the algorithm")


# ---------- part 2: polynomial product over F_2 -> F_{2^8} ----------
def karatsuba_terms(n):
    """Decomposition of the product of two polynomials with n = 2^k coefficients over F_2,
    as a list of (u, v, w): u, v are 0/1 vectors of length n (linear forms), w a 0/1 vector
    of length 2n-1 (output). Recursive Karatsuba: 3^k terms."""
    if n == 1:
        return [([1], [1], [1])]
    h = n // 2
    sub = karatsuba_terms(h)
    out = []
    L = 2 * n - 1
    for u, v, w in sub:
        # low * low  -> w at shift 0 and shift h (x^h(...)) via (1 + x^h) * low product minus ...
        # Karatsuba over F_2: ab = A0B0 (1 + x^h) + (A0+A1)(B0+B1) x^h + A1B1 (x^h + x^n)
        lo_u = u + [0] * h
        lo_v = v + [0] * h
        hi_u = [0] * h + u
        hi_v = [0] * h + v
        mid_u = u + u
        mid_v = v + v
        def place(shifts):
            r = [0] * L
            for s in shifts:
                for k, b in enumerate(w):
                    if b:
                        r[s + k] ^= 1
            return r
        out.append((lo_u, lo_v, place([0, h])))
        out.append((mid_u, mid_v, place([h])))
        out.append((hi_u, hi_v, place([h, n])))
    return out


def check_poly_reduction():
    p, n = 2, 8
    terms = karatsuba_terms(n)
    assert len(terms) == 27
    # the 27 terms compute the polynomial product
    for i in range(n):
        for j in range(n):
            want = [1 if k == i + j else 0 for k in range(2 * n - 1)]
            got = [0] * (2 * n - 1)
            for u, v, w in terms:
                if u[i] & v[j]:
                    got = [g ^ b for g, b in zip(got, w)]
            assert got == want, (i, j)
    m = [1, 1, 0, 1, 1, 0, 0, 0, 1]  # x^8 + x^4 + x^3 + x + 1
    assert irreducible(m, p), "octic is not irreducible"
    red = [vec(pmod(w, m, p), n) for _u, _v, w in terms]
    for i in range(n):
        for j in range(n):
            want = vec(pmod([0] * (i + j) + [1], m, p), n)
            got = [0] * n
            for (u, v, _w), c in zip(terms, red):
                if u[i] & v[j]:
                    got = [g ^ b for g, b in zip(got, c)]
            assert got == want, (i, j)
    # the same composition for F_{2^7}, as a boundary case of the argument
    m7 = [1, 1, 0, 0, 0, 0, 0, 1]  # x^7 + x + 1
    assert irreducible(m7, p)
    print("PASS x^8+x^4+x^3+x+1 irreducible over F_2; a length-27 decomposition of the binary "
          "8-coefficient product, reduced mod it, multiplies F_(2^8) on all 64 basis products")
    return terms, m


def main():
    D = json.load(open(DATA))
    m, A, C = check_f56(D)
    check_curve(D, m)
    random_products(m, A, C)
    check_poly_reduction()
    print("ALL ADDITION CHECKS PASSED")


if __name__ == "__main__":
    main()
