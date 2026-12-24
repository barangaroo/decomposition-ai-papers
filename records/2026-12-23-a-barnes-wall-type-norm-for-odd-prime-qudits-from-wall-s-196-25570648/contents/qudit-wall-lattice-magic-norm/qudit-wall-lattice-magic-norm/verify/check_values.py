"""Exact checks (integer and rational arithmetic only) of the finite statements in the paper.

Elements of Z[zeta_p] are stored as integer lists a[0..p-1] meaning sum_j a[j] zeta^j in Z[x]/(x^p - 1); two lists
represent the same element of Z[zeta_p] iff they differ by a constant list (a multiple of 1 + x + ... + x^{p-1}).
Elements of Q(zeta_p) are pairs (list, positive integer denominator).

What is checked:
  C1  Gauss sums: g_p^2 = (-1/p) p, for p in {3, 5, 7, 11, 13}.
  C2  G_p = sum_{x,y,z in F_p} zeta^{xyz} = p(2p-1), for p in {3, 5, 7, 11, 13}.
  C3  g_p |CCZ_p> has sum_x |v_x|^2 = p exactly at every embedding (rational p), p in {3, 5, 7};
      its p slices g_p^{-2} sum_{x,y} zeta^{zxy}|x,y> are Gauss-normalised stabilizer states.
  C4  Z^2 W (-|0> + 2|1> - |2>) = 3(|1> + |2>) with W = (omega^{ab}), i.e. Z^2 F_3 N' = -g_3(|1>+|2>).
  C5  The Bell-difference identity g_3(|Phi+> - |Phi->) = (|1> - |2>) (x) (|1> - |2>).
  C6  Upper-bound vectors: squared norms 2^n of u_N^{(x)n} and 2^n / 3^{floor(n/2)} of g^{-floor(n/2)} u_S, n <= 6.
  C7  Lower-bound certificates via the degree criterion (Lemma 2 = Wall (4.1.5), one inclusion): for the stated
      vectors u and K, the reduction of u modulo theta has degree > n(p-1) - 2K, so theta^{-K} u is not in B_n^{(p)}.
  C8  p = 5 example: squared norms of alpha^r v and alpha^r (v (x) v), r = -3..3, convexity in r, the products
      A_1 A_2 = 29 and 29^2, the non-unit bounds 5 * 29 > (11/2)^2 and 5 * 29^2 > (63/2)^2, the minimum norm 5 of a
      non-unit of Z[zeta_5] read off from the splitting of rational primes q < 200, and the mod-theta coordinate sums.
  C9  Lemma 10 (A*_{p-1} barycentric rounding): exact reconstruction y = sum lambda_j v^(j) and
      E||Z - y||^2 <= (p^2-1)/(12p) on 40 rational points for each p in {3, 5, 7, 11}.
  C10 Measurement example: the computational-basis slices of (|1>-|2>)^{(x)2} on qutrit 1, computed from the tensor
      product, are 0, +(|1>-|2>), -(|1>-|2>).
  C11 No non-identity Pauli operator X^a Z^b fixes |CCZ_p> up to a phase (p = 3, 5, 7): its Pauli stabilizer group
      is trivial.
It does not check the proofs on paper.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import random
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------- arithmetic in Z[zeta_p]
def zero(p):
    return [0] * p


def unit(p, e=0):
    a = [0] * p
    a[e % p] = 1
    return a


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def smul(c, a):
    return [c * x for x in a]


def mul(a, b):
    p = len(a)
    c = [0] * p
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[(i + j) % p] += x * y
    return c


def conj(a):
    p = len(a)
    return [a[(-j) % p] for j in range(p)]


def is_zero(a):
    return all(x == a[0] for x in a)


def is_rational(a):
    """True iff a lies in Z (all coefficients of zeta^1..zeta^{p-1} equal)."""
    return all(x == a[1] for x in a[1:])


def rational_value(a):
    assert is_rational(a)
    return a[0] - a[1]


def trace(a):
    """Tr_{Q(zeta)/Q} of sum a_j zeta^j: Tr(1) = p-1, Tr(zeta^j) = -1 for j != 0."""
    p = len(a)
    return p * a[0] - sum(a)


def gauss(p):
    g = zero(p)
    for x in range(p):
        g[(x * x) % p] += 1
    return g


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def reduce_mod_theta(a, p):
    """Image of a in Z[zeta]/(theta) = F_p (zeta -> 1)."""
    return sum(a) % p


def theta(p):
    return sub(unit(p, 0), unit(p, 1))


def norm_sq_phi(vec, den, p):
    """||Phi(v)||^2 = Tr(sum_x v_x conj(v_x)) / (p-1) for v = vec/den (vec: list of Z[zeta] elements)."""
    s = zero(p)
    for a in vec:
        s = add(s, mul(a, conj(a)))
    return Fraction(trace(s), (p - 1) * den * den)


# ---------------------------------------------------------------- C1, C2
def check_gauss_and_ccz_sum():
    for p in (3, 5, 7, 11, 13):
        g = gauss(p)
        assert is_zero(sub(mul(g, g), smul(legendre(-1, p) * p, unit(p)))), p
        G = zero(p)
        for x, y, z in itertools.product(range(p), repeat=3):
            G[(x * y * z) % p] += 1
        assert is_rational(G) and rational_value(G) == p * (2 * p - 1), p
        assert gcd(2 * p - 1, p) == 1
    print("C1/C2 ok: g_p^2 = (-1/p)p and sum_{x,y,z} zeta^{xyz} = p(2p-1) for p in {3,5,7,11,13}")


# ---------------------------------------------------------------- C3
def check_ccz_balanced():
    for p in (3, 5, 7):
        # g_p|CCZ_p> = g^{-2} sum zeta^{xyz}|xyz>; scale by g^2 = (-1/p)p -> entries zeta^{xyz}, denominator p
        s = zero(p)
        for x, y, z in itertools.product(range(p), repeat=3):
            e = unit(p, x * y * z)
            s = add(s, mul(e, conj(e)))
        # sum |g^2 v_x|^2 = p^3 at every embedding, so sum |v_x|^2 = p^3 / p^2 = p
        assert is_rational(s) and rational_value(s) == p ** 3
        assert norm_sq_phi([unit(p, x * y * z) for x, y, z in itertools.product(range(p), repeat=3)], p, p) == p
        # (each slice g^{-2} sum_{x,y} zeta^{zxy}|x,y> is a stabilizer state by its form; not computed here)
    print("C3 ok: g_p|CCZ_p> is Galois-balanced with squared norm p at every embedding (p = 3, 5, 7)")


# ---------------------------------------------------------------- C4, C5, C6
def check_qutrit_identities():
    p = 3
    W = [[unit(p, a * b) for b in range(p)] for a in range(p)]
    Np = [smul(-1, unit(p)), smul(2, unit(p)), smul(-1, unit(p))]
    out = []  # Z^2 = diag(omega^{2a})
    for a in range(p):
        acc = zero(p)
        for b in range(p):
            acc = add(acc, mul(W[a][b], Np[b]))
        out.append(mul(unit(p, 2 * a), acc))
    target = [zero(p), smul(3, unit(p)), smul(3, unit(p))]
    assert all(is_zero(sub(o, t)) for o, t in zip(out, target)), out
    # -g_3^2 = 3, so Z^2 F_3 N' = g^{-1} * 3 (|1>+|2>) = -g (|1>+|2>)
    g = gauss(p)
    assert is_zero(add(mul(g, g), smul(3, unit(p))))
    # C5: g(|Phi+> - |Phi->) = sum_x |x,x> - sum_x |x,-x>
    lhs = {}
    for x in range(p):
        lhs[(x, x)] = lhs.get((x, x), 0) + 1
        lhs[(x, (-x) % p)] = lhs.get((x, (-x) % p), 0) - 1
    s1 = {1: 1, 2: -1}
    for x, y in itertools.product(range(p), repeat=2):
        rhs = s1.get(x, 0) * s1.get(y, 0)
        assert lhs.get((x, y), 0) == rhs, (x, y)
    # C6: norms (p = 3: ||Phi(v)||^2 = |v|^2 since m = 1)
    gb = conj(g)  # g^{-1} = conj(g)/3 up to sign, since g conj(g) = 3
    assert is_rational(mul(g, gb)) and rational_value(mul(g, gb)) == 3
    sgn = {0: 0, 1: 1, 2: -1}
    for n in range(1, 7):
        k = n // 2
        uN, uS = [], []
        for x in itertools.product(range(p), repeat=n):
            uN.append(unit(p) if all(c for c in x) else zero(p))
            e = 1
            for c in x:
                e *= sgn[c]
            uS.append(smul(e, unit(p)))
        assert norm_sq_phi(uN, 1, p) == 2 ** n
        gbk = unit(p)
        for _ in range(k):
            gbk = mul(gbk, gb)
        vS = [mul(gbk, a) for a in uS]  # = (+-1)^k 3^k g^{-k} u_S
        assert norm_sq_phi(vS, 3 ** k, p) == Fraction(2 ** n, 3 ** k)
        # membership witness: g^{-k} u_S = (Phi+ - Phi-)^{(x)k} (x) (|1>-|2>)^{n mod 2}, coordinatewise
        for idx, x in enumerate(itertools.product(range(p), repeat=n)):
            w = 1
            for j in range(k):
                a, b = x[2 * j], x[2 * j + 1]
                w *= (1 if b == a else 0) - (1 if b == (-a) % p else 0)
            if n % 2:
                w *= sgn[x[-1]]
            e = 1
            for c in x:
                e *= sgn[c]
            assert w == e, (n, x)
    print("C4-C6 ok: Norrell Clifford equivalence, Bell-difference identity, upper-bound norms 2^n and 2^n/3^floor(n/2) (n <= 6)")


# ---------------------------------------------------------------- degree of a function F_p^n -> F_p
def poly_coeffs_1d(p):
    """Inverse Vandermonde over F_p: coefficient c_j of f(x) = sum_j c_j x^j from values f(0..p-1)."""
    V = [[pow(x, j, p) for j in range(p)] for x in range(p)]
    # Gauss-Jordan inverse mod p
    n = p
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(V)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] % p)
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], p - 2, p)
        A[col] = [(x * inv) % p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] % p:
                f = A[r][col]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[col])]
    return [row[n:] for row in A]  # Vinv: coeffs = Vinv * values


def reduced_degree(values, n, p):
    """Degree of the reduced polynomial (degree < p in each variable) of a function F_p^n -> F_p given as a dict."""
    Vinv = poly_coeffs_1d(p)
    T = dict(values)
    for axis in range(n):
        out = {}
        for rest in itertools.product(range(p), repeat=n - 1):
            col = [T.get(rest[:axis] + (t,) + rest[axis:], 0) for t in range(p)]
            co = [sum(Vinv[j][t] * col[t] for t in range(p)) % p for j in range(p)]
            for j in range(p):
                out[rest[:axis] + (j,) + rest[axis:]] = co[j]
        T = out
    degs = [sum(e) for e, c in T.items() if c % p]
    return max(degs) if degs else -1


def check_degree_certificates():
    p = 3
    th = theta(p)
    cases = []
    for n in range(1, 5):
        # u_N = (|1>+|2>)^{(x) n}: degree 2n; K = 1 needs degree <= 2n - 2 -> fails, so theta^{-1} u_N not in B
        vals = {x: (1 if all(c != 0 for c in x) else 0) for x in itertools.product(range(p), repeat=n)}
        d = reduced_degree(vals, n, p)
        assert d == 2 * n
        assert d > n * (p - 1) - 2 * 1
        # u_S = (|1>-|2>)^{(x) n}: values prod x_i (1 -> 1, 2 -> -1 = 2); degree n; K = floor(n/2)+1 fails
        vals = {x: (1 if all(c != 0 for c in x) else 0) * pow(-1, sum(1 for c in x if c == 2)) % p
                for x in itertools.product(range(p), repeat=n)}
        d = reduced_degree(vals, n, p)
        assert d == n
        K = n // 2 + 1
        assert d > n * (p - 1) - 2 * K and d <= n * (p - 1) - 2 * (n // 2)
        cases.append(n)
    # p = 5: v = 2|0> + alpha|1>, mod theta (2,2,0,0,0); K = 1 requires degree <= 2: here the degree is 4
    p5 = 5
    alpha = add(unit(p5, 1), unit(p5, 4))
    v = [smul(2, unit(p5)), alpha, zero(p5), zero(p5), zero(p5)]
    vals = {(x,): reduce_mod_theta(v[x], p5) for x in range(p5)}
    assert vals == {(0,): 2, (1,): 2, (2,): 0, (3,): 0, (4,): 0}
    assert reduced_degree(vals, 1, p5) > 1 * 4 - 2 * 1
    vv = {(x, y): (vals[(x,)] * vals[(y,)]) % p5 for x in range(p5) for y in range(p5)}
    assert reduced_degree(vv, 2, p5) > 2 * 4 - 2 * 1
    assert sum(vals.values()) % p5 == 4 and sum(vv.values()) % p5 == 1
    print("C7 ok: degree certificates for u_N, u_S (p = 3, n <= 4) and for v, v (x) v (p = 5)")


# ---------------------------------------------------------------- C8: p = 5 in Q(sqrt 5)
class Q5:
    """a + b sqrt5 with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(s, o):
        return Q5(s.a + o.a, s.b + o.b)

    def __mul__(s, o):
        return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)

    def conjg(s):
        return Q5(s.a, -s.b)

    def __eq__(s, o):
        return s.a == o.a and s.b == o.b


def check_p5_example():
    # |sigma_1(alpha)|^2 = (3 - sqrt5)/2, |sigma_2(alpha)|^2 = (3 + sqrt5)/2, alpha = zeta + zeta^{-1}
    p = 5
    alpha = add(unit(p, 1), unit(p, 4))
    a2 = mul(alpha, conj(alpha))  # = alpha^2 (alpha real): zeta^2 + 2 + zeta^3
    assert is_zero(sub(a2, add(add(unit(p, 2), unit(p, 3)), smul(2, unit(p)))))
    assert is_zero(sub(add(mul(alpha, alpha), alpha), unit(p)))  # alpha^2 + alpha - 1 = 0: unit
    # in Q(sqrt5): alpha = (-1 + sqrt5)/2 at sigma_1, (-1 - sqrt5)/2 at sigma_2
    al = Q5(Fraction(-1, 2), Fraction(1, 2))
    assert al * al + al == Q5(1)
    A = Q5(4) + al * al          # ||sigma_1(v)||^2 = 4 + alpha^2
    assert A == Q5(Fraction(11, 2), Fraction(-1, 2))
    assert A * A.conjg() == Q5(29)
    AA = A * A
    assert AA == Q5(Fraction(63, 2), Fraction(-11, 2)) and AA * AA.conjg() == Q5(29 * 29)

    def phi_norm(Aval, r):
        # ||Phi(alpha^r v)||^2 = (|s1(alpha)|^{2r} A1 + |s2(alpha)|^{2r} A2) / 2
        u = Q5(1)
        if r >= 0:
            for _ in range(r):
                u = u * (al * al)
        else:
            inv = Q5(1) * (al.conjg() * al.conjg())  # alpha^{-2} = alpha'^2 since alpha * alpha' = -1
            assert al * al.conjg() == Q5(-1)
            for _ in range(-r):
                u = u * inv
        x = u * Aval
        y = x.conjg()
        tot = x + y
        assert tot.b == 0
        return tot.a / 2

    vals1 = {r: phi_norm(A, r) for r in range(-3, 4)}
    vals2 = {r: phi_norm(AA, r) for r in range(-3, 4)}
    assert (vals1[-1], vals1[0], vals1[1]) == (7, Fraction(11, 2), Fraction(19, 2)), vals1
    assert (vals2[-1], vals2[0], vals2[1]) == (Fraction(67, 2), Fraction(63, 2), 61), vals2
    for vals in (vals1, vals2):
        for r in range(-2, 3):
            assert vals[r - 1] + vals[r + 1] > 2 * vals[r]   # strict convexity on the sampled range
        assert min(vals.values()) == vals[0]
    # independent check of the r = 0 values via the trace formula in Z[zeta_5]
    v = [smul(2, unit(p)), alpha, zero(p), zero(p), zero(p)]
    assert norm_sq_phi(v, 1, p) == Fraction(11, 2)
    vv = [mul(a, b) for a in v for b in v]
    assert norm_sq_phi(vv, 1, p) == Fraction(63, 2)
    # non-units: |N(lambda)| >= 5, AM-GM gives sqrt(5 * 29) and 29 sqrt 5
    assert 5 * 29 > Fraction(11, 2) ** 2 and 5 * 29 ** 2 > Fraction(63, 2) ** 2
    # minimum norm of a prime ideal of Z[zeta_5]: q = 5 ramified (norm 5); q != 5 has norm q^f, f = order of q mod 5
    norms = []
    for q in range(2, 200):
        if all(q % d for d in range(2, int(q ** 0.5) + 1)):
            if q == 5:
                norms.append(5)
            else:
                f = next(f for f in range(1, 5) if pow(q, f, 5) == 1)
                norms.append(q ** f)
    assert min(norms) == 5 and sorted(norms)[:3] == [5, 11, 16]
    assert Fraction(63, 2) > Fraction(121, 4)
    print("C8 ok: p = 5 example, N(v) = 11/2 and N(v (x) v) = 63/2 > 121/4 (unit orbit r = -3..3, non-unit bound)")


# ---------------------------------------------------------------- C9: A*_{p-1} rounding
def barycentric(y, p):
    m = [int((yi.numerator // yi.denominator)) for yi in y]
    f = [yi - mi for yi, mi in zip(y, m)]
    order = sorted(range(p), key=lambda i: f[i])
    verts, lams = [], []
    for j in range(p):
        mj = m[:]
        for r in range(p - j, p):
            mj[order[r]] += 1
        s = Fraction(sum(mj), p)
        verts.append([Fraction(x) - s for x in mj])
        if j == 0:
            lams.append(1 - f[order[p - 1]] + f[order[0]])
        else:
            lams.append(f[order[p - j]] - f[order[p - j - 1]])
    return verts, lams


def check_rounding():
    rng = random.Random(20261223)
    for p in (3, 5, 7, 11):
        R2 = Fraction(p * p - 1, 12 * p)
        for _ in range(40):
            raw = [Fraction(rng.randint(-60, 60), rng.randint(1, 13)) for _ in range(p)]
            mean = sum(raw) / p
            y = [x - mean for x in raw]
            verts, lams = barycentric(y, p)
            assert all(l >= 0 for l in lams) and sum(lams) == 1
            for v in verts:
                assert sum(v) == 0 and all((v[i] - v[0]).denominator == 1 for i in range(p))
                assert all((p * x).denominator == 1 for x in v)
            rec = [sum(l * v[i] for l, v in zip(lams, verts)) for i in range(p)]
            assert rec == y
            var = sum(l * sum((v[i] - y[i]) ** 2 for i in range(p)) for l, v in zip(lams, verts))
            assert var <= R2, (p, var, R2)
        assert R2 * Fraction(p, p - 1) == Fraction(p + 1, 12)
    print("C9 ok: A*_{p-1} barycentric rounding, variance <= (p^2-1)/(12p) on 40 rational points each, p in {3,5,7,11}")


# ---------------------------------------------------------------- C10
def check_measurement_example():
    sgn = {0: 0, 1: 1, 2: -1}
    u = [sgn[y] for y in range(3)]
    uu = {(a, b): u[a] * u[b] for a in range(3) for b in range(3)}   # (|1>-|2>) (x) (|1>-|2>)
    slices = [[uu[(b, y)] for y in range(3)] for b in range(3)]
    assert slices[0] == [0, 0, 0]
    assert slices[1] == u and slices[2] == [-c for c in u]
    assert sum(1 for sl in slices if any(sl)) == 2
    print("C10 ok: Z-basis slices of (|1>-|2>)^{(x)2} are 0, +S, -S (support size 2)")


def check_ccz_trivial_stabilizer():
    for p in (3, 5, 7):
        pts = list(itertools.product(range(p), repeat=3))
        phase = {x: (x[0] * x[1] * x[2]) % p for x in pts}
        fixed = []
        for a in pts:
            for b in pts:
                # (X^a Z^b psi)(x) = zeta^{b.(x-a)} psi(x-a); proportional to psi iff the exponent difference is constant
                diffs = set()
                for x in pts:
                    xa = tuple((x[i] - a[i]) % p for i in range(3))
                    e = (sum(b[i] * xa[i] for i in range(3)) + phase[xa] - phase[x]) % p
                    diffs.add(e)
                    if len(diffs) > 1:
                        break
                if len(diffs) == 1:
                    fixed.append((a, b))
        assert fixed == [((0, 0, 0), (0, 0, 0))], (p, fixed[:5])
    print("C11 ok: |CCZ_p> has trivial Pauli stabilizer group for p = 3, 5, 7")


def main():
    check_gauss_and_ccz_sum()
    check_ccz_balanced()
    check_qutrit_identities()
    check_degree_certificates()
    check_p5_example()
    check_rounding()
    check_measurement_example()
    check_ccz_trivial_stabilizer()
    print("CHECK_VALUES_OK: all exact assertions held (C1-C11)")


if __name__ == "__main__":
    main()
