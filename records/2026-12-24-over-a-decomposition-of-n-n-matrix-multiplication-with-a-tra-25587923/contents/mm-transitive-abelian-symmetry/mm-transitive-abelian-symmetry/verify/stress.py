#!/usr/bin/env python3
"""Stress file: tries to break the computational parts of the paper (standard library, exact arithmetic).

1. Independent recomputation
   1a. The cyclic C_{n^3} witness of Theorem 1 in characteristic 0: exact arithmetic in Q(zeta_N) as
       Q[x]/(Phi_N), N = n^3, for n = 2, 3 (check.py works over prime fields with matrices).
   1b. The twist identities of Theorem 2 over Q with Fractions (check.py works over F_1000003).
   1c. Lemma 3 in a non-eigenbasis: a = S D S^-1, eigenspace projections built as Lagrange polynomials in a.
2. Boundary cases
   2a. Exponents i + n j + n^2 k taken modulo n^3 - 1 (a root of unity of order n^3 - 1): the orbit does
       not sum to <n,n,n> (n = 2, 3), as Theorem 1 requires for any length below n^3.
   2b. The lift hypothesis of Theorem 1 can fail: clock and shift matrices commute in PGL_n but no lifts commute.
   2c. A single-slot element whose order is the characteristic (u = I + E_01 over F_2) is not diagonalizable,
       which is why Theorem 4 excludes it.
   2d. Theorem 1 with a nontrivial stabilizer: |A| = 2 n^3, H of order 2 (a scalar triple), n = 2, 3.
3. Mutations: each corrupted input below must be rejected by the checking code.
4. The -O refusal is inherited from check.py.
"""
import itertools
import random
import sys
from fractions import Fraction

import check

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

MUTATIONS = 0


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# ------------------------------------------------------------ 1a: Q(zeta_N) arithmetic
def cyclotomic(N):
    """Phi_N as a coefficient list (low degree first), by exact division of x^N - 1."""
    def polydiv(num, den):
        num = num[:]
        out = [0] * (len(num) - len(den) + 1)
        for i in range(len(num) - len(den), -1, -1):
            q = num[i + len(den) - 1] // den[-1]
            out[i] = q
            for j, c in enumerate(den):
                num[i + j] -= q * c
        assert all(c == 0 for c in num[:len(den) - 1])
        return out
    phi = [-1] + [0] * (N - 1) + [1]
    for d in range(1, N):
        if N % d == 0:
            phi = polydiv(phi, cyclotomic(d))
    return phi


def reduce_mod(poly, phi):
    poly = poly[:]
    deg = len(phi) - 1
    for i in range(len(poly) - 1, deg - 1, -1):
        c = poly[i]
        if c:
            for j in range(deg + 1):
                poly[i - deg + j] -= c * phi[j]
    return poly[:deg]


def witness_char0(n):
    """Coefficient of E_ij (x) E_kl (x) E_mo in sum_s g^s((J/n)^{x3}) equals n^-3 sum_s zeta^{s e} with
    e = (i - n j) + (n k - n^2 l) + (n^2 m - o); assert it is 1 on the support of <n,n,n> and 0 elsewhere."""
    N = n ** 3
    phi = cyclotomic(N)
    for (i, j, k, l, m, o) in itertools.product(range(n), repeat=6):
        e = (i - n * j) + (n * k - n * n * l) + (n * n * m - o)
        poly = [0] * N
        for s in range(N):
            poly[(s * e) % N] += 1
        red = reduce_mod(poly, phi)
        val = [Fraction(c, N) for c in red]
        expect = 1 if (j == k and l == m and o == i) else 0
        assert val[0] == expect and all(v == 0 for v in val[1:])
    return N ** 2


# ------------------------------------------------------------ 1b: twists over Q
def qmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def qinv(A):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        f = M[c][c]
        M[c] = [x / f for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                g = M[r][c]
                M[r] = [M[r][j] - g * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def qT(A):
    return [list(r) for r in zip(*A)]


def qact(a, b, c, t):
    X, Y, Z = t
    return (qmul(qmul(a, X), qinv(b)), qmul(qmul(b, Y), qinv(c)), qmul(qmul(c, Z), qinv(a)))


def qouter(t):
    X, Y, Z = t
    n = len(X)
    return tuple(X[i][j] * Y[k][l] * Z[m][o] for (i, j, k, l, m, o) in itertools.product(range(n), repeat=6))


def twists_over_Q(n, rng, trials=2):
    def rnd_inv():
        while True:
            A = [[Fraction(rng.randint(-4, 4)) for _ in range(n)] for _ in range(n)]
            try:
                qinv(A)
                return A
            except StopIteration:
                pass
    for _ in range(trials):
        a, b, c = rnd_inv(), rnd_inv(), rnd_inv()
        t = tuple([[Fraction(rng.randint(-5, 5)) for _ in range(n)] for _ in range(n)] for _ in range(3))
        s3 = lambda u: (lambda v: (v[1], v[2], v[0]))(qact(a, b, c, u))
        assert qouter(s3(s3(s3(t)))) == qouter(qact(qmul(qmul(b, c), a), qmul(qmul(c, a), b), qmul(qmul(a, b), c), t))
        s2 = lambda u: (lambda v: (qT(v[1]), qT(v[0]), qT(v[2])))(qact(a, b, c, u))
        A2, B2, C2 = qmul(qT(qinv(c)), a), qmul(qT(qinv(b)), b), qmul(qT(qinv(a)), c)
        assert qouter(s2(s2(t))) == qouter(qact(A2, B2, C2, t))
        # C2 and A2^{-T} have the same characteristic polynomial (conjugate): compare traces of powers
        Ai = qT(qinv(A2))
        P, Q = C2, Ai
        for _ in range(n):
            assert sum(P[i][i] for i in range(n)) == sum(Q[i][i] for i in range(n))
            P, Q = qmul(P, C2), qmul(Q, Ai)
    return True


# ------------------------------------------------------------ 1c: Lemma 3 in a non-eigenbasis
def lemma3_nondiagonal(n, q, rng):
    p = check.first_prime_1_mod(q, 200)
    z = check.prim_root_of_unity(q, p)
    e = [i % q for i in range(n)]  # at least two classes since n >= 2 and q >= 2
    S = check.rand_inv(n, p, rng)
    D = check.diag([pow(z, x, p) for x in e], p)
    a = check.mul(check.mul(S, D, p), check.inv(S, p), p)
    I = check.ident(n, p)
    x, y, w = ([[rng.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(3))
    lhs, _, back = check.orbit_sum(a, I, I, (x, y, w), q, p)
    assert back == (x, y, w)
    classes = sorted(set(e))
    rhs = {}
    for cls in classes:
        # Lagrange projection Pi_cls = prod_{c != cls} (a - z^c)/(z^cls - z^c), a polynomial in a
        Pi = I
        for c in classes:
            if c == cls:
                continue
            num = [[(a[i][j] - (pow(z, c, p) if i == j else 0)) % p for j in range(n)] for i in range(n)]
            den = pow((pow(z, cls, p) - pow(z, c, p)) % p, p - 2, p)
            Pi = check.mul(Pi, [[v * den % p for v in row] for row in num], p)
        xe = check.mul(Pi, x, p)          # component of x in the eigenvalue z^cls of X -> aX
        we = check.mul(w, Pi, p)          # component of w in the eigenvalue z^-cls of Z -> Z a^-1
        check.add_into(rhs, check.outer((xe, y, we), p), p, q)
    assert lhs == rhs
    return True


# ------------------------------------------------------------ 2a, 2b, 2c
def short_cyclic_fails(n):
    M = n ** 3 - 1
    p = check.first_prime_1_mod(M, 3)
    z = check.prim_root_of_unity(M, p)
    a = check.diag([pow(z, i, p) for i in range(n)], p)
    b = check.diag([pow(z, n * j, p) for j in range(n)], p)
    c = check.diag([pow(z, n * n * k, p) for k in range(n)], p)
    for scale in range(1, p):  # no rescaling of the seed (J (x) J (x) J) * scale works either
        J = [[1] * n for _ in range(n)]
        total, _, _ = check.orbit_sum(a, b, c, ([[scale] * n for _ in range(n)], J, J), M, p)
        assert total != check.mm_tensor(n)
    return M


def clock_shift_no_abelian_lift(n):
    p = check.first_prime_1_mod(n, 11)
    w = check.prim_root_of_unity(n, p)
    X = [[1 if i == (j + 1) % n else 0 for j in range(n)] for i in range(n)]
    Z = check.diag([pow(w, i, p) for i in range(n)], p)
    XZ, ZX = check.mul(X, Z, p), check.mul(Z, X, p)
    # XZ = w^{-1} ZX or w ZX: commute modulo scalars ...
    ratio = None
    for i in range(n):
        for j in range(n):
            if ZX[i][j]:
                r = XZ[i][j] * pow(ZX[i][j], p - 2, p) % p
                assert ratio in (None, r)
                ratio = r
    assert ratio != 1
    # ... but lifts lam*X, mu*Z have commutator ratio independent of lam, mu, hence never commute
    for lam, mu in itertools.product(range(1, 6), repeat=2):
        A = [[lam * v % p for v in row] for row in X]
        B = [[mu * v % p for v in row] for row in Z]
        assert check.mul(A, B, p) != check.mul(B, A, p)
    return True


def unipotent_not_diagonalizable():
    p = 2
    u = [[1, 1], [0, 1]]
    N = [[(u[i][j] - (1 if i == j else 0)) % p for j in range(2)] for i in range(2)]
    assert any(N[i][j] for i in range(2) for j in range(2))       # u != I
    assert check.mul(N, N, p) == [[0, 0], [0, 0]]                  # (u - I)^2 = 0, so u is unipotent
    assert check.mul(u, u, p) == check.ident(2, p)                 # order 2 = char F_2
    return True


# ------------------------------------------------------------ 2d: transitive group with a nontrivial stabilizer
def nontrivial_stabilizer(n):
    """A cyclic group of triples of order 2 n^3 whose element of order 2 is the scalar triple (-I, I, I),
    which acts trivially: the orbit of the seed has l = n^3 terms, the stabilizer H has order 2,
    sum over A of g(t_1) = |H| <n,n,n>, and the eigencharacter products are injective and lie in one
    coset of H^perp (Theorem 1(a),(b) with H != 1)."""
    N = 2 * n ** 3
    p = check.first_prime_1_mod(N, 3)
    z = check.prim_root_of_unity(N, p)
    ea = [1 + 2 * i for i in range(n)]            # exponents of the eigenvalues at the generator
    eb = [2 * n * j for j in range(n)]
    ec = [2 * n * n * k for k in range(n)]
    a = check.diag([pow(z, e, p) for e in ea], p)
    b = check.diag([pow(z, e, p) for e in eb], p)
    c = check.diag([pow(z, e, p) for e in ec], p)
    # g^{n^3} = (z^{n^3} I, I, I) = (-I, I, I): a nonidentity triple acting as the identity map
    pa, pb, pc = (check.ident(n, p),) * 3
    for _ in range(n ** 3):
        pa, pb, pc = check.mul(a, pa, p), check.mul(b, pb, p), check.mul(c, pc, p)
    assert pa == check.diag([p - 1] * n, p) and pb == check.ident(n, p) and pc == check.ident(n, p)
    ninv = pow(n, p - 2, p)
    J = [[ninv] * n for _ in range(n)]
    total, seen, back = check.orbit_sum(a, b, c, (J, J, J), N, p)
    assert back == (J, J, J)
    assert len({repr(check.outer(s, p)) for s in seen}) == n ** 3       # l = [A:H] = n^3
    assert total == {key: 2 for key in check.mm_tensor(n)}               # |H| * <n,n,n>
    psi = [(ea[i] + eb[j] + ec[k]) % N for i in range(n) for j in range(n) for k in range(n)]
    assert len(set(psi)) == n ** 3                                       # injective
    # H = <g^{n^3}>; a character with exponent e is trivial on H iff e * n^3 = 0 mod N
    assert {(e - psi[0]) * n ** 3 % N for e in psi} == {0}              # one coset of H^perp
    return N


# ------------------------------------------------------------ 3: mutations
def mutations(rng):
    # (a) corrupted seed of the cyclic witness
    def bad_seed():
        n, p = 3, 109
        a, b, c, t0 = check.cyclic_witness(n, p)
        X = [row[:] for row in t0[0]]
        X[1][2] = (X[1][2] + 1) % p
        total, _, _ = check.orbit_sum(a, b, c, (X, t0[1], t0[2]), n ** 3, p)
        assert total == check.mm_tensor(n)
    must_fail("perturbed seed entry", bad_seed)

    # (b) wrong exponent pattern beta_j = zeta^j (collisions in Psi)
    def bad_pattern():
        n, p = 2, 17
        z = check.prim_root_of_unity(8, p)
        a = check.diag([pow(z, i, p) for i in range(n)], p)
        b = check.diag([pow(z, j, p) for j in range(n)], p)
        c = check.diag([pow(z, 4 * k, p) for k in range(n)], p)
        J = [[pow(2, p - 2, p)] * n for _ in range(n)]
        total, _, _ = check.orbit_sum(a, b, c, (J, J, J), 8, p)
        assert total == check.mm_tensor(n)
    must_fail("exponent pattern with collisions", bad_pattern)

    # (c) twist with the composition reversed: T o tau_2 instead of tau_2 o T
    def bad_order():
        n, p = 3, 1000003
        a, b, c = (check.rand_inv(n, p, rng) for _ in range(3))
        t = tuple([[rng.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(3))
        s2 = lambda u: check.T_act(a, b, c, check.tau2(u), p)
        A2 = check.mul(check.tr(check.inv(c, p)), a, p)
        B2 = check.mul(check.tr(check.inv(b, p)), b, p)
        C2 = check.mul(check.tr(check.inv(a, p)), c, p)
        assert check.outer(s2(s2(t)), p) == check.outer(check.T_act(A2, B2, C2, t, p), p)
    must_fail("reversed composition in the transposition twist", bad_order)

    # (d) a term mixing the two row blocks is not fixed by T(diag(I_d, lam I), I, I)
    def mixed_term_fixed():
        n, p = 3, 10007
        a = check.diag([1, 2, 2], p)
        I = check.ident(n, p)
        X = [[1, 0, 0], [1, 0, 0], [0, 0, 0]]  # rows 0 and 1: both blocks
        t = (X, check.unit(n, 0, 0), check.unit(n, 0, 0))
        assert check.outer(check.T_act(a, I, I, t, p), p) == check.outer(t, p)
    must_fail("block-mixing term", mixed_term_fixed)

    # (e) Lemma 3 without the factor q
    def lemma_no_factor():
        n, q = 3, 5
        p = check.first_prime_1_mod(q, 50)
        z = check.prim_root_of_unity(q, p)
        e = [0, 1, 1]
        a = check.diag([pow(z, x, p) for x in e], p)
        I = check.ident(n, p)
        x, y, w = ([[rng.randrange(1, p) for _ in range(n)] for _ in range(n)] for _ in range(3))
        lhs, _, _ = check.orbit_sum(a, I, I, (x, y, w), q, p)
        rhs = {}
        for cls in set(e):
            xe = [[x[i][j] if e[i] == cls else 0 for j in range(n)] for i in range(n)]
            we = [[w[i][j] if e[j] == cls else 0 for j in range(n)] for i in range(n)]
            check.add_into(rhs, check.outer((xe, y, we), p), p, 1)
        assert lhs == rhs
    must_fail("orbit-sum identity without the factor q", lemma_no_factor)

    # (f) Corollary 5 arithmetic with the older lower bound 14 for R<2,3,3>
    def cor_with_14():
        vals = {d: (9 if d == 1 else 14) + (14 if d == 1 else 9) for d in (1, 2)}
        assert min(vals.values()) == 24
    must_fail("Corollary 5 with R<2,3,3> = 14", cor_with_14)

    # (g) the cyclic witness at the wrong length (one step short of the orbit)
    def short_orbit():
        n, p = 2, 17
        a, b, c, t0 = check.cyclic_witness(n, p)
        total, _, _ = check.orbit_sum(a, b, c, t0, n ** 3 - 1, p)
        assert total == check.mm_tensor(n)
    must_fail("orbit truncated to n^3 - 1 terms", short_orbit)


def main():
    rng = random.Random(1224)
    e2, e3 = witness_char0(2), witness_char0(3)
    print(f"[PASS 1a] C_8 and C_27 witnesses in Q(zeta_N): {e2} and {e3} coefficients equal those of <2,2,2>, <3,3,3>")
    for n in (2, 3, 4):
        assert twists_over_Q(n, rng)
    print("[PASS 1b] twist identities over Q (n=2,3,4), conjugacy via traces of powers")
    cnt = 0
    for n in (2, 3, 4):
        for q in (2, 3, 5):
            assert lemma3_nondiagonal(n, q, rng)
            cnt += 1
    print(f"[PASS 1c] Lemma 3 in a random non-eigenbasis, {cnt} cases, projections as polynomials in a")
    m2, m3 = short_cyclic_fails(2), short_cyclic_fails(3)
    print(f"[PASS 2a] with a root of unity of order n^3 - 1 ({m2}, {m3}) the orbit never sums to <n,n,n> (every seed scale)")
    assert all(clock_shift_no_abelian_lift(n) for n in (2, 3, 4))
    print("[PASS 2b] clock and shift commute modulo scalars but have no commuting lifts (n=2,3,4)")
    assert unipotent_not_diagonalizable()
    print("[PASS 2c] u = I + E_01 over F_2 has order 2 = char and is not diagonalizable")
    o2, o3 = nontrivial_stabilizer(2), nontrivial_stabilizer(3)
    print(f"[PASS 2d] cyclic groups of orders {o2}, {o3} with stabilizer of order 2: l = n^3, sum = 2<n,n,n>, Psi injective in one coset (n=2,3)")
    mutations(rng)
    assert MUTATIONS == 7
    print(f"[PASS 3] {MUTATIONS}/7 mutations rejected")
    print("STRESS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
