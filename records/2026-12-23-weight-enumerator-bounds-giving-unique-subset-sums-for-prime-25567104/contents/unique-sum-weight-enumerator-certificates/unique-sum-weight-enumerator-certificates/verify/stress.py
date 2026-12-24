#!/usr/bin/env python3
"""
Stress tests: try to break the statements of the paper by routes independent of check.py.

  A  Lemma 2 and Lemma 1(b): the group-ring splitting lemma on random vector lists (p = 3, 5, 7),
     and the reduction step of Lemma 1(b) on every M in GL_3(F_3) with P(M) = 0.
  B  Theorem 4 (with the binomial-moment identity of its averaging step): U(p,n,d) recomputed as 1 + p^n E[F*(X)] - F*(0) by summing over the binomial
     distribution (not the closed form), for all primes 5 <= p <= 61; failure of the binomial
     majorant at (p,n) = (5,6), (7,8); brute force of W_K(1/4) on random codes K(M) with p = 5, n = 5.
  C  Proposition 3 (energy identity) by enumerating all scalings for a 2x2 matrix over F_5, and a
     unique sum found directly.
  D  Theorem 6: Krawtchouk values recomputed from generating polynomials; dual weight
     distributions of the 31 stored codes by enumerating the dual code; the (5,6,5,3) bound
     compared with the 31 actual values.
  E  Theorem 7(a): top coefficient of P_{k1,k2}(M) against per(J_{k2} (x) M)/(k2!)^n.
  F  Theorem 8(a),(b): expectation over all scalings by enumerating codewords in [-t,t]^d;
     the count 1008 of 1296 recomputed from codewords (check.py uses zonotope collisions).
  G  Proposition 9: W_C(x) >= W_MDS(x) on random codes, equality exactly for MDS codes.
  H  Theorem 10(b): every stored coset union checked as an independent set in the graph itself;
     elementary baselines built as explicit product sets and checked the same way.
  I  Mutations of the certificate files, each of which check.py and check_cpp must reject.
  J  Refusal under python -O (this file and check.py).
Every check asserts; a printed line follows the assertions it summarises.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(HERE, "..", "certs")
RNG = random.Random(20261223)


# ----------------------------------------------------------------------------- group rings
class GroupRing:
    """F_p[F_p^n] as lists of length p^n indexed by base-p integers (first coordinate most significant)."""

    def __init__(self, p, n):
        self.p, self.n, self.size = p, n, p ** n
        self.vecs = list(itertools.product(range(p), repeat=n))
        self.index = {v: i for i, v in enumerate(self.vecs)}

    def one(self):
        a = [0] * self.size
        a[0] = 1
        return a

    def times_one_minus_g(self, a, v, k=1):
        """a * (1 - g^v)^k."""
        p = self.p
        for _ in range(k):
            shift = [self.index[tuple((x + y) % p for x, y in zip(u, v))] for u in self.vecs]
            b = list(a)
            for i, c in enumerate(a):
                if c:
                    b[shift[i]] = (b[shift[i]] - c) % p
            a = b
        return a

    def product(self, vectors, mult=None):
        a = self.one()
        for i, v in enumerate(vectors):
            a = self.times_one_minus_g(a, v, 1 if mult is None else mult[i])
        return a


def det_mod(M, p):
    M = [row[:] for row in M]
    n, d = len(M), 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p


def inverse_mod(M, p):
    n = len(M)
    A = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] % p)
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p - 2, p)
        A[c] = [x * inv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def P_of(M, p):
    n = len(M)
    R = GroupRing(p, n)
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    return R.product(basis + [tuple(r) for r in M])


def is_zero(a):
    return not any(a)


def minor(M, r, c):
    return [[x for j, x in enumerate(row) if j != c] for i, row in enumerate(M) if i != r]


# ----------------------------------------------------------------------------- A
def stress_A():
    # Lemma 2: for any list of vectors and functional phi with 1 <= w <= p-1 vectors off ker(phi),
    # the product vanishes iff the product over the vectors in ker(phi) vanishes.
    trials = vanishing = 0
    for p, n in [(3, 2), (3, 3), (5, 2), (5, 3), (7, 2)]:
        R = GroupRing(p, n)
        for _ in range(160 if p ** n <= 125 else 60):
            phi = [RNG.randrange(p) for _ in range(n)]
            if not any(phi):
                continue
            k = RNG.randrange(2, 2 * n + 4)
            vs = [tuple(RNG.randrange(p) for _ in range(n)) for _ in range(k)]
            # force a few vectors into ker(phi) so that the kernel product can vanish
            off = [v for v in vs if sum(a * b for a, b in zip(phi, v)) % p]
            w = len(off)
            if not 1 <= w <= p - 1:
                continue
            on = [v for v in vs if not sum(a * b for a, b in zip(phi, v)) % p]
            full, ker = R.product(vs), R.product(on)
            assert is_zero(full) == is_zero(ker), (p, n, phi, vs)
            trials += 1
            vanishing += is_zero(full)
        # the hypothesis w <= p-1 is needed: w = p vectors e_1 (phi = first coordinate) vanish alone
        e1 = tuple(int(j == 0) for j in range(n))
        assert is_zero(R.product([e1] * p)) and not is_zero(R.product([e1] * (p - 1)))
    assert trials >= 400 and vanishing >= 20, (trials, vanishing)

    # Lemma 1(b) reduction on all of GL_3(F_3): whenever P(M) = 0 and (x, Mx) has weight <= p-1 = 2,
    # the kernel product Y_H vanishes and some M_{r,c} (c in supp x, r in supp Mx) is invertible
    # with P(M_{r,c}) = 0.
    p = 3
    R = GroupRing(p, 3)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    n_zero = n_low = 0
    for entries in itertools.product(range(p), repeat=9):
        M = [list(entries[0:3]), list(entries[3:6]), list(entries[6:9])]
        if det_mod(M, p) == 0:
            continue
        if not is_zero(R.product(basis + [tuple(r) for r in M])):
            continue
        n_zero += 1
        Minv = inverse_mod(M, p)
        for x in itertools.product(range(p), repeat=3):
            if not any(x):
                continue
            Mx = [sum(M[i][j] * x[j] for j in range(3)) % p for i in range(3)]
            w = sum(1 for v in x if v) + sum(1 for v in Mx if v)
            if w > p - 1:
                continue
            n_low += 1
            YH = R.product([basis[i] for i in range(3) if x[i] == 0] + [tuple(M[i]) for i in range(3) if Mx[i] == 0])
            assert is_zero(YH)
            ok = False
            for c in range(3):
                for r in range(3):
                    if x[c] and Mx[r] and Minv[c][r]:
                        B = minor(M, r, c)
                        assert det_mod(B, p) != 0
                        ok = ok or is_zero(P_of(B, p))
            assert ok
    assert n_zero > 0 and n_low > 0
    # P(M) != 0 on all of GL_2(F_5) and on random M in GL_3(F_5) (p >= 5; consistent with Lemma 1)
    for entries in itertools.product(range(5), repeat=4):
        M = [list(entries[:2]), list(entries[2:])]
        if det_mod(M, 5):
            assert not is_zero(P_of(M, 5))
    cnt = 0
    while cnt < 40:
        M = [[RNG.randrange(5) for _ in range(3)] for _ in range(3)]
        if det_mod(M, 5):
            assert not is_zero(P_of(M, 5))
            cnt += 1
    print(f"A: Lemma 2 held on {trials} random lists ({vanishing} with vanishing product); "
          f"Lemma 1(b) reduction held on all {n_zero} M in GL_3(F_3) with P(M) = 0 ({n_low} low-weight pairs).")


# ----------------------------------------------------------------------------- B
def primes_in(a, b):
    return [q for q in range(a, b + 1) if q > 1 and all(q % r for r in range(2, int(q ** 0.5) + 1))]


def U_by_sum(p, n, d):
    """1 + p^n E[F*(X)] - F*(0), X ~ Bin(2n, 1 - 1/p), and whether F* majorises (p-1)^{-w} on [d, 2n]."""
    N = 2 * n
    denom = math.comb(N - d, p - 1)
    F = [Fraction(math.comb(N - w, p - 1), denom * (p - 1) ** d) + Fraction(1, (p - 1) ** (N - p + 2))
         for w in range(N + 1)]
    E = sum(Fraction(math.comb(N, x) * (p - 1) ** x, p ** N) * F[x] for x in range(N + 1))
    maj = all(F[w] >= Fraction(1, (p - 1) ** w) for w in range(d, N + 1))
    return 1 + p ** n * E - F[0], maj


def weight_enum_K(M, p):
    """Weight distribution of K(M) = {(-M^T v, v)} by enumeration."""
    n = len(M)
    A = [0] * (2 * n + 1)
    for v in itertools.product(range(p), repeat=n):
        u = [(-sum(M[i][j] * v[i] for i in range(n))) % p for j in range(n)]
        A[sum(1 for a in u if a) + sum(1 for a in v if a)] += 1
    return A


def Kperp_distance_at_least(M, p, dmin):
    """True iff every nonzero (x, Mx) has weight >= dmin (vectors x enumerated by weight, early exit)."""
    n = len(M)
    cols = [[M[i][j] for i in range(n)] for j in range(n)]
    for wt in range(1, min(n, dmin - 1) + 1):
        for supp in itertools.combinations(range(n), wt):
            for vals in itertools.product(range(1, p), repeat=wt):
                Mx = [0] * n
                for j, v in zip(supp, vals):
                    cj = cols[j]
                    for i in range(n):
                        Mx[i] += v * cj[i]
                if wt + sum(1 for a in Mx if a % p) < dmin:
                    return False
    return True


def stress_B():
    count = 0
    for p in primes_in(5, 61):
        U, maj = U_by_sum(p, p, 3)
        assert maj and U < 2, p
        count += 1
        if p >= 11:
            U, maj = U_by_sum(p, p + 1, 3)
            assert maj and U < 2, p
            count += 1
        if p <= 19:
            for n in range(p, (3 * p) // 2 + 1):
                U, maj = U_by_sum(p, n, p)
                assert maj and U < 2, (p, n)
                count += 1
    # boundary: the binomial majorant does not give < 2 at (5,6,3) and (7,8,3); Newton majorants are needed
    for p in (5, 7):
        U, maj = U_by_sum(p, p + 1, 3)
        assert (not maj) or U >= 2, p
    # brute force: random M in GL_5(F_5) with d(K-perp) >= 5 and d(K) >= 3
    p, n = 5, 5
    U553 = U_by_sum(5, 5, 3)[0]
    found = tries = 0
    while found < 6 and tries < 20000:
        tries += 1
        M = [[RNG.randrange(1, p) for _ in range(n)] for _ in range(n)]
        if det_mod(M, p) == 0 or not Kperp_distance_at_least(M, p, p):
            continue
        A = weight_enum_K(M, p)
        dK = min(w for w in range(1, 2 * n + 1) if A[w])
        if dK < 3:
            continue
        W = sum(Fraction(A[w], (p - 1) ** w) for w in range(2 * n + 1))
        assert W <= U553 < 2, (M, W)
        # averaging step of Theorem 4: sum_w A_w C(N-w, r) = p^(n-r) C(N, r) for r < d(K-perp)
        for r in range(p):
            assert sum(A[w] * math.comb(2 * n - w, r) for w in range(2 * n + 1)) == p ** (n - r) * math.comb(2 * n, r)
        found += 1
    assert found == 6
    print(f"B: {count} binomial-majorant bounds recomputed by summation below 2 (primes 5..61); "
          f"majorant fails at (5,6,3) and (7,8,3); W_K(1/4) <= {U553} and the Pless identity of the averaging step "
          f"(r <= p-1) on {found} random codes K(M), p = n = 5.")


# ----------------------------------------------------------------------------- C
def stress_C():
    p, n = 5, 2
    M = [[1, 2], [3, 4]]
    A = weight_enum_K(M, p)
    W = sum(Fraction(A[w], (p - 1) ** w) for w in range(2 * n + 1))
    total = Fraction(0)
    unique_found = False
    rows = [tuple(r) for r in M]
    for lam in itertools.product(range(1, p), repeat=n):
        for mu in itertools.product(range(1, p), repeat=n):
            r = {}
            for S in itertools.product((0, 1), repeat=n):
                for T in itertools.product((0, 1), repeat=n):
                    w = tuple((S[i] * lam[i] + sum(T[j] * mu[j] * rows[j][i] for j in range(n))) % p
                              for i in range(n))
                    r[w] = r.get(w, 0) + 1
            total += sum(v * v for v in r.values())
            unique_found = unique_found or (1 in r.values())
    E = total / (p - 1) ** (2 * n)
    assert E == 4 ** n * W, (E, W)
    assert unique_found
    print(f"C: E[energy] = 4^n W_K(1/(p-1)) = {E} for M = [[1,2],[3,4]] over F_5; a unique sum exists.")


# ----------------------------------------------------------------------------- D
def kraw_genfun(N, q):
    """K[w][k] = coefficient of z^w in (1 + (q-1)z)^(N-k) (1-z)^k."""
    K = [[0] * (N + 1) for _ in range(N + 1)]
    for k in range(N + 1):
        poly = [1]
        for _ in range(N - k):
            poly = [a + (q - 1) * b for a, b in zip(poly + [0], [0] + poly)]
        for _ in range(k):
            poly = [a - b for a, b in zip(poly + [0], [0] + poly)]
        for w in range(N + 1):
            K[w][k] = poly[w]
    return K


def parse_frac(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def stress_D():
    data = json.load(open(os.path.join(CERTS, "delsarte_unique_sum_certs.json")))
    for rec in data["full_delsarte_dual_certs"]:
        p, n, dp, d = rec["p"], rec["n"], rec["d_perp"], rec["d_primal"]
        N = 2 * n
        K = kraw_genfun(N, p)
        D = int(rec["common_denominator"])
        lam = [Fraction(int(s), D) for s in rec["lambda_numerators"]]
        z = Fraction(p - 2, 2 * (p - 1))
        sc = Fraction(4, p) ** n
        assert all(lam[w] <= 0 for w in range(d, N + 1))
        for k in range(dp, N + 1):
            assert sum(lam[w] * K[w][k] for w in range(N + 1)) >= sc * z ** k
        G0 = sum(lam[w] * K[w][0] for w in range(N + 1))
        ub = sc + p ** n * lam[0] - G0
        assert ub == parse_frac(rec["upper_bound"]) and ub < 2
    bound_5653 = next(parse_frac(r["upper_bound"]) for r in data["full_delsarte_dual_certs"]
                      if (r["p"], r["n"], r["d_perp"], r["d_primal"]) == (5, 6, 5, 3))
    cen = json.load(open(os.path.join(CERTS, "f5_12_6_6_unique_sum_census.json")))
    p = 5
    wes = set()
    for rec in cen["classes"]:
        G = rec["G"]
        Mb = [row[6:] for row in G]                       # G = [I | Mb]
        H = [[(-Mb[i][j]) % p for i in range(6)] + [int(j == r) for r in range(6)] for j in range(6)]  # [-Mb^T | I]
        B = [0] * 13
        for c in itertools.product(range(p), repeat=6):
            v = [sum(c[i] * H[i][j] for i in range(6)) % p for j in range(12)]
            B[sum(1 for a in v if a)] += 1
        assert B == rec["B"]
        A = rec["A"]
        WC = sum(Fraction(A[w], 4 ** w) for w in range(13))
        WCp = sum(Fraction(B[w], 4 ** w) for w in range(13))
        assert WC <= bound_5653 and WCp <= bound_5653
        # the binomial-moment identity holds exactly for r < 6 = d(C-perp) and fails at r = 6
        for r in range(6):
            assert sum(A[w] * math.comb(12 - w, r) for w in range(13)) == p ** (6 - r) * math.comb(12, r)
        assert sum(A[w] * math.comb(12 - w, 6) for w in range(13)) != math.comb(12, 6)
        wes.add(tuple(A))
    assert len(wes) == 9   # nine distinct weight enumerators among the 31 classes
    print(f"D: 7 dual certificates rechecked with generating-function Krawtchouk values; dual weight "
          f"distributions of 31 codes by enumeration (9 distinct); all 62 values W(1/4) <= {bound_5653}; "
          f"Pless identity exact for r <= 5 and failing at r = 6 on all 31.")


# ----------------------------------------------------------------------------- E
def permanent(A):
    n = len(A)
    total = 0
    for perm in itertools.permutations(range(n)):
        prod = 1
        for i in range(n):
            prod *= A[i][perm[i]]
            if not prod:
                break
        total += prod
    return total


def stress_E():
    cases = 0
    for p, n, reps in [(5, 2, 12), (7, 2, 6), (5, 3, 4)]:
        R = GroupRing(p, n)
        basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        for _ in range(reps):
            M = [[RNG.randrange(p) for _ in range(n)] for _ in range(n)]
            if det_mod(M, p) == 0:
                continue
            for k2 in range(1, p - 1):
                k1 = p - 1 - k2
                if n * k2 > 8:
                    continue
                a = R.product(basis + [tuple(r) for r in M], [k1] * n + [k2] * n)
                # Kronecker product J_{k2} (x) M  (n*k2 square)
                JM = [[M[i % n][j % n] for j in range(n * k2)] for i in range(n * k2)]
                coeff = permanent(JM) * pow(math.factorial(k2) ** n, p - 2, p) % p
                assert all(c == coeff for c in a), (p, n, M, k1, k2)
                MT = [list(r) for r in zip(*M)]
                assert a == R.product(basis + [tuple(r) for r in MT], [k1] * n + [k2] * n)
                cases += 1
    assert cases >= 25
    print(f"E: top-socle formula per(J (x) M)/(k2!)^n and transpose invariance held in {cases} cases.")


# ----------------------------------------------------------------------------- F
def code_from_parity(P, p):
    """All codewords of ker(P) (P: m x d)."""
    d = len(P[0])
    return [v for v in itertools.product(range(p), repeat=d)
            if all(sum(r[j] * v[j] for j in range(d)) % p == 0 for r in P)]


def stress_F():
    checked = 0
    for p, d, m, t, pts in [(7, 4, 2, 1, [0, 1, 2, 3]), (7, 5, 3, 1, [0, 1, 2, 3, 4]), (11, 3, 2, 2, [0, 1, 2]),
                            (7, 4, 2, 1, None)]:
        if pts is None:      # a non-MDS code: rows (1,1,0,0), (0,0,1,1)
            P = [[1, 1, 0, 0], [0, 0, 1, 1]]
        else:
            P = [[pow(a, r, p) for a in pts] for r in range(m)]
        C = code_from_parity(P, p)
        A = [0] * (d + 1)
        for v in C:
            A[sum(1 for a in v if a)] += 1
        x = Fraction(2 * t, p - 1)
        W = sum(A[w] * x ** w for w in range(d + 1))
        box = set(list(range(t + 1)) + list(range(p - t, p)))
        tot, free, parity_ok = 0, 0, True
        scalings = list(itertools.product(range(1, p), repeat=d))
        Cset = C
        for lam in scalings:
            inv = [pow(l, p - 2, p) for l in lam]
            # C_lambda = ker(P diag(lambda)) = lambda^{-1} o C
            cnt = sum(1 for v in Cset if any(v) and all((inv[j] * v[j]) % p in box for j in range(d)))
            tot += cnt
            free += (cnt == 0)
            parity_ok = parity_ok and cnt % 2 == 0
        assert Fraction(tot, len(scalings)) == W - 1, (p, d, m, t)
        assert parity_ok
        assert Fraction(free, len(scalings)) >= 1 - (W - 1) / 2
        if (p, d, m) == (7, 5, 3):
            assert free == 1008 * 6 and Fraction(free, len(scalings)) == Fraction(7, 9)
        checked += 1
    print(f"F: expectation identity, even counts and Markov bound checked over all scalings for {checked} codes; "
          f"collision-free fraction 7/9 for [5,2,4]_7 recomputed from codewords.")


# ----------------------------------------------------------------------------- G
def W_MDS(p, d, m, x):
    return 1 + sum(math.comb(d, r) * (1 - x) ** r * x ** (d - r) * (p ** (d - m - r) - 1) for r in range(d - m + 1))


def stress_G():
    xs = [Fraction(1, 7), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)]
    n_mds = n_non = 0
    for p, d, m in [(5, 4, 2), (5, 5, 2), (5, 5, 3), (7, 4, 2), (7, 5, 2), (7, 6, 3), (5, 7, 3)]:
        for trial in range(25):
            if trial == 0 and d <= p + 1:
                P = [[pow(a, r, p) for a in range(d)] for r in range(m)] if d <= p else None
                if P is None:
                    continue
            else:
                P = [[RNG.randrange(p) for _ in range(d)] for _ in range(m)]
            if det_mod([row[:m] for row in P], p) == 0 and \
                    all(det_mod([[row[j] for j in cols] for row in P], p) == 0 for cols in itertools.combinations(range(d), m)):
                continue          # not full rank
            C = code_from_parity(P, p)
            if len(C) != p ** (d - m):
                continue
            A = [0] * (d + 1)
            for v in C:
                A[sum(1 for a in v if a)] += 1
            dmin = min(w for w in range(1, d + 1) if A[w])
            mds = dmin == m + 1
            for x in xs:
                W = sum(A[w] * x ** w for w in range(d + 1))
                Wm = W_MDS(p, d, m, x)
                assert W >= Wm
                assert (W == Wm) == mds, (p, d, m, A, x)
            n_mds += mds
            n_non += not mds
    assert n_mds >= 5 and n_non >= 30
    assert W_MDS(7, 5, 2, Fraction(1, 3)) == Fraction(145, 27)
    print(f"G: W_C(x) >= W_MDS(x) at 5 points on {n_mds + n_non} random codes; equality exactly for the {n_mds} MDS codes.")


# ----------------------------------------------------------------------------- H
def independent(S, p, t, d):
    Sset = set(S)
    steps = [s for s in itertools.product(range(-t, t + 1), repeat=d) if any(s)]
    for v in S:
        for s in steps:
            if tuple((a + b) % p for a, b in zip(v, s)) in Sset:
                return False
    return True


def local_search_2d(p, t, iters, seed):
    V = list(itertools.product(range(p), repeat=2))
    idx = {v: i for i, v in enumerate(V)}
    D = [(a, b) for a in range(-t, t + 1) for b in range(-t, t + 1) if (a, b) != (0, 0)]
    N = [[idx[((x + a) % p, (y + b) % p)] for a, b in D] for (x, y) in V]
    rnd = random.Random(seed)
    inS, cnt = [False] * len(V), [0] * len(V)
    best = []

    def flip(v, on):
        inS[v] = on
        for u in N[v]:
            cnt[u] += 1 if on else -1
    for _ in range(iters):
        free = [v for v in range(len(V)) if not inS[v] and cnt[v] == 0]
        if free:
            flip(rnd.choice(free), True)
        else:
            one = [v for v in range(len(V)) if not inS[v] and cnt[v] == 1]
            v = rnd.choice(one) if one and rnd.random() < 0.9 else rnd.randrange(len(V))
            if inS[v]:
                continue
            for u in N[v]:
                if inS[u]:
                    flip(u, False)
            flip(v, True)
        if sum(inS) > len(best):
            best = [V[i] for i in range(len(V)) if inS[i]]
    return best


def stress_H():
    data = json.load(open(os.path.join(CERTS, "zonotope_macwilliams_certs.json")))
    one_dim, two_dim = {}, {}
    for (p, t) in [(5, 1), (7, 1), (11, 1), (13, 1), (7, 2), (11, 2), (13, 2)]:
        one = [(i * (t + 1),) for i in range(p // (t + 1))]
        assert independent(one, p, t, 1)
        best = []
        for seed in range(6):
            cand = local_search_2d(p, t, 60000, seed)
            if len(cand) > len(best):
                best = cand
        assert independent(best, p, t, 2)
        one_dim[(p, t)], two_dim[(p, t)] = one, best
    expected_baseline = {"C5_d3_t1": 10, "C5_d4_t1": 25, "C7_d4_t1": 100, "C7_d5_t1": 300, "C7_d6_t1": 1000,
                         "C11_d4_t1": 729, "C13_d4_t1": 1521, "C7sq_d3_t2": 8, "C11sq_d3_t2": 33,
                         "C13sq_d3_t2": 68, "C13sq_d5_t2": 1156}
    below = equal = above = 0
    for rec in data["packings"]:
        p, d, m, t = rec["p"], rec["d"], rec["m"], rec["t"]
        P = rec["P_lambda"]
        C = code_from_parity(P, p)
        I = set()
        for tr in rec["translates"]:
            # a point x with P x = tr: solve on the first m columns (Vandermonde, invertible)
            sub = [row[:m] for row in P]
            inv = inverse_mod(sub, p)
            x0 = [sum(inv[i][j] * tr[j] for j in range(m)) % p for i in range(m)] + [0] * (d - m)
            for c in C:
                I.add(tuple((a + b) % p for a, b in zip(x0, c)))
        assert len(I) == rec["certified_alpha"] and independent(list(I), p, t, d)
        # elementary baseline: products of the explicit 1- and 2-dimensional sets
        best = 0
        for k2 in range(d // 2 + 1):
            k1 = d - 2 * k2
            best = max(best, len(two_dim[(p, t)]) ** k2 * len(one_dim[(p, t)]) ** k1)
        assert best == expected_baseline[rec["label"]], (rec["label"], best)
        if d <= 4 and best <= 1600:
            k2 = max(range(d // 2 + 1), key=lambda k: len(two_dim[(p, t)]) ** k * len(one_dim[(p, t)]) ** (d - 2 * k))
            parts = [two_dim[(p, t)]] * k2 + [one_dim[(p, t)]] * (d - 2 * k2)
            S = [tuple(itertools.chain(*c)) for c in itertools.product(*parts)]
            assert len(S) == best and independent(S, p, t, d)
        a = rec["certified_alpha"]
        below += a < best
        equal += a == best
        above += a > best
    assert (below, equal, above) == (6, 3, 2)
    # the two larger ones are for C_7 (d = 5, 6): 343 < 367 and 1029 < 3 * 367 = 1101 (Polak-Schrijver)
    assert {r["label"]: r["certified_alpha"] for r in data["packings"]}["C7_d5_t1"] < 367
    assert {r["label"]: r["certified_alpha"] for r in data["packings"]}["C7_d6_t1"] < 3 * 367
    print(f"H: 11 coset unions checked as independent sets in the graphs; against explicit product sets "
          f"6 are smaller, 3 equal, 2 larger (C_7, d = 5, 6: 343 and 1029, below 367 and 3 * 367 from Polak-Schrijver).")


# ----------------------------------------------------------------------------- I
def build_cpp(tmp):
    exe = os.path.join(tmp, "check_cpp")
    subprocess.run(["clang++", "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                    os.path.join(HERE, "check_cpp.cpp"), "-o", exe], check=True)
    return exe


def run_both(cert_dir, exe):
    r1 = subprocess.run([sys.executable, os.path.join(HERE, "check.py"), cert_dir], capture_output=True, text=True)
    r2 = subprocess.run([exe, cert_dir], capture_output=True, text=True)
    return r1.returncode, r2.returncode


def stress_I():
    tmp = tempfile.mkdtemp(prefix="stress_")
    try:
        exe = build_cpp(tmp)
        base = os.path.join(tmp, "base")
        shutil.copytree(CERTS, base)
        assert run_both(base, exe) == (0, 0)

        def load(name):
            return json.load(open(os.path.join(base, name)))

        def F_star_U(p, n, d):
            N = 2 * n
            den = math.comb(N - d, p - 1)
            U = (1 + Fraction((p ** (n - p + 1) - 1) * math.comb(N, p - 1), den * (p - 1) ** d)
                 + Fraction(p ** n - 1, (p - 1) ** (N - p + 2)))
            return [str(U.numerator), str(U.denominator)]

        def m_maxn(f):
            d = f("delsarte_unique_sum_certs.json")
            for r in d["binomial_lagrange_certs"]:
                if r["tag"] == "max_n_closed_form_dp" and r["p"] == 79:
                    r["n"] = 149
                    r["upper_bound"] = F_star_U(79, 149, 79)
            return {"delsarte_unique_sum_certs.json": d}

        def m_label(f):
            d = f("zonotope_macwilliams_certs.json")
            src = next(r for r in d["packings"] if r["label"] == "C5_d3_t1")
            i = next(i for i, r in enumerate(d["packings"]) if r["label"] == "C13sq_d5_t2")
            fake = dict(src)
            fake["label"] = "C13sq_d5_t2"
            d["packings"][i] = fake
            return {"zonotope_macwilliams_certs.json": d}

        def m_K(f):
            d = f("zonotope_macwilliams_certs.json")
            r = next(r for r in d["packings"] if r["label"] == "C11_d4_t1")
            r["K_translates"] = 1
            r["translates"] = r["translates"][:1]
            r["certified_alpha"] = 121
            return {"zonotope_macwilliams_certs.json": d}

        def m_overlap(f):
            d = f("zonotope_macwilliams_certs.json")
            r = next(r for r in d["packings"] if r["label"] == "C7_d5_t1")
            r["translates"][1] = list(r["translates"][0])
            return {"zonotope_macwilliams_certs.json": d}

        def m_markov(f):
            d = f("zonotope_macwilliams_certs.json")
            d["markov_sharpness_census_5_2_7"]["collision_free_count"] = 1009
            return {"zonotope_macwilliams_certs.json": d}

        def m_sep(f):
            d = f("zonotope_macwilliams_certs.json")
            d["first_moment_separation_C7_d5"]["W_MDS_direct"] = ["144", "27"]
            return {"zonotope_macwilliams_certs.json": d}

        def m_dual_lambda(f):
            d = f("delsarte_unique_sum_certs.json")
            r = d["full_delsarte_dual_certs"][3]
            r["lambda_numerators"][0] = str(int(r["lambda_numerators"][0]) - 1)
            return {"delsarte_unique_sum_certs.json": d}

        def m_dual_sign(f):
            d = f("delsarte_unique_sum_certs.json")
            r = d["full_delsarte_dual_certs"][0]
            w = r["d_primal"]
            r["lambda_numerators"][w] = str(abs(int(r["lambda_numerators"][w])) + 1)
            return {"delsarte_unique_sum_certs.json": d}

        def m_fstar_ub(f):
            d = f("delsarte_unique_sum_certs.json")
            r = d["binomial_lagrange_certs"][0]
            r["upper_bound"] = [str(int(r["upper_bound"][0]) - 1), r["upper_bound"][1]]
            return {"delsarte_unique_sum_certs.json": d}

        def m_newton(f):
            d = f("delsarte_unique_sum_certs.json")
            r = d["newton_degree_p_minus_1_certs"][0]
            a, b = int(r["newton_coeffs"][2][0]), int(r["newton_coeffs"][2][1])
            g = Fraction(a + 1, b)
            r["newton_coeffs"][2] = [str(g.numerator), str(g.denominator)]
            return {"delsarte_unique_sum_certs.json": d}

        def m_census_G(f):
            d = f("f5_12_6_6_unique_sum_census.json")
            G = d["classes"][4]["G"]
            G[0][11] = (G[0][11] + 1) % 5
            return {"f5_12_6_6_unique_sum_census.json": d}

        def m_census_W(f):
            d = f("f5_12_6_6_unique_sum_census.json")
            d["max_W_C_perp"] = ["2508174", "2097152"]
            return {"f5_12_6_6_unique_sum_census.json": d}

        def m_f3(f):
            d = f("transpose_asymmetry_certs.json")
            d["f3_ajt_asymmetry"]["MT_ajt_witness_x"] = [1, 1, 2]
            return {"transpose_asymmetry_certs.json": d}

        def m_f5(f):
            d = f("transpose_asymmetry_certs.json")
            d["f5_group_ring_asymmetry"]["cases"][0]["support_size_M"] += 1
            return {"transpose_asymmetry_certs.json": d}

        def m_bool(f):
            d = f("zonotope_macwilliams_certs.json")
            next(r for r in d["packings"] if r["label"] == "C5_d3_t1")["t"] = True
            return {"zonotope_macwilliams_certs.json": d}

        raw_mutations = {
            "duplicate key": ("zonotope_macwilliams_certs.json", lambda s: s.replace('"label": "C5_d3_t1",', '"label": "C5_d3_t1", "p": 5,', 1)),
            "float literal": ("delsarte_unique_sum_certs.json", lambda s: s.replace('"p": 5', '"p": 5.0', 1)),
            "trailing garbage": ("transpose_asymmetry_certs.json", lambda s: s + "\n{}"),
        }
        json_mutations = {
            "max_n not maximal (p = 79, 150 -> 149)": m_maxn, "packing label spoofed": m_label,
            "translates K 6 -> 1": m_K, "overlapping translates": m_overlap, "Markov count 1009": m_markov,
            "separation value 144/27": m_sep, "dual lambda_0 perturbed": m_dual_lambda,
            "dual sign flipped": m_dual_sign, "binomial bound misstated": m_fstar_ub,
            "Newton coefficient perturbed": m_newton, "census generator entry changed": m_census_G,
            "census maximum misstated": m_census_W, "F_3 witness changed": m_f3, "F_5 support size changed": m_f5,
            "boolean in integer field": m_bool,
        }
        rejected_py = rejected_cpp = 0
        total = 0
        for name, fn in json_mutations.items():
            mdir = os.path.join(tmp, "m%02d" % total)
            shutil.copytree(base, mdir)
            for fname, obj in fn(lambda n: json.load(open(os.path.join(base, n)))).items():
                json.dump(obj, open(os.path.join(mdir, fname), "w"), indent=1)
            rp, rc = run_both(mdir, exe)
            assert rp != 0 and rc != 0, f"mutation not rejected: {name} (python {rp}, c++ {rc})"
            rejected_py += rp != 0
            rejected_cpp += rc != 0
            total += 1
        for name, (fname, fn) in raw_mutations.items():
            mdir = os.path.join(tmp, "m%02d" % total)
            shutil.copytree(base, mdir)
            s = open(os.path.join(base, fname)).read()
            s2 = fn(s)
            assert s2 != s
            open(os.path.join(mdir, fname), "w").write(s2)
            rp, rc = run_both(mdir, exe)
            assert rp != 0 and rc != 0, f"mutation not rejected: {name} (python {rp}, c++ {rc})"
            rejected_py += rp != 0
            rejected_cpp += rc != 0
            total += 1
        assert rejected_py == rejected_cpp == total == 18
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"I: {total} mutated certificate sets, each rejected by both check.py and check_cpp.")


# ----------------------------------------------------------------------------- J
def stress_J():
    r = subprocess.run([sys.executable, "-O", os.path.join(HERE, "check.py")], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in r.stderr
    r = subprocess.run([sys.executable, "-O", os.path.abspath(__file__)], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in r.stderr
    print("J: check.py and stress.py refuse to run under python -O.")


if __name__ == "__main__":
    for f in (stress_A, stress_B, stress_C, stress_D, stress_E, stress_F, stress_G, stress_H, stress_I, stress_J):
        f()
    print("All stress checks hold.")
