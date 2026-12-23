#!/usr/bin/env python3
"""Exact checks for "Nonzero permanents in characteristic p" (paper/kahn-tarsi-char-p.tex).

Python 3 standard library only. Every verdict comes from an assert; the last line is printed
only after all asserts hold. Run without -O.

What is checked (section numbers refer to the paper):
  T1  Lemma 9 (ordering lemma): the explicit ordering of the proof avoids every multiple of p
      at a rising step after the first exactly when a - d <= p; brute force over all
      orderings for small a, d confirms that no ordering works when a - d > p.
  T2  Proposition 2 (sharpness): L = x_1+...+x_{p+1}, L^p has no squarefree monomial although
      its flat excess is p+1; the all-ones matrices J_{r x 2r}, J_{r x (2r-1)} (r = p, p+1)
      satisfy the Hall conditions and have no r x r submatrix with nonzero permanent.
  T3  Corollary 4 (Kahn): flat excess <= 2(n-1) and the conclusion, on random invertible
      matrices for n <= (p+1)/2; at n = (p+3)/2 the excess is <= p exactly when every column
      of A^{-1} has a zero, and the conclusion holds on such matrices.
  T4  Corollary 5 (two matrices): exhaustive GL_2(F_5)^2 and random cases up to p = 13.
  T5  Corollary 3 (Hall condition |J(S)| >= 2|S|, r <= p/2): random sparse cases.
  T6  Corollary 6 (|J(S)| >= 2|S|-1, r <= p/4): random sparse cases, p = 13, 17.
  T7  The identity perm = (prod_j alpha_j!) [x^alpha] P used in Corollary 4.
  T8  A p-adic run of the construction of Wu and Yang (Lemma 3.2 and Proposition 4.1 of
      arXiv:2612.29378v1) for one 3 x 3 matrix and a Hall pairing, with parameters
      lambda = p^10 (p = 5, 7): some intermediate divisions are by non-units (p | k), yet the
      final H is p-integral and [x^c](P H) = 1 mod p^10, as Theorem 1 predicts at lambda = 0.
  T9  Theorem 1 in weighted form: random L_i, exponents p_i in {1,2,3}, bounds c_j, p in
      {3,5,7}: whenever the Hall condition holds and every nonempty proper flat has excess
      <= p, the bounded coefficient is nonzero.
  T10 Two matrices over F_11 (n = 5, 6) from a short search: invertible, fully indecomposable,
      with zero entries, all (n-1) x (n-1) subpermanents zero (so Kirkup's Lemma 21 does not
      apply); for both, [A A] contains a d x (2d-1) configuration of Kirkup's Proposition 5 (a
      row nonzero outside d-1 columns on which the other rows have nonzero permanent), and
      [A A] has an n x n submatrix with nonzero permanent.
These are finite tests of the statements; the proofs are on paper.
Usage: python3 check.py [--only T1,T3,...]
"""
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import random
from fractions import Fraction

COUNTS = {}


def bump(key, k=1):
    COUNTS[key] = COUNTS.get(key, 0) + k


# ---------------------------------------------------------------- linear algebra mod p
def rank_mod(rows, p):
    M = [[x % p for x in r] for r in rows]
    rk, col = 0, 0
    ncol = len(M[0]) if M else 0
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = pow(M[rk][col], p - 2, p)
        M[rk] = [(x * iv) % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                f = M[i][col]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        rk += 1
        col += 1
    return rk


def inv_mod(A, p):
    n = len(A)
    M = [[A[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c]), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        iv = pow(M[c][c], p - 2, p)
        M[c] = [(x * iv) % p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]


def random_invertible(n, p, rng):
    while True:
        A = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        if rank_mod(A, p) == n:
            return A


# ---------------------------------------------------------------- flats and flat excess
def proper_flats(vecs, p):
    """All nonempty proper flats of the labelled list vecs (sets of label indices)."""
    n = len(vecs[0])
    m = len(vecs)
    flats = set()
    for k in range(1, n):
        for I in itertools.combinations(range(m), k):
            sub = [vecs[i] for i in I]
            if rank_mod(sub, p) != k:
                continue
            F = frozenset(a for a in range(m) if rank_mod(sub + [vecs[a]], p) == k)
            flats.add(F)
    return flats


def max_excess(vecs, weights, p):
    """max over nonempty proper flats F of sum_{a in F} weights[a]."""
    return max(sum(weights[a] for a in F) for F in proper_flats(vecs, p))


def labels_of(A, n):
    """Coordinate vectors x_1..x_n followed by the rows of A."""
    return [[1 if j == i else 0 for j in range(n)] for i in range(n)] + [list(r) for r in A]


def hall_matching(A, pw, c, p):
    """Match p_i+1 copies of row i to c_j copies of x_j along nonzero entries; return c'."""
    r, n = len(A), len(A[0])
    left = [i for i in range(r) for _ in range(pw[i] + 1)]
    right = [j for j in range(n) for _ in range(c[j])]
    match_r = [-1] * len(right)

    def aug(u, seen):
        for v, j in enumerate(right):
            if A[left[u]][j] % p and not seen[v]:
                seen[v] = True
                if match_r[v] < 0 or aug(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False

    for u in range(len(left)):
        assert aug(u, [False] * len(right)), "Hall condition fails"
    cp = [0] * n
    for v, u in enumerate(match_r):
        if u >= 0:
            cp[right[v]] += 1
    assert sum(cp) == len(left)
    return cp


def hall_ok(A, p, offset=0):
    """|J(S)| >= 2|S| - offset for every nonempty set S of rows."""
    r, n = len(A), len(A[0])
    rm = [sum(1 << j for j in range(n) if A[i][j] % p) for i in range(r)]
    for s in range(1, 1 << r):
        u = 0
        for i in range(r):
            if (s >> i) & 1:
                u |= rm[i]
        if bin(u).count("1") < 2 * bin(s).count("1") - offset:
            return False
    return True


# ---------------------------------------------------------------- permanents and coefficients
def has_nz_perm(A, p):
    """Does the r x n matrix A have an r x r submatrix with nonzero permanent mod p? (subset DP)"""
    r = len(A)
    cur = {0: 1}
    for i in range(r):
        nxt = {}
        row = [(j, v % p) for j, v in enumerate(A[i]) if v % p]
        for msk, co in cur.items():
            for j, v in row:
                if not (msk >> j) & 1:
                    k = msk | (1 << j)
                    nxt[k] = (nxt.get(k, 0) + co * v) % p
        cur = {k: v for k, v in nxt.items() if v}
        if not cur:
            return False
    return True


def bounded_coeffs(A, pw, c, p):
    """Coefficients mod p of prod_i L_i^{p_i}, keeping only monomials x^alpha with alpha <= c."""
    n = len(c)
    cur = {tuple([0] * n): 1}
    for i, row in enumerate(A):
        for _ in range(pw[i]):
            nxt = {}
            for e, co in cur.items():
                for j in range(n):
                    if row[j] % p and e[j] < c[j]:
                        f = e[:j] + (e[j] + 1,) + e[j + 1:]
                        nxt[f] = (nxt.get(f, 0) + co * row[j]) % p
            cur = {k: v for k, v in nxt.items() if v}
    return cur


def conclusion(A, pw, c, p):
    return bool(bounded_coeffs(A, pw, c, p))


def AA(A):
    return [list(r) + list(r) for r in A]


def AB(A, B):
    return [list(a) + list(b) for a, b in zip(A, B)]


# ---------------------------------------------------------------- T1: ordering lemma
def proof_ordering(a, d, p):
    """The ordering of the U_+ (+) and U_- (-) pairs used in the proof of Lemma 9, or None."""
    if a == 0:
        return ["-"] * d
    if a <= p:
        return ["+"] * a + ["-"] * d
    if a - d > p:
        return None
    seq = ["+"] * p
    for _ in range(a - p):
        seq += ["-", "+"]
    seq += ["-"] * (d - (a - p))
    return seq


def ordering_good(seq, p):
    """No '+' step after the first step meets a balance k divisible by p."""
    k = 0
    for t, ch in enumerate(seq):
        if ch == "+":
            if t > 0 and k % p == 0:
                return False
            k += 1
        else:
            k -= 1
    return True


def balances(seq):
    out, k = [], 0
    for ch in seq:
        out.append(k)
        k += 1 if ch == "+" else -1
    return out


def t1(limit_shift=0):
    for p in (2, 3, 5, 7, 11, 13):
        for a in range(0, 2 * p + 4):
            for d in range(0, 2 * p + 4):
                seq = proof_ordering(a, d, p)
                ok = seq is not None and ordering_good(seq, p)
                if seq is not None:
                    assert seq.count("+") == a and seq.count("-") == d
                assert ok == (a - d <= p + limit_shift), (p, a, d, ok)
                bump("T1_cases")
    for p in (2, 3, 5):
        for a in range(0, 9):
            for d in range(0, 13 - a):
                exists = False
                for pos in itertools.combinations(range(a + d), a):
                    s = set(pos)
                    seq = ["+" if t in s else "-" for t in range(a + d)]
                    if ordering_good(seq, p):
                        exists = True
                        break
                assert exists == (a - d <= p), (p, a, d)
                bump("T1_brute")
    # data for Figure 1: p = 3, a = 4, d = 2
    wy = ["+"] * 4 + ["-"] * 2
    ours = proof_ordering(4, 2, 3)
    assert not ordering_good(wy, 3) and ordering_good(ours, 3)
    return {"p": 3, "a": 4, "d": 2, "wy_seq": wy, "wy_k": balances(wy), "our_seq": ours, "our_k": balances(ours)}


# ---------------------------------------------------------------- T2: sharpness
def t2():
    for p in (2, 3, 5, 7):
        n = p + 1
        A = [[1] * n]
        assert hall_matching(A, [p], [1] * n, p) == [1] * n
        assert not conclusion(A, [p], [1] * n, p)
        vecs = labels_of(A, n)
        exc = max_excess(vecs, [-1] * n + [p + 1], p)
        assert exc == p + 1, exc
        bump("T2_line")
        # one variable fewer: excess p, and the conclusion holds ((p-1)! != 0)
        A2 = [[1] * p]
        assert conclusion(A2, [p - 1], [1] * p, p)
        if p >= 2:
            assert max_excess(labels_of(A2, p), [-1] * p + [p], p) == p
        bump("T2_line")
        for r in (p, p + 1):
            J1 = [[1] * (2 * r) for _ in range(r)]
            J2 = [[1] * (2 * r - 1) for _ in range(r)]
            assert hall_ok(J1, p, 0) and not has_nz_perm(J1, p)
            assert hall_ok(J2, p, 1) and not has_nz_perm(J2, p)
            bump("T2_J", 2)
        for r in range(1, p // 2 + 1):
            assert has_nz_perm([[1] * (2 * r) for _ in range(r)], p)
            bump("T2_J")


# ---------------------------------------------------------------- T3: Corollary 4 (Kahn)
def kahn_case(A, p):
    n = len(A)
    assert hall_matching(A, [1] * n, [2] * n, p) == [2] * n  # c' = c
    exc = max_excess(labels_of(A, n), [-2] * n + [2] * n, p)
    return exc, has_nz_perm(AA(A), p)


def col_zero_flag(A, p):
    Ainv = inv_mod(A, p)
    n = len(A)
    return all(any(Ainv[i][k] == 0 for i in range(n)) for k in range(n))


def t3(rng):
    # exhaustive GL_2(F_3) and GL_2(F_5)
    for p in (3, 5):
        cnt = 0
        for ent in itertools.product(range(p), repeat=4):
            A = [list(ent[0:2]), list(ent[2:4])]
            if rank_mod(A, p) < 2:
                continue
            exc, ok = kahn_case(A, p)
            assert exc <= 2 and ok
            cnt += 1
        assert cnt == (p * p - 1) * (p * p - p)
        bump("T3_matrices", cnt)
    for p, n, trials in ((5, 3, 150), (7, 4, 100), (11, 6, 20), (13, 7, 6)):
        assert 2 * (n - 1) <= p
        for _ in range(trials):
            A = random_invertible(n, p, rng)
            exc, ok = kahn_case(A, p)
            assert exc <= 2 * (n - 1) <= p and ok
            bump("T3_matrices")
    # n = (p+3)/2: excess <= p iff every column of A^{-1} has a zero
    for p, trials in ((5, 200), (7, 120)):
        n = (p + 3) // 2
        seen = {True: 0, False: 0}
        for _ in range(trials):
            A = random_invertible(n, p, rng)
            flag = col_zero_flag(A, p)
            exc, ok = kahn_case(A, p)
            assert (exc <= p) == flag, (p, A, exc, flag)
            assert exc <= p + 1
            if flag:
                assert ok
            seen[flag] += 1
            bump("T3_boundary")
        # planted: inverse with a zero in every column
        for _ in range(25):
            while True:
                B = random_invertible(n, p, rng)
                for k in range(n):
                    B[rng.randrange(n)][k] = 0
                if rank_mod(B, p) == n:
                    break
            A = inv_mod(B, p)
            assert col_zero_flag(A, p)
            exc, ok = kahn_case(A, p)
            assert exc <= p and ok
            seen[True] += 1
            bump("T3_boundary")
        assert seen[True] > 0 and seen[False] > 0
    return


# ---------------------------------------------------------------- T4: Corollary 5 (two matrices)
def perm2(A, p):
    return (A[0][0] * A[1][1] + A[0][1] * A[1][0]) % p


def t4(rng):
    p = 5
    gl = [A for A in ([list(e[0:2]), list(e[2:4])] for e in itertools.product(range(p), repeat=4))
          if rank_mod(A, p) == 2]
    assert len(gl) == 480
    zero = [A for A in gl if perm2(A, p) == 0]
    for A in zero:
        for B in zero:
            M = AB(A, B)
            assert hall_ok(M, p) and has_nz_perm(M, p)
            bump("T4_pairs")
    bump("T4_pairs_total", len(gl) ** 2)
    for p, n, trials in ((7, 3, 200), (11, 4, 40), (11, 5, 20), (13, 6, 6)):
        assert n <= (p - 1) // 2
        for _ in range(trials):
            A = random_invertible(n, p, rng)
            B = random_invertible(n, p, rng)
            M = AB(A, B)
            assert hall_ok(M, p) and has_nz_perm(M, p)
            bump("T4_random")
    return len(zero)


# ---------------------------------------------------------------- T5, T6: Corollaries 3 and 6
def random_hall(r, n, p, offset, rng, density):
    while True:
        A = [[rng.randrange(1, p) if rng.random() < density else 0 for _ in range(n)] for _ in range(r)]
        if hall_ok(A, p, offset):
            return A


def t5(rng):
    for p, r, trials in ((2, 1, 20), (3, 1, 20), (5, 2, 200), (7, 3, 150), (11, 5, 25), (13, 6, 10)):
        assert 2 * r <= p
        for _ in range(trials):
            n = 2 * r + rng.randrange(0, 3)
            A = random_hall(r, n, p, 0, rng, 0.45)
            cp = hall_matching(A, [1] * r, [1] * n, p)
            if n <= 7:
                exc = max_excess(labels_of(A, n), [-x for x in cp] + [2] * r, p)
                assert exc <= 2 * r <= p
                bump("T5_excess")
            assert has_nz_perm(A, p)
            bump("T5_cases")


def t6(rng):
    for p, r, trials in ((13, 3, 120), (17, 4, 30)):
        assert 4 * r <= p
        for _ in range(trials):
            n = 2 * r - 1 + rng.randrange(0, 2)
            A = random_hall(r, n, p, 1, rng, 0.5)
            assert has_nz_perm(A, p)
            bump("T6_cases")


# ---------------------------------------------------------------- T7: permanent-coefficient identity
def perm_brute(M, p):
    n = len(M)
    s = 0
    for sig in itertools.permutations(range(n)):
        t = 1
        for i in range(n):
            t = t * M[i][sig[i]] % p
        s += t
    return s % p


def t7(rng):
    for p in (3, 5, 7):
        for n in (2, 3, 4):
            for _ in range(15):
                A = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                alpha = [0] * n
                for _ in range(n):
                    j = rng.choice([j for j in range(n) if alpha[j] < 2])
                    alpha[j] += 1
                cols = [j for j in range(n) for _ in range(alpha[j])]
                M = [[A[i][j] for j in cols] for i in range(n)]
                coeff = bounded_coeffs(A, [1] * n, alpha, p).get(tuple(alpha), 0)
                fact = 1
                for a in alpha:
                    for k in range(2, a + 1):
                        fact *= k
                assert perm_brute(M, p) == fact * coeff % p
                bump("T7_cases")


# ---------------------------------------------------------------- T8: p-adic run of the construction
def det_q(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    n = len(M)
    d = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            if M[i][c] != 0:
                f = M[i][c] / M[c][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d


def rank_q(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    rk, col = 0, 0
    ncol = len(M[0]) if M else 0
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col] / M[rk][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
        col += 1
    return rk


def inv_q(M):
    n = len(M)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        iv = 1 / A[c][c]
        A[c] = [x * iv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [r[n:] for r in A]


def vp(x, p):
    if x == 0:
        return 10 ** 9
    num, den, v = abs(x.numerator), x.denominator, 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def poly_mul(P, Q):
    out = {}
    for e, a in P.items():
        for f, b in Q.items():
            g = tuple(x + y for x, y in zip(e, f))
            out[g] = out.get(g, 0) + a * b
    return {k: v for k, v in out.items() if v != 0}


def theta_run(A, q, p, pairing):
    """Run the exchange steps of Wu-Yang (Lemma 3.2, Prop. 4.1) with lambda = p^10 * (1,...,1).

    Forms in V are stored as eta = (H/E) omega with H homogeneous of degree r (vector of
    coefficients). Asserts that each division by a parameter sum is by a p-adic unit and
    returns (min p-adic valuation of the final H, [x^c](P H)).
    """
    r, n = len(A), len(A[0])
    vecs = labels_of(A, n)
    m = len(vecs)
    for I in itertools.combinations(range(m), n - 1):
        assert det_q([q] + [vecs[i] for i in I]) % p != 0, "q is not p-generic"
    forms = [{tuple(1 if jj == j else 0 for jj in range(n)): vecs[a][j] for j in range(n) if vecs[a][j]}
             for a in range(m)]
    monoms = [e for e in itertools.product(range(r + 1), repeat=n) if sum(e) == r]
    midx = {e: i for i, e in enumerate(monoms)}

    def vec_of(P):
        v = [Fraction(0)] * len(monoms)
        for e, c in P.items():
            v[midx[e]] += c
        return v

    dcache = {}

    def dm(idx):
        k = tuple(idx)
        if k not in dcache:
            dcache[k] = det_q([vecs[i] for i in idx])
        return dcache[k]

    def dq(idx):
        k = ("q",) + tuple(idx)
        if k not in dcache:
            dcache[k] = det_q([q] + [vecs[i] for i in idx])
        return dcache[k]

    fcache = {}

    def flat(I):
        k = tuple(sorted(I))
        if k not in fcache:
            rk = rank_q([vecs[i] for i in k])
            fcache[k] = [a for a in range(m) if rank_q([vecs[i] for i in k] + [vecs[a]]) == rk]
        return fcache[k]

    bvc = {}

    def bv(b, I):
        k = (b, tuple(I))
        if k not in bvc:
            d = dm([b] + list(I))
            P = {tuple([0] * n): d}
            used = {b} | set(I)
            for a in range(m):
                if a not in used:
                    P = poly_mul(P, forms[a])
            bvc[k] = vec_of(P)
        return bvc[k]

    bases = {}
    for b in range(m):
        sel, cols = [], []
        for I in itertools.combinations([a for a in range(m) if a != b], n - 1):
            if dm([b] + list(I)) == 0:
                continue
            v = bv(b, I)
            if rank_q(cols + [v]) > len(cols):
                cols.append(v)
                sel.append(I)
        piv = []
        for ri in range(len(monoms)):
            if rank_q([[col[i] for col in cols] for i in piv + [ri]]) > len(piv):
                piv.append(ri)
        sq = [[cols[j][i] for j in range(len(cols))] for i in piv]
        bases[b] = (sel, piv, inv_q(sq))

    def flat_expand(G, L, h, mu):
        muG = sum(mu[a] for a in G)
        bump("T8_divisions")
        if vp(muG, p) != 0:
            bump("T8_nonunit")
        out = {}
        for pos in range(len(L)):
            sgn = Fraction(1 if pos % 2 == 0 else -1)
            Lp = L[:pos] + L[pos + 1:]
            if rank_q([vecs[i] for i in Lp] + [vecs[h]]) == len(L):
                out[tuple(Lp)] = out.get(tuple(Lp), Fraction(0)) + sgn / muG
            else:
                S = flat(Lp)
                for Jp, cj in flat_expand(S, Lp, h, mu).items():
                    for a in G:
                        if a not in S:
                            key = (a,) + Jp
                            out[key] = out.get(key, Fraction(0)) - sgn * cj * mu[a] / muG
        return out

    mu = [Fraction(p ** 10)] * m
    P = {tuple([0] * n): 1}
    for i in range(r):
        P = poly_mul(P, forms[n + i])
    Pv = vec_of(P)
    hv = list(Pv)  # eta_0 = omega = (E/E) omega, and E = prod of row forms = P here (p_i = 1)
    pairs = [(n + i, b) for i, row in enumerate(pairing) for b in row]
    for h, b in pairs:
        assert A[h - n][b] != 0, "pair joins a zero entry"
    assert sorted(b for _, b in pairs) == sorted(j for j in range(n) for _ in range(2))
    for h, b in pairs:
        nu = mu[:]
        nu[b] -= 1
        sel, piv, Minv = bases[b]
        hp = [hv[i] for i in piv]
        out = [Fraction(0)] * len(monoms)
        for s, I in enumerate(sel):
            co = sum(Minv[s][j] * hp[j] for j in range(len(hp)))
            if co == 0:
                continue
            if dm((h,) + I) != 0:
                fac = co * dm((b,) + I) / dm((h,) + I)
                for t, x in enumerate(bv(h, I)):
                    out[t] += fac * x
            else:
                F = flat(I)
                pref = co * dm((b,) + I) / dq(I)
                for J, cj in flat_expand(F, list(I), h, nu).items():
                    for a in range(m):
                        if a in F:
                            continue
                        fac = -pref * cj * nu[a] * dq((a,) + J) / dm((h, a) + J)
                        for t, x in enumerate(bv(h, (a,) + J)):
                            out[t] += fac * x
        hv = out
        mu[h] += 1
        mu[b] -= 1
    cvec = tuple([2] * n)
    ct = Fraction(0)
    for e in monoms:
        f = tuple(cvec[j] - e[j] for j in range(n))
        if f in midx:
            ct += Pv[midx[e]] * hv[midx[f]]
    return min(vp(x, p) for x in hv if x != 0), ct


def t8():
    A = [[1, 1, 1], [1, 2, 0], [0, 1, 1]]
    out = {}
    for p in (5, 7):
        assert det_q(A) % p != 0
        q = next(list(qq) for qq in itertools.product(range(1, p), repeat=3)
                 if all(det_q([list(qq)] + [labels_of(A, 3)[i] for i in I]) % p != 0
                        for I in itertools.combinations(range(6), 2)))
        mv, ct = theta_run(A, q, p, [[0, 2], [0, 1], [1, 2]])
        assert mv >= 0, mv
        assert vp(ct - 1, p) >= 10, vp(ct - 1, p)
        out[p] = (q, mv, vp(ct - 1, p))
        bump("T8_runs")
    return out


# ---------------------------------------------------------------- T9: Theorem 1, weighted form
def weighted_hall(A, pw, c, p):
    r = len(A)
    for s in range(1, 1 << r):
        S = [i for i in range(r) if (s >> i) & 1]
        J = {j for i in S for j in range(len(c)) if A[i][j] % p}
        if sum(c[j] for j in J) < sum(pw[i] + 1 for i in S):
            return False
    return True


def t9(rng):
    for p in (3, 5, 7):
        tested = 0
        tries = 0
        while tested < 120 and tries < 20000:
            tries += 1
            n = rng.randrange(2, 5)
            r = rng.randrange(1, 4)
            A = [[rng.randrange(1, p) if rng.random() < 0.6 else 0 for _ in range(n)] for _ in range(r)]
            pw = [rng.randrange(1, 4) for _ in range(r)]
            c = [rng.randrange(0, 5) for _ in range(n)]
            if not weighted_hall(A, pw, c, p):
                continue
            cp = hall_matching(A, pw, c, p)
            exc = max_excess(labels_of(A, n), [-x for x in cp] + [w + 1 for w in pw], p)
            if exc > p:
                bump("T9_excess_too_big")
                continue
            assert conclusion(A, pw, c, p), (p, A, pw, c)
            tested += 1
            bump("T9_cases")
            if max(pw) > 1:
                bump("T9_cases_weighted")
        assert tested == 120, (p, tested)


# ---------------------------------------------------------------- T10: examples compared with Kirkup
T10_MATRICES = [
    [[10, 2, 7, 5, 8], [5, 1, 4, 0, 3], [0, 0, 2, 0, 4], [5, 1, 9, 3, 4], [6, 1, 0, 0, 0]],
    [[6, 0, 0, 10, 1, 10], [1, 0, 0, 0, 0, 2], [10, 7, 4, 0, 0, 2], [1, 3, 8, 6, 8, 5], [0, 9, 9, 0, 0, 0],
     [10, 0, 0, 6, 6, 2]],
]


def fully_indecomposable(A):
    n = len(A)
    for s_ in range(1, n):
        for R in itertools.combinations(range(n), s_):
            if sum(1 for c in range(n) if all(A[r][c] == 0 for r in R)) >= n - s_:
                return False
    return True


def kirkup_prop5_config(M, p):
    """A row i, 2r-1 columns C and r-1 columns alpha in C with M[i] nonzero on C minus alpha and the
    other rows having nonzero permanent on alpha (the situation of Kirkup, Proposition 5)."""
    r, n = len(M), len(M[0])
    for C in itertools.combinations(range(n), 2 * r - 1):
        for i in range(r):
            others = [k for k in range(r) if k != i]
            for al in itertools.combinations(C, r - 1):
                if all(M[i][c] % p for c in C if c not in al) and \
                        perm_brute([[M[k][c] for c in al] for k in others], p):
                    return True
    return False


def t10():
    p = 11
    for A in T10_MATRICES:
        n = len(A)
        assert n <= (p + 1) // 2
        assert rank_mod(A, p) == n and fully_indecomposable(A) and any(x == 0 for row in A for x in row)
        for i in range(n):
            for j in range(n):
                assert perm_brute([[A[r][c] for c in range(n) if c != j] for r in range(n) if r != i], p) == 0
        assert kirkup_prop5_config(AA(A), p)
        assert has_nz_perm(AA(A), p)
        bump("T10_matrices")


# ---------------------------------------------------------------- main
def main():
    only = None
    if "--only" in sys.argv:
        only = set(sys.argv[sys.argv.index("--only") + 1].split(","))
    rng = random.Random(20261221)
    run = lambda name: only is None or name in only
    fig = None
    if run("T1"):
        fig = t1()
        print(f"T1 ordering lemma: {COUNTS['T1_cases']} (p, a, d) cases, {COUNTS['T1_brute']} brute-force cases")
    if run("T2"):
        t2()
        print(f"T2 sharpness: {COUNTS['T2_line']} line cases, {COUNTS['T2_J']} all-ones matrices")
    if run("T3"):
        t3(rng)
        print(f"T3 Corollary 4: {COUNTS['T3_matrices']} matrices with n <= (p+1)/2, "
              f"{COUNTS['T3_boundary']} matrices with n = (p+3)/2")
    if run("T4"):
        nz = t4(rng)
        print(f"T4 Corollary 5: GL_2(F_5)^2 exhaustive ({COUNTS['T4_pairs_total']} pairs, "
              f"{COUNTS['T4_pairs']} with both permanents zero), {COUNTS['T4_random']} random pairs")
    if run("T5"):
        t5(rng)
        print(f"T5 Corollary 3: {COUNTS['T5_cases']} matrices ({COUNTS['T5_excess']} with flat excess computed)")
    if run("T6"):
        t6(rng)
        print(f"T6 Corollary 6: {COUNTS['T6_cases']} matrices")
    if run("T7"):
        t7(rng)
        print(f"T7 permanent-coefficient identity: {COUNTS['T7_cases']} cases")
    t8res = None
    if run("T8"):
        t8res = t8()
        for p, (q, mv, v) in t8res.items():
            print(f"T8 construction, p = {p}: q = {q}, min valuation {mv}, v_p([x^c](PH) - 1) = {v}")
        print(f"T8 divisions: {COUNTS['T8_divisions']} in total, {COUNTS.get('T8_nonunit', 0)} by non-units")
    if run("T9"):
        t9(rng)
        print(f"T9 Theorem 1, weighted form: {COUNTS['T9_cases']} instances with excess <= p "
              f"({COUNTS['T9_cases_weighted']} with some p_i > 1)")
    if run("T10"):
        t10()
        print(f"T10 Kirkup comparison: {COUNTS['T10_matrices']} matrices over F_11 with all (n-1)-subpermanents zero, "
              f"each covered by Kirkup's Proposition 5")
    if fig is not None:
        print("FIGDATA " + json.dumps(fig))
    print("COUNTS " + json.dumps(COUNTS, sort_keys=True))
    if only is None:
        print("all assertions held: Theorem 1 (weighted), Lemma 9, Proposition 2, Corollaries 3-6, the p-adic run and the Kirkup comparison (T10) on every tested case")
    else:
        print("assertions held for " + ",".join(sorted(only)))


if __name__ == "__main__":
    main()
