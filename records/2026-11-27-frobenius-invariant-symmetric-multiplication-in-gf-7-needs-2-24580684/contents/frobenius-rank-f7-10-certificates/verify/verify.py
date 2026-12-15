#!/usr/bin/env python3
"""Exact checks for "Frobenius-invariant symmetric multiplication in F_{7^10} needs 25 products".

Python 3 standard library only, all arithmetic exact in F_7. Run from this folder:
    python3 -I verify.py
Writes ../logs/scan_solutions.txt and ../logs/t5.txt (input for scan.c).

Checks:
 [A] x^10 - 2x - 1 is irreducible over F_7 (so K = F_7[x]/(f) = F_{7^10}).
 [B] data/rank23_symmetric.json is a symmetric multiplication formula of length 23.
 [C] data/rank25_invariant_symmetric.json is a symmetric multiplication formula of length 25
     whose terms are permuted by sigma(z) = z^7, with orbit sizes 10, 10, 5.
 [D] Structure facts used in Section 2: dimensions of K_+, K_-, F = F_49 and their
     intersections; theta0 in F with tau(theta0) = -theta0 and theta0^2 = 3; 3 is a non-square mod 7;
     the Griesmer number g_7(5, 4) = 8.
 [E] Proposition 4.2 (the finite computation): over K_+ = F_{7^5}, in a normal basis,
     (i) no one-orbit decomposition, (ii) all two-orbit decompositions (each unique given its orbits),
     (iii) no pair of them related by a non-square twist of both weight classes.
     Control: with a square twist there are matches.
 [F] Positive control: the (+,+,+) block of the rank-25 formula is one of the decompositions in [E].
"""
import json, os, sys, time

q = 7
INV = [0, 1, 4, 5, 2, 3, 6]
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
LOGS = os.path.join(HERE, "..", "logs")
F10 = [6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 1]  # x^10 - 2x - 1, low to high
N = 10


# ---------------- polynomial arithmetic over F_7 ----------------
def trim(p):
    p = [c % q for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pmod(a, m):
    a = trim(a)
    m = trim(m)
    while len(a) >= len(m) and any(a):
        c = a[-1] * INV[m[-1]] % q
        s = len(a) - len(m)
        for i, x in enumerate(m):
            a[s + i] = (a[s + i] - c * x) % q
        a = trim(a)
    return a


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % q
    return trim(r)


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while any(b):
        a, b = b, pmod(a, b)
    return a


def ppowmod(a, e, m):
    r, b = [1], pmod(a, m)
    while e:
        if e & 1:
            r = pmod(pmul(r, b), m)
        b = pmod(pmul(b, b), m)
        e >>= 1
    return r


def irreducible(f):
    n = len(f) - 1
    x = [0, 1]
    if ppowmod(x, q ** n, f) != pmod(x, f):
        return False
    for p in {2, 5}:  # prime divisors of n = 10
        h = ppowmod(x, q ** (n // p), f) + [0, 0]
        h[1] = (h[1] - 1) % q  # h = x^(q^(n/p)) - x mod f
        g = pgcd(f, trim(h))
        if len(g) > 1:
            return False
    return True


# ---------------- K = F_7[x]/(f) as length-10 vectors ----------------
def kmul(a, b):
    r = pmod(pmul(trim(a), trim(b)), F10)
    return r + [0] * (N - len(r))


def unit(i, n=N):
    e = [0] * n
    e[i] = 1
    return e


def add(a, b):
    return [(x + y) % q for x, y in zip(a, b)]


def scal(c, a):
    return [c * x % q for x in a]


def rank(rows):
    A = [list(r) for r in rows]
    if not A:
        return 0
    r = 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = INV[A[r][c]]
        A[r] = [x * iv % q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][t] - f * A[r][t]) % q for t in range(len(A[0]))]
        r += 1
    return r


def solve_unique(cols, b):
    """Solve sum_j x_j cols[j] = b; return the unique solution, or None if inconsistent / not unique."""
    m, k = len(b), len(cols)
    A = [[cols[j][i] for j in range(k)] + [b[i]] for i in range(m)]
    r, piv = 0, []
    for c in range(k):
        p = next((i for i in range(r, m) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        iv = INV[A[r][c]]
        A[r] = [x * iv % q for x in A[r]]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][t] - f * A[r][t]) % q for t in range(k + 1)]
        piv.append(c)
        r += 1
    if any(A[i][k] for i in range(r, m)):
        return None, -1
    x = [0] * k
    for i, c in enumerate(piv):
        x[c] = A[i][k]
    return x, k - r


def check_formula(U, V, W):
    for i in range(N):
        for j in range(N):
            want = kmul(unit(i), unit(j))
            got = [sum(U[r][i] * V[r][j] * W[r][k] for r in range(len(U))) % q for k in range(N)]
            if got != want:
                return False
    return True


def main():
    t0 = time.time()
    os.makedirs(LOGS, exist_ok=True)

    # [A]
    assert irreducible(F10)
    print("[A] PASS  x^10 - 2x - 1 is irreducible over F_7")

    # [B]
    d23 = json.load(open(os.path.join(DATA, "rank23_symmetric.json")))
    assert d23["poly_coeffs_low_to_high"] == F10 and len(d23["U"]) == 23 and d23["U"] == d23["V"]
    assert check_formula(d23["U"], d23["V"], d23["W"])
    print("[B] PASS  symmetric multiplication formula of length 23 (so mu_7^sym(10) <= 23)")

    # Frobenius
    Fcols = [ppowmod(unit(j), 7, F10) for j in range(N)]
    Fcols = [c + [0] * (N - len(c)) for c in Fcols]

    def sig(v):
        return [sum(Fcols[j][i] * v[j] for j in range(N)) % q for i in range(N)]

    def sigk(v, k):
        for _ in range(k % 10):
            v = sig(v)
        return v

    assert sigk(unit(1), 10) == unit(1) and sigk(unit(1), 5) != unit(1) and sigk(unit(1), 2) != unit(1)

    # [C]
    d25 = json.load(open(os.path.join(DATA, "rank25_invariant_symmetric.json")))
    U, V, W = d25["U"], d25["V"], d25["W"]
    assert d25["poly_coeffs_low_to_high"] == F10 and len(U) == 25 and U == V
    assert check_formula(U, V, W)
    Sinv = [sigk(unit(j), 9) for j in range(N)]  # sigma^{-1}(e_j)

    def act(t):  # sigma . (u x v x w) = (u o sigma^-1) x (v o sigma^-1) x sigma(w)
        u, v, w = t
        return (tuple(sum(u[i] * Sinv[j][i] for i in range(N)) % q for j in range(N)),
                tuple(sum(v[i] * Sinv[j][i] for i in range(N)) % q for j in range(N)),
                tuple(sig(list(w))))

    def flat(t):
        u, v, w = t
        return tuple(u[i] * v[j] * w[k] % q for i in range(N) for j in range(N) for k in range(N))

    terms = [(tuple(U[r]), tuple(V[r]), tuple(W[r])) for r in range(25)]
    fl = [flat(t) for t in terms]
    pos = {x: i for i, x in enumerate(fl)}
    assert len(pos) == 25
    perm = [pos[flat(act(t))] for t in terms]  # KeyError would mean: not invariant
    orbits, seen = [], set()
    for r in range(25):
        if r in seen:
            continue
        o, s = [r], perm[r]
        while s != r:
            o.append(s)
            s = perm[s]
        seen |= set(o)
        orbits.append(o)
    assert sorted(len(o) for o in orbits) == [5, 10, 10]
    print("[C] PASS  symmetric formula of length 25, terms permuted by Frobenius, orbit sizes 10, 10, 5")

    # [D]
    def tau(v):
        return sigk(v, 5)

    def dim_fixed(k, sign):
        M = [[(sigk(unit(j), k)[i] - sign * (1 if i == j else 0)) % q for j in range(N)] for i in range(N)]
        return N - rank(M)

    assert dim_fixed(5, 1) == 5 and dim_fixed(5, -1) == 5 and dim_fixed(2, 1) == 2
    projF = lambda v: [sum(c) % q for c in zip(*[sigk(v, 2 * k) for k in range(5)])]
    Fb = []
    for j in range(N):
        c = projF(unit(j))
        if rank(Fb + [c]) > len(Fb):
            Fb.append(c)
    assert len(Fb) == 2
    th = None
    for c0 in range(q):
        for c1 in range(q):
            t = [(c0 * a + c1 * b) % q for a, b in zip(*Fb)]
            if any(t) and tau(t) == scal(6, t) and kmul(t, t) == scal(3, unit(0)):
                th = t
    assert th is not None
    assert sorted({x * x % q for x in range(1, q)}) == [1, 2, 4] and 3 not in {1, 2, 4}
    g = sum(-(-4 // 7 ** i) for i in range(5))
    assert g == 8
    print("[D] PASS  dim K_+ = dim K_- = 5, dim F_49 = 2; theta0 in F_49 with tau(theta0) = -theta0, theta0^2 = 3 (a non-square mod 7); g_7(5,4) = 8")

    # normal basis of K_+
    e = None
    for mask in range(1, q ** 3):
        x = [(mask // q ** t) % q for t in range(3)] + [0] * 7
        x = add(x, tau(x))
        if any(x) and rank([sigk(x, j) for j in range(5)]) == 5:
            e = x
            break
    E = [sigk(e, j) for j in range(5)]
    T5 = [[solve_unique(E, kmul(E[i], E[j]))[0] for j in range(5)] for i in range(5)]
    with open(os.path.join(LOGS, "t5.txt"), "w") as fh:
        fh.write(" ".join(str(T5[i][j][k]) for i in range(5) for j in range(5) for k in range(5)) + "\n")

    # [E] scan. Shift S: (S v)_j = v_{j-1}; sigma acts on functionals and on K_+ coordinates by S.
    S = lambda v, s: tuple(v[(j - s) % 5] for j in range(5))
    # Frobenius invariance of T5 and of the ansatz lets us keep only the 25 equations with i = 0.
    for i in range(5):
        for j in range(5):
            for k in range(5):
                assert T5[i][j][k] == T5[(i + 1) % 5][(j + 1) % 5][(k + 1) % 5]
    eqs = [(0, j, k) for j in range(5) for k in range(5)]
    rhs = [T5[i][j][k] for (i, j, k) in eqs]

    def normp(v):
        l = next(x for x in v if x)
        return tuple(x * INV[l] % q for x in v)

    pts = sorted({normp([(m // q ** t) % q for t in range(5)]) for m in range(1, q ** 5)})
    assert len(pts) == 2801
    seen, free, fixed = set(), [], []
    for p in pts:
        if p in seen:
            continue
        orb = {normp(S(p, s)) for s in range(5)}
        seen |= orb
        (free if len(orb) == 5 else fixed).append(p)
    assert len(free) == 560 and fixed == [(1, 1, 1, 1, 1)]

    def orbit_cols(a):  # column for weight coordinate m: sum_s (S^s a)_i (S^s a)_j [k == m + s]
        cols = []
        for m in range(5):
            col = []
            for (i, j, k) in eqs:
                s = (k - m) % 5
                col.append(a[(i - s) % 5] * a[(j - s) % 5] % q)
            cols.append(col)
        return cols

    C = [orbit_cols(a) for a in free]
    J = [1] * 25
    singles = sum(1 for o in range(560) if solve_unique(C[o] + [J], rhs)[1] >= 0)
    assert singles == 0
    sols = []
    nonunique = 0
    for o1 in range(560):
        for o2 in range(o1 + 1, 560):
            x, nul = solve_unique(C[o1] + C[o2] + [J], rhs)
            if nul < 0:
                continue
            if nul > 0:
                nonunique += 1
            sols.append((free[o1], tuple(x[0:5]), free[o2], tuple(x[5:10]), x[10]))
    # every reported solution must satisfy the full 125 equations
    for a1, w1, a2, w2, c in sols:
        for i in range(5):
            for j in range(5):
                for k in range(5):
                    val = c
                    for a, w in ((a1, w1), (a2, w2)):
                        for s in range(5):
                            val += a[(i - s) % 5] * a[(j - s) % 5] * w[(k - s) % 5]
                    assert val % q == T5[i][j][k]
    assert nonunique == 0
    with open(os.path.join(LOGS, "scan_solutions.txt"), "w") as fh:
        for a1, w1, a2, w2, c in sols:
            fh.write(" ".join(map(str, a1 + w1 + a2 + w2 + (c,))) + "\n")
    n0 = sum(1 for s in sols if s[4] == 0)
    print(f"[E] PASS  560 free orbits, 1 fixed; 0 one-orbit decompositions; {len(sols)} two-orbit decompositions "
          f"({n0} with c = 0, {len(sols) - n0} with c != 0), each unique given its orbits")

    SQ, NSQ = (1, 2, 4), (3, 5, 6)

    def wclass(w, scalars):
        return min(tuple(m * x % q for x in S(w, s)) for s in range(5) for m in scalars)

    plus = set()
    for a1, w1, a2, w2, c in sols:
        plus.add((wclass(w1, SQ), wclass(w2, SQ)))
        plus.add((wclass(w2, SQ), wclass(w1, SQ)))
    glue = sum(1 for a1, w1, a2, w2, c in sols if (wclass(w1, NSQ), wclass(w2, NSQ)) in plus)
    ctrl = sum(1 for a1, w1, a2, w2, c in sols if (wclass(w1, SQ), wclass(w2, SQ)) in plus)
    assert glue == 0 and ctrl > 0
    print(f"[E] PASS  0 pairs related by a non-square twist of both weight classes (square-twist control: {ctrl} matches)")

    # [F] positive control from the rank-25 formula
    def blockterm(t):
        u, v, w = t
        a = tuple(sum(u[i] * b[i] for i in range(N)) % q for b in E)
        pw = scal(4, add(list(w), tau(list(w))))  # projection onto K_+
        return a, tuple(solve_unique(E, pw)[0])

    found = []
    for o in orbits:
        if len(o) == 10:
            a, w = blockterm(terms[o[0]])
            lam = next(x for x in a if x)
            found.append((normp(a), tuple(2 * lam * lam * x % q for x in w)))
    # (If the size-5 orbit contributed to this block, the two size-10 orbits alone would not
    #  decompose T5 and the lookup below would fail.)

    def canon(a, w):
        best = None
        for s in range(5):
            sa = S(a, s)
            lam = next(x for x in sa if x)
            cand = (normp(sa), tuple(lam * lam * x % q for x in S(w, s)))
            best = cand if best is None or cand < best else best
        return best
    target = sorted(canon(a, w) for a, w in found)
    hit = [s for s in sols if sorted([canon(s[0], s[1]), canon(s[2], s[3])]) == target]
    assert len(hit) == 1
    print("[F] PASS  the (+,+,+) block of the rank-25 formula is one of the two-orbit decompositions in [E]")
    print(f"ALL CHECKS PASSED ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()
