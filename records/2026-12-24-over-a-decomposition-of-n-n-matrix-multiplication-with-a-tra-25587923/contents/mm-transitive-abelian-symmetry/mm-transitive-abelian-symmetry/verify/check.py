#!/usr/bin/env python3
"""Exact checks for the paper "Over C, a decomposition of n x n matrix multiplication
with a transitive finite cyclic group of sandwich symmetries has at least n^3 terms".

What this file checks (exact arithmetic over Z and over prime fields F_p; standard library only):
  Check 1  Sharpness in Theorem 1, abelian case: C_n^3 = {T(P^a, P^b, P^c)} acts simply
           transitively on the n^3 terms of the standard decomposition (n = 2..5), with commuting lifts.
  Check 2  Sharpness in Theorem 1, cyclic case: over F_p with a primitive n^3-th root of unity
           (n = 2, 3, 4, 5), the orbit of (J/n) x (J/n) x (J/n) under g = T(a, b, c) has exactly n^3
           terms and sums to <n,n,n> (all n^6 Brent equations); g has order n^3 modulo scalars.
  Check 3  The identities used in Theorem 2: tau_3 and tau_2 fix <n,n,n>; for sigma = tau_3 o T(a,b,c),
           sigma^3 = T(bca, cab, abc) with pairwise conjugate entries; for sigma = tau_2 o T(a,b,c),
           sigma^2 = T(c^-T a, b^-T b, a^-T c) with a^-T c = a^-T (c^-T a)^-T a^T (n = 2, 3, 4, random matrices).
  Check 4  Lemma 3 (orbit sums for a single-slot element of prime order) on random rank-one tensors.
  Check 5  The construction in Theorem 4: the two halves of a decomposition split by rows are fixed term
           by term by T(diag(I_d, lam I_{n-d}), I, I), and the eigenblocks of <n,n,n> under this element
           are <d,n,n> and <n-d,n,n> (n = 2..5, every d).
  Check 6  Arithmetic of Corollary 5 from the cited ranks R<1,3,3> = 9, R<2,3,3> = 15.
What it does not check: the proofs of Theorems 1, 2, 4 and Lemma 3 (they are on paper); the cited ranks.
"""
import itertools
import random
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------- matrices over F_p (lists of lists)
def ident(n, p):
    return [[1 % p if i == j else 0 for j in range(n)] for i in range(n)]


def mul(A, B, p):
    n, m, k = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(m)) % p for j in range(k)] for i in range(n)]


def tr(A):
    return [list(r) for r in zip(*A)]


def inv(A, p):
    n = len(A)
    M = [[A[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None:
            raise ValueError("singular matrix")
        M[c], M[piv] = M[piv], M[c]
        f = pow(M[c][c], p - 2, p)
        M[c] = [x * f % p for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                g = M[r][c]
                M[r] = [(M[r][j] - g * M[c][j]) % p for j in range(2 * n)]
    return [row[n:] for row in M]


def diag(vals, p):
    n = len(vals)
    return [[vals[i] % p if i == j else 0 for j in range(n)] for i in range(n)]


def unit(n, i, j):
    return [[1 if (r, c) == (i, j) else 0 for c in range(n)] for r in range(n)]


def rand_inv(n, p, rng):
    while True:
        A = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        try:
            inv(A, p)
            return A
        except ValueError:
            pass


def is_scalar(A, p):
    n = len(A)
    return all(A[i][j] % p == (A[0][0] % p if i == j else 0) for i in range(n) for j in range(n))


# ---------------------------------------------------------------- tensors in Mat_n^{(x)3}
def outer(t, p):
    """Rank-one tensor X (x) Y (x) Z as a dict over the index (i,j,k,l,m,o) of E_ij (x) E_kl (x) E_mo."""
    X, Y, Z = t
    n = len(X)
    out = {}
    for i, j in itertools.product(range(n), repeat=2):
        if X[i][j] % p == 0:
            continue
        for k, l in itertools.product(range(n), repeat=2):
            if Y[k][l] % p == 0:
                continue
            xy = X[i][j] * Y[k][l]
            for m, o in itertools.product(range(n), repeat=2):
                v = xy * Z[m][o] % p
                if v:
                    out[(i, j, k, l, m, o)] = v
    return out


def add_into(acc, d, p, coeff=1):
    for key, v in d.items():
        acc[key] = (acc.get(key, 0) + coeff * v) % p
        if acc[key] == 0:
            del acc[key]


def mm_tensor(n, rows=None):
    """<n,n,n> = sum E_ij (x) E_jk (x) E_ki, optionally restricted to first-factor rows i in `rows`."""
    rows = range(n) if rows is None else rows
    return {(i, j, j, k, k, i): 1 for i in rows for j in range(n) for k in range(n)}


def T_act(a, b, c, t, p):
    """T(a,b,c): X (x) Y (x) Z -> a X b^-1 (x) b Y c^-1 (x) c Z a^-1 (exact linear map)."""
    X, Y, Z = t
    ai, bi, ci = inv(a, p), inv(b, p), inv(c, p)
    return (mul(mul(a, X, p), bi, p), mul(mul(b, Y, p), ci, p), mul(mul(c, Z, p), ai, p))


def tau3(t):
    X, Y, Z = t
    return (Y, Z, X)


def tau2(t):
    X, Y, Z = t
    return (tr(Y), tr(X), tr(Z))


def tensor_map(f, tensor, n, p):
    """Apply a map defined on rank-one tensors to a sum of matrix-unit triples (linear extension)."""
    acc = {}
    for (i, j, k, l, m, o), v in tensor.items():
        add_into(acc, outer(f((unit(n, i, j), unit(n, k, l), unit(n, m, o))), p), p, v)
    return acc


def prim_root_of_unity(order, p):
    assert (p - 1) % order == 0
    for g in range(2, p):
        z = pow(g, (p - 1) // order, p)
        if all(pow(z, order // q, p) != 1 for q in prime_factors(order)):
            return z
    raise ValueError("no root")


def prime_factors(m):
    out, d = set(), 2
    while d * d <= m:
        while m % d == 0:
            out.add(d)
            m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def is_prime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def first_prime_1_mod(m, start=3):
    q = start
    while not (is_prime(q) and (q - 1) % m == 0):
        q += 1
    return q


# ---------------------------------------------------------------- Check 1
def check_abelian_sharp(n):
    p = 10007  # any prime works; entries are 0/1
    P = [[1 if i == (j + 1) % n else 0 for j in range(n)] for i in range(n)]  # e_j -> e_{j+1}
    Pw = [ident(n, p)]
    for _ in range(n - 1):
        Pw.append(mul(P, Pw[-1], p))
    for s in range(n):
        for t in range(n):
            assert mul(Pw[s], Pw[t], p) == mul(Pw[t], Pw[s], p)  # the lift is abelian
    terms = {(i, j, k): (unit(n, i, j), unit(n, j, k), unit(n, k, i)) for i in range(n) for j in range(n) for k in range(n)}
    orbit = []
    for (a, b, c) in itertools.product(range(n), repeat=3):
        img = T_act(Pw[a], Pw[b], Pw[c], terms[(0, 0, 0)], p)
        match = [key for key, tm in terms.items() if tm == img]
        assert len(match) == 1
        orbit.append(match[0])
        # the group permutes the decomposition: every term goes to a term
        for key, tm in terms.items():
            img2 = T_act(Pw[a], Pw[b], Pw[c], tm, p)
            assert img2 == terms[((key[0] + a) % n, (key[1] + b) % n, (key[2] + c) % n)]
    assert sorted(orbit) == sorted(terms)  # simply transitive on n^3 terms
    total = {}
    for tm in terms.values():
        add_into(total, outer(tm, p), p)
    assert total == mm_tensor(n)
    return len(orbit)


# ---------------------------------------------------------------- Check 2
def cyclic_witness(n, p):
    N = n ** 3
    z = prim_root_of_unity(N, p)
    a = diag([pow(z, i, p) for i in range(n)], p)
    b = diag([pow(z, n * j, p) for j in range(n)], p)
    c = diag([pow(z, n * n * k, p) for k in range(n)], p)
    ninv = pow(n, p - 2, p)
    J = [[ninv] * n for _ in range(n)]
    return a, b, c, (J, J, J)


def orbit_sum(a, b, c, t0, length, p):
    total, t, seen = {}, t0, []
    for _ in range(length):
        add_into(total, outer(t, p), p)
        seen.append(t)
        t = T_act(a, b, c, t, p)
    return total, seen, t


def check_cyclic_sharp(n, p):
    N = n ** 3
    a, b, c, t0 = cyclic_witness(n, p)
    total, seen, back = orbit_sum(a, b, c, t0, N, p)
    assert back == t0                           # g^N fixes t0
    assert len({repr(outer(s, p)) for s in seen}) == N  # the N terms are distinct tensors: orbit length N
    assert total == mm_tensor(n)                # all n^6 Brent equations
    # order of g modulo scalars is exactly N
    ga, gb, gc = ident(n, p), ident(n, p), ident(n, p)
    for s in range(1, N + 1):
        ga, gb, gc = mul(a, ga, p), mul(b, gb, p), mul(c, gc, p)
        scal = is_scalar(ga, p) and is_scalar(gb, p) and is_scalar(gc, p)
        assert scal == (s == N)
    # eigencharacter products Psi(i,j,k) = i + n j + n^2 k (exponents mod N) are a bijection onto Z/N
    psi = {(i + n * j + n * n * k) % N for i in range(n) for j in range(n) for k in range(n)}
    assert len(psi) == N
    return N


# ---------------------------------------------------------------- Check 3
def check_twists(n, p, rng):
    T = mm_tensor(n)
    assert tensor_map(tau3, T, n, p) == T
    assert tensor_map(tau2, T, n, p) == T
    for _ in range(3):
        a, b, c = rand_inv(n, p, rng), rand_inv(n, p, rng), rand_inv(n, p, rng)
        t = tuple([[rng.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(3))
        s3 = lambda u: tau3(T_act(a, b, c, u, p))
        A3, B3, C3 = mul(mul(b, c, p), a, p), mul(mul(c, a, p), b, p), mul(mul(a, b, p), c, p)
        assert outer(s3(s3(s3(t))), p) == outer(T_act(A3, B3, C3, t, p), p)
        assert B3 == mul(mul(inv(b, p), A3, p), b, p)
        assert C3 == mul(mul(a, A3, p), inv(a, p), p)
        s2 = lambda u: tau2(T_act(a, b, c, u, p))
        A2 = mul(tr(inv(c, p)), a, p)
        B2 = mul(tr(inv(b, p)), b, p)
        C2 = mul(tr(inv(a, p)), c, p)
        assert outer(s2(s2(t)), p) == outer(T_act(A2, B2, C2, t, p), p)
        assert C2 == mul(mul(tr(inv(a, p)), tr(inv(A2, p)), p), tr(a), p)
    return True


# ---------------------------------------------------------------- Check 4
def check_orbit_sum_lemma(n, q, rng, trials=4):
    """g = T(a, I, I), a = diag(zeta^e_i) of prime order q over F_p: sum_{s<q} g^s(x(x)y(x)z) equals
    q * sum_e x_e (x) y (x) z_{-e}, where x_e keeps the rows i with e_i = e and z_{-e} the columns."""
    p = first_prime_1_mod(q, 50)
    z = prim_root_of_unity(q, p)
    I = ident(n, p)
    count = 0
    for _ in range(trials):
        e = [rng.randrange(q) for _ in range(n)]
        if len(set(e)) < 2:
            e[0], e[-1] = 0, 1
        a = diag([pow(z, x, p) for x in e], p)
        x, y, w = ([[rng.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(3))
        lhs, _, back = orbit_sum(a, I, I, (x, y, w), q, p)
        assert back == (x, y, w)
        rhs = {}
        for cls in set(e):
            xe = [[x[i][j] if e[i] == cls else 0 for j in range(n)] for i in range(n)]
            we = [[w[i][j] if e[j] == cls else 0 for j in range(n)] for i in range(n)]
            add_into(rhs, outer((xe, y, we), p), p, q)
        assert lhs == rhs
        count += 1
    return count


# ---------------------------------------------------------------- Check 5
def check_single_slot_construction(n):
    p = 10007
    lam = 2
    cnt = 0
    for d in range(1, n):
        a = diag([1] * d + [lam] * (n - d), p)
        I = ident(n, p)
        assert not is_scalar(a, p)
        terms = [(unit(n, i, j), unit(n, j, k), unit(n, k, i)) for i in range(n) for j in range(n) for k in range(n)]
        for tm in terms:
            assert outer(T_act(a, I, I, tm, p), p) == outer(tm, p)   # fixed term by term (both halves), as tensors
        # eigenblocks: X -> aX has eigenvalue a_ii on E_ij; Z -> Z a^-1 has eigenvalue 1/a_ii on E_ki
        blocks = {}
        for (i, j, k, l, m, o) in mm_tensor(n):
            ev1, ev3 = a[i][i], inv(a, p)[o][o]
            assert ev1 * ev3 % p == 1               # zero-sum: the middle slot is the identity map
            blocks.setdefault(ev1, set()).add((i, j, k, l, m, o))
        assert set(blocks) == {1, lam}
        assert blocks[1] == set(mm_tensor(n, range(d)))          # <d,n,n>
        assert blocks[lam] == set(mm_tensor(n, range(d, n)))     # <n-d,n,n>
        assert len(blocks[1]) == d * n * n and len(blocks[lam]) == (n - d) * n * n
        cnt += 1
    return cnt


# ---------------------------------------------------------------- Check 6
def corollary5_value():
    R133, R233 = 9, 15  # cited: r(m,n,1) = mn; r(2,3,3) = 15 over every commutative ring
    vals = {d: (R133 if d == 1 else R233) + (R233 if d == 1 else R133) for d in (1, 2)}
    assert vals == {1: 24, 2: 24}
    return min(vals.values())


def main():
    rng = random.Random(20261224)
    sizes = [check_abelian_sharp(n) for n in range(2, 6)]
    assert sizes == [8, 27, 64, 125]
    print(f"[PASS Check 1] C_n^3 acts simply transitively on the standard decomposition, lengths {sizes} = n^3 (n=2..5)")

    prims = {2: 17, 3: 109, 4: 193, 5: 751}
    for n, p in prims.items():
        assert is_prime(p) and (p - 1) % n ** 3 == 0
        assert check_cyclic_sharp(n, p) == n ** 3
    print("[PASS Check 2] cyclic C_{n^3} orbit of (J/n)^{x3} sums to <n,n,n> over F_17, F_109, F_193, F_751 (n=2,3,4,5); orbit length and order n^3")

    for n in (2, 3, 4):
        assert check_twists(n, 1000003, rng)
    print("[PASS Check 3] tau_3, tau_2 fix <n,n,n>; (tau_3 T)^3 = T(bca,cab,abc) conjugate; (tau_2 T)^2 = T(c^-T a, b^-T b, a^-T c), a^-T c ~ (c^-T a)^-T (n=2,3,4)")

    tot = 0
    for n in (2, 3, 4):
        for q in (2, 3, 5, 7):
            tot += check_orbit_sum_lemma(n, q, rng)
    print(f"[PASS Check 4] Lemma 3 orbit-sum identity on {tot} random rank-one tensors (n=2,3,4; prime orders 2,3,5,7)")

    cnt = sum(check_single_slot_construction(n) for n in range(2, 6))
    print(f"[PASS Check 5] Theorem 4 construction: {cnt} pairs (n,d), terms fixed by T(diag(I_d, 2 I), I, I); eigenblocks <d,n,n> and <n-d,n,n>")

    v = corollary5_value()
    print(f"[PASS Check 6] Corollary 5 value: min_d R<d,3,3> + R<3-d,3,3> = {v}")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
