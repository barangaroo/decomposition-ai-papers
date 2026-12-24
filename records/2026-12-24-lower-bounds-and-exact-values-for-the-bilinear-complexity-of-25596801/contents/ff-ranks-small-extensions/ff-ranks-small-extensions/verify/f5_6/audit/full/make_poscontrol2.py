if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Positive controls: genuine bilinear algorithms for F_{5^n}=F5[x]/(f) built from
# polynomial evaluation at the 6 points of P^1(F5) plus Karatsuba at degree-2 places.
# n=3: R=5 (points 0..3, inf); n=4: R=9; n=5: R=12; n=6: R=15.
# Output scrambled (common random permutation, random diagonals on C1,C2) so the solver
# must rediscover the compensating diagonal on C3.  Also emits "negative" controls:
# the same algorithm with one column of C3 perturbed should usually give 0 solutions.
import random, sys, itertools
P = 5; INV = [0, 1, 3, 2, 4]
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def polymulmod(a, b, f):
    n = len(f) - 1; h = [0] * (2 * n)
    for i, x in enumerate(a):
        for j, y in enumerate(b): h[i + j] = (h[i + j] + x * y) % P
    for k in range(len(h) - 1, n - 1, -1):   # f monic
        c = h[k]
        if c:
            for i in range(n + 1): h[k - n + i] = (h[k - n + i] - c * f[i]) % P
    return h[:n]

def irreducible(n):
    for coeffs in itertools.product(range(P), repeat=n):
        f = list(coeffs) + [1]
        if f[0] == 0: continue
        # irreducible iff x^(5^n) = x mod f and no smaller-degree factor: brute check no roots in subfields via gcd: use x^(5^k) != x for k<n proper divisors
        def powx(e):
            r = [1] + [0] * (n - 1); base = [0, 1] + [0] * (n - 2) if n > 1 else [0]
            while e:
                if e & 1: r = polymulmod(r, base, f)
                base = polymulmod(base, base, f); e >>= 1
            return r
        X = [0, 1] + [0] * (n - 2)
        if powx(P ** n) != X: continue
        if any(powx(P ** k) == X for k in range(1, n) if n % k == 0): continue
        return f
quad_irr = [g for g in ([c0, c1, 1] for c0 in range(P) for c1 in range(P))
            if all((r * r + g[1] * r + g[0]) % P for r in range(P))]

def algorithm(n, nquad):
    # evaluation functionals on polynomials a of degree < n: list of (vecA, vecB) per mult
    A = []; B = []
    for alpha in range(P):
        v = [pow(alpha, i, P) for i in range(n)]; A.append(v); B.append(v)
    v = [0] * (n - 1) + [1]; A.append(v); B.append(v)    # infinity: leading coeffs
    for g in quad_irr[:nquad]:
        # a mod g = a0 + a1 t ; coefficients of t^i mod g
        red = []
        for i in range(n):
            # compute t^i mod g
            poly = [0] * (i + 1); poly[i] = 1
            for k in range(i, 1, -1):
                c = poly[k]
                if c:
                    poly[k - 2] = (poly[k - 2] - c * g[0]) % P; poly[k - 1] = (poly[k - 1] - c * g[1]) % P; poly[k] = 0
            red.append((poly + [0, 0])[:2])
        a0 = [red[i][0] for i in range(n)]; a1 = [red[i][1] for i in range(n)]
        s = [(x + y) % P for x, y in zip(a0, a1)]
        A += [a0, a1, s]; B += [a0, a1, s]
    return A, B

def solve_L(A, B, f, n):
    # find L (n x R) with sum_r L[:,r] A[r]x B[r]y = x*y mod f for all basis x=e_i, y=e_j
    R = len(A)
    rows = []  # equations per output coordinate k: unknown L[k][r]; for each (i,j): sum_r L[k][r] A[r][i] B[r][j] = target_k
    Pm = [[A[r][i] * B[r][j] % P for r in range(R)] for i in range(n) for j in range(n)]
    targets = []
    for i in range(n):
        for j in range(n):
            ei = [0] * n; ei[i] = 1; ej = [0] * n; ej[j] = 1
            targets.append(polymulmod(ei, ej, f))
    L = []
    for k in range(n):
        M = [Pm[e][:] + [targets[e][k]] for e in range(len(Pm))]
        # gaussian elimination
        piv = []; r = 0
        for c in range(R):
            p = next((i for i in range(r, len(M)) if M[i][c]), None)
            if p is None: continue
            M[r], M[p] = M[p], M[r]; iv = INV[M[r][c]]; M[r] = [x * iv % P for x in M[r]]
            for i in range(len(M)):
                if i != r and M[i][c]:
                    fct = M[i][c]; M[i] = [(x - fct * y) % P for x, y in zip(M[i], M[r])]
            piv.append(c); r += 1
        assert all(not row[R] for row in M[r:]), 'inconsistent'
        sol = [0] * R
        for i, c in enumerate(piv): sol[c] = M[i][R]
        L.append(sol)
    # verify
    for i in range(n):
        for j in range(n):
            ei = [0] * n; ei[i] = 1; ej = [0] * n; ej[j] = 1
            t = polymulmod(ei, ej, f)
            for k in range(n):
                assert sum(L[k][r] * A[r][i] * B[r][j] for r in range(R)) % P == t[k]
    return L

def emit(n, nquad, out, negative=False):
    f = irreducible(n)
    A, B = algorithm(n, nquad); R = len(A)
    L = solve_L(A, B, f, n)
    G1 = [[A[r][i] for r in range(R)] for i in range(n)]
    G2 = [[B[r][i] for r in range(R)] for i in range(n)]
    G3 = [row[:] for row in L]
    perm = list(range(R)); random.shuffle(perm)
    D1 = [random.randint(1, 4) for _ in range(R)]; D2 = [random.randint(1, 4) for _ in range(R)]
    def ap(G, D):
        H = [[0] * R for _ in G]
        for i, row in enumerate(G):
            for r in range(R): H[i][perm[r]] = row[r] * (D[r] if D else 1) % P
        return H
    H1, H2, H3 = ap(G1, D1), ap(G2, D2), ap(G3, None)
    if negative:  # perturb: replace one column of C3 randomly
        c = random.randrange(R)
        for i in range(n): H3[i][c] = random.randrange(P)
    out.write(f"{n} {R}\n")
    for H in (H1, H2, H3):
        for row in H: out.write(' '.join(map(str, row)) + '\n')
    return f, R


def emit2(n, nquad, out, negative=False):
    f = irreducible(n)
    A, B = algorithm(n, nquad); R = len(A)
    L = solve_L(A, B, f, n)
    G1 = [[A[r][i] for r in range(R)] for i in range(n)]
    G2 = [[B[r][i] for r in range(R)] for i in range(n)]
    G3 = [row[:] for row in L]
    perm = list(range(R)); random.shuffle(perm)
    D1 = [random.randint(1, 4) for _ in range(R)]; D2 = [random.randint(1, 4) for _ in range(R)]
    D3 = [random.randint(1, 4) for _ in range(R)]
    def ap(G, D):
        H = [[0] * R for _ in G]
        for i, row in enumerate(G):
            for r in range(R): H[i][perm[r]] = row[r] * D[r] % P
        return H
    H1, H2, H3 = ap(G1, D1), ap(G2, D2), ap(G3, D3)
    # original term r: a_r b_r l_r ; new columns: (D1 a)(D2 b)(D3 l) so planted d_r = (D1 D2 D3)^{-1}
    d = [0] * R
    for r in range(R): d[perm[r]] = INV[D1[r] * D2[r] * D3[r] % P]
    s = INV[d[0]]; d = [x * s % P for x in d]
    if negative:
        c = random.randrange(R)
        for i in range(n): H3[i][c] = random.randrange(P)
    out.write(f"{n} {R}\n")
    for H in (H1, H2, H3):
        for row in H: out.write(' '.join(map(str, row)) + '\n')
    return d

seed = int(sys.argv[1]); random.seed(seed)
with open(f'pos2_seed{seed}.txt', 'w') as out, open(f'pos2_seed{seed}_planted.txt', 'w') as pl:
    for n, nq in [(2, 0), (3, 0), (4, 1), (5, 2), (6, 3)]:
        d = emit2(n, nq, out); pl.write(''.join(map(str, d)) + '\n')
with open(f'neg2_seed{seed}.txt', 'w') as out:
    for n, nq in [(4, 1), (5, 2), (6, 3)]:
        for _ in range(2): emit2(n, nq, out, negative=True)
