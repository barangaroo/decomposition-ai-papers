#!/usr/bin/env python3
"""Stress tests that try to break the results of the paper (all checks assert).

A. Direct count. L is recomputed from its definition by a transfer count over consecutive
   triples (no operator, no Fourier analysis), and m^15 <= N^5 L is checked for every subset
   of every abelian group of order <= 6 and for seeded random subsets of the groups of
   order 7 to 10.
B. Operator identities and the sparse lemmas on small hosts, in exact rational arithmetic:
   t = tr(T^5) = N^5 L / m^15 (Lemma 13), the trace bound (3.1) for the three parameter rows,
   the local bound K_i >= kappa(h_i) of (3.2), and y >= Y of (3.3), on Cayley sum graphs and on
   seeded random regular bipartite graphs that are not Cayley graphs.
C. Weighted density statement on small groups: t(f) >= 1 for seeded random rational
   f : Z_n -> [0, 39/4] of mean one, computed exactly.
D. Pair bookkeeping recomputed by a second route (closed-form counts per N) and compared with
   the numbers in the paper.
E. Mutations, each of which must be rejected: three corrupted density certificates (program 1),
   and for the sparse test the constant 1081/10 raised to 1082/10 at (800, 80), the local bound
   without its F^2 term at (800, 82), and the parameter row of C <= 10 used at (800, 72).
"""
import copy
import itertools
import json
import os
import random
import sys
from fractions import Fraction as Q

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sparse_bernstein as SB  # noqa: E402
import sparse_sturm as SS      # noqa: E402

ROWS = [(Q(11, 10), Q(1)), (Q(23, 20), Q(11, 10)), (Q(13, 10), Q(5, 4))]


# ---------------------------------------------------------------- groups
def cyclic_product(mods):
    elems = list(itertools.product(*[range(k) for k in mods]))
    idx = {e: i for i, e in enumerate(elems)}
    add = [[idx[tuple((x + y) % k for x, y, k in zip(a, b, mods))] for b in elems] for a in elems]
    return len(elems), add


def count_L(N, add, A):
    """#{(x, y) in G^5 x G^5 : x_i + y_{i+d} in A, i mod 5, d in {0,1,2}}.

    y_j must satisfy x_{j-2} + y_j, x_{j-1} + y_j, x_j + y_j in A, so
    L = sum over x of prod_j c(x_{j-2}, x_{j-1}, x_j), c(a, b, c) = #{y : a+y, b+y, c+y in A}.
    Evaluated as the trace of the fifth power of a transfer matrix on pairs (x_{j-1}, x_j)."""
    inA = [False] * N
    for s in A:
        inA[s] = True
    c = [[[0] * N for _ in range(N)] for _ in range(N)]
    for a in range(N):
        for b in range(N):
            for cc in range(N):
                c[a][b][cc] = sum(1 for y in range(N) if inA[add[a][y]] and inA[add[b][y]] and inA[add[cc][y]])
    # T[(a,b),(b,c)] = c(a,b,c); T2[(a,b),(c,d)] = c(a,b,c) c(b,c,d)
    S = N * N
    T2 = [[0] * S for _ in range(S)]
    for a in range(N):
        for b in range(N):
            row = T2[a * N + b]
            for cc in range(N):
                v = c[a][b][cc]
                if v:
                    for d in range(N):
                        row[cc * N + d] += v * c[b][cc][d]
    T4 = [[sum(T2[i][k] * T2[k][j] for k in range(S) if T2[i][k]) for j in range(S)] for i in range(S)]
    # tr(T^5) = sum T4[(a,b),(c,a)] * T[(c,a),(a,b)] = sum T4[(a,b),(c,a)] c(c,a,b)
    return sum(T4[a * N + b][cc * N + a] * c[cc][a][b] for a in range(N) for b in range(N) for cc in range(N))


def part_A():
    rng = random.Random(20261226)
    full = [(2,), (3,), (4,), (2, 2), (5,), (6,)]
    sampled = [(7,), (8,), (2, 4), (2, 2, 2), (9,), (3, 3), (10,)]
    n_sets = 0
    for mods in full + sampled:
        N, add = cyclic_product(mods)
        if mods in full:
            subsets = [S for r in range(N + 1) for S in itertools.combinations(range(N), r)]
        else:
            subsets = [()] + [tuple(sorted(rng.sample(range(N), rng.randint(1, N)))) for _ in range(12)]
        for A in subsets:
            m = len(A)
            L = count_L(N, add, A)
            assert m ** 15 <= N ** 5 * L, (mods, A, L)
            if m == N:
                assert L == N ** 10
            n_sets += 1
    # Independent anchor: Z_7, A = {0, 1, 3} (a Sidon-type set) has L = 5901.
    N, add = cyclic_product((7,))
    assert count_L(N, add, (0, 1, 3)) == 5901
    print(f"A. direct count: m^15 <= N^5 L on {n_sets} subsets (all subsets for |G| <= 6); Z_7, {{0,1,3}}: L = 5901")


# ---------------------------------------------------------------- rung operator on a regular host
def host_quantities(adj):
    """Exact rung-operator quantities of a simple bipartite host with parts of size N, all degrees m."""
    N = len(adj)
    m = sum(adj[0])
    assert all(sum(r) == m for r in adj) and all(sum(adj[a][b] for a in range(N)) == m for b in range(N))
    C = Q(N, m)
    edges = [(a, b) for a in range(N) for b in range(N) if adj[a][b]]
    E = len(edges)
    p = Q(1, E)  # pi is uniform on the N m rungs
    Tk = [[(C * C if adj[a][d] and adj[c][b] else Q(0)) for (c, d) in edges] for (a, b) in edges]
    # A = p * T is the matrix of T in the orthonormal basis pi^(-1/2) delta_i (pi constant).
    A = [[p * v for v in row] for row in Tk]

    def mul(X, Y):
        Yt = list(zip(*Y))
        return [[sum(x * y for x, y in zip(r, col) if x and y) for col in Yt] for r in X]

    A2 = mul(A, A)
    A3 = mul(A2, A)
    A5 = mul(mul(A2, A2), A)
    t = sum(A5[i][i] for i in range(E))
    h = [sum(A[i]) for i in range(E)]
    K = [A3[i][i] / p for i in range(E)]       # kernel diagonal of T^3 relative to pi
    T2d = [A2[i][i] / p for i in range(E)]
    return dict(N=N, m=m, C=C, E=E, t=t, h=h, K=K, T2d=T2d, edges=edges)


def kappa(h, C, m):
    P = C * C / m + (h - C / m) ** 2 / (1 - Q(1, m))
    F = m * m * P - 3 * C * m * h + 2 * C * C
    assert F > 0
    return (3 * m * C * C * P - 2 * C ** 4 + F * F / ((m - 1) * (m - 2))) / (m * m)


def Y_bound(N, m):
    q, d = divmod(m * (m - 1), N - 1)
    return Q(N * (m * m + (N - 1 - d) * q * q + d * (q + 1) ** 2), m ** 4)


def beta(h, a, b, C):
    return 768 * a * b * h ** 2 - 144 * b * h ** 3 - (384 * a * a * b + 144 * b * b) * h - C * C * h ** 4


def check_host(adj, add_for_L=None):
    H = host_quantities(adj)
    N, m, C = H["N"], H["m"], H["C"]
    # Lemma 13(1): t = N^5 L / m^15 with L counted directly
    if add_for_L is not None:
        L = count_L(N, add_for_L[0], add_for_L[1])
    else:
        L = count_L_host(adj)
    assert H["t"] == Q(N ** 5 * L, m ** 15), (H["t"], L)
    y = sum(H["h"]) / H["E"]
    assert y >= Y_bound(N, m), (y, Y_bound(N, m))
    for hi, Ki, T2i in zip(H["h"], H["K"], H["T2d"]):
        assert 0 <= hi <= C and T2i == C * C * hi
        if m >= 3:
            assert Ki >= kappa(hi, C, m), (hi, Ki)
    for a, b in ROWS:  # trace bound (3.1), shift zero
        rhs = sum(beta(hi, a, b, C) + 9 * hi * hi * Ki for hi, Ki in zip(H["h"], H["K"])) / H["E"]
        assert 108 * H["t"] >= rhs
    return H


def count_L_host(adj):
    """L for a general bipartite host: y_j adjacent to x_{j-2}, x_{j-1}, x_j."""
    N = len(adj)
    c = [[[sum(1 for y in range(N) if adj[a][y] and adj[b][y] and adj[cc][y]) for cc in range(N)]
          for b in range(N)] for a in range(N)]
    total = 0
    for x0, x1 in itertools.product(range(N), repeat=2):
        # dp over x2, x3, x4 with cyclic closure c(x3,x4,x0) c(x4,x0,x1)
        for x2, x3, x4 in itertools.product(range(N), repeat=3):
            v = c[x3][x4][x0] * c[x4][x0][x1] * c[x0][x1][x2] * c[x1][x2][x3] * c[x2][x3][x4]
            total += v
    return total


def random_regular(N, m, rng):
    while True:
        adj = [[0] * N for _ in range(N)]
        ok = True
        for _ in range(m):
            perm = list(range(N))
            for _ in range(200):
                rng.shuffle(perm)
                if all(not adj[a][perm[a]] for a in range(N)):
                    break
            else:
                ok = False
                break
            for a in range(N):
                adj[a][perm[a]] = 1
        if ok:
            return adj


def is_cayley_sum_like(adj):
    """Crude invariant: in a Cayley sum graph on Z_N every pair of rows has the same multiset
    of codegrees as the pair (0, s). We only use it to report how many hosts are non-Cayley."""
    N = len(adj)
    co = sorted(sorted(sum(adj[a][y] * adj[c][y] for y in range(N)) for c in range(N)) for a in range(N))
    return all(r == co[0] for r in co)


def part_B():
    rng = random.Random(1226)
    hosts = 0
    noncayley = 0
    for n, A in [(7, (0, 1, 3)), (8, (0, 1, 3)), (9, (0, 1, 2, 4)), (10, (0, 2, 3)), (8, (0, 1, 2, 5))]:
        N, add = cyclic_product((n,))
        adj = [[1 if add[a][b] in A else 0 for b in range(N)] for a in range(N)]
        check_host(adj, (add, A))
        hosts += 1
    for N, m in [(7, 3), (8, 3), (8, 4), (9, 3)]:
        for _ in range(2):
            adj = random_regular(N, m, rng)
            check_host(adj)
            hosts += 1
            noncayley += int(not is_cayley_sum_like(adj))
    assert noncayley >= 1
    print(f"B. exact operator checks on {hosts} hosts ({noncayley} with unequal row codegree profiles, not Cayley): "
          "t = N^5 L/m^15, T^2(i,i) = C^2 h_i, (3.1) for 3 rows, (3.2), y >= Y")


# ---------------------------------------------------------------- weighted density statement
def t_weighted(n, f):
    """t(f) = E_{a,b in Z_n^5} prod_i prod_{d=-1,0,1} f(a_i + b_{i+d}), exact."""
    # t = tr(T^5) with T on L^2(pi), pi(a,b) = f(a+b)/n^2; use the symmetric matrix
    # A[(a,b),(c,d)] = sqrt(pi(a,b) pi(c,d)) f(a+d) f(c+b). Its fifth-power trace is rational:
    # tr(A^5) = sum over cycles of prod pi(i_k) * prod T(i_k, i_{k+1}), computed with the
    # non-symmetric matrix B = T diag(pi), which has the same trace powers.
    supp = [(a, b) for a in range(n) for b in range(n) if f[(a + b) % n]]
    B = [[f[(a + d) % n] * f[(c + b) % n] * f[(c + d) % n] / (n * n) for (c, d) in supp] for (a, b) in supp]

    def mul(X, Y):
        Yt = list(zip(*Y))
        return [[sum(x * y for x, y in zip(r, col)) for col in Yt] for r in X]

    B2 = mul(B, B)
    B5 = mul(mul(B2, B2), B)
    return sum(B5[i][i] for i in range(len(supp)))


def part_C():
    rng = random.Random(39)
    cap = Q(39, 4)
    tested = 0
    for n in (3, 4, 5):
        for _ in range(4):
            raw = [Q(rng.randint(0, 40), 1) for _ in range(n)]
            if sum(raw) == 0:
                continue
            f = [r * n / sum(raw) for r in raw]
            if max(f) > cap:
                continue
            assert sum(f) == n
            t = t_weighted(n, f)
            assert t >= 1, (n, f, t)
            tested += 1
    f1 = [Q(1)] * 4
    assert t_weighted(4, f1) == 1  # equality at f = 1
    assert tested >= 6
    print(f"C. t(f) >= 1 exactly for {tested} random f : Z_n -> [0, 39/4] of mean one (n <= 5); t(1) = 1")


# ---------------------------------------------------------------- bookkeeping
def part_D():
    empty = dense = star = sparse = 0
    rows = [0, 0, 0]
    for N in range(1, 801):
        mden = -(-4 * N // 39)            # least m with 39 m >= 4 N
        empty += 1
        dense += N - mden + 1
        mstar = 0                          # largest m with m^5 <= N^3
        while (mstar + 1) ** 5 <= N ** 3:
            mstar += 1
        lo, hi = 1, mden - 1               # 0 < m, 39 m < 4 N
        star += max(0, min(hi, mstar) - lo + 1)
        for m in range(max(lo, mstar + 1), hi + 1):
            sparse += 1
            rows[int(N > 10 * m) + int(N > 11 * m)] += 1
    assert (empty, dense, star, sparse) == (800, 287948, 26091, 6361)
    assert rows == [719, 2325, 3317]
    assert empty + dense + star + sparse == sum(N + 1 for N in range(1, 801)) == 321200
    pairs = [(N, m) for N in range(1, 801) for m in range(1, N + 1) if 39 * m < 4 * N and m ** 5 > N ** 3]
    assert min(m for _, m in pairs) == 31 and max(m for _, m in pairs) == 82
    assert min(N for N, _ in pairs) == 303
    assert sum(1 for N, _ in pairs if N >= 789) == 319
    # (39, 4) has 39m = 4N exactly: it belongs to the density case (equality included).
    assert 39 * 4 >= 4 * 39
    print("D. pairs recounted: 800 + 287948 + 26091 + 6361 = 321200; rows 719, 2325, 3317; 31 <= m <= 82; "
          "first sparse N = 303; 319 sparse pairs with N >= 789")


# ---------------------------------------------------------------- mutations
def part_E():
    import density_check as DC
    cert = DC.load_exact_json(DC.CERT_FILE)
    killed = 0
    muts = []
    m1 = copy.deepcopy(cert)
    n_old = DC.Q(m1["sec2_xmax"]["n"]) - Q(1, 10)
    m1["sec2_xmax"]["n"] = [n_old.numerator, n_old.denominator]
    muts.append(("sec2_xmax slope n lowered by 1/10", m1))
    m2 = copy.deepcopy(cert)
    m2["intervals"][13]["dg"] = [m2["intervals"][13]["dg"][0] * 2, m2["intervals"][13]["dg"][1]]
    muts.append(("delta doubled on interval 14", m2))
    m3 = copy.deepcopy(cert)
    m3["intervals"][7]["x"][1] = m3["intervals"][8]["x"][1]
    muts.append(("interval 8 stretched over interval 9", m3))
    for name, mut in muts:
        try:
            DC.verify_certificate(mut)
        except (AssertionError, ValueError, KeyError, TypeError):
            killed += 1
        else:
            raise AssertionError(f"density mutation accepted: {name}")
    assert killed == len(muts) >= 2

    # sparse: raise the constant at the tightest pair
    p = SB.coefficients(800, 80, 0)
    SB.certify(SB.bernstein(p))
    p[0] -= Q(1, 10)
    try:
        SB.certify(SB.bernstein(p))
    except AssertionError:
        killed += 1
    else:
        raise AssertionError("1082/10 accepted at (800, 80)")
    assert not SS.test(800, 82, weakened=True)
    killed += 1
    # wrong parameter row: C = 800/72 > 11 must use row 3; row 1 must fail there
    p = SB.coefficients(800, 72, 0)
    try:
        SB.certify(SB.bernstein(p))
    except AssertionError:
        killed += 1
    else:
        raise AssertionError("row 1 accepted at (800, 72)")
    print(f"E. {killed} mutations rejected ({len(muts)} density certificates, 3 sparse)")
    return killed


def main():
    part_D()
    part_A()
    part_B()
    part_C()
    part_E()
    print("stress: all checks passed")


if __name__ == "__main__":
    main()
