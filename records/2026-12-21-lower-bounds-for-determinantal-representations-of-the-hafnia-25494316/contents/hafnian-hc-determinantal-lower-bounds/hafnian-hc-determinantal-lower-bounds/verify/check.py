#!/usr/bin/env python3
"""Exact verification of the computational statements behind the lower bounds
for determinantal representations of the hafnian and the Pfaffian (regular and,
via the critical-locus lemma, all representations) and for regular representations
of the undirected Hamiltonian cycle polynomial on 5, 6 and 7 vertices.

Standard library only. Every quantity is an integer or a Fraction; no floating
point arithmetic is used in any mathematical check. Every verdict comes from an
``assert``. Run with ``python3 -B check.py``; it refuses ``python -O``.

Optional command-line arguments name the sections to run (default: all), e.g.
``python3 -B check.py petersen uhc``. The closing summary line is printed only
when every section has run and every assertion has held.
"""
import sys

if not __debug__:
    print("Verification requires assertions; do not run with -O.")
    sys.exit(2)

import json
import math
from fractions import Fraction
from itertools import combinations, permutations, product

COUNTS = {}


# ---------------------------------------------------------------------------
# Exact algebra: sparse multivariate polynomials, determinants, ranks
# ---------------------------------------------------------------------------

class Poly:
    """Sparse multivariate polynomial: monomial (sorted tuple of variable
    indices, with repetition) -> nonzero int or Fraction coefficient."""

    __slots__ = ("t",)
    __hash__ = None

    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def var(i):
        return Poly({(i,): 1})

    @staticmethod
    def const(c):
        return Poly({(): c})

    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.t.items()})
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(sorted(k1 + k2))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    __rmul__ = __mul__

    def __eq__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(o)
        return self.t == o.t

    def diff(self, i):
        r = {}
        for k, v in self.t.items():
            c = k.count(i)
            if c:
                lst = list(k)
                lst.remove(i)
                kk = tuple(lst)
                r[kk] = r.get(kk, 0) + c * v
        return Poly(r)

    def variables(self):
        return {x for k in self.t for x in k}

    def coeff_of(self, mono):
        """Polynomial cofactor of the monomial `mono` among terms divisible by it
        and containing no further copy of its variables."""
        r = {}
        for k, v in self.t.items():
            lst = list(k)
            ok = True
            for x in mono:
                if x in lst:
                    lst.remove(x)
                else:
                    ok = False
                    break
            if ok and not any(x in lst for x in mono):
                kk = tuple(lst)
                r[kk] = r.get(kk, 0) + v
        return Poly(r)


def mono(*pairs):
    """Monomial polynomial from (variable, exponent) pairs times coefficient 1."""
    k = []
    for v, e in pairs:
        k += [v] * e
    return Poly({tuple(sorted(k)): 1})


def laplace_det(M):
    """Determinant by memoised Laplace expansion along rows (any ring)."""
    m = len(M)
    memo = {}

    def rec(r, cols):
        if r == m:
            return 1
        if cols in memo:
            return memo[cols]
        total = 0
        pos = 0
        for c in range(m):
            if (cols >> c) & 1:
                e = M[r][c]
                if not (e == 0):
                    term = e * rec(r + 1, cols & ~(1 << c))
                    total = total + term if pos % 2 == 0 else total - term
                pos += 1
        memo[cols] = total
        return total

    return rec(0, (1 << m) - 1)


def bareiss_det(M):
    """Exact integer determinant by Bareiss fraction-free elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [list(r) for r in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def frac_det(M):
    """Exact determinant over Q by Gaussian elimination with Fractions."""
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    det = Fraction(1)
    for k in range(n):
        p = next((i for i in range(k, n) if A[i][k] != 0), None)
        if p is None:
            return Fraction(0)
        if p != k:
            A[k], A[p] = A[p], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            if f:
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
    return det


def frac_rank(M):
    """Exact rank over Q."""
    A = [[Fraction(x) for x in r] for r in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                for j in range(c, cols):
                    A[i][j] -= f * A[r][j]
        r += 1
    return r


def rank_mod_p(M, p):
    """Exact rank of an integer matrix over the prime field F_p."""
    A = [[x % p for x in r] for r in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c] * inv % p
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - f * A[r][j]) % p
        r += 1
    return r


def submatrix(M, rows, cols):
    return [[M[r][c] for c in cols] for r in rows]


def primes_dividing_le(x, bound):
    """Set of primes <= bound dividing the positive integer x, and the cofactor
    left after removing them (1 iff every prime factor of x is <= bound)."""
    x = abs(x)
    assert x > 0
    ps = set()
    for p in range(2, bound + 1):
        if all(p % q for q in range(2, math.isqrt(p) + 1)):
            while x % p == 0:
                ps.add(p)
                x //= p
    return ps, x


# ---------------------------------------------------------------------------
# Hafnian and Pfaffian as matching sums
# ---------------------------------------------------------------------------

def matching_sum(verts, w, signed, forced=()):
    """Sum over perfect matchings mu of the sorted vertex list `verts` that
    contain every edge of `forced`: sgn(mu) * prod_{e in mu \\ forced} w(e)
    (sgn = 1 for the hafnian). The sign is that of the Pfaffian expansion
    along the first remaining vertex: (-1)^(position - 1)."""
    partner = {}
    for a, b in forced:
        partner[a] = b
        partner[b] = a
    memo = {}

    def rec(rem):
        if not rem:
            return 1
        if rem in memo:
            return memo[rem]
        v0 = rem[0]
        total = 0
        for idx in range(1, len(rem)):
            j = rem[idx]
            if v0 in partner:
                if partner[v0] != j:
                    continue
                val = 1
            else:
                if j in partner:
                    continue
                val = w(v0, j)
                if val == 0:
                    continue
            term = val * rec(rem[1:idx] + rem[idx + 1:])
            if signed and idx % 2 == 0:
                term = -term
            total = total + term
        memo[rem] = total
        return total

    return rec(tuple(sorted(verts)))


def weight_fn(z):
    """Edge-weight function from a dict {(i, j): value} with i < j."""
    return lambda i, j: z.get((i, j) if i < j else (j, i), 0)


def haf_graph(verts, missing):
    """Hafnian of the complete graph on `verts` minus the edges `missing`."""
    miss = {tuple(sorted(e)) for e in missing}
    return matching_sum(verts, lambda i, j: 0 if (i, j) in miss else 1, False)


def polar_entry(nv, z, p, q, signed):
    """H_z(E_p, E_q): coefficient of x_p x_q in F(z + x) for F = Haf_nv or
    Pf_nv (multilinear; zero when p and q share a vertex)."""
    if len({p[0], p[1], q[0], q[1]}) < 4:
        return 0
    return matching_sum(range(nv), weight_fn(z), signed, forced=(p, q))


def polar_matrix(nv, z, rows, signed, cols=None):
    cols = rows if cols is None else cols
    return [[polar_entry(nv, z, p, q, signed) for q in cols] for p in rows]


def all_matchings(verts):
    verts = list(verts)
    if not verts:
        yield []
        return
    v0 = verts[0]
    for idx in range(1, len(verts)):
        rest = verts[1:idx] + verts[idx + 1:]
        for m in all_matchings(rest):
            yield [(v0, verts[idx])] + m


def edges_of(verts):
    return list(combinations(sorted(verts), 2))


# ---------------------------------------------------------------------------
# A. Theorem 6 (framework): binary edge weights
# ---------------------------------------------------------------------------

def check_weights():
    """Theorem 6 (framework): the weights w(i,j) = 2^(i-1) + 2^(j-1) are pairwise
    distinct, constant on perfect matchings of K_8, K_10 and on Hamiltonian
    cycles of K_5, K_6, K_7."""
    w = lambda i, j: (1 << i) + (1 << j)   # vertices labelled 0..V-1
    for V in list(range(4, 51)):
        ws = [w(i, j) for i, j in combinations(range(V), 2)]
        assert len(set(ws)) == len(ws) == V * (V - 1) // 2
    for n in (4, 5):
        cnt = 0
        for m in all_matchings(range(2 * n)):
            assert sum(w(i, j) for i, j in m) == (1 << (2 * n)) - 1
            cnt += 1
        assert cnt == math.prod(range(1, 2 * n, 2))
        COUNTS["perfect_matchings_K%d" % (2 * n)] = cnt
    for n in (5, 6, 7):
        cnt = 0
        for p in permutations(range(1, n)):
            if p[0] < p[-1]:
                seq = (0,) + p
                assert sum(w(seq[i], seq[(i + 1) % n]) for i in range(n)) == 2 * ((1 << n) - 1)
                cnt += 1
        assert cnt == math.factorial(n - 1) // 2
        COUNTS["hamiltonian_cycles_K%d" % n] = cnt


# ---------------------------------------------------------------------------
# B. Lemma 8 (Petersen)
# ---------------------------------------------------------------------------

E5 = edges_of(range(5))
E5_IDX = {e: i for i, e in enumerate(E5)}
U = [Poly.var(10 + i) for i in range(5)]      # u_i = y_{i,5}, variable index 10+i


def petersen_G(u):
    """Weighted Petersen (Kneser KG(5,2)) matrix: G[e1][e2] = u_i when e1, e2
    partition {0..4} minus {i}, else 0."""
    G = [[0] * 10 for _ in range(10)]
    for a, e1 in enumerate(E5):
        for b, e2 in enumerate(E5):
            if not set(e1) & set(e2):
                (i,) = set(range(5)) - set(e1) - set(e2)
                G[a][b] = u[i]
    return G


def check_petersen():
    """Lemma 8 (Petersen): G(u) is the polar matrix of Q_u(z) = sum_i u_i
    Haf_4(z without i); exact principal minor identities over Z[u0..u4];
    rank 6 over every field of characteristic 2 for every u != 0."""
    # Haf_6 with z-variables 0..9 on E(K_5) and u-variables 10..14 on edges (i,5).
    var = {e: Poly.var(E5_IDX[e]) for e in E5}
    for i in range(5):
        var[(i, 5)] = U[i]
    h6 = matching_sum(range(6), weight_fn(var), False)
    assert len(h6.t) == 15
    for k in h6.t:
        assert sum(1 for x in k if x >= 10) == 1 and sum(1 for x in k if x < 10) == 2
    G = petersen_G(U)
    for a in range(10):
        assert G[a][a] == 0
        for b in range(10):
            if a != b:
                assert h6.coeff_of((a, b)) == (G[a][b] if isinstance(G[a][b], Poly) else Poly.const(G[a][b]))
    # Principal minors.
    det_cnt = 0
    for a in range(5):
        keep = [E5_IDX[e] for e in E5 if a not in e]
        assert laplace_det(submatrix(G, keep, keep)) == -mono((10 + a, 6))
        det_cnt += 1
    for a in range(5):
        for b, c in combinations([x for x in range(5) if x != a], 2):
            drop = {tuple(sorted((a, b))), tuple(sorted((a, c)))}
            keep = [E5_IDX[e] for e in E5 if e not in drop]
            assert laplace_det(submatrix(G, keep, keep)) == 4 * mono((10 + a, 4), (10 + b, 2), (10 + c, 2))
            det_cnt += 1
    for e in E5:
        a, b = e
        keep = [E5_IDX[f] for f in E5 if f != e]
        others = [(10 + k, 1) for k in range(5) if k not in e]
        assert laplace_det(submatrix(G, keep, keep)) == 16 * mono((10 + a, 3), (10 + b, 3), *others)
        det_cnt += 1
    assert laplace_det(G) == 48 * mono(*[(10 + k, 2) for k in range(5)])
    det_cnt += 1
    # Characteristic 2: G(u) is alternating; every 8x8 principal minor and the
    # determinant have only even coefficients, so rank <= 6, while the 6x6
    # minor -u_a^6 gives rank >= 6 whenever u_a != 0.
    for drop in combinations(range(10), 2):
        keep = [i for i in range(10) if i not in drop]
        d8 = laplace_det(submatrix(G, keep, keep))
        assert all(v % 2 == 0 for v in d8.t.values())
        det_cnt += 1
    for bits in range(1, 32):
        u01 = [(bits >> i) & 1 for i in range(5)]
        assert rank_mod_p(petersen_G(u01), 2) == 6
    COUNTS["petersen_symbolic_minors"] = det_cnt
    COUNTS["petersen_f2_points"] = 31


# ---------------------------------------------------------------------------
# C. Lemma 9 (Hessian witnesses)
# ---------------------------------------------------------------------------

# Hessian witnesses for Haf_8 (vertices 0..7; hubs 0, 1). Weights of z_0.
W_K26 = {
    (0, 2): -1, (0, 3): 1, (0, 4): -1, (0, 5): 1, (0, 6): 1, (0, 7): 1,
    (1, 2): -1, (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): 1, (1, 7): -1,
}
W_K25_ISO = {
    (0, 3): -1, (0, 4): 1, (0, 5): -1, (0, 6): 1, (0, 7): -1,
    (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): -1, (1, 7): -1,
}
W_K25_E12 = {
    (1, 2): -1,
    (0, 3): 1, (0, 4): -1, (0, 5): 1, (0, 6): 1, (0, 7): 1,
    (1, 3): -1, (1, 4): 1, (1, 5): 1, (1, 6): 1, (1, 7): 1,
}
W_M1_K15 = {(0, 2): 1, (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): 1, (1, 7): 1}

CAND28 = edges_of(range(2, 8))          # the 15 edges inside {2..7}
ROWS_K26 = [CAND28[i] for i in (0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14)]
ROWS_K25_ISO = [CAND28[i] for i in (0, 1, 2, 3, 4, 6, 7, 9, 12, 14)]
ROWS_K25_E12 = [CAND28[i] for i in (0, 1, 3, 4, 6, 8, 9, 12, 13, 14)]
ROWS_M1_K15 = [e for e in edges_of(range(3, 8)) if e != (3, 4)]

# (name, weights, minor rows, expected determinant)
TEMPLATES_N4 = [
    ("K26", W_K26, ROWS_K26, 4096),
    ("K25_ISO", W_K25_ISO, ROWS_K25_ISO, -1024),
    ("K25_E12", W_K25_E12, ROWS_K25_E12, -256),
    ("M1_K15", W_M1_K15, ROWS_M1_K15, 16),
]


def template_k(name):
    """Size k of the nonsingular Hessian minor of a template, after asserting
    its determinant is the stated power of two."""
    for nm, wts, rows, expect in TEMPLATES_N4:
        if nm == name:
            d = bareiss_det(polar_matrix(8, wts, rows, False))
            assert d == expect
            assert abs(d) & (abs(d) - 1) == 0     # +-2^a: nonzero in odd characteristic
            return len(rows)
    raise AssertionError(name)


def check_hessian_witnesses():
    """Lemma 9 (Hessian witnesses): (n-2)-matching 6x6 minor = -1 for Haf and
    Pf (n = 4, 5, 6); M_r + K_{1,5} gives the Petersen matrix with 9x9 minor 16
    and determinant 48 (r = 1, 2, 3); three n = 4 witness minors for Haf_8."""
    cnt = 0
    for n in (4, 5, 6):
        V = 2 * n
        W = list(range(V - 4, V))
        rows = edges_of(W)
        for z in ({(2 * i, 2 * i + 1): 1 for i in range(n - 2)},
                  {(i, V - 5 - i): 1 for i in range(n - 2)}):
            for signed in (False, True):
                H = polar_matrix(V, z, rows, signed)
                assert bareiss_det(H) == -1
                cnt += 1
    for r in (1, 2, 3):
        V = 2 * r + 6
        z = {(2 * i, 2 * i + 1): 1 for i in range(r)}
        centre = 2 * r
        W = list(range(2 * r + 1, V))
        for x in W:
            z[(centre, x)] = 1
        rows = edges_of(W)
        H = polar_matrix(V, z, rows, False)
        relabel = {W[k]: k for k in range(5)}
        G1 = petersen_G([1] * 5)
        for a, e1 in enumerate(rows):
            for b, e2 in enumerate(rows):
                ia = E5_IDX[(relabel[e1[0]], relabel[e1[1]])]
                ib = E5_IDX[(relabel[e2[0]], relabel[e2[1]])]
                assert H[a][b] == G1[ia][ib]
        assert bareiss_det(H) == 48
        keep = list(range(1, 10))
        assert bareiss_det(submatrix(H, keep, keep)) == 16
        cnt += 1
    for name, _, _, _ in TEMPLATES_N4:
        template_k(name)
        cnt += 1
    COUNTS["hessian_witness_minors"] = cnt


# ---------------------------------------------------------------------------
# D. Theorem 10 (hafnian, characteristic not 2): finite case analysis
# ---------------------------------------------------------------------------

def odd_parts(total, k, lo=1):
    """Nondecreasing tuples of k odd positive integers >= lo summing to total."""
    if k == 0:
        if total == 0:
            yield ()
        return
    if k == 1:
        if total >= lo and total % 2 == 1:
            yield (total,)
        return
    x = lo
    while x * k <= total:
        for rest in odd_parts(total - x, k - 1, x):
            yield (x,) + rest
        x += 2


def tb_structures(V, nu):
    """Tutte-Berge maximal graphs on V vertices with matching number nu:
    t universal vertices joined to V - 2 nu + t odd cliques (t <= nu)."""
    out = []
    for t in range(nu + 1):
        k = V - 2 * nu + t
        for parts in odd_parts(V - t, k):
            s = math.comb(t, 2) + t * (V - t) + sum(math.comb(c, 2) for c in parts)
            out.append((t, parts, s))
    return out


def eg(V, r):
    """Erdos-Gallai maximum edge count with matching number <= r (2r+1 <= V)."""
    return max(math.comb(2 * r + 1, 2), math.comb(r, 2) + r * (V - r))


def contains_template(es, tmpl, hubs, leaves):
    """Does edge set `es` contain the image of template edges under some map
    fixing the hub set and the leaf set? (Haf is invariant under relabelling,
    so the template's Hessian minor transfers.)"""
    for ph in permutations(hubs):
        for pl in permutations(leaves):
            mp = dict(zip(hubs, ph))
            mp.update(zip(leaves, pl))
            if all(tuple(sorted((mp[i], mp[j]))) in es for i, j in tmpl):
                return True
    return False


def contains_matching_plus_star(es, hubs, leaves):
    """Does `es` contain a star K_{1,5} centred at a hub plus a perfect
    matching of the other hubs into the remaining leaves (M_r + K_{1,5})?"""
    for v0 in hubs:
        others = [h for h in hubs if h != v0]
        nb = [x for x in leaves if (v0, x) in es]
        for W in combinations(nb, 5):
            rest = [x for x in leaves if x not in W]
            assert len(rest) == len(others)
            for p in permutations(rest):
                if all((others[i], p[i]) in es for i in range(len(others))):
                    return True
    return False


def check_tutte_berge_cases():
    """Theorem 10 (hafnian, characteristic not 2): enumeration of Tutte-Berge
    structures with nu = n - 2, and the n = 4, 5, 6 subgraph case analysis."""
    expected = {4: [(2, (1,) * 6, 13)], 5: [(3, (1,) * 7, 24)], 6: [(4, (1,) * 8, 38)]}
    tb_total = 0
    for n in range(4, 26):
        V = 2 * n
        thresh = math.comb(2 * n - 3, 2)
        structs = tb_structures(V, n - 2)
        tb_total += len(structs)
        hits = [x for x in structs if x[2] > thresh]
        assert hits == expected.get(n, []), (n, hits)
        assert max(x[2] for x in structs) == eg(V, n - 2)
        assert 2 * (thresh - (math.comb(n - 2, 2) + (n - 2) * (n + 2))) == (n - 2) * (n - 7)
    COUNTS["tutte_berge_structures_nu_n_minus_2_n4_to_25"] = tb_total

    # n = 4: K_2 v 6K_1 minus d <= 2 edges; h <= 9n - 16 = 20 must fail.
    hubs, leaves = (0, 1), tuple(range(2, 8))
    base = [(0, 1)] + [(i, j) for i in hubs for j in leaves]
    assert len(base) == 13
    k = {nm: template_k(nm) for nm, _, _, _ in TEMPLATES_N4}
    supp = {nm: [e for e, v in wts.items() if v != 0] for nm, wts, _, _ in TEMPLATES_N4}
    cnt = 0
    for d in (0, 1, 2):
        for drop in combinations(base, d):
            es = set(base) - set(drop)
            s = len(es)
            names = {0: ["K26"], 1: ["K25_E12"], 2: ["K25_E12", "K25_ISO", "M1_K15"]}[d]
            best = max((k[nm] for nm in names if contains_template(es, supp[nm], hubs, leaves)), default=0)
            assert best > 0, drop
            assert 2 * (28 - s) + (4 - 3) * best > 2 * 20
            cnt += 1
    assert cnt == 92
    COUNTS["masks_n4"] = cnt

    # n = 5: K_{3,7} minus <= 2 edges contains M_2 + K_{1,5}; h <= 29 must fail.
    hubs, leaves = (0, 1, 2), tuple(range(3, 10))
    b37 = [(i, j) for i in hubs for j in leaves]
    cnt = 0
    for d in (0, 1, 2):
        for drop in combinations(b37, d):
            es = set(b37) - set(drop)
            assert contains_matching_plus_star(es, hubs, leaves), drop
            cnt += 1
    assert cnt == 232
    assert 2 * (45 - 24) + (5 - 3) * 9 > 2 * 29
    COUNTS["masks_n5"] = cnt

    # n = 6: K_{4,8} minus <= 1 edge contains M_3 + K_{1,5}; h <= 38 must fail.
    hubs, leaves = (0, 1, 2, 3), tuple(range(4, 12))
    b48 = [(i, j) for i in hubs for j in leaves]
    cnt = 0
    for d in (0, 1):
        for drop in combinations(b48, d):
            es = set(b48) - set(drop)
            assert contains_matching_plus_star(es, hubs, leaves), drop
            cnt += 1
    assert cnt == 33
    assert 2 * (66 - 38) + (6 - 3) * 9 > 2 * 38
    COUNTS["masks_n6"] = cnt


# ---------------------------------------------------------------------------
# E. Arithmetic of Theorems 10 and 11
# ---------------------------------------------------------------------------

def h1_bound(n):
    return 9 * n - 14


def h2_bound(n):
    return min(math.comb(n + 2, 2) + 3 * n - 8, math.comb(n + 3, 2) + 1, 9 * n - 14)


def check_bound_arithmetic():
    """Theorems 10 and 11 (hafnian and Pfaffian): Erdos-Gallai closed forms and
    the final bounds for n = 4..25; Erdos-Gallai formula equals the maximum
    over Tutte-Berge structures for V <= 16."""
    for n in range(4, 26):
        V, N = 2 * n, n * (2 * n - 1)
        assert N - eg(V, n - 2) == min(6 * n - 6, math.comb(n + 2, 2))
        assert N - eg(V, n - 3) == min(10 * n - 15, math.comb(n + 3, 2))
        if n >= 5:
            assert N - eg(V, n - 4) == min(14 * n - 28, math.comb(n + 4, 2))
        # Theorem 10: assume h <= 9n - 16 and reach a contradiction in each case.
        lim = 9 * n - 16
        if n == 4:
            assert N > lim and N - eg(8, 1) > lim
        else:
            assert N - eg(V, n - 4) > lim
            assert (14 * n - 28) - (9 * n - 15) == 5 * n - 13 > 0
            assert 2 * (math.comb(n + 4, 2) - (9 * n - 15)) == n * n - 11 * n + 42 > 0
            assert N - eg(V, n - 3) + 5 > lim
            assert 2 * (math.comb(n + 3, 2) + 5 - (9 * n - 15)) == n * n - 13 * n + 46 > 0
        assert 2 * (N - math.comb(2 * n - 3, 2)) + 6 * (n - 3) == 18 * n - 30
        assert (18 * n - 30) // 2 > lim
        # Theorem 11: every characteristic.
        lb = min(N - eg(V, n - 2) + 3 * (n - 3), N - eg(V, n - 3))
        if n >= 5:
            assert N - eg(V, n - 4) >= N - eg(V, n - 3)
        assert lb + 1 == h2_bound(n)
        assert lb + 1 == min(math.comb(n + 2, 2) + 3 * n - 8, math.comb(n + 3, 2) + 1, 9 * n - 14)
        assert h2_bound(n) <= h1_bound(n)
        if n >= 9:
            assert h2_bound(n) == h1_bound(n)
    assert [h2_bound(n) for n in range(4, 11)] == [19, 28, 37, 46, 56, 67, 76]
    assert [h1_bound(n) for n in range(4, 9)] == [22, 31, 40, 49, 58]
    cnt = 0
    for V in range(2, 17):
        for r in range(0, (V - 1) // 2 + 1):
            assert max(x[2] for x in tb_structures(V, r)) == eg(V, r)
            cnt += 1
    COUNTS["erdos_gallai_pairs_checked"] = cnt


# ---------------------------------------------------------------------------
# F. Lemma 12 (critical locus) and Corollary 13 (regularity)
# ---------------------------------------------------------------------------

def check_critical_locus():
    """Lemma 12 (critical locus): partial derivatives of F_4 are +-single
    variables; for n = 3, 4 and every pair {k,l} in Q, F_{2n-2}(X without i,j)
    = s x_kl F_{2n-4}(X without Q) + R with R free of E(Q); and
    d F_{2n} / d x_ij = +- F_{2n-2}(X without i,j). Corollary 13: codimension 4."""
    cnt = 0
    for n in (2, 3, 4):
        V = 2 * n
        E = edges_of(range(V))
        idx = {e: i for i, e in enumerate(E)}
        x = {e: Poly.var(idx[e]) for e in E}
        for signed in (False, True):
            F = matching_sum(range(V), weight_fn(x), signed)
            for e in E:
                rest = [v for v in range(V) if v not in e]
                sub = matching_sum(rest, weight_fn(x), signed)
                dF = F.diff(idx[e])
                assert dF == sub or dF == -sub
                if n == 2:
                    assert len(dF.t) == 1
                    ((m, c),) = dF.t.items()
                    assert len(m) == 1 and abs(c) == 1
                    assert E[m[0]] == tuple(sorted(set(range(4)) - set(e)))
                cnt += 1
            if n >= 3:
                Q = list(range(V - 4, V))
                EQ = {idx[e] for e in edges_of(Q)}
                Hq = matching_sum(range(V - 4), weight_fn(x), signed)
                for kl in edges_of(Q):
                    ij = tuple(v for v in Q if v not in kl)
                    rest = [v for v in range(V) if v not in ij]
                    sub = matching_sum(rest, weight_fn(x), signed)
                    assert sub.variables() & EQ <= {idx[kl]}
                    c = sub.diff(idx[kl])
                    assert c == Hq or c == -Hq
                    R = sub - x[kl] * c
                    assert not (R.variables() & EQ)
                    cnt += 1
    COUNTS["critical_locus_identities"] = cnt
    # Corollary 13: matrices of rank <= m-2 have codimension (m-(m-2))^2 = 4.
    for m in range(2, 200):
        assert m * m - (m - 2) * (2 * m - (m - 2)) == 4
        assert (m - 2) * (m + 2) == m * m - 4
    assert 4 < 6


# ---------------------------------------------------------------------------
# G. Theorem 14 (size-16 hafnian)
# ---------------------------------------------------------------------------

PRIMES_SEEN = set()


def record_primes(q, bound=59):
    """Assert numerator and denominator of q have only primes <= bound and
    record them."""
    q = Fraction(q)
    for x in (q.numerator, q.denominator):
        if x != 0:
            ps, cof = primes_dividing_le(x, bound)
            assert cof == 1, (q, cof)
            PRIMES_SEEN.update(ps)


class Haf16Case:
    """One configuration K_13 minus `missing` (+ 3 isolated vertices)."""

    C = list(range(13))

    def __init__(self, missing, coords):
        self.missing = missing
        self.alpha = [haf_graph([c for c in self.C if c != i], missing) for i in self.C]
        self.h = {}
        for trip in combinations(self.C, 3):
            self.h[trip] = haf_graph([c for c in self.C if c not in trip], missing)
        self.coords = coords          # function: coordinate vector (12) -> u (13)
        self.basis = [coords([Fraction(int(a == b)) for b in range(12)]) for a in range(12)]
        for bvec in self.basis:
            assert sum(Fraction(a) * x for a, x in zip(self.alpha, bvec)) == 0
        assert frac_rank(self.basis) == 12
        self._pairs = {}

    def hval(self, i, j, k):
        if i == j or j == k or i == k:
            return 0
        return self.h[tuple(sorted((i, j, k)))]

    def mat_of(self, uvec):
        """M[j][k] = sum_i u_i h_ijk."""
        return [[sum(uvec[i] * self.hval(i, j, k) for i in self.C if uvec[i]) for k in self.C] for j in self.C]

    def pair_vectors(self):
        if not self._pairs:
            mats = [self.mat_of(b) for b in self.basis]
            for a in range(12):
                for b in range(12):
                    vb = self.basis[b]
                    self._pairs[(a, b)] = [sum(mats[a][j][k] * vb[j] for j in self.C) for k in self.C]
        return self._pairs

    def T_basis(self, a, b, c):
        vec = self.pair_vectors()[(a, b)]
        return sum(vec[k] * self.basis[c][k] for k in self.C)

    def M_of_w(self, wvec, norm):
        pv = self.pair_vectors()
        return [[Fraction(sum(pv[(a, b)][k] * wvec[k] for k in self.C)) / norm for b in range(12)] for a in range(12)]


def unit(n, i):
    return [Fraction(int(i == j)) for j in range(n)]


def check_haf16():
    """Theorem 14 (size-16 hafnian): Tutte-Berge enumeration for V = 16, alpha
    values, the trilinear normal forms in all four subcases, witness ranks with
    nonsingular minors whose primes are <= 59, and diagonal-lemma checks."""
    # Tutte-Berge enumeration, V = 16.
    for nu in range(1, 5):
        assert max(x[2] for x in tb_structures(16, nu)) <= 54
    assert max(x[2] for x in tb_structures(16, 4)) == 54
    assert [x for x in tb_structures(16, 4) if x[2] == 54] == [(4, (1,) * 12, 54)]
    s5 = tb_structures(16, 5)
    assert max(x[2] for x in s5) == 65 and [x for x in s5 if x[2] == 65] == [(5, (1,) * 11, 65)]
    s6 = tb_structures(16, 6)
    assert sorted(x for x in s6 if x[2] >= 75) == [(0, (1, 1, 1, 13), 78), (6, (1,) * 10, 75)]
    COUNTS["tutte_berge_structures_V16_nu_le_6"] = sum(len(tb_structures(16, nu)) for nu in range(0, 7))
    # Case arithmetic with h <= 59.
    assert 120 - 54 > 59
    assert (120 - 65) + 5 > 59
    assert 2 * (120 - 75) + (8 - 3) * 6 > 2 * 59
    for d in (0, 1, 2):
        s = 78 - d
        kappa = s - 61
        assert kappa == 17 - d
        r = kappa - 6
        assert 12 - r == d + 1
    # The k = 6 minor at nu = 6: Hessian of Haf_16 at a 6-matching.
    z = {(2 * i, 2 * i + 1): 1 for i in range(6)}
    assert bareiss_det(polar_matrix(16, z, edges_of(range(12, 16)), False)) == -1

    F = Fraction
    # Subcase d = 0.
    def coords0(c):
        return list(c) + [-sum(c)]
    c0 = Haf16Case([], coords0)
    assert c0.alpha == [10395] * 13 and set(c0.h.values()) == {945}
    for a in range(12):
        for b in range(12):
            for c in range(12):
                ua, ub, uc = c0.basis[a], c0.basis[b], c0.basis[c]
                assert Fraction(c0.T_basis(a, b, c)) / 945 == 2 * sum(ua[i] * ub[i] * uc[i] for i in range(13))
    w0 = coords0([F(1)] * 12)
    assert w0[12] == -12
    M0 = c0.M_of_w(w0, 945)
    assert frac_rank(M0) == 12
    d0 = frac_det(M0)
    record_primes(d0)
    record_primes(12 - F(1, 12))
    assert 12 - F(1, 12) == F(143, 12)
    for row in M0:
        for x in row:
            record_primes(x.denominator)

    # Subcase d = 1: K_13 - (0,1); coordinates (A, b, u_2..u_11).
    cf1 = F(11, 10)
    def coords1(c):
        A, b = c[0], c[1]
        r = list(c[2:])
        return [(A + b) / 2, (A - b) / 2] + r + [-cf1 * A - sum(r)]
    c1 = Haf16Case([(0, 1)], coords1)
    assert c1.alpha == [10395, 10395] + [9450] * 11
    assert F(c1.alpha[0], c1.alpha[2]) == cf1
    assert c1.hval(2, 3, 4) == 840 and c1.hval(0, 2, 3) == 945
    R1 = list(range(2, 13))

    def nf1(cu, cv, cw):
        u, v, w = coords1(cu), coords1(cv), coords1(cw)
        P3 = sum(u[i] * v[i] * w[i] for i in R1)
        P2 = lambda x, y: sum(x[i] * y[i] for i in R1)
        Au, Av, Aw, bu, bv, bw = cu[0], cv[0], cw[0], cu[1], cv[1], cw[1]
        return (2 * P3 - F(1, 40) * (Au * P2(v, w) + Av * P2(u, w) + Aw * P2(u, v))
                + F(1793, 2000) * Au * Av * Aw
                + F(99, 160) * (Au * bv * bw + Av * bu * bw + Aw * bu * bv))

    for a in range(12):
        for b in range(12):
            for c in range(12):
                assert Fraction(c1.T_basis(a, b, c)) / 840 == nf1(unit(12, a), unit(12, b), unit(12, c))
    assert 2 * cf1 + 11 * F(1, 40) == F(99, 40)
    w1 = coords1([F(0), F(1)] + [F(1)] * 10)
    assert w1[2:] == [1] * 10 + [-10]
    M1 = c1.M_of_w(w1, 840)
    assert frac_rank(M1) == 12
    record_primes(frac_det(M1))
    for row in M1:
        for x in row:
            record_primes(x.denominator)
    assert 10 - F(1, 10) == F(99, 10)

    # Subcase d = 2 disjoint: K_13 - {(0,1),(2,3)}; coordinates (S, D, x, y, u_4..u_11).
    cfd = F(45, 41)
    def coordsd(c):
        S, D, x, y = c[0], c[1], c[2], c[3]
        r = list(c[4:])
        return [(S + D + 2 * x) / 4, (S + D - 2 * x) / 4, (S - D + 2 * y) / 4, (S - D - 2 * y) / 4] + r + [-cfd * S - sum(r)]
    cd = Haf16Case([(0, 1), (2, 3)], coordsd)
    assert cd.alpha == [9450] * 4 + [8610] * 9
    assert F(cd.alpha[0], cd.alpha[4]) == cfd
    assert cd.hval(4, 5, 6) == 750 and cd.hval(0, 4, 5) == 840 and cd.hval(0, 2, 4) == 945
    lam = F(23, 1025)
    a_, b_, e_ = F(3717, 16400), F(63, 200), F(2457, 8200)
    Rd = list(range(4, 13))

    def headd(cu, cv, cw):
        u, v, w = coordsd(cu), coordsd(cv), coordsd(cw)
        P3 = sum(u[i] * v[i] * w[i] for i in Rd)
        P2 = lambda x, y: sum(x[i] * y[i] for i in Rd)
        return 2 * P3 - lam * (cu[0] * P2(v, w) + cv[0] * P2(u, w) + cw[0] * P2(u, v))

    def M3(S, D, x, y):
        return [[a_ * S, b_ * x, -b_ * y], [b_ * x, b_ * D + e_ * S, 0], [-b_ * y, 0, -b_ * D + e_ * S]]

    for a in range(12):
        for b in range(12):
            for c in range(12):
                rem = Fraction(cd.T_basis(a, b, c)) / 750 - headd(unit(12, a), unit(12, b), unit(12, c))
                if max(a, b, c) >= 4:
                    assert rem == 0
                elif a >= 1 and b >= 1:
                    wc = unit(4, c)
                    assert rem == M3(*wc)[a - 1][b - 1]
    assert 2 * cfd + 9 * lam == F(2457, 1025)
    wd = coordsd([F(0), F(1), F(0), F(0)] + [F(1)] * 8)
    assert wd[4:] == [1] * 8 + [-8]
    Md = cd.M_of_w(wd, 750)
    rank_d = frac_rank(Md)
    assert rank_d == 12
    assert frac_det(Md) != 0
    record_primes(frac_det(Md))
    sub10 = submatrix(Md, range(2, 12), range(2, 12))
    dd = frac_det(sub10)
    assert dd != 0
    record_primes(dd)
    for row in Md:
        for x in row:
            record_primes(x.denominator)
    assert F(1, 2) * (8 - F(1, 8)) == F(63, 16)
    COUNTS["haf16_disjoint_witness_full_rank"] = rank_d
    # rank M3(0, D, x, y) >= 2 when (D, x, y) != 0 (lower-right 2x2 minor
    # -b^2 D^2, or -b^2 x^2 / -b^2 y^2 when D = 0). The rank is 3 exactly when
    # D (x^2 - y^2) != 0, since det M3(0, D, x, y) = b^3 D (x^2 - y^2).
    Pd, Px, Py = Poly.var(1), Poly.var(2), Poly.var(3)
    M3s = [[0, b_ * Px, -b_ * Py], [b_ * Px, b_ * Pd, 0], [-b_ * Py, 0, -b_ * Pd]]
    assert laplace_det(M3s) == b_ ** 3 * Pd * (Px * Px - Py * Py)
    m3_ranks = []
    for (D, x, y) in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 2, 3), (1, 1, 0), (2, 3, 3), (2, 3, 5), (1, -1, 7)):
        rk = frac_rank(M3(0, F(D), F(x), F(y)))
        assert rk >= 2
        assert rk == (3 if D * (x * x - y * y) != 0 else 2)
        m3_ranks.append(rk)
    assert m3_ranks.count(3) == 3
    Sv = F(1)
    Dv = e_ * Sv / b_
    m3 = M3(Sv, Dv, F(0), F(0))
    assert m3[0][0] * m3[2][2] - m3[0][2] * m3[2][0] == 0    # (1,3) minor with y = 0
    assert m3[0][0] * m3[1][1] == 2 * a_ * e_ * Sv * Sv      # (1,2) minor = 2ae S^2 - b^2 x^2 at x = 0

    # Subcase d = 2 adjacent: K_13 - {(0,1),(0,2)}; coordinates (L, E, x, u_3..u_11).
    def coordsa(c):
        L, E, x = c[0], c[1], c[2]
        r = list(c[3:])
        return [E, (L - 2 * E + x) / 2, (L - 2 * E - x) / 2] + r + [-F(10, 9) * L + E - sum(r)]
    ca = Haf16Case([(0, 1), (0, 2)], coordsa)
    assert ca.alpha == [10395, 9450, 9450] + [8505] * 10
    assert (F(ca.alpha[0], ca.alpha[3]), F(ca.alpha[1], ca.alpha[3])) == (F(11, 9), F(10, 9))
    assert ca.hval(3, 4, 5) == 735 and ca.hval(1, 3, 4) == 840 and ca.hval(0, 1, 2) == 945
    assert ca.hval(0, 3, 4) == 945
    lama = F(2, 63)
    Ra = list(range(3, 13))

    def heada(cu, cv, cw):
        u, v, w = coordsa(cu), coordsa(cv), coordsa(cw)
        P3 = sum(u[i] * v[i] * w[i] for i in Ra)
        P2 = lambda x, y: sum(x[i] * y[i] for i in Ra)
        return 2 * P3 - lama * (cu[0] * P2(v, w) + cv[0] * P2(u, w) + cw[0] * P2(u, v))

    def M2(L, E, x):
        return [[F(160, 63) * L - 2 * E, -F(9, 7) * x], [-F(9, 7) * x, F(5, 7) * L - F(9, 7) * E]]

    for a in range(12):
        for b in range(12):
            for c in range(12):
                rem = Fraction(ca.T_basis(a, b, c)) / 735 - heada(unit(12, a), unit(12, b), unit(12, c))
                if max(a, b, c) >= 3:
                    assert rem == 0
                elif a >= 1 and b >= 1:
                    assert rem == M2(*unit(3, c))[a - 1][b - 1]
    # sum_R mu_i = -(160/63) L + 2 w_0 with mu_i = 2 w_i - (2/63) L.
    for c in range(12):
        cw = unit(12, c)
        w = coordsa(cw)
        assert sum(2 * w[i] - lama * cw[0] for i in Ra) == -F(160, 63) * cw[0] + 2 * cw[1]
    wa = coordsa([F(0), F(0), F(1)] + [F(1)] * 9)
    assert wa[3:] == [1] * 9 + [-9]
    Ma = ca.M_of_w(wa, 735)
    rank_a = frac_rank(Ma)
    assert rank_a == 12
    assert frac_det(Ma) != 0
    record_primes(frac_det(Ma))
    sub11 = submatrix(Ma, range(1, 12), range(1, 12))
    da = frac_det(sub11)
    assert da != 0
    record_primes(da)
    for row in Ma:
        for x in row:
            record_primes(x.denominator)
    assert F(1, 2) * (9 - F(1, 9)) == F(40, 9)
    COUNTS["haf16_adjacent_witness_full_rank"] = rank_a
    mu = [F(v) for v in (1, -1, 1, -1, 2, -2, 3, -3, 5, -5)]
    assert sum(mu) == 0 and sum(1 / m for m in mu) == 0
    ws0 = coordsa([F(0), F(0), F(0)] + [m / 2 for m in mu[:9]])
    assert ws0[3:] == [m / 2 for m in mu]
    Ms0 = ca.M_of_w(ws0, 735)
    assert frac_rank(submatrix(Ms0, range(1, 12), range(1, 12))) == 10
    keepLx = [1] + list(range(3, 12))
    assert frac_rank(submatrix(Ms0, keepLx, keepLx)) == 10

    # Constants of the normal forms (the A_u A_v A_w coefficient 1793/2000 of
    # Subcase d = 1 vanishes on {A_u = A_v = 0} and is not used).
    for q in c1.alpha + cd.alpha + ca.alpha + [945, 840, 750, 735, F(1, 40), F(99, 160), F(99, 40),
                                                 lam, F(2457, 1025), a_, b_, e_, lama, F(160, 63),
                                                 F(9, 7), F(5, 7), F(40, 9), F(63, 16), F(45, 41)]:
        record_primes(q)
    alpha_primes = set()
    for c in c1.alpha + cd.alpha + ca.alpha + c0.alpha:
        ps, cof = primes_dividing_le(c, 41)
        assert cof == 1
        alpha_primes |= ps
    assert max(alpha_primes) == 41
    assert max(PRIMES_SEEN) == 59
    COUNTS["largest_prime_used"] = max(PRIMES_SEEN)

    # Diagonal lemma: rank of diag(mu) on H_0^(q) = {sum u_i = 0}.
    cnt = 0
    for q in range(3, 14):
        B = [[F(int(j == i)) - F(int(j == q - 1)) for j in range(q)] for i in range(q - 1)]
        tests = []
        tests.append([F(0)] * (q - 2) + [F(2), F(3)])
        tests.append([F(j + 1) for j in range(q)])
        tests.append([F(1)] * (q - 1) + [F(-(q - 1))])
        if q % 2 == 0:
            tests.append([F((j // 2 + 1) * (-1) ** j) for j in range(q)])
        for m in tests:
            t = sum(1 for x in m if x != 0)
            Mq = [[sum(B[a][i] * m[i] * B[b][i] for i in range(q)) for b in range(q - 1)] for a in range(q - 1)]
            if t <= q - 1:
                expect = t
            else:
                expect = q - 1 if sum(1 / x for x in m) != 0 else q - 2
            assert frac_rank(Mq) == expect
            cnt += 1
    COUNTS["diagonal_lemma_checks"] = cnt


# ---------------------------------------------------------------------------
# H. Theorem 5 (Hamiltonian cycles)
# ---------------------------------------------------------------------------

def uhc_data(n):
    E = edges_of(range(n))
    idx = {e: i for i, e in enumerate(E)}
    cyc = []
    for p in permutations(range(1, n)):
        if p[0] < p[-1]:
            seq = (0,) + p
            cyc.append(frozenset(idx[tuple(sorted((seq[i], seq[(i + 1) % n])))] for i in range(n)))
    return E, idx, cyc


UHC = {n: uhc_data(n) for n in (5, 6, 7)}


def uhc_hess(n, z, e, f):
    """Coefficient of x_e x_f in UHC_n(z + x) (z: dict edge index -> weight)."""
    _, _, cyc = UHC[n]
    total = 0
    for C in cyc:
        if e in C and f in C and e != f:
            term = 1
            for g in C:
                if g != e and g != f:
                    term = term * z.get(g, 0)
                    if term == 0:
                        break
            total = total + term
    return total


def uhc_c3(n, zset):
    """All monomials of c_3(1_zset, y) = [lambda^3] UHC_n(1_zset + lambda y)
    with their integer coefficients (keys: sorted triples of edge indices)."""
    _, _, cyc = UHC[n]
    mons = {}
    for C in cyc:
        miss = sorted(C - zset)
        assert len(miss) >= 2       # zset spans no Hamiltonian path
        if len(miss) == 3:
            k = tuple(miss)
            mons[k] = mons.get(k, 0) + 1
        elif len(miss) == 2:
            for g in C & zset:
                k = tuple(sorted(miss + [g]))
                mons[k] = mons.get(k, 0) + 1
    return mons


def no_linear_factor(mons):
    """True iff no nonempty variable set A meets every monomial in exactly one
    variable (brute force over all subsets of the variables that occur)."""
    vs = sorted({x for m in mons for x in m})
    pos = {v: i for i, v in enumerate(vs)}
    masks = [sum(1 << pos[x] for x in m) for m in mons]
    for A in range(1, 1 << len(vs)):
        if all(bin(m & A).count("1") == 1 for m in masks):
            return False
    return True


def adjacency(n, es):
    adj = [0] * n
    for a, b in es:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def ham_path_in(adj, vs):
    """A Hamiltonian path of the subgraph induced on vertex list vs, or None."""
    vs = list(vs)
    if len(vs) == 1:
        return vs
    for p in permutations(vs):
        if p[0] < p[-1] and all((adj[p[i]] >> p[i + 1]) & 1 for i in range(len(p) - 1)):
            return list(p)
    return None


def has_ham_path(n, adj):
    """Bitmask dynamic programme for a Hamiltonian path."""
    dp = [0] * (1 << n)
    for v in range(n):
        dp[1 << v] = 1 << v
    for mask in range(1, 1 << n):
        ends = dp[mask]
        e = ends
        while e:
            b = e & -e
            u = b.bit_length() - 1
            e ^= b
            nxt = adj[u] & ~mask
            while nxt:
                c = nxt & -nxt
                dp[mask | c] |= c
                nxt ^= c
    return dp[(1 << n) - 1] != 0


def find_2pc(n, adj):
    """Two vertex-disjoint paths with >= 2 vertices each spanning all vertices."""
    for r in range(2, n - 1):
        for part in combinations(range(n), r):
            if 0 not in part:
                continue
            other = [v for v in range(n) if v not in part]
            if len(other) < 2:
                continue
            p1 = ham_path_in(adj, part)
            if p1 is None:
                continue
            p2 = ham_path_in(adj, other)
            if p2 is not None:
                return p1, p2
    return None


def find_cycle_minus_one(n, adj):
    for v in range(n):
        rest = [x for x in range(n) if x != v]
        r0 = rest[0]
        for p in permutations(rest[1:]):
            seq = [r0] + list(p)
            if p[0] < p[-1] and all((adj[seq[i]] >> seq[(i + 1) % (n - 1)]) & 1 for i in range(n - 1)):
                return v, seq
    return None


def find_path_plus_point(n, adj):
    for v in range(n):
        p = ham_path_in(adj, [x for x in range(n) if x != v])
        if p is not None:
            return v, p
    return None


def edge_ix(n, a, b):
    return UHC[n][1][tuple(sorted((a, b)))]


def minor_2pc(n, paths):
    p1, p2 = paths
    a1, b1, a2, b2 = p1[0], p1[-1], p2[0], p2[-1]
    z = {edge_ix(n, p[i], p[i + 1]): 1 for p in (p1, p2) for i in range(len(p) - 1)}
    rows = [edge_ix(n, a1, a2), edge_ix(n, b1, b2), edge_ix(n, a1, b2), edge_ix(n, b1, a2)]
    return bareiss_det([[uhc_hess(n, z, e, f) for f in rows] for e in rows])


def minor_cycle(n, found):
    v, seq = found
    m = len(seq)
    z = {edge_ix(n, seq[i], seq[(i + 1) % m]): 1 for i in range(m)}
    rows = [edge_ix(n, v, seq[i]) for i in range(4)]
    return bareiss_det([[uhc_hess(n, z, e, f) for f in rows] for e in rows])


def minor_path_point(n, found):
    v, p = found
    z = {edge_ix(n, p[i], p[i + 1]): 1 for i in range(len(p) - 1)}
    rows = [edge_ix(n, v, p[0]), edge_ix(n, v, p[-1])]
    return bareiss_det([[uhc_hess(n, z, e, f) for f in rows] for e in rows])


def coeff_one_monomial(n, es):
    """A Hamiltonian cycle with exactly three edges outside S whose present
    edges z_0 give that triple coefficient 1 in c_3(1_{z_0}, y)."""
    E, idx, cyc = UHC[n]
    S = {idx[e] for e in es}
    for C in cyc:
        miss = C - S
        if len(miss) == 3:
            mons = uhc_c3(n, C & S)
            if mons.get(tuple(sorted(miss))) == 1:
                return True
    return False


def gcd_2x2_minors(H):
    g = 0
    m = len(H)
    for r1, r2 in combinations(range(m), 2):
        for c1, c2 in combinations(range(m), 2):
            g = math.gcd(g, H[r1][c1] * H[r2][c2] - H[r1][c2] * H[r2][c1])
            if g == 1:
                return 1
    return g


T_ = Poly.var(0)


def uhc_weighted_minor(n, z, rows, cols):
    return laplace_det([[uhc_hess(n, z, e, f) for f in cols] for e in rows])


def canon(n, adj):
    """Canonical code: minimum adjacency bitmask over all vertex orderings that
    respect an isomorphism-invariant colour refinement starting from degrees;
    also returns the number of orderings attaining it (= |Aut|)."""
    col = [bin(adj[v]).count("1") for v in range(n)]
    ncol = len(set(col))
    while True:
        sig = [(col[v], tuple(sorted(col[u] for u in range(n) if (adj[v] >> u) & 1))) for v in range(n)]
        keys = sorted(set(sig))
        new = [keys.index(s) for s in sig]
        if len(keys) == ncol:
            col = new
            break
        col, ncol = new, len(keys)
    cells = [[v for v in range(n) if col[v] == c] for c in sorted(set(col))]
    pairs = list(combinations(range(n), 2))
    best, mult = None, 0
    for choice in product(*[permutations(c) for c in cells]):
        order = [v for cell in choice for v in cell]
        code = 0
        for bit, (a, b) in enumerate(pairs):
            if (adj[order[a]] >> order[b]) & 1:
                code |= 1 << bit
        if best is None or code < best:
            best, mult = code, 1
        elif code == best:
            mult += 1
    return best, mult


def graph_classes(n):
    """All isomorphism classes of graphs on n vertices by edge augmentation;
    completeness is asserted by orbit counting: sum n!/|Aut| = C(N, m) for
    every edge count m."""
    pairs = list(combinations(range(n), 2))
    N = len(pairs)
    level = {canon(n, [0] * n)[0]: [0] * n}
    classes = []
    for m in range(N + 1):
        orbit_total = 0
        nxt = {}
        for code, adj in level.items():
            _, aut = canon(n, adj)
            assert math.factorial(n) % aut == 0
            orbit_total += math.factorial(n) // aut
            es = [(a, b) for a, b in pairs if (adj[a] >> b) & 1]
            classes.append(es)
            if m < N:
                for a, b in pairs:
                    if not (adj[a] >> b) & 1:
                        adj2 = list(adj)
                        adj2[a] |= 1 << b
                        adj2[b] |= 1 << a
                        c2, _ = canon(n, adj2)
                        if c2 not in nxt:
                            nxt[c2] = adj2
        assert orbit_total == math.comb(N, m), (n, m, orbit_total)
        level = nxt
    return classes


def k4_minor_polys(adj):
    """For a labelled (K_4 - e) + K_1 or K_4 + K_1 on 5 vertices, map the
    canonical labelling onto it and return the weighted Hessian minor as a
    univariate polynomial in t."""
    iso = [v for v in range(5) if adj[v] == 0]
    assert len(iso) == 1
    v = iso[0]
    k4 = [x for x in range(5) if x != v]
    present = [(a, b) for a, b in combinations(k4, 2) if (adj[a] >> b) & 1]
    one = Poly.const(1)
    if len(present) == 5:
        (miss,) = [(a, b) for a, b in combinations(k4, 2) if not (adj[a] >> b) & 1]
        rest = [x for x in k4 if x not in miss]
        lab = rest + list(miss)          # canonical 0,1 = rest; 2,3 = missing edge
        wt = {(0, 1): one, (0, 2): one, (0, 3): one, (1, 2): one, (1, 3): T_}
        z = {edge_ix(5, lab[a], lab[b]): w for (a, b), w in wt.items()}
        rows = [edge_ix(5, v, lab[i]) for i in (0, 1, 2)]
        cols = [edge_ix(5, v, lab[i]) for i in (0, 2, 3)]
        return uhc_weighted_minor(5, z, rows, cols)
    assert len(present) == 6
    lab = k4
    wt = {(0, 1): one, (0, 2): one, (0, 3): one, (1, 2): T_, (1, 3): one, (2, 3): T_ + 1}
    z = {edge_ix(5, lab[a], lab[b]): w for (a, b), w in wt.items()}
    rows = [edge_ix(5, v, lab[i]) for i in range(4)]
    return uhc_weighted_minor(5, z, rows, rows)


def upoly(coeffs):
    """Univariate polynomial in t from coefficient list, constant term first."""
    p = Poly()
    for i, c in enumerate(coeffs):
        if c:
            p = p + Poly({(0,) * i: c})
    return p


POLY_K4E = upoly([0, 0, 1, -1])                       # -t^2 (t - 1)
POLY_K4 = upoly([0, -16, -55, -82, -55, -16])        # -t (16t^4 + 55t^3 + 82t^2 + 55t + 16)


def check_uhc():
    """Theorem 5 (Hamiltonian cycles): every graph on n = 5, 6, 7 vertices with
    no Hamiltonian path is dispatched to a case giving h >= 2n - 2."""
    # Universal minors.
    assert bareiss_det([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]) == 1
    assert bareiss_det([[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]) == 1
    assert bareiss_det([[0, 1], [1, 0]]) == -1
    # Weighted K_4 polynomials: content 1 (nonzero in every characteristic).
    assert math.gcd(*[abs(c) for c in POLY_K4.t.values()]) == 1
    assert {k: c % 2 for k, c in POLY_K4.t.items() if c % 2} == {(0, 0): 1, (0, 0, 0, 0): 1}  # t^2 (t+1)^2 mod 2
    assert POLY_K4E == upoly([0, 0, 1]) * upoly([1, -1])

    # n = 5: all 1024 labelled graphs.
    n, N = 5, 10
    E, idx, cyc = UHC[5]
    c = {"nonhp": 0, "s_le_2": 0, "s3_coeff1": 0, "s4_star_no_linear_factor": 0, "s4_gcd1": 0,
         "s5_2pc": 0, "s5_k4_minus_e": 0, "s6_k4": 0}
    for mask in range(1 << N):
        es = [E[i] for i in range(N) if (mask >> i) & 1]
        s = len(es)
        adj = adjacency(n, es)
        if has_ham_path(n, adj):
            continue
        c["nonhp"] += 1
        assert s <= 6
        Sset = {idx[e] for e in es}
        degs = sorted(bin(a).count("1") for a in adj)
        if s <= 2:
            h = N - s
            c["s_le_2"] += 1
        elif s == 3:
            mons = uhc_c3(n, Sset)
            assert 1 in mons.values()
            h = N - s + 1
            c["s3_coeff1"] += 1
        elif s == 4:
            Hm = [[uhc_hess(n, {i: 1 for i in Sset}, e, f) for f in range(N)] for e in range(N)]
            if degs == [1, 1, 1, 1, 4]:
                mons = uhc_c3(n, Sset)
                assert len(mons) == 12 and set(mons.values()) == {1}
                assert no_linear_factor(list(mons))
                assert gcd_2x2_minors(Hm) != 1
                h = N - s + 2
                c["s4_star_no_linear_factor"] += 1
            else:
                assert gcd_2x2_minors(Hm) == 1
                h = N - s + (n - 3) * 2 // 2
                c["s4_gcd1"] += 1
        elif s == 5:
            found = find_2pc(n, adj)
            if found is not None:
                assert abs(minor_2pc(n, found)) == 1
                h = N - s + 2 * (n - 3)
                c["s5_2pc"] += 1
            else:
                assert degs == [0, 2, 2, 3, 3]
                assert k4_minor_polys(adj) == POLY_K4E
                h = N - s + -(-(n - 3) * 3 // 2)
                c["s5_k4_minus_e"] += 1
        else:
            assert degs == [0, 3, 3, 3, 3]
            assert k4_minor_polys(adj) == POLY_K4
            h = N - s + (n - 3) * 4 // 2
            c["s6_k4"] += 1
        assert h >= 2 * n - 2
    COUNTS["uhc5_labelled_graphs"] = 1 << N
    COUNTS.update({"uhc5_" + k: v for k, v in c.items()})

    # n = 6, 7: all isomorphism classes.
    for n, expect_classes in ((6, 156), (7, 1044)):
        N = n * (n - 1) // 2
        E, idx, cyc = UHC[n]
        classes = graph_classes(n)
        assert len(classes) == expect_classes
        COUNTS["graph_classes_n%d" % n] = len(classes)
        c = {"nonhp": 0, "small_s": 0, "two_paths": 0, "cycle_n_minus_1": 0, "coeff1": 0,
             "path_plus_point": 0, "k2_join_5k1": 0}
        ppp_edges = []
        maxs = {6: 10, 7: 15}[n]
        for es in classes:
            s = len(es)
            adj = adjacency(n, es)
            if has_ham_path(n, adj):
                continue
            c["nonhp"] += 1
            assert s <= maxs
            if s <= N - (2 * n - 2):
                h = N - s
                c["small_s"] += 1
            else:
                found2 = find_2pc(n, adj)
                foundc = find_cycle_minus_one(n, adj)
                if found2 is not None:
                    assert abs(minor_2pc(n, found2)) == 1
                    h = N - s + 2 * (n - 3)
                    c["two_paths"] += 1
                elif foundc is not None:
                    assert abs(minor_cycle(n, foundc)) == 1
                    h = N - s + 2 * (n - 3)
                    c["cycle_n_minus_1"] += 1
                elif s == N - (2 * n - 2) + 1:
                    assert coeff_one_monomial(n, es)
                    h = N - s + 1
                    c["coeff1"] += 1
                else:
                    foundp = find_path_plus_point(n, adj)
                    if foundp is not None:
                        assert abs(minor_path_point(n, foundp)) == 1
                        h = N - s + (n - 3)
                        c["path_plus_point"] += 1
                        ppp_edges.append(s)
                    else:
                        degs = sorted(bin(a).count("1") for a in adj)
                        assert n == 7 and s == 11 and degs == [2, 2, 2, 2, 2, 6, 6]
                        hubs = [v for v in range(n) if bin(adj[v]).count("1") == 6]
                        ind = [v for v in range(n) if v not in hubs]
                        assert all(not (adj[a] >> b) & 1 for a, b in combinations(ind, 2))
                        z0 = [(hubs[0], v) for v in ind] + [(hubs[1], ind[3]), (hubs[1], ind[4])]
                        zset = {edge_ix(n, a, b) for a, b in z0}
                        mons = uhc_c3(n, zset)
                        assert len(mons) == 24 and set(mons.values()) == {1}
                        assert no_linear_factor(list(mons))
                        h = N - s + 2
                        c["k2_join_5k1"] += 1
            assert h >= 2 * n - 2, (n, es, h)
        COUNTS.update({"uhc%d_%s" % (n, k): v for k, v in c.items()})
        if n == 6:
            assert c["coeff1"] == 6 and c["path_plus_point"] == 2 and c["k2_join_5k1"] == 0
            assert ppp_edges == [7, 7]
        else:
            assert c["coeff1"] == 6 and c["path_plus_point"] == 1 and c["k2_join_5k1"] == 1
            assert ppp_edges == [11]


# ---------------------------------------------------------------------------
# Output tables and driver
# ---------------------------------------------------------------------------

def table_rows():
    rows = []
    for n in range(4, 11):
        N = math.comb(2 * n, 2)
        rows.append({"n": n, "N": N, "h1": h1_bound(n), "h2": h2_bound(n), "mr_ceiling": -(-N // 2)})
    return rows


def figdata():
    ns = list(range(4, 17))
    return {"n": ns, "h1": [h1_bound(n) for n in ns], "h2": [h2_bound(n) for n in ns],
            "mr_ceiling": [-(-math.comb(2 * n, 2) // 2) for n in ns],
            "perm_mr": [-(-n * n // 2) for n in ns]}


# ---------------------------------------------------------------------------
# I. Remark (directed to undirected Hamiltonian cycles)
# ---------------------------------------------------------------------------

def directed_hc(N):
    """Directed Hamiltonian cycle polynomial HC_N: monomial (frozenset of arcs) -> coefficient."""
    out = {}
    for perm in permutations(range(1, N)):
        order = (0,) + perm
        arcs = frozenset((order[i], order[(i + 1) % N]) for i in range(N))
        out[arcs] = out.get(arcs, 0) + 1
    return out


def gadget_projection(N, pad):
    """Undirected graph on 3N + pad vertices: vertex v of the digraph becomes the forced path
    in_v - mid_v - out_v (with `pad` extra forced vertices subdividing the path of v = 0);
    the edge {out_u, in_v} carries the arc variable (u, v); every other edge is 0. Returns the
    sum over undirected Hamiltonian cycles of the products of edge labels, as a monomial dict."""
    vin = {v: 3 * v for v in range(N)}
    vmid = {v: 3 * v + 1 for v in range(N)}
    vout = {v: 3 * v + 2 for v in range(N)}
    n = 3 * N + pad
    adj = {x: {} for x in range(n)}

    def add(a, b, lab):
        adj[a][b] = lab
        adj[b][a] = lab
    for v in range(N):
        chain = [vin[v], vmid[v]] + ([3 * N + i for i in range(pad)] if v == 0 else []) + [vout[v]]
        for a, b in zip(chain, chain[1:]):
            add(a, b, None)                      # forced edge, weight 1
    for u in range(N):
        for v in range(N):
            if u != v:
                add(vout[u], vin[v], (u, v))
    out = {}
    start = vin[0]

    def dfs(path, seen):
        x = path[-1]
        if len(path) == n:
            if start in adj[x]:
                labs = [adj[path[i]][path[i + 1]] for i in range(n - 1)] + [adj[x][start]]
                key = frozenset(l for l in labs if l is not None)
                out[key] = out.get(key, 0) + 1
            return
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                path.append(y)
                dfs(path, seen)
                path.pop()
                seen.discard(y)
    dfs([start], {start})
    # every undirected cycle was traversed in both directions from `start`
    assert all(c % 2 == 0 for c in out.values())
    return {k: c // 2 for k, c in out.items()}


def check_transfer():
    """Remark after Theorem 5: substituting arc variables, 1 and 0 into UHC_n with
    n = 3N + pad gives exactly the directed Hamiltonian cycle polynomial HC_N
    (N = 3, 4, 5; pad = 0, 1, 2), with every coefficient equal to 1."""
    cnt = 0
    for N in (3, 4, 5):
        hc = directed_hc(N)
        assert set(hc.values()) == {1} and len(hc) == math.factorial(N - 1)
        for pad in (0, 1, 2):
            assert gadget_projection(N, pad) == hc, (N, pad)
            cnt += 1
    COUNTS["directed_transfer_cases"] = cnt


SECTIONS = [
    ("weights", check_weights),
    ("petersen", check_petersen),
    ("hessian", check_hessian_witnesses),
    ("tutteberge", check_tutte_berge_cases),
    ("arith", check_bound_arithmetic),
    ("critical", check_critical_locus),
    ("haf16", check_haf16),
    ("uhc", check_uhc),
    ("transfer", check_transfer),
]


def main():
    wanted = sys.argv[1:] or [name for name, _ in SECTIONS]
    for name in wanted:
        assert name in dict(SECTIONS), name
    for name, fn in SECTIONS:
        if name in wanted:
            fn()
    if set(wanted) != {name for name, _ in SECTIONS}:
        print("sections passed: " + ", ".join(wanted))
        return
    t = table_rows()
    assert [r["h2"] for r in t] == [19, 28, 37, 46, 56, 67, 76]
    assert [r["mr_ceiling"] for r in t[:4]] == [14, 23, 33, 46]
    print("COUNTS " + json.dumps(COUNTS, sort_keys=True))
    print("TABLE " + json.dumps(t))
    print("FIGDATA " + json.dumps(figdata()))
    print("check: all assertions held: framework arithmetic, Petersen lemma, Hessian witnesses, "
          "hafnian and Pfaffian bounds (n = 4..25), critical-locus lemma, size-16 hafnian bound, "
          "Hamiltonian cycle bounds (n = 5, 6, 7), directed-to-undirected substitution")


if __name__ == "__main__":
    main()
