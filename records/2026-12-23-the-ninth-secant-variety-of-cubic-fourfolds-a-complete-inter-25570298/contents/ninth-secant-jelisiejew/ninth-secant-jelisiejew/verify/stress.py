"""Stress tests: try to break the finite statements that the four verifiers check.

Run from this directory: python3 stress.py   (Python 3.9+ with NumPy, like two of the verifiers; about 10 s).
Every check is an assertion. Nothing here imports the verifiers' linear algebra: the exterior algebra, the
quotient map, the rank routines and the Jacobian matrix are written again below. Only the input data (the
witness of Table 3) is read from the verifiers' source; Table 3 is also retyped here and compared.

1. Independent recomputation.
   - rank K_{T,u} = 55 for the witness T and u = (-1,-2,-3,-4,-5,1), with a different quotient map
     (a unimodular change of basis of C^5) and a different exterior-algebra encoding, modulo the prime
     2^31 - 1. Since rank K_{T,u} <= 55 for every symmetric T (Lemma 3.1(3)), rank 55 modulo p gives 55 over Q;
   - the five vectors iota_u(e_k) lie in the radical, and beta_{T,u} is symmetric (Lemma 3.1(3));
   - the ranks of Example 5.6 (Jelisiejew's pencil at t = 0): 49, 49, 54, 49, 54, 54 for the coordinate
     projections and 55 for u, exactly over Q by fraction-free elimination;
   - the degree-7 part of the Jacobian ideal of f_T has dimension 792 modulo the prime 10007 (a third prime);
   - the cubes of 40 random points of the quartic cone S span a space of dimension 28 (Lemma 5.1);
   - the integer bookkeeping of the text: 9*6-1 = 53, ranks 60 and 55, bidegree (55, 9) from the
     determinant line bundle, 55 - 3*9 = 28, 10*28 = 280, 27 + 18 = 45, deg A >= 114.
2. Boundary cases: a sum of nine integer cubes gives rank K <= 54 over Q (it lies in X, Proposition 3.2); a
   sum of ten gives 55; one product x(x)y(x)z gives rank <= 6 (Lemma 3.1(1)); a cubic that does not involve
   x_5 (a cone, singular at e_5) has Jacobian degree-7 dimension below 792.
3. Mutations: mutation_tests.py (four corrupted copies of the verifiers) must pass, and four corrupted inputs
   to the checks above must be rejected.
4. Every verifier, mutation_tests.py and this file refuse python3 -O.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import random
import re
import subprocess
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
P_BIG = 2**31 - 1
MUTATIONS = 0
U_SPECIAL = (-1, -2, -3, -4, -5, 1)

# Table 3 of the paper, retyped: T_abc = TABLE[k][j], k = number of indices equal to 5, j = sum of the others.
TABLE = (
    (19, 11, 78, 85, 66, 80, 77, 1, 49, 7, 9, 50, 52),
    (83, 52, 26, 100, 31, 71, 72, 12, 4),
    (9, 83, 100, 97, 79),
    (80,),
)


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except AssertionError:
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# ---------------------------------------------------------------- exact and modular ranks (own code)

def rank_mod(rows, p):
    a = np.array(rows, dtype=np.int64) % p
    r = 0
    nrows, ncols = a.shape
    for c in range(ncols):
        nz = np.nonzero(a[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            a[[r, piv]] = a[[piv, r]]
        inv = pow(int(a[r, c]), p - 2, p)
        a[r] = (a[r] * inv) % p
        col = a[:, c].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if nzr.size:
            # products stay below 2^63 because entries are < p <= 2^31
            a[nzr] = (a[nzr] - (col[nzr, None] * a[r][None, :]) % p) % p
        r += 1
        if r == nrows:
            break
    return r


def rank_exact(rows):
    """Rank over Q with Fractions (a different route from the verifiers' fraction-free elimination)."""
    m = [[Fraction(x) for x in r] for r in rows]
    r = 0
    ncols = len(m[0])
    for c in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = 1 / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(r + 1, len(m)):
            f = m[i][c]
            if f != 0:
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


# ---------------------------------------------------------------- exterior algebra by bitmasks

def wedge_basis(n, k):
    return [sum(1 << i for i in s) for s in itertools.combinations(range(n), k)]


PAIRS2 = wedge_basis(5, 2)
TRIPLES3 = wedge_basis(5, 3)
TINDEX = {m: i for i, m in enumerate(TRIPLES3)}


def wedge_vec_mask(i, mask):
    """e_i ^ e_mask, as (sign, mask) or None."""
    if mask >> i & 1:
        return None
    below = bin(mask & ((1 << i) - 1)).count("1")
    return (-1) ** below, mask | (1 << i)


def quotient_map(u, seed):
    """An integer 5x6 matrix with kernel exactly spanned by u (u_5 = 1), times a random unimodular 5x5."""
    base = [[1 if c == k else 0 for c in range(5)] + [-u[k]] for k in range(5)]   # e_5 -> -(u_0..u_4)
    rng = random.Random(seed)
    m = [[int(i == j) for j in range(5)] for i in range(5)]
    for _ in range(12):   # elementary row operations keep det = +-1
        i, j = rng.sample(range(5), 2)
        f = rng.randint(-3, 3)
        m[i] = [x + f * y for x, y in zip(m[i], m[j])]
    pi = [[sum(m[i][k] * base[k][c] for k in range(5)) for c in range(6)] for i in range(5)]
    assert all(sum(pi[i][c] * u[c] for c in range(6)) == 0 for i in range(5))
    assert rank_exact(pi) == 5
    return pi


def flattening(T, pi):
    """Matrix of K_{T,u}: rows (b, triple), columns (a, pair)."""
    rows = [[0] * 60 for _ in range(60)]
    for a, b in itertools.product(range(6), repeat=2):
        z = [sum(pi[k][c] * T(a, b, c) for c in range(6)) for k in range(5)]
        for m, pm in enumerate(PAIRS2):
            for k in range(5):
                if not z[k]:
                    continue
                w = wedge_vec_mask(k, pm)
                if w is None:
                    continue
                s, mask = w
                rows[10 * b + TINDEX[mask]][10 * a + m] += s * z[k]
    return rows


def radical_vectors(pi):
    """iota_u(w) = sum_i e_i^* (x) (pi(e_i) ^ w) for w = the 5 basis vectors of C^5, as 60-vectors."""
    vecs = []
    for w in range(5):
        v = [0] * 60
        for i in range(6):
            for k in range(5):
                if pi[k][i] == 0 or k == w:
                    continue
                s, mask = wedge_vec_mask(k, 1 << w)
                v[10 * i + PAIRS2.index(mask)] += s * pi[k][i]
        vecs.append(v)
    return vecs


def table_tensor(table):
    def T(a, b, c):
        idx = (a, b, c)
        return table[idx.count(5)][sum(x for x in idx if x != 5)]
    return T


def cubes_tensor(points):
    def T(a, b, c):
        return sum(p[a] * p[b] * p[c] for p in points)
    return T


def pencil(t):
    base = {(0, 1, 3): 1, (0, 4, 4): -1, (1, 2, 2): 1, (2, 4, 5): 1, (3, 5, 5): 1, (5, 5, 5): t}
    return lambda a, b, c: base.get(tuple(sorted((a, b, c))), 0)


def coordinate_quotient(i):
    keep = [c for c in range(6) if c != i]
    return [[1 if c == keep[k] else 0 for c in range(6)] for k in range(5)]


# ---------------------------------------------------------------- Jacobian in degree 7

def monomials(n, d):
    return list(itertools.combinations_with_replacement(range(n), d))


def jacobian_dim7(T, p):
    """dim of span{ x^m * d f_T / d x_i : |m| = 5 } in degree 7, modulo p."""
    # f_T = sum_{a,b,c} T_abc x_a x_b x_c ; coefficient of the sorted monomial (a<=b<=c) is T * (multinomial)
    f = {}
    for a, b, c in itertools.product(range(6), repeat=3):
        key = tuple(sorted((a, b, c)))
        f[key] = f.get(key, 0) + T(a, b, c)
    partials = []
    for i in range(6):
        d = {}
        for mono, coef in f.items():
            e = mono.count(i)
            if e and coef:
                lst = list(mono)
                lst.remove(i)
                key = tuple(lst)
                d[key] = d.get(key, 0) + e * coef
        partials.append(d)
    deg7 = {m: k for k, m in enumerate(monomials(6, 7))}
    assert len(deg7) == comb(12, 5) == 792
    rows = []
    for dpi in partials:
        for m5 in monomials(6, 5):
            row = [0] * 792
            for mono, coef in dpi.items():
                row[deg7[tuple(sorted(mono + m5))]] += coef
            rows.append(row)
    assert len(rows) == 6 * comb(10, 5) == 1512
    return rank_mod(rows, p)


# ---------------------------------------------------------------- checks

def check_witness_table():
    src = (HERE / "verify_projected_ranks.py").read_text()
    block = src[src.index("CONE = (") : src.index(")\n\n\ndef cone_tensor")]
    nums = [tuple(int(x) for x in re.findall(r"-?\d+", line)) for line in block.splitlines()[1:] if re.search(r"\d", line)]
    assert tuple(nums) == TABLE, "Table 3 retyped here differs from the verifier's witness"


def check_flattening():
    T = table_tensor(TABLE)
    pi = quotient_map(U_SPECIAL, seed=2026)
    K = flattening(T, pi)
    assert rank_mod(K, P_BIG) == 55
    # Lemma 3.1(3): radical vectors and symmetry of beta. beta(x, y) = <y, K x> via the pairing L^2 x L^3 -> L^5.
    rad = radical_vectors(pi)
    for v in rad:
        assert any(v)
        image = [sum(K[r][c] * v[c] for c in range(60)) for r in range(60)]
        assert not any(image)
    beta = [[0] * 60 for _ in range(60)]
    for col in range(60):
        a, m = divmod(col, 10)
        for row in range(60):
            b, t = divmod(row, 10)
            if K[row][col]:
                # pair e_b^* (x) pair n with e_b (x) triple t: coefficient of the top form in pair_n ^ triple_t
                for n, pn in enumerate(PAIRS2):
                    if pn & TRIPLES3[t]:
                        continue
                    sign = 1
                    for i in range(5):
                        if pn >> i & 1:
                            sign *= (-1) ** bin(TRIPLES3[t] & ((1 << i) - 1)).count("1")
                    beta[10 * b + n][col] += sign * K[row][col]
    assert all(beta[i][j] == beta[j][i] for i in range(60) for j in range(60))
    print("Witness: rank K_{T,u} = 55 modulo 2^31-1 with an independent quotient map; beta symmetric; 5 radical vectors.")


def check_pencil():
    T0 = pencil(0)
    coords = [rank_exact(flattening(T0, coordinate_quotient(i))) for i in range(6)]
    special = rank_exact(flattening(T0, quotient_map(U_SPECIAL, seed=7)))
    assert coords == [49, 49, 54, 49, 54, 54] and special == 55, (coords, special)
    print("Jelisiejew's pencil at t = 0: coordinate projections 49, 49, 54, 49, 54, 54; u gives 55 (exact over Q).")


def check_jacobian():
    assert jacobian_dim7(table_tensor(TABLE), 10007) == 792
    print("Witness: degree-7 part of the Jacobian ideal has dimension 792 modulo 10007.")


def check_cone_span():
    rng = random.Random(11)
    rows = []
    for _ in range(40):
        r, s, z = (rng.randint(-9, 9) for _ in range(3))
        v = (r**4, r**3 * s, r**2 * s**2, r * s**3, s**4, z)
        rows.append([v[a] * v[b] * v[c] for a, b, c in monomials(6, 3)])
    assert rank_exact(rows) == 28 == sum(13 - 4 * k for k in range(4))
    print("Cubes of 40 random points of the quartic cone span a space of dimension 28.")


def check_bookkeeping():
    assert 9 * 6 - 1 == 53 and comb(8, 3) - 1 == 55 and comb(8, 3) - 2 - 1 == 53   # AH: dim sigma_9, codim 2 in P^55
    assert 6 * comb(5, 2) == 60 and 60 - 5 == 55                                       # E_u and the quotient
    assert comb(4, 1) == 4 and 6 * 4 == 24 and 24 - 1 == 23 and 55 - 2 * 23 == 9       # O(55 - 46) = O(9)
    assert 55 - 3 * 9 == 28 and 10 * 28 == 280                                         # deg C, deg X
    assert (36 - 1) - (9 - 1) == 27 and 27 + 2 * 9 == 45 == 5 * 9                      # Veronese incidence
    lower = 4 * 280 // 10 + 1                                                          # 10 deg A > 1120
    assert lower == 113 and (lower + 1) % 2 == 0 and lower + 1 == 114                  # even degree
    assert comb(6 + 5 - 1, 5) * 6 == 1512 and comb(11 + 1, 5) == 792                   # Jacobian matrix
    assert comb(22 + 2, 2) == 276 and 3 * comb(14 + 2, 2) == 360 and comb(9 + 2, 2) == 55  # plane nonic
    print("Integer bookkeeping of the text: 53, 60, 55, O(9), 28, 280, 45, deg A >= 114, 792, 276.")


def boundary_cases():
    rng = random.Random(5)
    pi = quotient_map(U_SPECIAL, seed=3)
    pts9 = [[rng.randint(-5, 5) for _ in range(6)] for _ in range(9)]
    pts10 = pts9 + [[rng.randint(-5, 5) for _ in range(6)]]
    r9 = rank_exact(flattening(cubes_tensor(pts9), pi))
    r10 = rank_exact(flattening(cubes_tensor(pts10), pi))
    assert r9 <= 54 and r10 == 55, (r9, r10)
    x, y, z = ([rng.randint(-5, 5) for _ in range(6)] for _ in range(3))
    prod_t = lambda a, b, c: x[a] * y[b] * z[c]
    assert rank_exact(flattening(prod_t, pi)) <= 6
    cone5 = lambda a, b, c: 0 if 5 in (a, b, c) else TABLE[0][a + b + c]   # f does not involve x_5
    assert jacobian_dim7(cone5, 10007) < 792
    print(f"Boundary: nine cubes give rank {r9} <= 54, ten give 55; a product gives <= 6; a cone has Jacobian dimension < 792.")


def mutations():
    r = subprocess.run([sys.executable, str(HERE / "mutation_tests.py")], capture_output=True, text=True, timeout=300)
    assert r.returncode == 0 and "ALL 4 MUTATIONS REJECTED" in r.stdout, r.stdout + r.stderr

    def wrong_radical():
        K = flattening(table_tensor(TABLE), coordinate_quotient(5))      # quotient by e_5, not by u
        for v in radical_vectors(quotient_map(U_SPECIAL, seed=2026)):
            assert not any(sum(K[r][c] * v[c] for c in range(60)) for r in range(60))
    must_fail("radical vectors of u tested against the quotient by e_5", wrong_radical)

    def nine_cubes_as_witness():
        rng = random.Random(9)
        pts = [[rng.randint(-5, 5) for _ in range(6)] for _ in range(9)]
        assert rank_mod(flattening(cubes_tensor(pts), quotient_map(U_SPECIAL, 1)), P_BIG) == 55
    must_fail("a sum of nine cubes in place of the witness", nine_cubes_as_witness)

    def singular_cubic():
        assert jacobian_dim7(lambda a, b, c: 1 if (a, b, c) == (0, 0, 0) else 0, 10007) == 792
    must_fail("x_0^3 in place of the witness in the Jacobian check", singular_cubic)

    def pencil_coordinate():
        assert rank_exact(flattening(pencil(0), coordinate_quotient(5))) == 55
    must_fail("coordinate projection e_5 in place of u for the pencil", pencil_coordinate)
    print(f"mutation_tests.py: all 4 rejected; {MUTATIONS} further mutations rejected here.")


def optimized_refused():
    names = ["verify_projected_ranks.py", "verify_smooth_and_component.py", "verify_nonic_plane.py",
             "verify_veronese_incidence.py", "mutation_tests.py", "stress.py"]
    for name in names:
        r = subprocess.run([sys.executable, "-O", str(HERE / name)], capture_output=True, text=True, timeout=120, cwd=HERE)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, name
        assert "ALL ASSERTIONS HOLD" not in r.stdout
    print("All four verifiers, mutation_tests.py and stress.py refuse python3 -O.")


if __name__ == "__main__":
    check_witness_table()
    check_flattening()
    check_pencil()
    check_jacobian()
    check_cone_span()
    check_bookkeeping()
    boundary_cases()
    mutations()
    optimized_refused()
    assert MUTATIONS == 4
    print(f"stress: all assertions held; independent recomputations agree; {MUTATIONS + 4} mutations rejected.")
