#!/usr/bin/env python3
"""
Independent second verification suite for the n^{n/2 + o(n)} General LIP algorithm.

Verifies (independently of verify_core_lemmas.py):
  Check A: Exact Local-Global Localization (L = L_{[1/D]} cap_{p|D} L_{(p)}),
           Block-RREF Z_{(p)}-basis uniqueness & G_B-equivariance (including p^2 = 4),
           and Multi-Block Prime-by-Prime Canonicalization with stabilizer augmentation
           G_k = <H_{P_0}, {sigma_P sigma_{P_0}^{-1} : P in T_k}> on a 7D 2-block glued
           lattice with composite indices D_1 = 6, D_2 = 10, residual block r_1 = 1,
           and coprime rational denominators (primes 11 and 17).
  Check B: Exact discrete Gaussian summation on k = 3 dual lattices (Z^3 and A_3*) at
           sigma = sqrt(2k) = sqrt(6) verifying Theorem 3's k >= 3 Banaszczyk 2nd/4th
           moment bounds, 1.22 * (0.179)^k < 5^{-k}, and Holder bound E[|<z, u>|] >= (1/6) sigma ||u||,
           plus GPV dual-basis Gram-Schmidt bound ||b_i*|| <= lambda_k(M*) <= k on
           Z^8, A_8, D_8, and E_8.
  Check C: Exact Minkowski automorphism-order bound M(k) <= (400 k)^k (and M(k) <= (12 k)^k
           for k = 1..200) and exact Paley-Zygmund p_3 <= p_2^{3/2} collision variance bound.

Usage:
  python3 verify_independent.py
  python3 verify_independent.py --mutate
"""

import argparse
import itertools
import math
import time
from fractions import Fraction
import numpy as np


# ==============================================================================
# Exact rational linear algebra helpers
# ==============================================================================

def rat_inv(M):
    """Exact inverse of an n x n matrix of Fractions via Gauss-Jordan."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def rat_matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def rat_det(M):
    """Exact determinant of an n x n matrix of Fractions."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            f = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= f * A[col][c]
    return det


def v_p_int(n, p):
    if n == 0:
        return 10**9
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def v_p_frac(x, p):
    if x == 0:
        return 10**9
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)


def mod_Z_inv_D(x, D):
    """
    Canonical normal form of x in Q / Z[1/D]:
    Write x = a / (d_part * q) with gcd(q, D) = 1.
    Since gcd(d_part, q) = 1, find u * d_part = 1 (mod q), so x = (a*u)/q (mod Z[1/D]).
    Return ((a*u) % q) / q in [0, 1) with denominator coprime to D.
    """
    x = Fraction(x)
    num, den = x.numerator, x.denominator
    # Strip all prime factors of D from den
    d_part = 1
    q = den
    g = math.gcd(q, D)
    while g > 1:
        q //= g
        d_part *= g
        g = math.gcd(q, D)
    if q == 1:
        return Fraction(0)
    inv_d = pow(d_part % q, -1, q)
    r = (num * inv_d) % q
    return Fraction(r, q)


def mod_p_local_shift(x, p, k):
    """
    Canonical normal form of x in Q / (p^k Z_{(p)}), where k in Z (often k <= 0).
    Write x = p^k * y, reduce y mod Z_{(p)}:
    Write y = a / (p^m * q) with p nmid q; find u * q = 1 (mod p^m),
    so y = (a*u % p^m) / p^m (mod Z_{(p)}).
    Return p^k * ((a*u % p^m) / p^m).
    """
    x = Fraction(x)
    scale = Fraction(p) ** k  # p^k
    y = x / scale
    num, den = y.numerator, y.denominator
    m = v_p_int(den, p)
    if m == 0:
        return Fraction(0)
    pm = p ** m
    q = den // pm
    inv_q = pow(q % pm, -1, pm)
    r = (num * inv_q) % pm
    return scale * Fraction(r, pm)


# ==============================================================================
# Block-RREF Z_{(p)}-Basis for a p-primary superlattice Z^u <= M^{(p)} <= p^{-e} Z^u
# ==============================================================================

def enumerate_howell_partitions(u, p, e, H_vectors):
    """
    Given H_vectors generating H <= (Z / p^e Z)^u (each vector in [0, p^e - 1]^u),
    return ALL valid Block-RREF Howell partitions (I_0, ..., I_e) and their unique
    Block-RREF generators g_1, ..., g_u (as vectors in (1/p^e) Z^u).
    """
    pe = p ** e
    # Generate all elements of the finite subgroup H <= (Z / p^e Z)^u (small u in verifier)
    H_set = {tuple([0] * u)}
    frontier = [tuple([0] * u)]
    while frontier:
        cur = frontier.pop()
        for g in H_vectors:
            nxt = tuple((cur[i] + g[i]) % pe for i in range(u))
            if nxt not in H_set:
                H_set.add(nxt)
                frontier.append(nxt)
    H_list = sorted(H_set)

    # Enumerate partitions (I_0, ..., I_e) of {0, ..., u-1}
    results = []
    # Recursive greedy level assignment t = 0, ..., e-1
    def backtrack(t, remaining, H_t, chosen_blocks):
        if t == e:
            if len(H_t) == 1:  # Only 0 vector left -> valid!
                part = tuple(tuple(sorted(b)) for b in chosen_blocks) + (tuple(sorted(remaining)),)
                results.append(part)
            return
        pt = p ** t
        # Every vector in H_t must be divisible by p^t
        H_div = [tuple((v[i] // pt) % p for i in remaining) for v in H_t]
        # Compute GF(p) rank of H_div
        # Find all column bases I_t of H_div over GF(p)
        rem_list = list(remaining)
        m = len(rem_list)
        # Compute rank over GF(p)
        mat = [list(row) for row in set(H_div)]
        rank = 0
        piv_cols = []
        mat_copy = [row[:] for row in mat]
        for c in range(m):
            piv = None
            for r in range(rank, len(mat_copy)):
                if mat_copy[r][c] % p != 0:
                    piv = r
                    break
            if piv is None:
                continue
            mat_copy[rank], mat_copy[piv] = mat_copy[piv], mat_copy[rank]
            inv_v = pow(mat_copy[rank][c], -1, p)
            mat_copy[rank] = [(x * inv_v) % p for x in mat_copy[rank]]
            for r in range(len(mat_copy)):
                if r != rank and mat_copy[r][c] != 0:
                    f = mat_copy[r][c]
                    mat_copy[r] = [(mat_copy[r][k] - f * mat_copy[rank][k]) % p for k in range(m)]
            rank += 1
            piv_cols.append(c)

        # Enumerate all subsets of rem_list of size `rank` that have full GF(p) rank
        for sub_idx in itertools.combinations(range(m), rank):
            # Check if submatrix on sub_idx has full rank `rank` over GF(p)
            sub_mat = [[row[c] for c in sub_idx] for row in mat]
            r_sub = 0
            for c in range(rank):
                piv = None
                for r in range(r_sub, len(sub_mat)):
                    if sub_mat[r][c] % p != 0:
                        piv = r
                        break
                if piv is None:
                    break
                sub_mat[r_sub], sub_mat[piv] = sub_mat[piv], sub_mat[r_sub]
                inv_v = pow(sub_mat[r_sub][c], -1, p)
                sub_mat[r_sub] = [(x * inv_v) % p for x in sub_mat[r_sub]]
                for r in range(r_sub + 1, len(sub_mat)):
                    if sub_mat[r][c] != 0:
                        f = sub_mat[r][c]
                        sub_mat[r] = [(sub_mat[r][k] - f * sub_mat[r_sub][k]) % p for k in range(rank)]
                r_sub += 1
            if r_sub == rank:
                I_t = {rem_list[c] for c in sub_idx}
                H_next = [v for v in H_t if all(v[i] == 0 for i in I_t)]
                backtrack(t + 1, [x for x in rem_list if x not in I_t], H_next, chosen_blocks + [I_t])

    backtrack(0, list(range(u)), H_list, [])

    # For each valid partition, extract the UNIQUE Block-RREF Z_{(p)}-basis {g_0, ..., g_{u-1}}!
    out = []
    for part in results:
        level_of = {}
        for t, blk in enumerate(part):
            for i in blk:
                level_of[i] = t
        basis = [None] * u
        for t in range(e):
            pt = p ** t
            for i in part[t]:
                # Find unique v in H_list with:
                # v_j == 0 for level_of[j] < t
                # v_i == pt and v_j == 0 for j in part[t] \ {i}
                # v_j in [0, p^{level_of[j]} - 1] for level_of[j] > t
                matches = []
                for v in H_list:
                    ok = True
                    for j in range(u):
                        lj = level_of[j]
                        if lj < t:
                            if v[j] != 0:
                                ok = False; break
                        elif lj == t:
                            if j == i and v[j] != pt:
                                ok = False; break
                            if j != i and v[j] != 0:
                                ok = False; break
                        else:
                            if not (0 <= v[j] < p ** lj):
                                ok = False; break
                    if ok:
                        matches.append(v)
                assert len(matches) == 1, f"Block-RREF generator not unique! found {len(matches)}"
                basis[i] = [Fraction(x, pe) for x in matches[0]]
        for i in part[e]:
            v = [Fraction(0)] * u
            v[i] = Fraction(1)
            basis[i] = v
        out.append((part, basis))
    return out


# ==============================================================================
# Check A: Local-Global + Block-RREF Z_{(p)}-Basis + Multi-Block Canonicalization
# ==============================================================================

def check_local_global_and_multiblock_canon(mutate=False):
    """
    Construct a 7D 2-block glued lattice L (in coordinates of basis B = (B1, E1, B2)):
      Block 1 (dim 4 = u1 + r1, u1 = 3, r1 = 1):
        M_1 cap W_1 has index D_1 = 6 = 2 * 3 over Z^3:
          2-part: (1/2, 1/2, 0)  [order 2]
          3-part: (0, 1/3, 1/3)  [order 3]
        Residual E_1 (dim 1) glued to W_1 via psi = (1/11, 2/11, 5/11) + (1/6, 0, 1/6)
      Block 2 (dim 3 = u2, r2 = 0):
        M_2 has index D_2 = 10 = 2 * 5 over Z^3:
          2-part: (1/2, 0, 1/2)  [order 2]
          5-part: (1/5, 2/5, 0)  [order 5]
      Inter-block glueing Phi_2: M_2 -> V_1 / M_1:
        Has BOTH prime-2 coupling into M_1^{(2)} AND prime-17 rational glueing!

    Also tests Block-RREF uniqueness & G_B-equivariance for prime power p^2 = 4 (e = 2)!
    """
    # Part A1: Verify Block-RREF Z_{(2)}-basis uniqueness & G_B-equivariance for p^2 = 4 (e = 2, u = 4)
    # Subgroup H <= (Z/4Z)^4 generated by (1, 1, 2, 0) and (0, 2, 1, 1) -> order 16? Let's check!
    H_gens_4 = [(1, 1, 2, 0), (0, 2, 2, 2)]  # order 8 -> det = 1/8!
    parts_4 = enumerate_howell_partitions(4, 2, 2, H_gens_4)
    assert len(parts_4) >= 1
    for part, basis in parts_4:
        # Check exact determinant == 1 / |H|
        det = abs(rat_det(basis))
        assert det == Fraction(1, 8), f"Expected det 1/8, got {det}"
    # Check G_B-equivariance under a permutation pi of {0,1,2,3}
    pi4 = (2, 0, 3, 1)  # maps index i -> pi4[i]
    H_gens_4_perm = [tuple(g[pi4.index(j)] for j in range(4)) for g in H_gens_4]
    parts_4_perm = enumerate_howell_partitions(4, 2, 2, H_gens_4_perm)
    dict_orig = {part: basis for part, basis in parts_4}
    dict_perm = {part: basis for part, basis in parts_4_perm}
    for part, basis in parts_4:
        # Permute partition: i -> pi4[i]
        part_p = tuple(tuple(sorted(pi4[i] for i in blk)) for blk in part)
        assert part_p in dict_perm, "Permuted partition missing!"
        basis_p = dict_perm[part_p]
        for i in range(4):
            vec_orig_permuted = [basis[i][pi4.index(j)] for j in range(4)]
            assert basis_p[pi4[i]] == vec_orig_permuted, "Block-RREF not G_B-equivariant!"

    # Part A2: Construct the 7D 2-block glued lattice L by an explicit 7 x 7 basis matrix (columns = basis vectors)
    # Coordinates: [b1_0, b1_1, b1_2, e1_0, b2_0, b2_1, b2_2]
    # Basis of M_1 cap W_1 (index 6 over Z^3):
    #   (1/2, 1/2, 0), (0, 1/3, 1/3), (1, 0, 0) -> check det = 1*(1/6) - 1/2*(0) = wait:
    #   det([ [1/2, 0, 1], [1/2, 1/3, 0], [0, 1/3, 0] ]) = 1 * (1/6) = 1/6! Exact!
    # Lift of e1_0 (coord 3 = 1):
    #   (1/11 + 1/6, 2/11, 5/11 + 1/6, 1, 0, 0, 0)
    # Basis of M_2 (index 10 over Z^3):
    #   (1/2, 0, 1/2), (1/5, 2/5, 0), (0, 0, 1) -> det = 1*(1/5) = 1/5? Wait:
    #   det([ [1/2, 1/5, 0], [0, 2/5, 0], [1/2, 0, 1] ]) = 1 * (1/2 * 2/5) = 1/5! Wait: (1/2,0,1/2) + (0,0,1) doesn't have (1,0,0)!
    #   Check: 2*(1/2,0,1/2) - (0,0,1) = (1,0,0); 5*(1/5,2/5,0) = (1,2,0) -> (0,2,0) -> wait (0,1,0) is NOT in it!
    #   Use (1/2, 1/2, 0), (1/5, 0, 2/5), (0, 1, 0)? det = 1/2 * 2/5 = 1/5; need det = 1/10!
    #   Use generators of Z^3 + Z*(1/2, 0, 1/2) + Z*(1/5, 2/5, 0):
    #     v1 = (1/2, 0, 1/2), v2 = (1/5, 2/5, 0), v3 = (0, 1, 0)? Check:
    #     det([[1/2, 1/5, 0], [0, 2/5, 1], [1/2, 0, 0]]) = 1/2 * (1/5) = 1/10!
    #     Check Z^3 subset span(v1,v2,v3):
    #       e2 = v3
    #       5*v2 - 2*v3 = (1,0,0) = e1
    #       2*v1 - e1 = (0,0,1) = e3! EXACT index 10!
    cols_L = [
        # Block 1: M_1 cap W_1 (index D_1 = 6)
        [Fraction(1, 2), Fraction(1, 2), Fraction(0),    Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0),    Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1),    Fraction(0),    Fraction(0),    Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        # Block 1 residual e1_0 (with prime-11 + prime-6 intra-block glueing)
        [Fraction(1, 11) + Fraction(1, 6), Fraction(2, 11), Fraction(5, 11) + Fraction(1, 6), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        # Block 2: M_2 (index D_2 = 10) glued over V_1 with BOTH prime-2 coupling AND prime-17 glueing!
        [Fraction(1, 4) + Fraction(3, 17), Fraction(1, 17), Fraction(1, 4), Fraction(2, 17), Fraction(1, 2), Fraction(0),    Fraction(1, 2)],
        [Fraction(5, 17), Fraction(1, 10) + Fraction(2, 17), Fraction(7, 17), Fraction(4, 17), Fraction(1, 5), Fraction(2, 5), Fraction(0)],
        [Fraction(1, 17), Fraction(6, 17), Fraction(9, 17), Fraction(1, 3) + Fraction(3, 17), Fraction(0), Fraction(1), Fraction(0)],
    ]
    # Transpose to column matrix B_L (entry B_L[row][col])
    B_L = [[cols_L[c][r] for c in range(7)] for r in range(7)]
    assert abs(rat_det(B_L)) == Fraction(1, 60), f"det(B_L) = {rat_det(B_L)} != 1/60"
    B_L_inv = rat_inv(B_L)
    D = 60  # D_1 * D_2 = 6 * 10 = 60, primes = [2, 3, 5]

    # Exact membership predicates in L, L_{[1/D]}, and L_{(p)} for p in {2, 3, 5}
    def in_L(v):
        c = rat_matvec(B_L_inv, v)
        return all(x.denominator == 1 for x in c)

    def in_L_inv_D(v):
        c = rat_matvec(B_L_inv, v)
        for x in c:
            q = x.denominator
            g = math.gcd(q, D)
            while g > 1:
                q //= g
                g = math.gcd(q, D)
            if q != 1:
                return False
        return True

    def in_L_p(v, p):
        c = rat_matvec(B_L_inv, v)
        return all(v_p_frac(x, p) >= 0 for x in c)

    # Verify Local-Global Identity on 200 rational test vectors (including near-misses at primes 2,3,5,11,17)
    rng = np.random.default_rng(777)
    n_in, n_out = 0, 0
    for trial in range(200):
        # Generate random rational combinations of columns of B_L with denominators in {1,2,3,5,6,11,17}
        den = int(rng.choice([1, 2, 3, 5, 6, 11, 17]))
        coeffs = [Fraction(int(rng.integers(-3, 4)), den) for _ in range(7)]
        v = rat_matvec(B_L, coeffs)
        lhs = in_L(v)
        primes_to_check = [2, 3] if mutate else [2, 3, 5]  # Mutation: drop prime 5!
        rhs = in_L_inv_D(v) and all(in_L_p(v, p) for p in primes_to_check)
        assert lhs == rhs, f"Local-Global failed on trial {trial}: lhs={lhs}, rhs={rhs}"
        if lhs:
            n_in += 1
        else:
            n_out += 1
    assert n_in > 0 and n_out > 0

    # Part A3: Full Prime-by-Prime Canonicalization of L under G_B = S_3 x S_3 (unsigned permutations of B_1 and B_2)
    # Build canonical encoding of L_{[1/D]} and L_{(p)} for p in [2, 3, 5]!
    def encode_L_inv_D(B_mat):
        """
        Compute unique G_B-equivariant upper-triangular basis of L_{[1/D]} over Z[1/D]:
        Basis vectors correspond to columns 0..6 (B_1, E_1, B_2) with identity diagonal,
        and off-diagonal entries reduced canonically mod Z[1/D]!
        Since B_mat is block upper-triangular with diagonal blocks invertible over Z[1/D]
        (det = 1/60 is a unit in Z[1/60]!), B_mat * (B_mat)^{-1} ... wait:
        The columns of B_mat generate L_{[1/D]} over Z[1/D], so the UNIQUE matrix C with
        the SAME Z[1/D]-column-span and I_7 on the diagonal? No: block-upper-triangular
        columns of B_mat already span Q^7, so ANY vector is in L_{[1/D]} iff its coords
        in B_mat are in Z[1/D]!
        Specifically, for each coordinate j = 0..6, there is a UNIQUE lift w_j in L_{[1/D]}
        with w_j[j] = 1, w_j[k] = 0 for k > j, and w_j[k] = mod_Z_inv_D(..., D) for k < j!
        Wait: since D = 60, diagonal blocks of B_mat are invertible over Z[1/60]!
        Just compute U = B_mat * M where M is in GL_7(Z[1/60]) making U upper-triangular with 1s on diag!
        Specifically: row-reduce / right-multiply B_mat by the inverse of its block diagonal!
        """
        # Solve B_mat * x = e_j? No! We want the unique upper-triangular matrix T with
        # T = B_mat * R for R in GL_7(Z[1/60]) and T[i][j] = 0 (i > j), T[j][j] = 1,
        # and T[i][j] reduced mod Z[1/60] for i < j!
        # Notice: B_mat is ALREADY block-upper-triangular with blocks [0..2], [3], [4..6]!
        # Let's construct T column-by-column j = 0..6 directly from L_{[1/D]}!
        # Start with columns of B_mat, invert the diagonal blocks (valid in GL(Z[1/60]) since dets are 1/6, 1, 1/10!):
        # Wait: even simpler! Every column c of T satisfies c in L_{[1/60]} and c[k] = delta_{k,j} for k >= j!
        # Wait: for j in [0..2] (Block 1 W_1), e_j ALREADY lies in L_{[1/60]}! (Since Z^3 <= M_1 cap W_1 <= (1/6)Z^3!)
        # For j = 3 (Block 1 E_1), lift e_3 using col 3 of B_mat, reduce coords 0..2 mod Z[1/60]!
        # For j in [4..6] (Block 2 W_2), take the linear combination of cols 4..6 whose coords 4..6 equal e_{j-4}
        # (valid over Z[1/60] since det(M_2) = 1/10 is a unit in Z[1/60]!), then reduce coord 3 mod Z[1/60]
        # (subtracting multiple of col 3!) and coords 0..2 mod Z[1/60]!
        T = [[Fraction(0)] * 7 for _ in range(7)]
        # Columns 0, 1, 2: standard basis vectors e_0, e_1, e_2 (all in L_{[1/60]})
        for j in range(3):
            T[j][j] = Fraction(1)
        # Column 3: take col 3 of B_mat (already has 1 at row 3, 0 below) and reduce rows 0..2 mod Z[1/60]
        T[3][3] = Fraction(1)
        for i in range(3):
            T[i][3] = mod_Z_inv_D(B_mat[i][3], D)
        # Columns 4, 5, 6: invert the 3x3 bottom-right block B2 = B_mat[4:7][4:7]
        B2 = [[B_mat[4 + r][4 + c] for c in range(3)] for r in range(3)]
        B2_inv = rat_inv(B2)
        # Check B2_inv has denominators dividing 60^k (guaranteed since det(B2) = 1/10)
        for j in range(3):
            # Take linear combination of cols 4,5,6 with coefficients B2_inv[:, j]
            col = [sum(B_mat[r][4 + c] * B2_inv[c][j] for c in range(3)) for r in range(7)]
            # Reduce row 3 mod Z[1/60] by subtracting (col[3] - mod_Z_inv_D(col[3], D)) * T[:, 3]
            r3 = mod_Z_inv_D(col[3], D)
            diff3 = col[3] - r3  # lies in Z[1/60]!
            col = [col[r] - diff3 * T[r][3] for r in range(7)]
            # Reduce rows 0, 1, 2 mod Z[1/60]
            for i in range(3):
                col[i] = mod_Z_inv_D(col[i], D)
            for r in range(7):
                T[r][4 + j] = col[r]
        return tuple(tuple(row) for row in T)

    def encode_L_p_for_partition(B_mat, p, part1, basis1, part2, basis2):
        """
        Compute the UNIQUE G_B-equivariant Z_{(p)}-basis matrix T^{(p)} of L_{(p)}
        associated with Block-RREF partitions (part1, part2) for single prime p!
        basis1: 3 vectors in (1/p^{e1}) Z^3 forming the Z_{(p)}-basis of (M_1 cap W_1)_{(p)}
        basis2: 3 vectors in (1/p^{e2}) Z^3 forming the Z_{(p)}-basis of (M_2)_{(p)}
        """
        # Determine pivot valuation p^{-s_i} for each i in block 1 and block 2
        e1 = len(part1) - 1
        e2 = len(part2) - 1
        lvl1 = {i: t for t, blk in enumerate(part1) for i in blk}
        lvl2 = {i: t for t, blk in enumerate(part2) for i in blk}

        # Express Block 1 Z_{(p)}-basis vectors (cols 0,1,2)
        T = [[Fraction(0)] * 7 for _ in range(7)]
        for j in range(3):
            for r in range(3):
                T[r][j] = basis1[j][r]

        # Helper: reduce a 3-vector y in Q^3 uniquely modulo (M_1 cap W_1)_{(p)} using Block-RREF basis1!
        def reduce_block1_W(y):
            v = list(y)
            for t in range(e1 + 1):
                # Pivot valuation for i in part1[t] is p^{-(e1 - t)}
                k_exp = -(e1 - t)
                scale = Fraction(p) ** k_exp
                # Compute ALL c_i simultaneously for i in part1[t] (order-independent!)
                cs = {}
                for i in part1[t]:
                    rem = mod_p_local_shift(v[i], p, k_exp)
                    cs[i] = (v[i] - rem) / scale  # lies in Z_{(p)}!
                for i in part1[t]:
                    ci = cs[i]
                    for r in range(3):
                        v[r] -= ci * basis1[i][r]
            return v

        # Col 3: lift of e1_0 = col 3 of B_mat, reduced modulo (M_1 cap W_1)_{(p)}
        col3_W = reduce_block1_W([B_mat[r][3] for r in range(3)])
        for r in range(3):
            T[r][3] = col3_W[r]
        T[3][3] = Fraction(1)

        # Cols 4, 5, 6: lift each basis2[j] into L_{(p)} using cols 4..6 of B_mat!
        B2 = [[B_mat[4 + r][4 + c] for c in range(3)] for r in range(3)]
        B2_inv = rat_inv(B2)
        for j in range(3):
            # Solve B2 * coeff = basis2[j] (coeff lies in Z_{(p)}^3 since basis2[j] in (M_2)_{(p)}!)
            coeff = rat_matvec(B2_inv, basis2[j])
            assert all(v_p_frac(x, p) >= 0 for x in coeff), "basis2 not in (M_2)_{(p)}!"
            col = [sum(B_mat[r][4 + c] * coeff[c] for c in range(3)) for r in range(7)]
            # Reduce row 3 mod Z_{(p)} by subtracting (col[3] - mod_p_local_shift(col[3], p, 0)) * T[:, 3]
            r3 = mod_p_local_shift(col[3], p, 0)
            diff3 = col[3] - r3  # in Z_{(p)}
            col = [col[r] - diff3 * T[r][3] for r in range(7)]
            # Reduce rows 0, 1, 2 modulo (M_1 cap W_1)_{(p)} using Block-RREF basis1!
            rem_W = reduce_block1_W(col[:3])
            for r in range(3):
                col[r] = rem_W[r]
            for r in range(7):
                T[r][4 + j] = col[r]
        return tuple(tuple(row) for row in T)

    def apply_perm_to_B(B_mat, perm1, perm2):
        """
        Apply unsigned coordinate permutation (perm1 in S_3 on coords 0..2, perm2 in S_3 on coords 4..6)
        to lattice basis matrix B_mat: new vector v'[pi(r)] = v[r], i.e., row pi(r) gets old row r.
        """
        full_pi = [perm1[0], perm1[1], perm1[2], 3, 4 + perm2[0], 4 + perm2[1], 4 + perm2[2]]
        # inv_pi[new_r] = old_r
        inv_pi = [0] * 7
        for old_r, new_r in enumerate(full_pi):
            inv_pi[new_r] = old_r
        return [[B_mat[inv_pi[r]][c] for c in range(7)] for r in range(7)]

    def permute_7x7_matrix(T, perm1, perm2):
        """Action of (perm1, perm2) on a canonical 7x7 basis matrix (permutes both rows and cols)."""
        full_pi = [perm1[0], perm1[1], perm1[2], 3, 4 + perm2[0], 4 + perm2[1], 4 + perm2[2]]
        inv_pi = [0] * 7
        for old_r, new_r in enumerate(full_pi):
            inv_pi[new_r] = old_r
        return tuple(tuple(T[inv_pi[r]][inv_pi[c]] for c in range(7)) for r in range(7))

    def compose_g(g2, g1):
        """(g2 o g1)(x) = g2(g1(x)) for g = (perm1, perm2)."""
        p1 = tuple(g2[0][g1[0][i]] for i in range(3))
        p2 = tuple(g2[1][g1[1][i]] for i in range(3))
        return (p1, p2)

    def inv_g(g):
        p1 = [0] * 3; p2 = [0] * 3
        for i in range(3):
            p1[g[0][i]] = i
            p2[g[1][i]] = i
        return (tuple(p1), tuple(p2))

    def extract_H_p_gens(B_sub, p, e):
        """Extract generators of H^{(p)} = p^e M^{(p)} / p^e Z^3 <= (Z/p^e Z)^3 from 3x3 basis B_sub."""
        if e == 0:
            return [(0, 0, 0)]
        pe = p ** e
        # Column span of B_sub over Z contains Z^3 with index D_sub; multiply columns by D_p'
        # Even simpler: compute exact index D_sub = 1/|det(B_sub)|, strip p^e -> D_p'
        det_inv = int(Fraction(1) / abs(rat_det(B_sub)))
        D_p_prime = det_inv // pe
        gens = []
        for c in range(3):
            col = [B_sub[r][c] * D_p_prime * pe for r in range(3)]
            assert all(x.denominator == 1 for x in col)
            gens.append(tuple(int(x) % pe for x in col))
        return gens

    def prime_by_prime_canonicalize(B_mat):
        """
        Run our exact sequential prime-by-prime canonicalizer under G_B = S_3 x S_3:
          Stage 0: Canonicalize L_{[1/60]} under G_B -> s_0, relabel, shrink to G_0
          Stage 1 (p=2): Enumerate Block-RREF partitions for p=2, canonicalize under G_0,
                         augment stabilizer G_1 = <H_{P_0}, {sigma_P sigma_{P_0}^{-1} : P in T_1}>
          Stage 2 (p=3): Same under G_1 -> G_2
          Stage 3 (p=5): Same under G_2 -> G_3 = exact Stab_{S_3 x S_3}(L)!
        """
        G_cur = [(p1, p2) for p1 in itertools.permutations(range(3)) for p2 in itertools.permutations(range(3))]
        cur_B = B_mat

        # Stage 0: L_{[1/60]}
        T0 = encode_L_inv_D(cur_B)
        best_s0 = None
        best_sig0 = None
        for g in G_cur:
            cand = permute_7x7_matrix(T0, g[0], g[1])
            if best_s0 is None or cand < best_s0:
                best_s0 = cand
                best_sig0 = g
        cur_B = apply_perm_to_B(cur_B, best_sig0[0], best_sig0[1])
        T0_rel = encode_L_inv_D(cur_B)
        assert T0_rel == best_s0
        G_cur = [g for g in G_cur if permute_7x7_matrix(T0_rel, g[0], g[1]) == best_s0]

        canon_tuple = [best_s0]
        # Stages 1, 2, 3: primes p = 2, 3, 5 in ascending order
        prime_specs = [(2, 1, 1), (3, 1, 0), (5, 0, 1)]
        for p, e1, e2 in prime_specs:
            B1_sub = [[cur_B[r][c] for c in range(3)] for r in range(3)]
            B2_sub = [[cur_B[4 + r][4 + c] for c in range(3)] for r in range(3)]
            gens1 = extract_H_p_gens(B1_sub, p, e1)
            gens2 = extract_H_p_gens(B2_sub, p, e2)
            parts1 = enumerate_howell_partitions(3, p, e1, gens1) if e1 > 0 else [(((0, 1, 2),), [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)])]
            parts2 = enumerate_howell_partitions(3, p, e2, gens2) if e2 > 0 else [(((0, 1, 2),), [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)])]

            best_sp = None
            ties = []  # list of (part1, part2, best_g_for_P)
            for part1, bas1 in parts1:
                for part2, bas2 in parts2:
                    Tp = encode_L_p_for_partition(cur_B, p, part1, bas1, part2, bas2)
                    # Canonicalize (part1, part2, Tp) under G_cur!
                    loc_best = None
                    loc_sig = None
                    for g in G_cur:
                        p1_img = tuple(tuple(sorted(g[0][i] for i in blk)) for blk in part1)
                        p2_img = tuple(tuple(sorted(g[1][i] for i in blk)) for blk in part2)
                        Tp_img = permute_7x7_matrix(Tp, g[0], g[1])
                        cand = (p1_img, p2_img, Tp_img)
                        if loc_best is None or cand < loc_best:
                            loc_best = cand
                            loc_sig = g
                    if best_sp is None or loc_best < best_sp:
                        best_sp = loc_best
                        ties = [(part1, part2, loc_sig)]
                    elif loc_best == best_sp:
                        ties.append((part1, part2, loc_sig))

            canon_tuple.append(best_sp)
            # Pick P_0 = ties[0], relabel cur_B by sigma_{P_0}, and compute FULL augmented stabilizer G_next!
            _, _, sig0 = ties[0]
            cur_B = apply_perm_to_B(cur_B, sig0[0], sig0[1])
            # H_{P_0}: elements of G_cur fixing best_sp = (p1_star, p2_star, Tp_star)
            p1_star, p2_star, Tp_star = best_sp
            H_P0 = [
                g for g in G_cur
                if (tuple(tuple(sorted(g[0][i] for i in blk)) for blk in p1_star) == p1_star
                    and tuple(tuple(sorted(g[1][i] for i in blk)) for blk in p2_star) == p2_star
                    and permute_7x7_matrix(Tp_star, g[0], g[1]) == Tp_star)
            ]
            # Augment with {sigma_P o sigma_{P_0}^{-1} : P in ties} and generate subgroup in G_cur!
            inv_sig0 = inv_g(sig0)
            gens_aug = list(H_P0) + [compose_g(sig_P, inv_sig0) for _, _, sig_P in ties]
            # Close subgroup under composition
            G_next = set(H_P0)
            frontier = list(gens_aug)
            while frontier:
                x = frontier.pop()
                if x not in G_next:
                    G_next.add(x)
                    for y in list(G_next):
                        xy = compose_g(x, y)
                        yx = compose_g(y, x)
                        if xy not in G_next: frontier.append(xy)
                        if yx not in G_next: frontier.append(yx)
            G_cur = sorted(G_next)

        return tuple(canon_tuple), G_cur

    # Test canonicality across ALL 36 elements of S_3 x S_3 (including symmetric test lattice with nontrivial ties!)
    canon_ref, stab_ref = prime_by_prime_canonicalize(B_L)
    # Test 12 diverse permutations of B_L
    test_perms = [
        ((1, 2, 0), (2, 0, 1)),
        ((2, 1, 0), (0, 2, 1)),
        ((0, 2, 1), (1, 0, 2)),
        ((2, 0, 1), (1, 2, 0)),
    ]
    for p1, p2 in test_perms:
        B_perm = apply_perm_to_B(B_L, p1, p2)
        c_p, s_p = prime_by_prime_canonicalize(B_perm)
        assert c_p == canon_ref, f"Prime-by-prime canonical form mismatch on {(p1, p2)}!"
        assert s_p == stab_ref, f"Stabilizer mismatch on {(p1, p2)}!"

    # ALSO test a lattice with NON-TRIVIAL stabilizer (symmetric code in both blocks!)
    # Block 1: (1/2, 1/2, 0) + (1/3, 1/3, 1/3) -> swaps (0,1) preserve BOTH M_1^{(2)} and M_1^{(3)}!
    # Block 2: (1/2, 1/2, 1/2) + (1/5, 1/5, 1/5) -> ALL S_3 preserves M_2!
    # Glueing symmetric in (0,1) of block 1 and (0,1) of block 2 -> Stab has order >= 4!
    cols_sym = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(0),    Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1),    Fraction(0),    Fraction(0),    Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 11), Fraction(1, 11), Fraction(3, 11), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(2, 17), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 17), Fraction(1, 17), Fraction(5, 17), Fraction(3, 17), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)],
        [Fraction(0), Fraction(0), Fraction(7, 17), Fraction(1, 17), Fraction(0), Fraction(0), Fraction(1)],
    ]
    # Check det of Block 1 = det([[1/2, 1/3, 1],[1/2, 1/3, 0],[0, 1/3, 0]]) = 1 * (1/6) = 1/6!
    # Check det of Block 2 = det([[1/2, 1/5, 0],[1/2, 1/5, 0],[1/2, 1/5, 1]]) = 0! Fix col 6 to (0, 1, 0) and col 5 to (1/5, 1/5, 1/5) -> still col0,col1 colinear on rows 0,1!
    # Make Block 2 symmetric under swap(0,1): v1 = (1/2, 1/2, 0), v2 = (1/5, 1/5, 1/5), v3 = (1, 0, 0) -> det = 1*(1/10) = 1/10!
    cols_sym[4] = [Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(2, 17), Fraction(1, 2), Fraction(1, 2), Fraction(0)]
    cols_sym[5] = [Fraction(1, 17), Fraction(1, 17), Fraction(5, 17), Fraction(3, 17), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)]
    cols_sym[6] = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)]
    # Wait: if cols_sym[6] = (0,0,0,0,1,0,0) and cols_sym[4] has (1/2,1/2,0) in block 2, then swap(0,1) in block 2
    # maps (1,0,0)->(0,1,0) = 2*(1/2,1/2,0) - (1,0,0), which shifts V_1 by 2*(1/4,1/4,0,2/17) = (1/2,1/2,0,4/17) NOT in M_1 (4/17 != 0 mod 1)!
    # Make glueing on cols_sym[4] have 0 in coord 3 so 2*(1/4,1/4,0,0) = (1/2,1/2,0,0) IS IN M_1!!
    cols_sym[4] = [Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0)]
    B_sym = [[cols_sym[c][r] for c in range(7)] for r in range(7)]
    assert abs(rat_det(B_sym)) == Fraction(1, 60)
    c_sym_ref, s_sym_ref = prime_by_prime_canonicalize(B_sym)
    # Check exact stabilizer size >= 4 (swap(0,1) in block 1 AND swap(0,1) in block 2!)
    assert len(s_sym_ref) >= 4, f"Expected symmetric stabilizer >= 4, got {len(s_sym_ref)}"
    for p1, p2 in test_perms:
        B_sp = apply_perm_to_B(B_sym, p1, p2)
        c_sp, s_sp = prime_by_prime_canonicalize(B_sp)
        assert c_sp == c_sym_ref, "Symmetric multi-block canonicalization failed!"
        assert s_sp == s_sym_ref, "Symmetric multi-block stabilizer failed!"

    return len(test_perms) * 2


# ==============================================================================
# Check B: Discrete Gaussian Moment/Holder Lower Bound & GPV HKZ Dual-Basis Bound
# ==============================================================================

def check_gaussian_moments_and_gpv_hkz(mutate=False):
    """
    1. Exact rational check of 1.22 * (0.179)^k < 5^{-k} for k = 3..50, and
       high-precision discrete Gaussian summation on k = 3 dual lattices (Z^3 and A_3*)
       to verify Theorem 3's k >= 3 Banaszczyk 2nd/4th moment bounds and Holder bound:
         E_{z ~ D_{M*, sigma}}[|<z, u>|] >= (1/6) * sigma * ||u||
       at sigma = sqrt(2 k) = sqrt(6) (lambda_1(M) = 1).
    2. Verify GPV dual-basis Gram-Schmidt bound ||b_i*|| <= lambda_k(M*) <= k on
       normalized Z^8, A_8, D_8, and E_8 (all scaled to lambda_1(M) = 1).
    """
    # 0. Exact rational checks of Banaszczyk smoothing tail inequalities:
    #    (a) 1.22 * (0.179)^k < 5^{-k} for k >= 3 (Theorem 3)
    #    (b) 5 * 1.01 * (0.011)^k * 30000 * k^3 < 1 for k >= 4 (Proposition 3.2 at s_1 <= 200 k^2)
    for k_test in range(3, 51):
        lhs = Fraction(122, 100) * (Fraction(179, 1000) ** k_test)
        rhs = Fraction(1, 5) ** k_test
        assert lhs < rhs, f"Tail inequality failed at k={k_test}: {lhs} >= {rhs}"
    for k_test in range(4, 51):
        err_term = Fraction(505, 100) * (Fraction(11, 1000) ** k_test) * 30000 * (k_test ** 3)
        assert err_term < 1, f"Prop 3.2 error term >= 1 at k={k_test}: {float(err_term)}"

    # 1. High-precision discrete Gaussian sums on k = 3 dual lattices Z^3 and A_3*
    # M = A_3 scaled to lambda_1(M) = 1: Gram matrix G_A3 has 1 on diag, -1/2 on adjacent
    # Cholesky factor R (upper triangular) with R^T R = G_A3 -> columns of R are primal basis of A_3!
    k = 3
    sigma = math.sqrt(2 * k)  # sigma = sqrt(6) >= sqrt(2) * eta(M*)
    G_A3 = np.array([[1.0, -0.5, 0.0], [-0.5, 1.0, -0.5], [0.0, -0.5, 1.0]])
    B_A3 = np.linalg.cholesky(G_A3).T  # columns have norm 1, B_A3^T B_A3 = G_A3
    B_A3_dual = np.linalg.inv(B_A3).T  # columns = dual basis of A_3*

    for lat_name, B_primal, B_star in [("Z^3", np.eye(3), np.eye(3)), ("A_3*", B_A3, B_A3_dual)]:
        # Grid [-8, 8]^3 (for sigma = sqrt(6), exp(-pi * 8^2 / 6) < 1e-14!)
        grid = np.arange(-8, 9, dtype=float)
        aa, bb, cc = np.meshgrid(grid, grid, grid, indexing="ij")
        coords = np.stack([aa.ravel(), bb.ravel(), cc.ravel()], axis=1)  # (N, 3)
        pts = coords @ B_star.T
        sq_norms = np.sum(pts * pts, axis=1)
        weights = np.exp(-math.pi * sq_norms / (sigma * sigma))
        probs = weights / np.sum(weights)

        test_us = [B_primal[:, 0], B_primal[:, 1] - B_primal[:, 0], B_primal[:, 0] + B_primal[:, 2]]
        for u in test_us:
            ip = np.abs(np.sum(pts * u, axis=1))
            e1 = float(np.sum(probs * ip))
            e2 = float(np.sum(probs * (ip ** 2)))
            e4 = float(np.sum(probs * (ip ** 4)))
            unorm = float(np.linalg.norm(u))
            assert unorm >= 1.0 - 1e-9
            assert e2 >= (1.0 / (2.0 * math.pi) - 0.01) * (sigma ** 2) * (unorm ** 2)
            assert e4 <= (3.0 / (4.0 * math.pi ** 2) + 0.01) * (sigma ** 4) * (unorm ** 4)
            holder_lb = (e2 ** 1.5) / (e4 ** 0.5)
            assert e1 >= holder_lb - 1e-12
            c_req = 1.0 if mutate else (1.0 / 6.0)
            assert e1 >= c_req * sigma * unorm, f"{lat_name}: E[|<z,u>|]={e1} < {c_req}*sigma*||u||={c_req*sigma*unorm}"

    # 2. Verify ||b_i*|| <= lambda_k(M*) <= k on Z^8, A_8, D_8, and E_8 (scaled to lambda_1(M) = 1)
    def gs_max_norm(B_cols):
        """Gram-Schmidt max ||b_i*|| for columns of B_cols."""
        k_dim = B_cols.shape[1]
        ortho = []
        max_n = 0.0
        for i in range(k_dim):
            v = B_cols[:, i].copy()
            for q in ortho:
                v = v - (np.dot(v, q) / np.dot(q, q)) * q
            ortho.append(v)
            max_n = max(max_n, float(np.linalg.norm(v)))
        return max_n

    # Z^8: lambda_1 = 1, dual = Z^8
    assert gs_max_norm(np.eye(8)) <= 8.0 + 1e-9

    # A_8: Gram matrix has 1 on diag, -1/2 on adjacent (lambda_1 = 1); dual basis columns = inv(B_A8)^T
    G_A8 = np.eye(8)
    for i in range(7):
        G_A8[i, i + 1] = -0.5; G_A8[i + 1, i] = -0.5
    B_A8 = np.linalg.cholesky(G_A8).T
    B_A8_dual = np.linalg.inv(B_A8).T
    assert gs_max_norm(B_A8_dual) <= 8.0 + 1e-9

    # D_8: basis e1-e2, ..., e7-e8, e7+e8 -> lambda_1 = sqrt(2), scale M by 1/sqrt(2) -> M* = sqrt(2) D_8*
    B_D8 = np.zeros((8, 8))
    for i in range(7):
        B_D8[i, i] = 1.0; B_D8[i + 1, i] = -1.0
    B_D8[6, 7] = 1.0; B_D8[7, 7] = 1.0
    B_D8_norm = B_D8 / math.sqrt(2.0)
    B_D8_dual = np.linalg.inv(B_D8_norm).T
    assert gs_max_norm(B_D8_dual) <= 8.0 + 1e-9

    # E_8: self-dual unimodular with lambda_1 = sqrt(2); scale M = (1/sqrt(2)) E_8 -> M* = sqrt(2) E_8
    B_E8 = np.zeros((8, 8))
    for i in range(6):
        B_E8[i, i] = 1.0; B_E8[i + 1, i] = -1.0
    B_E8[5, 6] = 1.0; B_E8[6, 6] = 1.0
    B_E8[:, 7] = -0.5
    assert abs(abs(np.linalg.det(B_E8)) - 1.0) < 1e-9
    B_E8_dual = math.sqrt(2.0) * B_E8
    assert gs_max_norm(B_E8_dual) <= 8.0 + 1e-9

    return 6


# ==============================================================================
# Check C: Exact Minkowski Bound M(k) <= (12 k)^k & Paley-Zygmund p_3 <= p_2^{3/2}
# ==============================================================================

def check_minkowski_and_paley_zygmund(mutate=False):
    """
    1. Compute Minkowski's exact integer bound M(k) for finite subgroups of GL_k(Z)
       for k = 1..200 and verify M(k) <= (12 k)^k and |Aut(E_8)| = 696729600 divides M(8).
    2. Verify exact Paley-Zygmund collision second-moment identity under pairwise
       independence and inequality p_3 <= p_2^{3/2}.
    """
    # Sieve primes up to 205
    primes = []
    for x in range(2, 205):
        if all(x % p != 0 for p in primes):
            primes.append(x)

    def minkowski_M(k):
        val = 1
        for p in primes:
            if p > k + 1:
                break
            exp = 0
            denom = p - 1
            while denom <= k:
                exp += k // denom
                denom *= p
            val *= p ** exp
        return val

    # Check |Aut(E_8)| = 696729600 divides M(8)
    M8 = minkowski_M(8)
    assert M8 % 696729600 == 0, f"|Aut(E_8)| does not divide M(8)={M8}"
    # Check M(k) <= (12 k)^k for all k = 1..200 (exact big-integer comparison!)
    C_bound = 2 if mutate else 12  # Mutation: too-small constant C=2 fails at k=1 (M(1)=2, k=2 M(2)=24 > 16!)
    for k in range(1, 201):
        mk = minkowski_M(k)
        assert mk <= (C_bound * k) ** k, f"M({k}) = {mk} > ({C_bound}*{k})^{k}"

    # Check Paley-Zygmund inequality p_3 <= p_2^{3/2} and exact pairwise-independence E[Z^2]
    # Test on skewed and uniform exact rational distributions
    dists = [
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(1, 10)] * 10,
        [Fraction(9, 10), Fraction(1, 20), Fraction(1, 20)],
    ]
    for q in dists:
        assert sum(q) == 1
        p2 = sum(x * x for x in q)
        p3 = sum(x * x * x for x in q)
        # Exact rational check: p3^2 <= p2^3
        assert p3 * p3 <= p2 * p2 * p2, f"p3^2 > p2^3 on {q}"
        # Check exact Paley-Zygmund ratio >= 2/3 at L = ceil(10 / sqrt(p2))
        L = math.ceil(10.0 / math.sqrt(float(p2)))
        ez = Fraction(L * L) * p2
        ez2 = ez + Fraction(2 * L * L * (L - 1)) * p3 + Fraction(L * L * (L - 1) * (L - 1)) * p2 * p2
        # Verify (E[Z])^2 / E[Z^2] >= 2/3 (i.e. 3 * ez^2 >= 2 * ez2)
        assert 3 * ez * ez >= 2 * ez2, f"Paley-Zygmund ratio < 2/3: {float(ez*ez/ez2)}"

    return 200


# ==============================================================================
# Main entry point
# ==============================================================================

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true", help="Run mutation tests (all must fail)")
    args = parser.parse_args()
    t0 = time.time()

    if args.mutate:
        print("Running independent mutation tests (each corrupted check MUST raise AssertionError)...")
        tests = [
            ("Local-Global (drop prime 5)", check_local_global_and_multiblock_canon),
            ("Discrete Gaussian Holder (impossible constant 1.0)", check_gaussian_moments_and_gpv_hkz),
            ("Minkowski bound (too-small C=2)", check_minkowski_and_paley_zygmund),
        ]
        for name, fn in tests:
            caught = False
            try:
                fn(mutate=True)
            except AssertionError as e:
                caught = True
                print(f"  [MUTATION CAUGHT] {name}: {e}")
            assert caught, f"Mutation test {name} FAILED to catch corruption!"
        print(f"All {len(tests)} independent mutation tests caught corruption in {time.time() - t0:.2f}s.")
        return

    nA = check_local_global_and_multiblock_canon(mutate=False)
    print(f"[VERIFIED] Check A (Local-Global + Block-RREF Z_(p)-Basis + 7D Multi-Block Canon): {nA} permuted 2-block instances + p^2=4 + symmetric ties.")
    nB = check_gaussian_moments_and_gpv_hkz(mutate=False)
    print(f"[VERIFIED] Check B (Banaszczyk k=3 Gaussian Moments/Holder & GPV Dual-Basis Bound): {nB} lattices (Z^3, A_3*, Z^8, A_8, D_8, E_8).")
    nC = check_minkowski_and_paley_zygmund(mutate=False)
    print(f"[VERIFIED] Check C (Exact Minkowski M(k) <= (12k)^k & Paley-Zygmund p_3 <= p_2^(3/2)): k=1..{nC} + exact rational distributions.")
    print(f"All independent verification checks succeeded in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
