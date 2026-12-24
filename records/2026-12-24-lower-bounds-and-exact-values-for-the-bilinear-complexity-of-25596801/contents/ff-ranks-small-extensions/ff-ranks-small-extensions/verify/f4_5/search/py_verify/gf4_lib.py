"""
From-scratch Python 3 stdlib library for exact GF(4) arithmetic, linear algebra,
linear coding theory, trilinear Schur-product verification, and finite division
algebra (presemifield / semifield) analysis.

ZERO external dependencies. ZERO floating-point arithmetic.
GF(4) = F_2[x] / (x^2 + x + 1) represented by integers 0, 1, 2 (omega), 3 (omega^2).
"""

from __future__ import annotations
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# 1. Exact GF(4) arithmetic derived from F_2[x] / (x^2 + x + 1)
# ---------------------------------------------------------------------------


def _poly_mul_mod_f4(a: int, b: int) -> int:
    """Multiply two polynomials of degree <= 1 over F_2 modulo x^2 + x + 1."""
    # a = a0 + a1*x, b = b0 + b1*x
    a0, a1 = a & 1, (a >> 1) & 1
    b0, b1 = b & 1, (b >> 1) & 1
    c0 = a0 & b0
    c1 = (a0 & b1) ^ (a1 & b0)
    c2 = a1 & b1
    # x^2 == x + 1 mod (x^2 + x + 1)
    r0 = c0 ^ c2
    r1 = c1 ^ c2
    return r0 | (r1 << 1)


GF4_ADD: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(a ^ b for b in range(4)) for a in range(4)
)
GF4_MUL: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(_poly_mul_mod_f4(a, b) for b in range(4)) for a in range(4)
)
GF4_INV: Tuple[int, ...] = (0, 1, 3, 2)  # 0 unused; 1^-1=1, w^-1=w^2, (w^2)^-1=w
GF4_DIV: Tuple[Tuple[int, ...], ...] = tuple(
    tuple(0 if b == 0 else GF4_MUL[a][GF4_INV[b]] for b in range(4))
    for a in range(4)
)
GF4_CONJ: Tuple[int, ...] = tuple(GF4_MUL[a][a] for a in range(4))  # Frobenius x -> x^2
GF4_NONZERO: Tuple[int, ...] = (1, 2, 3)


def verify_gf4_axioms() -> None:
    """Exhaustively verify all field axioms of GF(4)."""
    elems = range(4)
    for a in elems:
        assert GF4_ADD[a][0] == a and GF4_ADD[0][a] == a
        assert GF4_ADD[a][a] == 0  # characteristic 2
        assert GF4_MUL[a][1] == a and GF4_MUL[1][a] == a
        assert GF4_MUL[a][0] == 0 and GF4_MUL[0][a] == 0
        assert GF4_CONJ[GF4_CONJ[a]] == a
        if a != 0:
            assert GF4_MUL[a][GF4_INV[a]] == 1
            assert GF4_MUL[GF4_INV[a]][a] == 1
        for b in elems:
            assert GF4_ADD[a][b] == GF4_ADD[b][a]
            assert GF4_MUL[a][b] == GF4_MUL[b][a]
            assert GF4_CONJ[GF4_ADD[a][b]] == GF4_ADD[GF4_CONJ[a]][GF4_CONJ[b]]
            assert GF4_CONJ[GF4_MUL[a][b]] == GF4_MUL[GF4_CONJ[a]][GF4_CONJ[b]]
            for c in elems:
                assert GF4_ADD[GF4_ADD[a][b]][c] == GF4_ADD[a][GF4_ADD[b][c]]
                assert GF4_MUL[GF4_MUL[a][b]][c] == GF4_MUL[a][GF4_MUL[b][c]]
                assert GF4_MUL[a][GF4_ADD[b][c]] == GF4_ADD[GF4_MUL[a][b]][GF4_MUL[a][c]]
    # Verify omega = 2 satisfies x^2 + x + 1 = 0
    assert GF4_ADD[GF4_ADD[GF4_MUL[2][2]][2]][1] == 0
    assert GF4_ADD[GF4_ADD[GF4_MUL[3][3]][3]][1] == 0


# ---------------------------------------------------------------------------
# 2. Exact linear algebra over GF(4) and GF(2)
# ---------------------------------------------------------------------------


def vec_add(u: Sequence[int], v: Sequence[int]) -> List[int]:
    return [a ^ b for a, b in zip(u, v)]


def vec_scale(s: int, u: Sequence[int]) -> List[int]:
    row = GF4_MUL[s]
    return [row[a] for a in u]


def vec_dot(u: Sequence[int], v: Sequence[int]) -> int:
    acc = 0
    for a, b in zip(u, v):
        acc ^= GF4_MUL[a][b]
    return acc


def vec_schur(u: Sequence[int], v: Sequence[int]) -> List[int]:
    return [GF4_MUL[a][b] for a, b in zip(u, v)]


def vec_weight(u: Sequence[int]) -> int:
    return sum(1 for a in u if a != 0)


def vec_support_mask(u: Sequence[int]) -> int:
    m = 0
    for i, a in enumerate(u):
        if a != 0:
            m |= 1 << i
    return m


def vec_conj(u: Sequence[int]) -> List[int]:
    return [GF4_CONJ[a] for a in u]


def mat_transpose(M: Sequence[Sequence[int]]) -> List[List[int]]:
    if not M:
        return []
    nrows = len(M)
    ncols = len(M[0])
    return [[M[r][c] for r in range(nrows)] for c in range(ncols)]


def mat_mul(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0]) if k > 0 else 0
    assert m == 0 or len(A[0]) == k
    BT = mat_transpose(B)
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        row_a = A[i]
        out_i = out[i]
        for j in range(n):
            col_b = BT[j]
            acc = 0
            for t in range(k):
                acc ^= GF4_MUL[row_a[t]][col_b[t]]
            out_i[j] = acc
    return out


def vec_mat_mul(v: Sequence[int], M: Sequence[Sequence[int]]) -> List[int]:
    """Row vector v times matrix M."""
    k = len(M)
    n = len(M[0]) if k > 0 else 0
    assert len(v) == k
    out = [0] * n
    for i, s in enumerate(v):
        if s:
            row = M[i]
            mul_s = GF4_MUL[s]
            for j in range(n):
                out[j] ^= mul_s[row[j]]
    return out


def mat_vec_mul(M: Sequence[Sequence[int]], v: Sequence[int]) -> List[int]:
    """Matrix M times column vector v."""
    return [vec_dot(row, v) for row in M]


def mat_identity(k: int) -> List[List[int]]:
    return [[1 if i == j else 0 for j in range(k)] for i in range(k)]


def rref(M: Sequence[Sequence[int]]) -> Tuple[List[List[int]], List[int]]:
    """Compute exact Reduced Row Echelon Form over GF(4). Returns (R, pivot_cols)."""
    A = [list(row) for row in M]
    if not A:
        return [], []
    nrows = len(A)
    ncols = len(A[0])
    pivots: List[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = GF4_INV[A[r][c]]
        if inv != 1:
            mul_inv = GF4_MUL[inv]
            A[r] = [mul_inv[x] for x in A[r]]
        row_r = A[r]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                mul_f = GF4_MUL[factor]
                row_i = A[i]
                for j in range(c, ncols):
                    row_i[j] ^= mul_f[row_r[j]]
        pivots.append(c)
        r += 1
    return A, pivots


def mat_rank(M: Sequence[Sequence[int]]) -> int:
    _, pivs = rref(M)
    return len(pivs)


def mat_det(M: Sequence[Sequence[int]]) -> int:
    """Exact determinant of a square matrix over GF(4) (char 2: row swap keeps sign)."""
    n = len(M)
    if n == 0:
        return 1
    assert all(len(row) == n for row in M)
    A = [list(row) for row in M]
    det = 1
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            # In characteristic 2, -1 == 1 so sign does not flip.
        val = A[c][c]
        det = GF4_MUL[det][val]
        inv = GF4_INV[val]
        row_c = A[c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                factor = GF4_MUL[A[i][c]][inv]
                mul_f = GF4_MUL[factor]
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] ^= mul_f[row_c[j]]
    return det


def mat_inv(M: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact inverse of an invertible square matrix over GF(4)."""
    n = len(M)
    assert all(len(row) == n for row in M)
    aug = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    R, pivs = rref(aug)
    if len(pivs) < n or pivs[n - 1] >= n:
        raise ValueError("Matrix is singular over GF(4)")
    return [row[n:] for row in R]


def nullspace(M: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact basis of right kernel {v : M v^T = 0} over GF(4)."""
    if not M:
        return []
    ncols = len(M[0])
    R, pivs = rref(M)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for row_idx, pc in enumerate(pivs):
            # In char 2, -a == a
            v[pc] = R[row_idx][fc]
        basis.append(v)
    return basis


def rref_f2(M: Sequence[Sequence[int]]) -> Tuple[List[List[int]], List[int]]:
    """Exact RREF over F_2 (entries in {0, 1})."""
    A = [[x & 1 for x in row] for row in M]
    if not A:
        return [], []
    nrows = len(A)
    ncols = len(A[0])
    pivots: List[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        row_r = A[r]
        for i in range(nrows):
            if i != r and A[i][c]:
                row_i = A[i]
                for j in range(c, ncols):
                    row_i[j] ^= row_r[j]
        pivots.append(c)
        r += 1
    return A, pivots


def nullspace_f2(M: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact basis of right kernel over F_2."""
    if not M:
        return []
    ncols = len(M[0])
    R, pivs = rref_f2(M)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for row_idx, pc in enumerate(pivs):
            v[pc] = R[row_idx][fc]
        basis.append(v)
    return basis


# ---------------------------------------------------------------------------
# 3. Bit-packed GF(4) vectors for ultra-fast exact exhaustive checks
# ---------------------------------------------------------------------------


# Precomputed exact popcount and parity tables for 16-bit masks (Python 3.9 compatible & fast)
_POP16: Tuple[int, ...] = tuple(bin(i).count("1") for i in range(65536))
_PAR16: Tuple[int, ...] = tuple(_POP16[i] & 1 for i in range(65536))


def popcount(x: int) -> int:
    if x < 65536:
        return _POP16[x]
    c = 0
    while x:
        c += _POP16[x & 65535]
        x >>= 16
    return c


def parity(x: int) -> int:
    if x < 65536:
        return _PAR16[x]
    p = 0
    while x:
        p ^= _PAR16[x & 65535]
        x >>= 16
    return p


def pack_vec(v: Sequence[int]) -> Tuple[int, int]:
    """Pack GF(4)^n vector v into (lo_bits, hi_bits) where v_r = lo_r + 2*hi_r."""
    lo = 0
    hi = 0
    for r, x in enumerate(v):
        if x & 1:
            lo |= 1 << r
        if x & 2:
            hi |= 1 << r
    return lo, hi


def unpack_vec(packed: Tuple[int, int], n: int) -> List[int]:
    lo, hi = packed
    return [((lo >> r) & 1) | (((hi >> r) & 1) << 1) for r in range(n)]


def pack_schur(p1: Tuple[int, int], p2: Tuple[int, int]) -> Tuple[int, int]:
    """Exact bitwise Schur product in GF(4)^n: (a1+b1*w)(a2+b2*w)."""
    a1, b1 = p1
    a2, b2 = p2
    bb = b1 & b2
    return (a1 & a2) ^ bb, (a1 & b2) ^ (b1 & a2) ^ bb


def pack_dot_is_zero(p1: Tuple[int, int], p2: Tuple[int, int]) -> bool:
    """Return True iff the GF(4) inner product of packed vectors p1, p2 is 0."""
    a, b = pack_schur(p1, p2)
    return (parity(a) == 0) and (parity(b) == 0)


def pack_dot(p1: Tuple[int, int], p2: Tuple[int, int]) -> int:
    a, b = pack_schur(p1, p2)
    return parity(a) | (parity(b) << 1)


def pack_weight(p: Tuple[int, int]) -> int:
    return popcount(p[0] | p[1])


# ---------------------------------------------------------------------------
# 4. Linear codes over GF(4)
# ---------------------------------------------------------------------------


def canonical_generator(G: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    """Canonical RREF generator matrix (zero rows removed) as an immutable tuple."""
    R, pivs = rref(G)
    return tuple(tuple(R[i]) for i in range(len(pivs)))


def dual_code(G: Sequence[Sequence[int]]) -> List[List[int]]:
    """Return canonical RREF generator matrix H of the Euclidean dual C^perp."""
    H_raw = nullspace(G)
    R, pivs = rref(H_raw)
    H = [R[i] for i in range(len(pivs))]
    # Sanity verify orthogonality and complementary dimensions
    k = mat_rank(G)
    n = len(G[0])
    assert len(H) == n - k
    if H:
        prod = mat_mul(G, mat_transpose(H))
        assert all(x == 0 for row in prod for x in row)
    return H


def enumerate_codewords(
    G: Sequence[Sequence[int]], include_zero: bool = True
) -> List[List[int]]:
    """Enumerate all 4^k codewords of the linear code spanned by rows of G."""
    G_can = canonical_generator(G)
    k = len(G_can)
    n = len(G_can[0]) if k > 0 else 0
    # Build incrementally by linear combinations of rows
    words: List[List[int]] = [[0] * n]
    for row in G_can:
        row2 = vec_scale(2, row)
        row3 = vec_scale(3, row)
        cur_len = len(words)
        for idx in range(cur_len):
            w = words[idx]
            words.append([a ^ b for a, b in zip(w, row)])
            words.append([a ^ b for a, b in zip(w, row2)])
            words.append([a ^ b for a, b in zip(w, row3)])
    if not include_zero:
        return words[1:]
    return words


def enumerate_packed_codewords(
    G: Sequence[Sequence[int]], include_zero: bool = True
) -> List[Tuple[int, int]]:
    """Enumerate all 4^k codewords in bit-packed (lo, hi) representation."""
    G_can = canonical_generator(G)
    words: List[Tuple[int, int]] = [(0, 0)]
    for row in G_can:
        p1 = pack_vec(row)
        p2 = pack_vec(vec_scale(2, row))
        p3 = pack_vec(vec_scale(3, row))
        cur_len = len(words)
        for idx in range(cur_len):
            a, b = words[idx]
            words.append((a ^ p1[0], b ^ p1[1]))
            words.append((a ^ p2[0], b ^ p2[1]))
            words.append((a ^ p3[0], b ^ p3[1]))
    if not include_zero:
        return words[1:]
    return words


def enumerate_projective_codewords(G: Sequence[Sequence[int]]) -> List[List[int]]:
    """Enumerate all (4^k - 1)/3 nonzero projective codewords (first nonzero = 1)."""
    G_can = canonical_generator(G)
    k = len(G_can)
    n = len(G_can[0])
    # First nonzero coefficient in the linear combination of RREF rows is 1!
    # Wait: in RREF, each row has a unique pivot column with 1, and earlier rows
    # have 0 in later pivot columns, so leading coefficient = 1 <=> first nonzero
    # coordinate at the earliest active pivot is 1! Wait: a non-pivot column before
    # a pivot column could be nonzero, so we normalize explicitly by first nonzero
    # coordinate of the codeword to be 100% canonical.
    # Actually: for unique projective representatives of C\{0}/F_4*, taking leading
    # coefficient = 1 in any basis of G gives EXACTLY one representative per line.
    out: List[List[int]] = []
    # Recursive/iterative: pick highest (or lowest) active row i with coeff 1,
    # and arbitrary coeffs in {0,1,2,3} for rows > i.
    sub: List[List[int]] = [[0] * n]
    for i in range(k - 1, -1, -1):
        row = G_can[i]
        for w in sub:
            out.append([a ^ b for a, b in zip(row, w)])
        row2 = vec_scale(2, row)
        row3 = vec_scale(3, row)
        cur_len = len(sub)
        for idx in range(cur_len):
            w = sub[idx]
            sub.append([a ^ b for a, b in zip(w, row)])
            sub.append([a ^ b for a, b in zip(w, row2)])
            sub.append([a ^ b for a, b in zip(w, row3)])
    # Normalize each representative so its first nonzero coordinate is 1
    norm_out: List[List[int]] = []
    for w in out:
        first_nz = 0
        for x in w:
            if x != 0:
                first_nz = x
                break
        assert first_nz != 0
        if first_nz == 1:
            norm_out.append(w)
        else:
            norm_out.append(vec_scale(GF4_INV[first_nz], w))
    return norm_out


def weight_distribution(G: Sequence[Sequence[int]]) -> Tuple[Dict[int, int], int]:
    """Compute exact weight distribution {weight: count} and minimum distance d."""
    words = enumerate_packed_codewords(G, include_zero=True)
    dist: Dict[int, int] = {}
    for p in words:
        w = pack_weight(p)
        dist[w] = dist.get(w, 0) + 1
    nz_weights = [w for w in dist if w > 0]
    d = min(nz_weights) if nz_weights else 0
    return dict(sorted(dist.items())), d


def support_masks_of_weight(G: Sequence[Sequence[int]], wt: int) -> List[int]:
    """Return sorted unique support bitmasks of codewords of weight wt."""
    words = enumerate_packed_codewords(G, include_zero=False)
    masks = {p[0] | p[1] for p in words if pack_weight(p) == wt}
    return sorted(masks)


def apply_monomial(
    G: Sequence[Sequence[int]],
    perm: Sequence[int],
    diag: Optional[Sequence[int]] = None,
) -> List[List[int]]:
    """
    Apply monomial map (perm, diag) to code G:
    new_v[j] = diag[j] * old_v[perm[j]]  (pullback convention: col j comes from old col perm[j]).
    If diag is None, diag = [1, ..., 1].
    """
    n = len(G[0])
    assert len(perm) == n
    if diag is None:
        diag = [1] * n
    assert len(diag) == n and all(d in (1, 2, 3) for d in diag)
    return [
        [GF4_MUL[diag[j]][row[perm[j]]] for j in range(n)]
        for row in G
    ]


def apply_monomial_pushforward(
    G: Sequence[Sequence[int]],
    perm: Sequence[int],
    diag: Optional[Sequence[int]] = None,
) -> List[List[int]]:
    """
    Pushforward convention: old coordinate i moves to new coordinate perm[i]
    and is scaled by diag[i]: new_v[perm[i]] = diag[i] * old_v[i].
    """
    n = len(G[0])
    assert len(perm) == n
    if diag is None:
        diag = [1] * n
    assert len(diag) == n and all(d in (1, 2, 3) for d in diag)
    out = [[0] * n for _ in range(len(G))]
    for r, row in enumerate(G):
        out_r = out[r]
        for i in range(n):
            out_r[perm[i]] = GF4_MUL[diag[i]][row[i]]
    return out


def apply_frobenius(G: Sequence[Sequence[int]]) -> List[List[int]]:
    """Apply Frobenius conjugation x -> x^2 entrywise to generator matrix G."""
    return [[GF4_CONJ[x] for x in row] for row in G]


def codes_equal(G1: Sequence[Sequence[int]], G2: Sequence[Sequence[int]]) -> bool:
    return canonical_generator(G1) == canonical_generator(G2)


def is_mutually_intersecting(
    G1: Sequence[Sequence[int]], G2: Sequence[Sequence[int]]
) -> Tuple[bool, int]:
    """
    Check whether every nonzero u in C1 and v in C2 have overlapping supports.
    Returns (is_intersecting, num_disjoint_projective_pairs).
    """
    s1 = list({p[0] | p[1] for p in enumerate_packed_codewords(G1, include_zero=False)})
    s2 = list({p[0] | p[1] for p in enumerate_packed_codewords(G2, include_zero=False)})
    disjoint = 0
    for m1 in s1:
        for m2 in s2:
            if (m1 & m2) == 0:
                disjoint += 1
    return (disjoint == 0), disjoint


# ---------------------------------------------------------------------------
# 5. Exact Trilinear Schur-Product & Matrix-Invertibility Verifier
# ---------------------------------------------------------------------------


def build_multiplication_tensor(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    G3: Sequence[Sequence[int]],
) -> List[List[List[int]]]:
    """
    Construct the k x k x k multiplication tensor T over GF(4) defined by
      T[i][j][m] = sum_{r=0}^{n-1} G1[i][r] * G2[j][r] * G3[m][r],
    so that (e_i . e_j)_m = T[i][j][m] and
      mu(x, y) = sum_{r=0}^{n-1} (x G1)_r * (y G2)_r * c_r,
    where c_r is column r of G3.
    """
    k = len(G1)
    n = len(G1[0])
    assert len(G2) == k and len(G2[0]) == n
    assert len(G3) == k and len(G3[0]) == n
    T = [[[0] * k for _ in range(k)] for _ in range(k)]
    for i in range(k):
        r1 = G1[i]
        for j in range(k):
            r2 = G2[j]
            uv = [GF4_MUL[r1[r]][r2[r]] for r in range(n)]
            for m in range(k):
                r3 = G3[m]
                acc = 0
                for r in range(n):
                    acc ^= GF4_MUL[uv[r]][r3[r]]
                T[i][j][m] = acc
    return T


def verify_trilinear_triple(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    G3: Sequence[Sequence[int]],
    check_all_pairs: bool = True,
) -> Dict[str, object]:
    """
    Independently verify ALL THREE equivalent conditions for (G1, G2, G3) to define
    a k-dimensional division algebra over GF(4) of tensor rank <= n:
      (A) Schur-product condition: for ALL (4^k - 1)^2 pairs u in C1\\{0}, v in C2\\{0},
          u odot v not in C3^perp (i.e., G3 (u odot v)^T != 0).
      (B) Matrix-invertibility condition: for ALL 4^k - 1 nonzero w in C3,
          det(G1 diag(w) G2^T) != 0.
      (C) Explicit rank-n bilinear decomposition tensor T: all 4^k - 1 nonzero left
          multiplications L_x and right multiplications R_y are invertible, and
          sum_r (x G1)_r (y G2)_r c_r == T(x, y) on all k^2 basis pairs.
    """
    k = len(G1)
    n = len(G1[0])
    assert len(G2) == k and len(G2[0]) == n
    assert len(G3) == k and len(G3[0]) == n

    r1, r2, r3 = mat_rank(G1), mat_rank(G2), mat_rank(G3)
    w1, d1 = weight_distribution(G1)
    w2, d2 = weight_distribution(G2)
    w3, d3 = weight_distribution(G3)

    # Condition B: det(G1 diag(w) G2^T) != 0 for all w in C3\{0}
    c3_words = enumerate_codewords(G3, include_zero=False)
    singular_w_count = 0
    for w in c3_words:
        # Build M(w) = G1 diag(w) G2^T
        M = [[0] * k for _ in range(k)]
        for i in range(k):
            g1i = G1[i]
            scaled = [GF4_MUL[g1i[r]][w[r]] for r in range(n)]
            for j in range(k):
                M[i][j] = vec_dot(scaled, G2[j])
        if mat_det(M) == 0:
            singular_w_count += 1

    # Condition A: u odot v not in C3^perp for ALL (4^k - 1)^2 pairs
    # Uses exact bit-packed GF(4) arithmetic (cross-tested against naive arithmetic).
    c1_packed = enumerate_packed_codewords(G1, include_zero=False)
    c2_packed = enumerate_packed_codewords(G2, include_zero=False)
    g3_packed = [pack_vec(row) for row in G3]

    total_pairs_checked = 0
    schur_failures = 0
    if check_all_pairs:
        par16 = _PAR16
        use_fast = n <= 16
        for a1, b1 in c1_packed:
            for a2, b2 in c2_packed:
                total_pairs_checked += 1
                bb = b1 & b2
                sa = (a1 & a2) ^ bb
                sb = (a1 & b2) ^ (b1 & a2) ^ bb
                # Check if G3 (u odot v)^T == 0
                in_dual = True
                if use_fast:
                    for ga, gb in g3_packed:
                        gbb = sb & gb
                        if par16[(sa & ga) ^ gbb] or par16[(sa & gb) ^ (sb & ga) ^ gbb]:
                            in_dual = False
                            break
                else:
                    for ga, gb in g3_packed:
                        gbb = sb & gb
                        if parity((sa & ga) ^ gbb) or parity((sa & gb) ^ (sb & ga) ^ gbb):
                            in_dual = False
                            break
                if in_dual:
                    schur_failures += 1

    # Condition C: Explicit multiplication tensor and rank-n decomposition check
    T = build_multiplication_tensor(G1, G2, G3)
    # Check all k^2 basis products directly via sum_r a_r(e_i) b_r(e_j) c_r
    decomp_ok = True
    for i in range(k):
        for j in range(k):
            prod = [0] * k
            for r in range(n):
                coeff = GF4_MUL[G1[i][r]][G2[j][r]]
                if coeff:
                    mul_c = GF4_MUL[coeff]
                    for m in range(k):
                        prod[m] ^= mul_c[G3[m][r]]
            if prod != T[i][j]:
                decomp_ok = False
                break

    # Verify all 4^k - 1 nonzero left and right multiplication operators are invertible
    # Left mult L_x: (y L_x)_m = sum_j y_j (sum_i x_i T[i][j][m])
    # So row j, col m of L_x is sum_i x_i T[i][j][m].
    all_vecs = enumerate_codewords(mat_identity(k), include_zero=False)
    singular_L = 0
    singular_R = 0
    for x in all_vecs:
        Lx = [[0] * k for _ in range(k)]
        Rx = [[0] * k for _ in range(k)]
        for i, xi in enumerate(x):
            if xi:
                mul_xi = GF4_MUL[xi]
                for j in range(k):
                    for m in range(k):
                        Lx[j][m] ^= mul_xi[T[i][j][m]]
                        Rx[j][m] ^= mul_xi[T[j][i][m]]
        if mat_det(Lx) == 0:
            singular_L += 1
        if mat_det(Rx) == 0:
            singular_R += 1

    valid = (
        r1 == k
        and r2 == k
        and r3 == k
        and d1 >= k
        and d2 >= k
        and d3 >= k
        and singular_w_count == 0
        and (not check_all_pairs or schur_failures == 0)
        and decomp_ok
        and singular_L == 0
        and singular_R == 0
    )

    return {
        "valid": valid,
        "k": k,
        "n": n,
        "ranks": (r1, r2, r3),
        "min_distances": (d1, d2, d3),
        "weight_distributions": (w1, w2, w3),
        "c3_nonzero_checked": len(c3_words),
        "singular_Mw_count": singular_w_count,
        "pairs_checked": total_pairs_checked,
        "schur_failures": schur_failures,
        "decomp_basis_match": decomp_ok,
        "singular_L_count": singular_L,
        "singular_R_count": singular_R,
        "tensor": T,
    }


# ---------------------------------------------------------------------------
# 6. Division Algebra (Semifield) Isotopy & Structural Invariant Analyzer
# ---------------------------------------------------------------------------


def tensor_mul(
    T: Sequence[Sequence[Sequence[int]]], x: Sequence[int], y: Sequence[int]
) -> List[int]:
    """Compute x * y for row vectors x, y under multiplication tensor T."""
    k = len(T)
    out = [0] * k
    for i, xi in enumerate(x):
        if xi:
            Ti = T[i]
            for j, yj in enumerate(y):
                if yj:
                    c = GF4_MUL[xi][yj]
                    mul_c = GF4_MUL[c]
                    Tij = Ti[j]
                    for m in range(k):
                        out[m] ^= mul_c[Tij[m]]
    return out


def left_mult_matrix(
    T: Sequence[Sequence[Sequence[int]]], a: Sequence[int]
) -> List[List[int]]:
    """Matrix L_a (row-vector convention) such that y @ L_a == a * y."""
    k = len(T)
    L = [[0] * k for _ in range(k)]
    for i, ai in enumerate(a):
        if ai:
            mul_ai = GF4_MUL[ai]
            Ti = T[i]
            for j in range(k):
                Tij = Ti[j]
                Lj = L[j]
                for m in range(k):
                    Lj[m] ^= mul_ai[Tij[m]]
    return L


def right_mult_matrix(
    T: Sequence[Sequence[Sequence[int]]], b: Sequence[int]
) -> List[List[int]]:
    """Matrix R_b (row-vector convention) such that x @ R_b == x * b."""
    k = len(T)
    R = [[0] * k for _ in range(k)]
    for j, bj in enumerate(b):
        if bj:
            mul_bj = GF4_MUL[bj]
            for i in range(k):
                Tij = T[i][j]
                Ri = R[i]
                for m in range(k):
                    Ri[m] ^= mul_bj[Tij[m]]
    return R


def kaplansky_unital_isotope(
    T: Sequence[Sequence[Sequence[int]]],
    e1: Optional[Sequence[int]] = None,
    e2: Optional[Sequence[int]] = None,
    G1: Optional[Sequence[Sequence[int]]] = None,
    G2: Optional[Sequence[Sequence[int]]] = None,
    G3: Optional[Sequence[Sequence[int]]] = None,
    normalize_unit_to_e0: bool = True,
) -> Dict[str, object]:
    """
    Construct a unital isotope (D, *, 1) of presemifield (D, .) via Kaplansky's trick:
      x * y := (x @ R_{e2}^{-1}) . (y @ L_{e1}^{-1}),  with two-sided unit e = e1 . e2.
    Optionally changes basis by P (new_v = old_v @ P^{-1}, old_v = new_v @ P) so that
    the identity element becomes e_0 = (1, 0, ..., 0).
    If (G1, G2, G3) are provided, also returns the transformed rank-n decomposition
    (G1_iso, G2_iso, G3_iso) and verifies it matches T_iso on all k^2 basis pairs.
    """
    k = len(T)
    if e1 is None:
        e1 = [1] + [0] * (k - 1)
    if e2 is None:
        e2 = [1] + [0] * (k - 1)
    L_e1 = left_mult_matrix(T, e1)
    R_e2 = right_mult_matrix(T, e2)
    L_inv = mat_inv(L_e1)
    R_inv = mat_inv(R_e2)
    e = tensor_mul(T, e1, e2)
    assert any(x != 0 for x in e), "e1 . e2 must be nonzero"

    # Build raw unital tensor T_raw: x * y = (x R_inv) . (y L_inv)
    T_raw = [[[0] * k for _ in range(k)] for _ in range(k)]
    for i in range(k):
        u = R_inv[i]  # e_i @ R_inv
        for j in range(k):
            v = L_inv[j]  # e_j @ L_inv
            T_raw[i][j] = tensor_mul(T, u, v)

    # Basis change P so that row 0 of P is e (thus e_0 @ P == e)
    if normalize_unit_to_e0:
        piv = next(idx for idx, val in enumerate(e) if val != 0)
        P = [list(e)]
        for idx in range(k):
            if idx != piv:
                row = [0] * k
                row[idx] = 1
                P.append(row)
        P_inv = mat_inv(P)
        # In new basis: x_new *' y_new = ((x_new @ P) *_raw (y_new @ P)) @ P_inv
        T_iso = [[[0] * k for _ in range(k)] for _ in range(k)]
        for i in range(k):
            for j in range(k):
                prod_old = tensor_mul(T_raw, P[i], P[j])
                T_iso[i][j] = vec_mat_mul(prod_old, P_inv)
        unit = [1] + [0] * (k - 1)
    else:
        P = mat_identity(k)
        P_inv = mat_identity(k)
        T_iso = T_raw
        unit = list(e)

    # Verify two-sided identity on all basis vectors
    I_k = mat_identity(k)
    for i in range(k):
        assert tensor_mul(T_iso, unit, I_k[i]) == I_k[i], "Left identity failed"
        assert tensor_mul(T_iso, I_k[i], unit) == I_k[i], "Right identity failed"

    result: Dict[str, object] = {
        "tensor": T_iso,
        "unit": unit,
        "P": P,
        "P_inv": P_inv,
        "R_e2_inv": R_inv,
        "L_e1_inv": L_inv,
    }

    if G1 is not None and G2 is not None and G3 is not None:
        # Original: (x . y)_m = sum_r (x G1)_r (y G2)_r (G3)_{m,r}
        # New: (x_new *' y_new) = (((x_new P R_inv) . (y_new P L_inv)) P_inv)
        # Note (v @ P_inv)_m = sum_t v_t (P_inv)_{t,m} = sum_t (P_inv^T)_{m,t} v_t
        # So G1_iso = P @ R_inv @ G1, G2_iso = P @ L_inv @ G2, G3_iso = P_inv^T @ G3
        G1_iso = mat_mul(mat_mul(P, R_inv), G1)
        G2_iso = mat_mul(mat_mul(P, L_inv), G2)
        G3_iso = mat_mul(mat_transpose(P_inv), G3)
        T_check = build_multiplication_tensor(G1_iso, G2_iso, G3_iso)
        assert T_check == T_iso, "Transformed rank-n decomposition mismatch."
        result["G1_iso"] = G1_iso
        result["G2_iso"] = G2_iso
        result["G3_iso"] = G3_iso

    return result


def _f4_vec_to_f2(v: Sequence[int]) -> List[int]:
    """Expand a GF(4)^k vector into F_2^{2k} using basis (1, omega) per coordinate."""
    out: List[int] = []
    for x in v:
        out.append(x & 1)
        out.append((x >> 1) & 1)
    return out


def _build_f2_tensor(T: Sequence[Sequence[Sequence[int]]]) -> List[List[List[int]]]:
    """
    Convert a k x k x k GF(4)-bilinear tensor T into its exact (2k) x (2k) x (2k)
    F_2-bilinear tensor T2 on basis {e_0, w*e_0, e_1, w*e_1, ..., e_{k-1}, w*e_{k-1}}.
    """
    k = len(T)
    n2 = 2 * k
    basis_f4: List[List[int]] = []
    for i in range(k):
        v1 = [0] * k
        v1[i] = 1
        v2 = [0] * k
        v2[i] = 2
        basis_f4.append(v1)
        basis_f4.append(v2)
    T2 = [[[0] * n2 for _ in range(n2)] for _ in range(n2)]
    for a in range(n2):
        for b in range(n2):
            prod = tensor_mul(T, basis_f4[a], basis_f4[b])
            T2[a][b] = _f4_vec_to_f2(prod)
    return T2


def _solve_nuclei_f2(T2: Sequence[Sequence[Sequence[int]]]) -> Dict[str, List[List[int]]]:
    """
    Compute exact left, middle, right nuclei, full nucleus, center, and centroid
    over the PRIME field F_2 directly from the F_2 multiplication tensor T2.
    """
    d = len(T2)

    def mul2(x: Sequence[int], y: Sequence[int]) -> List[int]:
        out = [0] * d
        for i, xi in enumerate(x):
            if xi:
                Ti = T2[i]
                for j, yj in enumerate(y):
                    if yj:
                        Tij = Ti[j]
                        for m in range(d):
                            out[m] ^= Tij[m]
        return out

    I_d = [[1 if i == j else 0 for j in range(d)] for i in range(d)]

    # Left nucleus: a in F_2^d s.t. (a * e_i) * e_j == a * (e_i * e_j) for all i, j
    eq_l: List[List[int]] = []
    eq_m: List[List[int]] = []
    eq_r: List[List[int]] = []
    eq_comm: List[List[int]] = []

    for i in range(d):
        ei = I_d[i]
        # Commutativity equations: a * e_i + e_i * a == 0
        cols_comm = [
            [x ^ y for x, y in zip(mul2(I_d[a], ei), mul2(ei, I_d[a]))]
            for a in range(d)
        ]
        for m in range(d):
            row = [cols_comm[a][m] for a in range(d)]
            if any(row):
                eq_comm.append(row)

        for j in range(d):
            ej = I_d[j]
            eij = T2[i][j]
            # Left: (e_a * e_i) * e_j + e_a * (e_i * e_j) == 0
            cols_l = [
                [x ^ y for x, y in zip(mul2(T2[a][i], ej), mul2(I_d[a], eij))]
                for a in range(d)
            ]
            # Middle: (e_i * e_a) * e_j + e_i * (e_a * e_j) == 0
            cols_m = [
                [x ^ y for x, y in zip(mul2(T2[i][a], ej), mul2(ei, T2[a][j]))]
                for a in range(d)
            ]
            # Right: (e_i * e_j) * e_a + e_i * (e_j * e_a) == 0
            cols_r = [
                [x ^ y for x, y in zip(mul2(eij, I_d[a]), mul2(ei, T2[j][a]))]
                for a in range(d)
            ]
            for m in range(d):
                rl = [cols_l[a][m] for a in range(d)]
                if any(rl):
                    eq_l.append(rl)
                rm = [cols_m[a][m] for a in range(d)]
                if any(rm):
                    eq_m.append(rm)
                rr = [cols_r[a][m] for a in range(d)]
                if any(rr):
                    eq_r.append(rr)

    nl = nullspace_f2(eq_l) if eq_l else I_d
    nm = nullspace_f2(eq_m) if eq_m else I_d
    nr = nullspace_f2(eq_r) if eq_r else I_d
    nuc_eq = eq_l + eq_m + eq_r
    nuc = nullspace_f2(nuc_eq) if nuc_eq else I_d
    cen_eq = nuc_eq + eq_comm
    center = nullspace_f2(cen_eq) if cen_eq else I_d

    # Exact centroid over F_2: linear maps M in F_2^{d x d} (row vector convention:
    # M(x) = x @ M) satisfying (e_i * e_j) @ M == (e_i @ M) * e_j == e_i * (e_j @ M)
    # Variables: M[r][c] indexed by r*d + c (d^2 variables).
    nvars = d * d
    eq_cent: List[List[int]] = []
    for i in range(d):
        for j in range(d):
            eij = T2[i][j]
            for m in range(d):
                # Equation 1: ((e_i * e_j) @ M)_m + ((e_i @ M) * e_j)_m == 0
                # ((e_i * e_j) @ M)_m = sum_r eij[r] * M[r][m]
                # ((e_i @ M) * e_j)_m = sum_c M[i][c] * T2[c][j][m]
                row1 = [0] * nvars
                for r in range(d):
                    if eij[r]:
                        row1[r * d + m] ^= 1
                for c in range(d):
                    if T2[c][j][m]:
                        row1[i * d + c] ^= 1
                if any(row1):
                    eq_cent.append(row1)

                # Equation 2: ((e_i * e_j) @ M)_m + (e_i * (e_j @ M))_m == 0
                # (e_i * (e_j @ M))_m = sum_c M[j][c] * T2[i][c][m]
                row2 = [0] * nvars
                for r in range(d):
                    if eij[r]:
                        row2[r * d + m] ^= 1
                for c in range(d):
                    if T2[i][c][m]:
                        row2[j * d + c] ^= 1
                if any(row2):
                    eq_cent.append(row2)
    centroid = nullspace_f2(eq_cent) if eq_cent else []

    return {
        "N_l_f2": nl,
        "N_m_f2": nm,
        "N_r_f2": nr,
        "N_f2": nuc,
        "Z_f2": center,
        "centroid_f2": centroid,
    }


def analyze_division_algebra(
    T: Sequence[Sequence[Sequence[int]]],
    unit: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """
    Analyze a k-dimensional unital division algebra (semifield) over GF(4):
    - Checks unit, division property, commutativity, associativity.
    - Computes exact GF(4)-dimensions and F_2-dimensions (and orders) of
      left/middle/right nuclei, nucleus, center, and centroid.
    - If associative, verifies finite field isomorphism F_{4^k} by finding an
      explicit primitive element of order 4^k - 1 and its minimal polynomial over GF(4).
    """
    k = len(T)
    if unit is None:
        unit = [1] + [0] * (k - 1)
    I_k = mat_identity(k)

    # 1. Verify unit
    is_unital = all(
        tensor_mul(T, unit, I_k[i]) == I_k[i] and tensor_mul(T, I_k[i], unit) == I_k[i]
        for i in range(k)
    )

    # 2. Verify division algebra property
    all_nz = enumerate_codewords(I_k, include_zero=False)
    is_division = all(mat_det(left_mult_matrix(T, x)) != 0 for x in all_nz)

    # 3. Commutativity & Associativity
    is_commutative = all(T[i][j] == T[j][i] for i in range(k) for j in range(i + 1, k))
    is_associative = True
    assoc_witness = None
    for i in range(k):
        for j in range(k):
            ij = T[i][j]
            for l in range(k):
                lhs = tensor_mul(T, ij, I_k[l])
                rhs = tensor_mul(T, I_k[i], T[j][l])
                if lhs != rhs:
                    is_associative = False
                    assoc_witness = (i, j, l, lhs, rhs)
                    break
            if not is_associative:
                break
        if not is_associative:
            break

    # 4. GF(4) Nuclei & Center (exact linear systems over GF(4))
    eq_l: List[List[int]] = []
    eq_m: List[List[int]] = []
    eq_r: List[List[int]] = []
    eq_comm: List[List[int]] = []
    for i in range(k):
        ei = I_k[i]
        cols_c = [
            vec_add(tensor_mul(T, I_k[a], ei), tensor_mul(T, ei, I_k[a]))
            for a in range(k)
        ]
        for m in range(k):
            row = [cols_c[a][m] for a in range(k)]
            if any(row):
                eq_comm.append(row)
        for j in range(k):
            ej = I_k[j]
            eij = T[i][j]
            cols_l = [
                vec_add(tensor_mul(T, T[a][i], ej), tensor_mul(T, I_k[a], eij))
                for a in range(k)
            ]
            cols_m = [
                vec_add(tensor_mul(T, T[i][a], ej), tensor_mul(T, ei, T[a][j]))
                for a in range(k)
            ]
            cols_r = [
                vec_add(tensor_mul(T, eij, I_k[a]), tensor_mul(T, ei, T[j][a]))
                for a in range(k)
            ]
            for m in range(k):
                rl = [cols_l[a][m] for a in range(k)]
                if any(rl):
                    eq_l.append(rl)
                rm = [cols_m[a][m] for a in range(k)]
                if any(rm):
                    eq_m.append(rm)
                rr = [cols_r[a][m] for a in range(k)]
                if any(rr):
                    eq_r.append(rr)

    nl_f4 = nullspace(eq_l) if eq_l else I_k
    nm_f4 = nullspace(eq_m) if eq_m else I_k
    nr_f4 = nullspace(eq_r) if eq_r else I_k
    nuc_f4 = nullspace(eq_l + eq_m + eq_r) if (eq_l + eq_m + eq_r) else I_k
    cen_f4 = nullspace(eq_l + eq_m + eq_r + eq_comm) if (eq_l + eq_m + eq_r + eq_comm) else I_k

    # 5. Exact F_2 Nuclei, Center, and Centroid
    T2 = _build_f2_tensor(T)
    f2_inv = _solve_nuclei_f2(T2)

    # Cross-check: for any GF(4)-bilinear unital algebra, F_2-dims of nuclei/center
    # MUST be >= 2 * GF(4)-dims (in fact equal since they are GF(4)-subspaces.)
    assert len(f2_inv["N_l_f2"]) == 2 * len(nl_f4)
    assert len(f2_inv["N_m_f2"]) == 2 * len(nm_f4)
    assert len(f2_inv["N_r_f2"]) == 2 * len(nr_f4)
    assert len(f2_inv["N_f2"]) == 2 * len(nuc_f4)
    assert len(f2_inv["Z_f2"]) == 2 * len(cen_f4)
    if is_unital:
        # For a unital algebra, centroid is isomorphic to center.
        assert len(f2_inv["centroid_f2"]) == len(f2_inv["Z_f2"])

    # 6. If associative & division, verify explicitly it is the finite field F_{4^k}
    primitive_elem = None
    min_poly = None
    if is_unital and is_division and is_associative:
        assert is_commutative, "Wedderburn's Little Theorem violation."
        order = (4**k) - 1
        # Proper prime divisors of order
        tmp = order
        primes: List[int] = []
        p = 2
        while p * p <= tmp:
            if tmp % p == 0:
                primes.append(p)
                while tmp % p == 0:
                    tmp //= p
            p += 1
        if tmp > 1:
            primes.append(tmp)

        def pow_alg(base: Sequence[int], exp: int) -> List[int]:
            res = list(unit)
            cur = list(base)
            e = exp
            while e > 0:
                if e & 1:
                    res = tensor_mul(T, res, cur)
                cur = tensor_mul(T, cur, cur)
                e >>= 1
            return res

        for x in all_nz:
            if pow_alg(x, order) != list(unit):
                continue
            if all(pow_alg(x, order // pr) != list(unit) for pr in primes):
                primitive_elem = list(x)
                # Compute minimal polynomial of x over GF(4):
                # Find linear relation among 1, x, x^2, ..., x^k
                powers = [list(unit)]
                cur = list(unit)
                for _ in range(k):
                    cur = tensor_mul(T, cur, x)
                    powers.append(cur)
                # Solve sum_{d=0}^k c_d * powers[d] == 0 with c_k = 1
                M_poly = mat_transpose(powers)  # k x (k+1)
                ns = nullspace(M_poly)
                assert len(ns) == 1
                coeffs = ns[0]
                assert coeffs[k] != 0
                inv_lead = GF4_INV[coeffs[k]]
                min_poly = vec_scale(inv_lead, coeffs)  # monic, degree k
                break
        assert primitive_elem is not None, "Failed to find primitive element in field."

    return {
        "k": k,
        "order": 4**k,
        "is_unital": is_unital,
        "is_division": is_division,
        "is_commutative": is_commutative,
        "is_associative": is_associative,
        "assoc_witness": assoc_witness,
        "is_finite_field": is_unital and is_division and is_associative,
        "dim_f4_Nl": len(nl_f4),
        "dim_f4_Nm": len(nm_f4),
        "dim_f4_Nr": len(nr_f4),
        "dim_f4_N": len(nuc_f4),
        "dim_f4_Z": len(cen_f4),
        "order_Nl": 2 ** len(f2_inv["N_l_f2"]),
        "order_Nm": 2 ** len(f2_inv["N_m_f2"]),
        "order_Nr": 2 ** len(f2_inv["N_r_f2"]),
        "order_N": 2 ** len(f2_inv["N_f2"]),
        "order_Z": 2 ** len(f2_inv["Z_f2"]),
        "order_centroid": 2 ** len(f2_inv["centroid_f2"]),
        "primitive_element": primitive_elem,
        "min_poly_over_f4": min_poly,
    }


# ---------------------------------------------------------------------------
# 7. Exact Integer Coding-Theory Bounds (Griesmer, Singleton, NMDS)
# ---------------------------------------------------------------------------


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling division for a >= 0, b > 0 (no floating point)."""
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def griesmer_bound(q: int, k: int, d: int) -> int:
    """Exact integer Griesmer lower bound g_q(k, d) = sum_{i=0}^{k-1} ceil(d / q^i)."""
    total = 0
    q_pow = 1
    for _ in range(k):
        total += ceil_div(d, q_pow)
        q_pow *= q
    return total


def verify_nmds_via_griesmer(q: int, n: int, k: int, d_min: int) -> Dict[str, object]:
    """
    Symbolically check with exact integer arithmetic whether every [n, k, >= d_min]_q
    code is forced to have d = d_min and d^perp = n - k (NMDS when d_min = n - k).
    """
    g_next = griesmer_bound(q, k, d_min + 1)
    d_forced_exact = g_next > n

    dual_exclusions = []
    all_dual_lt_excluded = True
    target_d_dual = n - k  # for NMDS: d(C) + d(C^perp) = n + 2 - 2 = n (actually NMDS is d=n-k, d^perp=k)
    # Wait: for [n, k, d] NMDS, Singleton defect is s(C) = n - k + 1 - d = 1 => d = n - k,
    # and s(C^perp) = k + 1 - d^perp = 1 => d^perp = k.
    # Check shortening on any dual codeword of weight w in 1 .. k - 1:
    # A dual codeword of weight w supported on T means the restriction C -> F_q^T has
    # image dimension <= w - 1, so shortening C on T gives a [n - w, >= k - w + 1, >= d_min]_q code.
    for w in range(1, k):
        short_n = n - w
        short_k = k - w + 1
        g_short = griesmer_bound(q, short_k, d_min)
        excluded = g_short > short_n
        if not excluded:
            all_dual_lt_excluded = False
        dual_exclusions.append(
            {
                "w": w,
                "short_n": short_n,
                "short_k": short_k,
                "griesmer": g_short,
                "excluded": excluded,
            }
        )

    return {
        "q": q,
        "n": n,
        "k": k,
        "d_min": d_min,
        "griesmer_d_plus_1": g_next,
        "d_forced_exact": d_forced_exact,
        "dual_exclusions_1_to_k_minus_1": dual_exclusions,
        "d_dual_ge_k_forced": all_dual_lt_excluded,
        "is_forced_nmds": (
            d_forced_exact
            and all_dual_lt_excluded
            and d_min == n - k
            and griesmer_bound(q, n - k, k + 1) > n
        ),
    }


# ---------------------------------------------------------------------------
# 8. Self-tests
# ---------------------------------------------------------------------------


def _self_test() -> None:
    verify_gf4_axioms()

    # Cross-check mat_det against exact Leibniz formula for 3x3 and 4x4 matrices
    from itertools import permutations

    def det_leibniz(M: List[List[int]]) -> int:
        n = len(M)
        acc = 0
        for p in permutations(range(n)):
            term = 1
            for i in range(n):
                term = GF4_MUL[term][M[i][p[i]]]
            acc ^= term
        return acc

    test_mats = [
        [[1, 2, 3], [2, 1, 1], [3, 0, 2]],
        [[0, 2, 1], [3, 1, 0], [1, 3, 2]],
        [[1, 2, 3, 1], [2, 3, 1, 0], [3, 0, 2, 1], [1, 1, 0, 2]],
        [[1, 2, 3, 1], [2, 3, 1, 0], [3, 1, 2, 1], [0, 0, 0, 0]],
    ]
    for M in test_mats:
        d_gauss = mat_det(M)
        d_leib = det_leibniz(M)
        assert d_gauss == d_leib, f"det mismatch: {d_gauss} vs {d_leib}"
        if d_gauss != 0:
            invM = mat_inv(M)
            assert mat_mul(M, invM) == mat_identity(len(M))
            assert mat_mul(invM, M) == mat_identity(len(M))

    # Cross-check packed Schur & dot product against naive implementation
    test_vecs = [
        [0, 1, 2, 3, 1, 2, 3, 0, 2, 1],
        [3, 2, 1, 0, 3, 3, 2, 1, 1, 2],
        [1, 1, 1, 1, 2, 2, 2, 3, 3, 3],
        [2, 0, 3, 1, 0, 2, 1, 3, 0, 2],
    ]
    for u in test_vecs:
        pu = pack_vec(u)
        assert unpack_vec(pu, len(u)) == u
        assert pack_weight(pu) == vec_weight(u)
        for v in test_vecs:
            pv = pack_vec(v)
            assert unpack_vec(pack_schur(pu, pv), len(u)) == vec_schur(u, v)
            assert pack_dot(pu, pv) == vec_dot(u, v)
            assert pack_dot_is_zero(pu, pv) == (vec_dot(u, v) == 0)

    # Check [6, 3, 4]_4 hexacode weight distribution: 1 + 45 y^4 + 18 y^6
    hexacode = [
        [1, 0, 0, 1, 2, 3],
        [0, 1, 0, 1, 3, 2],
        [0, 0, 1, 1, 1, 1],
    ]
    wd, d = weight_distribution(hexacode)
    assert d == 4 and wd == {0: 1, 4: 45, 6: 18}, f"Bad hexacode wd: {wd}"
    H_hex = dual_code(hexacode)
    wd_dual, d_dual = weight_distribution(H_hex)
    assert d_dual == 4 and wd_dual == {0: 1, 4: 45, 6: 18}
    proj = enumerate_projective_codewords(hexacode)
    assert len(proj) == (4**3 - 1) // 3 == 21
    assert len({tuple(v) for v in proj}) == 21

    print("gf4_lib.py self-test PASSED (exact GF(4) axioms, det/inv, packed ops, hexacode).")


if __name__ == "__main__":
    _self_test()
