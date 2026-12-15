"""Clean-room exact verifier for {0,1} matrices, real rank, binary/Boolean rank,
isolation sets, basicness, 2-sum property, and matrix equivalence.

ZERO floating-point arithmetic anywhere: strictly Python int and fractions.Fraction.
Every PASS comes from an explicit assertion that can fail.
"""

from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple


class VerificationError(AssertionError):
    """Raised whenever an exact verification check fails."""


def validate_binary_matrix(M: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    """Validate that M is a non-empty rectangular matrix with strict integer entries in {0, 1}.

    Rejects floats, booleans (True/False), strings, ragged rows, empty matrices, and values outside {0, 1}.
    """
    if not isinstance(M, (list, tuple)) or len(M) == 0:
        raise VerificationError("Matrix must be a non-empty list or tuple of rows.")
    n = len(M)
    first_row = M[0]
    if not isinstance(first_row, (list, tuple)) or len(first_row) == 0:
        raise VerificationError("Matrix rows must be non-empty lists or tuples.")
    m = len(first_row)
    rows: List[Tuple[int, ...]] = []
    for i, row in enumerate(M):
        if not isinstance(row, (list, tuple)):
            raise VerificationError(f"Row {i} is not a list or tuple.")
        if len(row) != m:
            raise VerificationError(f"Ragged matrix: row 0 has len {m}, row {i} has len {len(row)}.")
        clean_row: List[int] = []
        for j, val in enumerate(row):
            if type(val) is not int or val not in (0, 1):
                raise VerificationError(
                    f"Entry ({i}, {j}) = {val!r} (type {type(val).__name__}) is not strict int in {{0, 1}}."
                )
            clean_row.append(val)
        rows.append(tuple(clean_row))
    return tuple(rows)


def transpose(M: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    M_t = validate_binary_matrix(M)
    n, m = len(M_t), len(M_t[0])
    return tuple(tuple(M_t[i][j] for i in range(n)) for j in range(m))


def basicness_report(M: Sequence[Sequence[int]]) -> Dict[str, object]:
    """Check whether M is basic (no all-zero rows/cols, no duplicate rows/cols)."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    zero_rows = [i for i in range(n) if all(v == 0 for v in mat[i])]
    cols = [tuple(mat[i][j] for i in range(n)) for j in range(m)]
    zero_cols = [j for j in range(m) if all(v == 0 for v in cols[j])]

    seen_rows: Dict[Tuple[int, ...], int] = {}
    dup_rows: List[Tuple[int, int]] = []
    for i, r in enumerate(mat):
        if r in seen_rows:
            dup_rows.append((seen_rows[r], i))
        else:
            seen_rows[r] = i

    seen_cols: Dict[Tuple[int, ...], int] = {}
    dup_cols: List[Tuple[int, int]] = []
    for j, c in enumerate(cols):
        if c in seen_cols:
            dup_cols.append((seen_cols[c], j))
        else:
            seen_cols[c] = j

    basic = (len(zero_rows) == 0 and len(zero_cols) == 0 and len(dup_rows) == 0 and len(dup_cols) == 0)
    return {
        "is_basic": basic,
        "shape": (n, m),
        "zero_rows": zero_rows,
        "zero_cols": zero_cols,
        "dup_rows": dup_rows,
        "dup_cols": dup_cols,
    }


def is_basic(M: Sequence[Sequence[int]]) -> bool:
    return bool(basicness_report(M)["is_basic"])


def assert_basic(M: Sequence[Sequence[int]]) -> None:
    rep = basicness_report(M)
    if not rep["is_basic"]:
        raise VerificationError(f"Matrix is NOT basic: {rep}")


def kernel(M: Sequence[Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
    """Return the kernel of M: delete all-zero rows/cols and duplicate rows/cols."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    kept_rows: List[int] = []
    seen_r = set()
    for i in range(n):
        r = mat[i]
        if any(v != 0 for v in r) and r not in seen_r:
            seen_r.add(r)
            kept_rows.append(i)
    kept_cols: List[int] = []
    seen_c = set()
    for j in range(m):
        c = tuple(mat[i][j] for i in kept_rows)
        if any(v != 0 for v in c) and c not in seen_c:
            seen_c.add(c)
            kept_cols.append(j)
    if not kept_rows or not kept_cols:
        return ()
    res = tuple(tuple(mat[i][j] for j in kept_cols) for i in kept_rows)
    assert_basic(res)
    return res


def find_2sum_witness(M: Sequence[Sequence[int]]) -> Optional[Tuple[str, Tuple[int, int, int]]]:
    """Return ('row', (i, j, k)) if row_i + row_j == row_k (over Z) for distinct i,j,k,
    or ('col', (i, j, k)) for columns, else None.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])

    # Check rows: exact integer vector sum
    row_to_indices: Dict[Tuple[int, ...], List[int]] = {}
    for idx, r in enumerate(mat):
        row_to_indices.setdefault(r, []).append(idx)
    for i in range(n):
        ri = mat[i]
        for j in range(i + 1, n):
            rj = mat[j]
            s = tuple(ri[c] + rj[c] for c in range(m))
            if s in row_to_indices:
                for k in row_to_indices[s]:
                    if k != i and k != j:
                        # Double check exact sum
                        for c in range(m):
                            assert mat[i][c] + mat[j][c] == mat[k][c]
                        return ("row", (i, j, k))

    # Check columns: exact integer vector sum
    cols = [tuple(mat[r][c] for r in range(n)) for c in range(m)]
    col_to_indices: Dict[Tuple[int, ...], List[int]] = {}
    for idx, c in enumerate(cols):
        col_to_indices.setdefault(c, []).append(idx)
    for i in range(m):
        ci = cols[i]
        for j in range(i + 1, m):
            cj = cols[j]
            s = tuple(ci[r] + cj[r] for r in range(n))
            if s in col_to_indices:
                for k in col_to_indices[s]:
                    if k != i and k != j:
                        for r in range(n):
                            assert mat[r][i] + mat[r][j] == mat[r][k]
                        return ("col", (i, j, k))
    return None


def has_2sum(M: Sequence[Sequence[int]]) -> bool:
    return find_2sum_witness(M) is not None


def exact_det_bareiss(A: Sequence[Sequence[int]]) -> int:
    """Exact determinant of an n x n integer matrix using fraction-free Bareiss algorithm."""
    n = len(A)
    if n == 0:
        raise VerificationError("Empty matrix passed to exact_det_bareiss.")
    B = [[int(A[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        if len(A[i]) != n:
            raise VerificationError("Non-square matrix passed to exact_det_bareiss.")
        for j in range(n):
            if type(A[i][j]) is not int:
                raise VerificationError(f"Non-int entry ({i},{j}) in exact_det_bareiss.")

    sign = 1
    prev_pivot = 1
    for k in range(n):
        pivot_row = -1
        for p in range(k, n):
            if B[p][k] != 0:
                pivot_row = p
                break
        if pivot_row == -1:
            return 0
        if pivot_row != k:
            B[k], B[pivot_row] = B[pivot_row], B[k]
            sign = -sign
        piv = B[k][k]
        for i in range(k + 1, n):
            bik = B[i][k]
            for j in range(k + 1, n):
                num = B[i][j] * piv - bik * B[k][j]
                if num % prev_pivot != 0:
                    raise VerificationError("Bareiss exact divisibility invariant violated!")
                B[i][j] = num // prev_pivot
            B[i][k] = 0
        prev_pivot = piv
    return sign * B[n - 1][n - 1]


def exact_inverse_fraction(B_int: Sequence[Sequence[int]]) -> List[List[Fraction]]:
    """Exact inverse of a nonsingular d x d integer matrix over Q via Gauss-Jordan over Fraction."""
    d = len(B_int)
    aug = [
        [Fraction(B_int[i][j]) for j in range(d)] + [Fraction(1 if i == j else 0) for j in range(d)]
        for i in range(d)
    ]
    for col in range(d):
        piv = -1
        for r in range(col, d):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            raise VerificationError("Matrix is singular in exact_inverse_fraction.")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p_val = aug[col][col]
        aug[col] = [x / p_val for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * d)]
    inv = [row[d:] for row in aug]
    # Verify exact B * inv == I
    for i in range(d):
        for j in range(d):
            s = sum(Fraction(B_int[i][k]) * inv[k][j] for k in range(d))
            expected = Fraction(1 if i == j else 0)
            if s != expected:
                raise VerificationError(f"Inverse verification failed at ({i}, {j}): {s} != {expected}")
    return inv


def exact_rank_fraction_rref(M: Sequence[Sequence[int]]) -> Tuple[int, List[int], List[int]]:
    """Compute exact real rank over Q via Fraction Gaussian elimination,
    returning (rank, pivot_rows, pivot_cols).
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    # Work on a copy with row tracking so pivot_rows are exact original row indices
    A = [[Fraction(mat[i][j]) for j in range(m)] for i in range(n)]
    row_order = list(range(n))
    pivot_cols: List[int] = []
    r = 0
    for c in range(m):
        if r == n:
            break
        piv = -1
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
            row_order[r], row_order[piv] = row_order[piv], row_order[r]
        p_val = A[r][c]
        A[r] = [x / p_val for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(m)]
        pivot_cols.append(c)
        r += 1
    pivot_rows = row_order[:r]
    return r, pivot_rows, pivot_cols


def exact_rank_bareiss(M: Sequence[Sequence[int]]) -> int:
    """Compute exact real rank over Q via fraction-free integer Bareiss with complete pivoting."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    A = [[mat[i][j] for j in range(m)] for i in range(n)]
    prev_pivot = 1
    rank = 0
    for k in range(min(n, m)):
        pr, pc = -1, -1
        for i in range(k, n):
            for j in range(k, m):
                if A[i][j] != 0:
                    pr, pc = i, j
                    break
            if pr != -1:
                break
        if pr == -1:
            break
        if pr != k:
            A[k], A[pr] = A[pr], A[k]
        if pc != k:
            for i in range(n):
                A[i][k], A[i][pc] = A[i][pc], A[i][k]
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, m):
                num = A[i][j] * piv - aik * A[k][j]
                if num % prev_pivot != 0:
                    raise VerificationError("Rectangular Bareiss divisibility invariant failed!")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = piv
        rank += 1
    return rank


def exact_real_rank(M: Sequence[Sequence[int]], certify: bool = True) -> int:
    """Compute and dual-certify exact real rank over Q (zero floats).

    Cross-checks Fraction RREF against fraction-free integer Bareiss,
    verifies nonzero minor det(M[pivot_rows, pivot_cols]) != 0 (lower bound >= r),
    and verifies exact rational factorization M == L @ U (upper bound <= r).
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    r_frac, piv_rows, piv_cols = exact_rank_fraction_rref(mat)
    r_bar = exact_rank_bareiss(mat)
    if r_frac != r_bar:
        raise VerificationError(f"Internal rank mismatch: Fraction RREF={r_frac} vs Bareiss={r_bar}")
    if certify and r_frac > 0:
        B = [[mat[i][j] for j in piv_cols] for i in piv_rows]
        det_B = exact_det_bareiss(B)
        if det_B == 0:
            raise VerificationError("Basis minor has determinant 0!")
        B_inv = exact_inverse_fraction(B)
        # L = M[:, piv_cols] * B^{-1}  (n x r)
        # U = M[piv_rows, :]            (r x m)
        L = [
            [sum(Fraction(mat[i][piv_cols[k]]) * B_inv[k][t] for k in range(r_frac)) for t in range(r_frac)]
            for i in range(n)
        ]
        U = [[Fraction(mat[piv_rows[t]][j]) for j in range(m)] for t in range(r_frac)]
        for i in range(n):
            for j in range(m):
                val = sum(L[i][t] * U[t][j] for t in range(r_frac))
                if val != Fraction(mat[i][j]):
                    raise VerificationError(
                        f"Exact rank factorization L*U != M at ({i},{j}): {val} != {mat[i][j]}"
                    )
    elif certify and r_frac == 0:
        for i in range(n):
            for j in range(m):
                if mat[i][j] != 0:
                    raise VerificationError(f"Rank 0 claimed but M[{i}][{j}] = {mat[i][j]}")
    return r_frac


def verify_binary_decomposition(
    M: Sequence[Sequence[int]],
    U: Sequence[Sequence[int]],
    V: Sequence[Sequence[int]],
) -> int:
    """Verify exact binary-rank decomposition M == U @ V over Z with strict {0,1} entries.

    Returns r (number of rank-1 binary factors) if valid; raises VerificationError otherwise.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if len(U) == 0 or len(V) == 0:
        raise VerificationError("Empty factor matrix U or V.")
    U_clean = validate_binary_matrix(U)
    V_clean = validate_binary_matrix(V)
    if len(U_clean) != n:
        raise VerificationError(f"U has {len(U_clean)} rows, expected {n}.")
    r = len(U_clean[0])
    if len(V_clean) != r:
        raise VerificationError(f"V has {len(V_clean)} rows, expected {r} (matching cols of U).")
    if len(V_clean[0]) != m:
        raise VerificationError(f"V has {len(V_clean[0])} cols, expected {m}.")
    for i in range(n):
        for j in range(m):
            s = 0
            for k in range(r):
                s += U_clean[i][k] * V_clean[k][j]
            if s != mat[i][j]:
                raise VerificationError(
                    f"Binary decomposition mismatch at ({i}, {j}): sum={s}, M[{i}][{j}]={mat[i][j]}."
                )
    return r


def rectangles_to_UV(
    n: int,
    m: int,
    rects: Sequence[Tuple[Sequence[int], Sequence[int]]],
) -> Tuple[List[List[int]], List[List[int]]]:
    """Convert list of (row_indices, col_indices) rectangles to strict {0,1} U (n x r), V (r x m)."""
    if not isinstance(rects, (list, tuple)) or len(rects) == 0:
        raise VerificationError("Rectangle list must be non-empty.")
    r = len(rects)
    U = [[0] * r for _ in range(n)]
    V = [[0] * m for _ in range(r)]
    for k, rect in enumerate(rects):
        if not isinstance(rect, (list, tuple)) or len(rect) != 2:
            raise VerificationError(f"Rectangle {k} must be a (rows, cols) pair.")
        rows_k, cols_k = rect
        if len(rows_k) == 0 or len(cols_k) == 0:
            raise VerificationError(f"Rectangle {k} has empty row or col set.")
        seen_r = set()
        for i in rows_k:
            if type(i) is not int or not (0 <= i < n):
                raise VerificationError(f"Rectangle {k} invalid row index {i!r}.")
            if i in seen_r:
                raise VerificationError(f"Rectangle {k} duplicate row index {i}.")
            seen_r.add(i)
            U[i][k] = 1
        seen_c = set()
        for j in cols_k:
            if type(j) is not int or not (0 <= j < m):
                raise VerificationError(f"Rectangle {k} invalid col index {j!r}.")
            if j in seen_c:
                raise VerificationError(f"Rectangle {k} duplicate col index {j}.")
            seen_c.add(j)
            V[k][j] = 1
    return U, V


def verify_binary_rectangles(
    M: Sequence[Sequence[int]],
    rects: Sequence[Tuple[Sequence[int], Sequence[int]]],
) -> int:
    mat = validate_binary_matrix(M)
    U, V = rectangles_to_UV(len(mat), len(mat[0]), rects)
    return verify_binary_decomposition(mat, U, V)


def verify_boolean_decomposition(
    M: Sequence[Sequence[int]],
    U: Sequence[Sequence[int]],
    V: Sequence[Sequence[int]],
) -> int:
    """Verify exact Boolean-rank decomposition M == OR_k (u_k v_k^T) with strict {0,1} entries.

    Returns r if valid; raises VerificationError otherwise.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if len(U) == 0 or len(V) == 0:
        raise VerificationError("Empty factor matrix U or V.")
    U_clean = validate_binary_matrix(U)
    V_clean = validate_binary_matrix(V)
    if len(U_clean) != n:
        raise VerificationError(f"U has {len(U_clean)} rows, expected {n}.")
    r = len(U_clean[0])
    if len(V_clean) != r:
        raise VerificationError(f"V has {len(V_clean)} rows, expected {r}.")
    if len(V_clean[0]) != m:
        raise VerificationError(f"V has {len(V_clean[0])} cols, expected {m}.")
    for i in range(n):
        for j in range(m):
            covered = 0
            for k in range(r):
                if U_clean[i][k] == 1 and V_clean[k][j] == 1:
                    covered = 1
                    break
            if covered != mat[i][j]:
                raise VerificationError(
                    f"Boolean decomposition mismatch at ({i}, {j}): OR={covered}, M[{i}][{j}]={mat[i][j]}."
                )
    return r


def verify_boolean_rectangles(
    M: Sequence[Sequence[int]],
    rects: Sequence[Tuple[Sequence[int], Sequence[int]]],
) -> int:
    mat = validate_binary_matrix(M)
    U, V = rectangles_to_UV(len(mat), len(mat[0]), rects)
    return verify_boolean_decomposition(mat, U, V)


def verify_isolation_set(
    M: Sequence[Sequence[int]],
    S: Sequence[Tuple[int, int]],
) -> int:
    """Verify exact isolation-set condition from Parnas-Shraibman (realrank.tex lines 210-215):
    - Every (r, c) in S has M[r][c] == 1.
    - No two elements share a row or share a column.
    - No two elements belong to an all-one 2x2 submatrix of M,
      i.e., for all distinct (r1, c1), (r2, c2) in S, NOT (M[r1][c2] == 1 and M[r2][c1] == 1).

    Returns len(S) if valid; raises VerificationError otherwise.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if not isinstance(S, (list, tuple)):
        raise VerificationError("Isolation set S must be a list or tuple of (row, col) pairs.")
    used_rows = set()
    used_cols = set()
    pts: List[Tuple[int, int]] = []
    for idx, item in enumerate(S):
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise VerificationError(f"Element {idx} of S is not a (row, col) pair: {item!r}.")
        r, c = item
        if type(r) is not int or type(c) is not int:
            raise VerificationError(f"Element {idx} coordinates must be strict int: {item!r}.")
        if not (0 <= r < n) or not (0 <= c < m):
            raise VerificationError(f"Element {idx} = ({r}, {c}) out of bounds for {n}x{m} matrix.")
        if mat[r][c] != 1:
            raise VerificationError(f"Element ({r}, {c}) has M[{r}][{c}] = {mat[r][c]} != 1.")
        if r in used_rows:
            raise VerificationError(f"Duplicate row {r} in isolation set S.")
        if c in used_cols:
            raise VerificationError(f"Duplicate col {c} in isolation set S.")
        used_rows.add(r)
        used_cols.add(c)
        pts.append((r, c))

    k = len(pts)
    for a in range(k):
        r1, c1 = pts[a]
        for b in range(a + 1, k):
            r2, c2 = pts[b]
            if mat[r1][c2] == 1 and mat[r2][c1] == 1:
                raise VerificationError(
                    f"Isolation violation: ({r1},{c1}) and ({r2},{c2}) form an all-one 2x2 submatrix "
                    f"(M[{r1}][{c2}]=1 and M[{r2}][{c1}]=1)."
                )
    return k


def apply_permutation(
    M: Sequence[Sequence[int]],
    row_perm: Sequence[int],
    col_perm: Sequence[int],
    do_transpose: bool = False,
) -> Tuple[Tuple[int, ...], ...]:
    """Return permuted matrix P: P[i][j] = M_base[row_perm[i]][col_perm[j]],
    where M_base is M^T if do_transpose else M.
    """
    mat = transpose(M) if do_transpose else validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if len(row_perm) != n or sorted(row_perm) != list(range(n)):
        raise VerificationError(f"Invalid row_perm for n={n}: {row_perm}")
    if len(col_perm) != m or sorted(col_perm) != list(range(m)):
        raise VerificationError(f"Invalid col_perm for m={m}: {col_perm}")
    return tuple(tuple(mat[row_perm[i]][col_perm[j]] for j in range(m)) for i in range(n))


def verify_isomorphism(
    M1: Sequence[Sequence[int]],
    M2: Sequence[Sequence[int]],
    witness: Tuple[bool, Sequence[int], Sequence[int]],
) -> None:
    """Verify that witness = (do_transpose, row_perm, col_perm) maps M1 exactly to M2."""
    do_transpose, row_perm, col_perm = witness
    if type(do_transpose) is not bool:
        raise VerificationError("do_transpose must be bool.")
    M2_clean = validate_binary_matrix(M2)
    P = apply_permutation(M1, row_perm, col_perm, do_transpose=do_transpose)
    if P != M2_clean:
        raise VerificationError("Isomorphism witness does NOT map M1 to M2.")


def _refine_bipartite_partition(
    row_masks: List[int],
    col_masks: List[int],
    r_cells: List[Tuple[int, ...]],
    c_cells: List[Tuple[int, ...]],
) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """Equitable partition refinement on a bipartite graph (deterministic, isomorphism-invariant)."""
    while True:
        changed = False
        # Compute col cell bitmasks
        c_cell_masks = []
        for cell in c_cells:
            mask = 0
            for c in cell:
                mask |= (1 << c)
            c_cell_masks.append(mask)

        new_r_cells: List[Tuple[int, ...]] = []
        for cell in r_cells:
            if len(cell) == 1:
                new_r_cells.append(cell)
                continue
            buckets: Dict[Tuple[int, ...], List[int]] = {}
            for r in cell:
                rm = row_masks[r]
                sig = tuple((rm & cm).bit_count() if hasattr(int, "bit_count") else bin(rm & cm).count("1") for cm in c_cell_masks)
                buckets.setdefault(sig, []).append(r)
            if len(buckets) > 1:
                changed = True
            for sig in sorted(buckets.keys()):
                new_r_cells.append(tuple(buckets[sig]))
        r_cells = new_r_cells

        r_cell_masks = []
        for cell in r_cells:
            mask = 0
            for r in cell:
                mask |= (1 << r)
            r_cell_masks.append(mask)

        new_c_cells: List[Tuple[int, ...]] = []
        for cell in c_cells:
            if len(cell) == 1:
                new_c_cells.append(cell)
                continue
            buckets = {}
            for c in cell:
                cm = col_masks[c]
                sig = tuple((cm & rm).bit_count() if hasattr(int, "bit_count") else bin(cm & rm).count("1") for rm in r_cell_masks)
                buckets.setdefault(sig, []).append(c)
            if len(buckets) > 1:
                changed = True
            for sig in sorted(buckets.keys()):
                new_c_cells.append(tuple(buckets[sig]))
        c_cells = new_c_cells

        if not changed:
            break
    return r_cells, c_cells


def _canon_oriented(
    mat: Tuple[Tuple[int, ...], ...],
) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...], Tuple[int, ...]]:
    """Canonical form up to row and column permutations (no transpose),
    returning (canon_matrix, row_perm, col_perm) with exact self-check.

    Uses exact individualization-refinement with lexicographic minimization over all leaves
    and exact orbit pruning from discovered automorphisms.
    """
    n, m = len(mat), len(mat[0])
    row_masks = [0] * n
    col_masks = [0] * m
    for i in range(n):
        for j in range(m):
            if mat[i][j] == 1:
                row_masks[i] |= (1 << j)
                col_masks[j] |= (1 << i)

    r_init, c_init = _refine_bipartite_partition(
        row_masks, col_masks, [tuple(range(n))], [tuple(range(m))]
    )

    best_mat: Optional[Tuple[Tuple[int, ...], ...]] = None
    best_rperm: Optional[Tuple[int, ...]] = None
    best_cperm: Optional[Tuple[int, ...]] = None
    # Track first leaf that achieved best_mat, plus any automorphisms found as (r_map, c_map)
    aut_r_maps: List[Tuple[int, ...]] = []
    aut_c_maps: List[Tuple[int, ...]] = []

    def dfs(r_cells: List[Tuple[int, ...]], c_cells: List[Tuple[int, ...]]) -> None:
        nonlocal best_mat, best_rperm, best_cperm
        # Check if all cells are singletons
        target_side = None
        target_idx = -1
        best_sz = 10**9
        for idx, cell in enumerate(r_cells):
            if 1 < len(cell) < best_sz:
                best_sz = len(cell)
                target_side = "r"
                target_idx = idx
        for idx, cell in enumerate(c_cells):
            if 1 < len(cell) < best_sz:
                best_sz = len(cell)
                target_side = "c"
                target_idx = idx

        if target_side is None:
            rperm = tuple(cell[0] for cell in r_cells)
            cperm = tuple(cell[0] for cell in c_cells)
            cand = tuple(tuple(mat[rperm[i]][cperm[j]] for j in range(m)) for i in range(n))
            if best_mat is None or cand < best_mat:
                best_mat = cand
                best_rperm = rperm
                best_cperm = cperm
            elif cand == best_mat and best_rperm is not None and best_cperm is not None:
                # Discovered an automorphism mapping best_rperm[i] -> rperm[i], best_cperm[j] -> cperm[j]
                rmap = [0] * n
                inv_rmap = [0] * n
                for i in range(n):
                    rmap[best_rperm[i]] = rperm[i]
                    inv_rmap[rperm[i]] = best_rperm[i]
                cmap = [0] * m
                inv_cmap = [0] * m
                for j in range(m):
                    cmap[best_cperm[j]] = cperm[j]
                    inv_cmap[cperm[j]] = best_cperm[j]
                # Explicitly verify this is a true automorphism of mat
                for i in range(n):
                    for j in range(m):
                        if mat[rmap[i]][cmap[j]] != mat[i][j]:
                            raise VerificationError("Internal error: recorded map is not an automorphism!")
                aut_r_maps.append(tuple(rmap))
                aut_c_maps.append(tuple(cmap))
                aut_r_maps.append(tuple(inv_rmap))
                aut_c_maps.append(tuple(inv_cmap))
            return

        # Compute fixed vertices (singleton cells before branching) so we only use automorphisms
        # that stabilize the current prefix!
        fixed_r = [cell[0] for cell in r_cells if len(cell) == 1]
        fixed_c = [cell[0] for cell in c_cells if len(cell) == 1]

        if target_side == "r":
            cell = r_cells[target_idx]
            visited_in_cell = set()
            for x in cell:
                if x in visited_in_cell:
                    continue
                rest = tuple(v for v in cell if v != x)
                new_r = r_cells[:target_idx] + [(x,), rest] + r_cells[target_idx + 1 :]
                rr, cc = _refine_bipartite_partition(row_masks, col_masks, new_r, c_cells)
                dfs(rr, cc)
                # Mark orbit of x under automorphisms fixing fixed_r & fixed_c
                visited_in_cell.add(x)
                if aut_r_maps:
                    cell_set = set(cell)
                    frontier = [x]
                    while frontier:
                        cur = frontier.pop()
                        for rmap, cmap in zip(aut_r_maps, aut_c_maps):
                            if all(rmap[fr] == fr for fr in fixed_r) and all(cmap[fc] == fc for fc in fixed_c):
                                nxt = rmap[cur]
                                if nxt in cell_set and nxt not in visited_in_cell:
                                    visited_in_cell.add(nxt)
                                    frontier.append(nxt)
        else:
            cell = c_cells[target_idx]
            visited_in_cell = set()
            for x in cell:
                if x in visited_in_cell:
                    continue
                rest = tuple(v for v in cell if v != x)
                new_c = c_cells[:target_idx] + [(x,), rest] + c_cells[target_idx + 1 :]
                rr, cc = _refine_bipartite_partition(row_masks, col_masks, r_cells, new_c)
                dfs(rr, cc)
                visited_in_cell.add(x)
                if aut_c_maps:
                    cell_set = set(cell)
                    frontier = [x]
                    while frontier:
                        cur = frontier.pop()
                        for rmap, cmap in zip(aut_r_maps, aut_c_maps):
                            if all(rmap[fr] == fr for fr in fixed_r) and all(cmap[fc] == fc for fc in fixed_c):
                                nxt = cmap[cur]
                                if nxt in cell_set and nxt not in visited_in_cell:
                                    visited_in_cell.add(nxt)
                                    frontier.append(nxt)

    dfs(r_init, c_init)
    assert best_mat is not None and best_rperm is not None and best_cperm is not None
    # Self-verify witness
    verify_isomorphism(mat, best_mat, (False, best_rperm, best_cperm))
    return best_mat, best_rperm, best_cperm


def canonical_form_with_witness(
    M: Sequence[Sequence[int]],
    allow_transpose: bool = True,
) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[bool, Tuple[int, ...], Tuple[int, ...]]]:
    """Compute exact canonical form of M and witness (do_transpose, row_perm, col_perm)
    mapping M -> canon(M). When allow_transpose=True, canonical orientation has rows <= cols.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if not allow_transpose:
        cm, rp, cp = _canon_oriented(mat)
        return cm, (False, rp, cp)

    if n < m:
        cm, rp, cp = _canon_oriented(mat)
        return cm, (False, rp, cp)
    elif m < n:
        mat_t = transpose(mat)
        cm, rp, cp = _canon_oriented(mat_t)
        verify_isomorphism(mat, cm, (True, rp, cp))
        return cm, (True, rp, cp)
    else:
        cm1, rp1, cp1 = _canon_oriented(mat)
        mat_t = transpose(mat)
        cm2, rp2, cp2 = _canon_oriented(mat_t)
        if cm1 <= cm2:
            return cm1, (False, rp1, cp1)
        else:
            verify_isomorphism(mat, cm2, (True, rp2, cp2))
            return cm2, (True, rp2, cp2)


def canonical_form(M: Sequence[Sequence[int]], allow_transpose: bool = True) -> Tuple[Tuple[int, ...], ...]:
    cm, _ = canonical_form_with_witness(M, allow_transpose=allow_transpose)
    return cm


def find_isomorphism(
    M1: Sequence[Sequence[int]],
    M2: Sequence[Sequence[int]],
    allow_transpose: bool = True,
) -> Optional[Tuple[bool, Tuple[int, ...], Tuple[int, ...]]]:
    """Return an explicit verified witness (do_transpose, row_perm, col_perm) mapping M1 -> M2,
    or None if M1 and M2 are NOT equivalent.
    """
    m1 = validate_binary_matrix(M1)
    m2 = validate_binary_matrix(M2)
    s1, t1 = len(m1), len(m1[0])
    s2, t2 = len(m2), len(m2[0])
    if allow_transpose:
        if {s1, t1} != {s2, t2}:
            return None
    else:
        if (s1, t1) != (s2, t2):
            return None

    c1, (tr1, rp1, cp1) = canonical_form_with_witness(m1, allow_transpose=allow_transpose)
    c2, (tr2, rp2, cp2) = canonical_form_with_witness(m2, allow_transpose=allow_transpose)
    if c1 != c2:
        return None

    # Compose w1: M1 -> C and w2^{-1}: C -> M2!
    # C[i][j] = M1^{(tr1)}[rp1[i]][cp1[j]] and C[i][j] = M2^{(tr2)}[rp2[i]][cp2[j]]
    # Let inv_rp2[rp2[i]] = i, inv_cp2[cp2[j]] = j.
    # Then M2^{(tr2)}[a][b] = C[inv_rp2[a]][inv_cp2[b]] = M1^{(tr1)}[rp1[inv_rp2[a]]][cp1[inv_cp2[b]]].
    # If tr2 is False: M2[a][b] = M1^{(tr1)}[R[a]][C[b]] -> witness (tr1, R, C).
    # If tr2 is True:  M2[b][a] = M2^T[a][b] = M1^{(tr1)}[R[a]][C[b]]
    #                = (M1^{(tr1)})^T[C[b]][R[a]] = M1^{(not tr1)}[C[b]][R[a]] -> witness (not tr1, C, R).
    nr, nc = len(c1), len(c1[0])
    inv_rp2 = [0] * nr
    for i, v in enumerate(rp2):
        inv_rp2[v] = i
    inv_cp2 = [0] * nc
    for j, v in enumerate(cp2):
        inv_cp2[v] = j
    R = tuple(rp1[inv_rp2[a]] for a in range(nr))
    C = tuple(cp1[inv_cp2[b]] for b in range(nc))
    if not tr2:
        witness = (tr1, R, C)
    else:
        witness = (not tr1, C, R)
    verify_isomorphism(m1, m2, witness)
    return witness


def circulant_C2k(k: int) -> Tuple[Tuple[int, ...], ...]:
    """Construct the 2k x 2k circulant matrix C_{2k} from Parnas-Shraibman Lemma Realkplus1Bin2k:
    row 0 has k consecutive 1s followed by k 0s, shifted right cyclically.
    """
    if type(k) is not int or k < 1:
        raise ValueError("k must be positive int.")
    n = 2 * k
    return tuple(
        tuple(1 if ((j - i) % n) < k else 0 for j in range(n))
        for i in range(n)
    )
