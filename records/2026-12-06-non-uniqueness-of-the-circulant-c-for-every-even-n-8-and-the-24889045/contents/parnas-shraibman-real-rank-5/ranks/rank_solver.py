"""Exact, zero-float solvers for i(M), R_bool(M), R_bin(M), and R_real(M).

All matrix arithmetic is exact over Z (Python arbitrary-precision ints).
Every returned certificate (isolation set, Boolean factorization, binary factorization)
is strictly verified by exact assertions before returning.
"""

from __future__ import annotations

import ctypes
import os
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from pysat.solvers import Solver

Matrix = List[List[int]]

# ---------------------------------------------------------------------------
# Load C++20 exact isolation-set library
# ---------------------------------------------------------------------------
_DIR = Path(__file__).resolve().parent
_LIB_PATH = _DIR / "libiso_clique.dylib"
_ISO_LIB = None


def _get_iso_lib():
    global _ISO_LIB
    if _ISO_LIB is None:
        lib = ctypes.CDLL(str(_LIB_PATH))
        lib.solve_iso_exact.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_uint64),
        ]
        lib.solve_iso_exact.restype = ctypes.c_int

        lib.enum_iso_k_exact.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_uint64),
        ]
        lib.enum_iso_k_exact.restype = ctypes.c_int
        _ISO_LIB = lib
    return _ISO_LIB


# ---------------------------------------------------------------------------
# Basic exact matrix utilities (zero floating-point)
# ---------------------------------------------------------------------------
def validate_binary_matrix(M: Sequence[Sequence[int]]) -> Tuple[int, int]:
    n = len(M)
    if n == 0:
        return 0, 0
    m = len(M[0])
    for row in M:
        if len(row) != m:
            raise ValueError("Ragged matrix")
        for x in row:
            if x not in (0, 1):
                raise ValueError(f"Non-binary entry: {x}")
    return n, m


def transpose(M: Matrix) -> Matrix:
    n, m = validate_binary_matrix(M)
    if n == 0 or m == 0:
        return []
    return [[M[i][j] for i in range(n)] for j in range(m)]


def is_basic(M: Matrix) -> bool:
    n, m = validate_binary_matrix(M)
    if n == 0 or m == 0:
        return False
    row_tuples = [tuple(r) for r in M]
    if any(all(x == 0 for x in r) for r in row_tuples):
        return False
    if len(set(row_tuples)) != n:
        return False
    col_tuples = [tuple(M[i][j] for i in range(n)) for j in range(m)]
    if any(all(x == 0 for x in c) for c in col_tuples):
        return False
    if len(set(col_tuples)) != m:
        return False
    return True


def kernel(M: Matrix) -> Matrix:
    """Return the basic kernel of M (remove all-zero and duplicate rows/cols)."""
    n, m = validate_binary_matrix(M)
    seen_r = set()
    rows = []
    for r in M:
        t = tuple(r)
        if any(t) and t not in seen_r:
            seen_r.add(t)
            rows.append(list(r))
    if not rows:
        return []
    seen_c = set()
    keep_c = []
    for j in range(m):
        c = tuple(rows[i][j] for i in range(len(rows)))
        if any(c) and c not in seen_c:
            seen_c.add(c)
            keep_c.append(j)
    if not keep_c:
        return []
    return [[rows[i][j] for j in keep_c] for i in range(len(rows))]


def real_rank_exact(M: Matrix) -> int:
    """Exact rank over Q using fraction-free integer elimination (zero float)."""
    n, m = validate_binary_matrix(M)
    if n == 0 or m == 0:
        return 0
    A = [[int(x) for x in row] for row in M]
    rank = 0
    for col in range(m):
        pivot = -1
        for r in range(rank, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        A[rank], A[pivot] = A[pivot], A[rank]
        pv = A[rank][col]
        for r in range(rank + 1, n):
            rv = A[r][col]
            if rv != 0:
                # Row_r = pv * Row_r - rv * Row_rank (exact over Z; gcd-reduced to avoid blowup)
                row_r = A[r]
                row_p = A[rank]
                g = 0
                for c in range(col, m):
                    val = pv * row_r[c] - rv * row_p[c]
                    row_r[c] = val
                    if val:
                        g = abs(val) if g == 0 else _gcd(g, abs(val))
                if g > 1:
                    for c in range(col, m):
                        row_r[c] //= g
        rank += 1
        if rank == n:
            break
    return rank


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def _popcount(x: int) -> int:
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Exact certificate verifiers (independent assertions)
# ---------------------------------------------------------------------------
def verify_isolation_set(M: Matrix, iso: Sequence[Tuple[int, int]]) -> None:
    n, m = validate_binary_matrix(M)
    seen_r = set()
    seen_c = set()
    for r, c in iso:
        assert 0 <= r < n and 0 <= c < m, f"Out of range ({r}, {c})"
        assert M[r][c] == 1, f"Entry ({r}, {c}) is not 1"
        assert r not in seen_r, f"Duplicate row {r}"
        assert c not in seen_c, f"Duplicate col {c}"
        seen_r.add(r)
        seen_c.add(c)
    L = len(iso)
    for i in range(L):
        r1, c1 = iso[i]
        for j in range(i + 1, L):
            r2, c2 = iso[j]
            assert M[r1][c2] == 0 or M[r2][c1] == 0, (
                f"Entries ({r1},{c1}) and ({r2},{c2}) form an all-1 2x2 submatrix"
            )


def verify_bool_factorization(M: Matrix, A: Matrix, B: Matrix) -> None:
    n, m = validate_binary_matrix(M)
    nA, k = validate_binary_matrix(A)
    kB, mB = validate_binary_matrix(B)
    assert nA == n and k == kB and mB == m, (
        f"Dimension mismatch: M={n}x{m}, A={nA}x{k}, B={kB}x{mB}"
    )
    for i in range(n):
        for j in range(m):
            val = 0
            for t in range(k):
                if A[i][t] and B[t][j]:
                    val = 1
                    break
            assert val == M[i][j], f"Boolean product mismatch at ({i},{j}): got {val}, want {M[i][j]}"


def verify_bin_factorization(M: Matrix, A: Matrix, B: Matrix) -> None:
    n, m = validate_binary_matrix(M)
    nA, k = validate_binary_matrix(A)
    kB, mB = validate_binary_matrix(B)
    assert nA == n and k == kB and mB == m, (
        f"Dimension mismatch: M={n}x{m}, A={nA}x{k}, B={kB}x{mB}"
    )
    for i in range(n):
        for j in range(m):
            s = 0
            for t in range(k):
                s += A[i][t] * B[t][j]
            assert s == M[i][j], f"Integer product mismatch at ({i},{j}): got {s}, want {M[i][j]}"


def is_valid_bin_factorization(M: Matrix, A: Matrix, B: Matrix) -> bool:
    n = len(M)
    m = len(M[0]) if n else 0
    k = len(B)
    for i in range(n):
        for j in range(m):
            s = 0
            for t in range(k):
                s += A[i][t] * B[t][j]
            if s != M[i][j]:
                return False
    return True


# ---------------------------------------------------------------------------
# Exact isolation set solver & enumerator (C++20 backend)
# ---------------------------------------------------------------------------
def solve_iso_exact(M: Matrix) -> Tuple[int, List[Tuple[int, int]], int]:
    """Return (i(M), witness_iso_set, bb_nodes)."""
    n, m = validate_binary_matrix(M)
    if n == 0 or m == 0:
        return 0, [], 0
    flat = (ctypes.c_uint8 * (n * m))()
    idx = 0
    for i in range(n):
        for j in range(m):
            flat[idx] = M[i][j]
            idx += 1
    cap = min(n, m)
    out_r = (ctypes.c_int * cap)()
    out_c = (ctypes.c_int * cap)()
    nodes = ctypes.c_uint64(0)
    lib = _get_iso_lib()
    sz = lib.solve_iso_exact(n, m, flat, out_r, out_c, ctypes.byref(nodes))
    if sz < 0:
        raise RuntimeError(f"solve_iso_exact error code {sz}")
    iso = [(int(out_r[t]), int(out_c[t])) for t in range(sz)]
    verify_isolation_set(M, iso)
    return sz, iso, int(nodes.value)


def enum_iso_k_exact(M: Matrix, k: int, max_sets: int = 200000) -> Tuple[List[List[Tuple[int, int]]], int]:
    """Return (list_of_k_iso_sets, total_count_found)."""
    n, m = validate_binary_matrix(M)
    if k <= 0 or k > min(n, m):
        return [], 0
    flat = (ctypes.c_uint8 * (n * m))()
    idx = 0
    for i in range(n):
        for j in range(m):
            flat[idx] = M[i][j]
            idx += 1
    out_r = (ctypes.c_int * (max_sets * k))()
    out_c = (ctypes.c_int * (max_sets * k))()
    total_found = ctypes.c_uint64(0)
    lib = _get_iso_lib()
    stored = lib.enum_iso_k_exact(
        n, m, flat, k, max_sets, out_r, out_c, ctypes.byref(total_found)
    )
    if stored < 0:
        raise RuntimeError(f"enum_iso_k_exact error code {stored}")
    sets: List[List[Tuple[int, int]]] = []
    for s in range(stored):
        base = s * k
        cur = sorted((int(out_r[base + t]), int(out_c[base + t])) for t in range(k))
        verify_isolation_set(M, cur)
        sets.append(cur)
    return sets, int(total_found.value)


# ---------------------------------------------------------------------------
# Fast exact upper bounds for R_bin(M) (trivial + row/col disjoint-sum basis)
# ---------------------------------------------------------------------------
def _row_basis_decomposition(M: Matrix) -> Tuple[int, Matrix, Matrix]:
    """Try to express rows as disjoint sums of lighter rows (exact binary decomposition)."""
    n, m = validate_binary_matrix(M)
    # Bitmask of each row
    masks = []
    for i in range(n):
        mask = 0
        for j in range(m):
            if M[i][j]:
                mask |= (1 << j)
        masks.append(mask)

    # Sort rows by popcount ascending so lighter rows are considered as basis elements first
    order = sorted(range(n), key=lambda i: (_popcount(masks[i]), i))
    basis_rows: List[int] = []
    basis_masks: List[int] = []
    # row_combo[i] = list of indices into basis_rows summing disjointly to row i
    row_combo: Dict[int, List[int]] = {}

    for r in order:
        rm = masks[r]
        if rm == 0:
            row_combo[r] = []
            continue
        # Check if rm is a disjoint union of some subset of basis_masks:
        # Try 1-sum (duplicate), 2-sum, and greedy exact disjoint cover of rm
        found: Optional[List[int]] = None
        # Check singletons & pairs first (fast exact)
        B = len(basis_masks)
        for a in range(B):
            if basis_masks[a] == rm:
                found = [a]
                break
        if found is None:
            # Restrict to basis masks that are subsets of rm
            sub = [a for a in range(B) if (basis_masks[a] & ~rm) == 0]
            # Check pairs
            for idx_a in range(len(sub)):
                a = sub[idx_a]
                need = rm ^ basis_masks[a]
                for idx_b in range(idx_a + 1, len(sub)):
                    b = sub[idx_b]
                    if basis_masks[b] == need:
                        found = [a, b]
                        break
                if found is not None:
                    break
            # Check triples if small
            if found is None and len(sub) <= 16:
                for idx_a in range(len(sub)):
                    a = sub[idx_a]
                    ma = basis_masks[a]
                    for idx_b in range(idx_a + 1, len(sub)):
                        b = sub[idx_b]
                        mb = basis_masks[b]
                        if ma & mb:
                            continue
                        need = rm ^ (ma | mb)
                        for idx_c in range(idx_b + 1, len(sub)):
                            c = sub[idx_c]
                            if basis_masks[c] == need:
                                found = [a, b, c]
                                break
                        if found is not None:
                            break
                    if found is not None:
                        break
        if found is not None:
            row_combo[r] = found
        else:
            idx_new = len(basis_rows)
            basis_rows.append(r)
            basis_masks.append(rm)
            row_combo[r] = [idx_new]

    k = len(basis_rows)
    A = [[0] * k for _ in range(n)]
    B = [[0] * m for _ in range(k)]
    for i in range(n):
        for t in row_combo[i]:
            A[i][t] = 1
    for t, r in enumerate(basis_rows):
        for j in range(m):
            B[t][j] = M[r][j]
    verify_bin_factorization(M, A, B)
    return k, A, B


def fast_bin_upper_bound(M: Matrix) -> Tuple[int, Matrix, Matrix]:
    """Compute a fast verified binary decomposition (best of row-basis and col-basis)."""
    kr, Ar, Br = _row_basis_decomposition(M)
    Mt = transpose(M)
    kc, Ac, Bc = _row_basis_decomposition(Mt)
    if kc < kr:
        # M = (Ac * Bc)^T = Bc^T * Ac^T
        A_col = transpose(Bc)
        B_col = transpose(Ac)
        verify_bin_factorization(M, A_col, B_col)
        return kc, A_col, B_col
    return kr, Ar, Br


def has_2sum_property(M: Matrix) -> bool:
    """Return True iff M has two rows summing to a third row OR two cols summing to a third col."""
    n, m = validate_binary_matrix(M)
    row_masks = [sum((M[i][j] << j) for j in range(m)) for i in range(n)]
    row_set = set(row_masks)
    for i in range(n):
        mi = row_masks[i]
        for j in range(i + 1, n):
            mj = row_masks[j]
            if (mi & mj) == 0 and (mi | mj) in row_set:
                return True
    col_masks = [sum((M[i][j] << i) for i in range(n)) for j in range(m)]
    col_set = set(col_masks)
    for i in range(m):
        mi = col_masks[i]
        for j in range(i + 1, m):
            mj = col_masks[j]
            if (mi & mj) == 0 and (mi | mj) in col_set:
                return True
    return False


# ---------------------------------------------------------------------------
# SAT encodings for R_bool(M) <= k and R_bin(M) <= k
# ---------------------------------------------------------------------------
def _add_lex_leq(clauses: List[List[int]], next_var: List[int],
                 vec1: List[int], vec2: List[int]) -> None:
    """Enforce vec1 <=_lex vec2 (MSB at index 0) using Tseitin prefix-equality vars."""
    L = len(vec1)
    if L == 0:
        return
    # i = 0: vec1[0] => vec2[0]
    clauses.append([-vec1[0], vec2[0]])
    if L == 1:
        return
    # e_prev means vec1[0..i-1] == vec2[0..i-1]
    e_prev = next_var[0]
    next_var[0] += 1
    # (vec1[0] == vec2[0]) => e_prev
    clauses.append([vec1[0], vec2[0], e_prev])
    clauses.append([-vec1[0], -vec2[0], e_prev])
    for i in range(1, L):
        clauses.append([-e_prev, -vec1[i], vec2[i]])
        if i + 1 < L:
            e_cur = next_var[0]
            next_var[0] += 1
            clauses.append([-e_prev, vec1[i], vec2[i], e_cur])
            clauses.append([-e_prev, -vec1[i], -vec2[i], e_cur])
            e_prev = e_cur


def build_bool_cnf(
    M: Matrix,
    k: int,
    iso_set: Optional[Sequence[Tuple[int, int]]] = None,
    sym_break: bool = True,
) -> Tuple[List[List[int]], int, List[List[int]], List[List[int]]]:
    """Build exact CNF for R_bool(M) <= k.

    Returns (clauses, num_vars, a_vars, b_vars).
    """
    n, m = validate_binary_matrix(M)
    next_var = [1]

    def alloc() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    a = [[alloc() for _ in range(k)] for _ in range(n)]
    b = [[alloc() for _ in range(k)] for _ in range(m)]
    clauses: List[List[int]] = []

    # 1. Zero entries forbidden
    for i in range(n):
        for j in range(m):
            if M[i][j] == 0:
                ai = a[i]
                bj = b[j]
                for t in range(k):
                    clauses.append([-ai[t], -bj[t]])

    # 2. One entries covered
    z_map: Dict[Tuple[int, int], List[int]] = {}
    for i in range(n):
        for j in range(m):
            if M[i][j] == 1:
                zs = [alloc() for _ in range(k)]
                z_map[(i, j)] = zs
                clauses.append(zs)
                ai = a[i]
                bj = b[j]
                for t in range(k):
                    clauses.append([-zs[t], ai[t]])
                    clauses.append([-zs[t], bj[t]])

    # 3. Isolation-set anchoring (sound: no two iso entries can share a rectangle)
    L = 0
    if iso_set:
        L = len(iso_set)
        assert L <= k, f"iso_set size {L} > k={k}"
        for t, (rt, ct) in enumerate(iso_set):
            clauses.append([a[rt][t]])
            clauses.append([b[ct][t]])
            clauses.append([z_map[(rt, ct)][t]])

    # 4. Lex symmetry breaking on unanchored rectangles t = L .. k-1
    if sym_break and k - L >= 2:
        for t in range(L, k - 1):
            v1 = [a[i][t] for i in range(n)] + [b[j][t] for j in range(m)]
            v2 = [a[i][t + 1] for i in range(n)] + [b[j][t + 1] for j in range(m)]
            _add_lex_leq(clauses, next_var, v1, v2)

    return clauses, next_var[0] - 1, a, b


def build_bin_cnf(
    M: Matrix,
    k: int,
    iso_set: Optional[Sequence[Tuple[int, int]]] = None,
    mode: str = "dts",
    sym_break: bool = True,
) -> Tuple[List[List[int]], int, List[List[int]], List[List[int]]]:
    """Build exact CNF for R_bin(M) <= k.

    Modes:
      - 'dts': row/col disjointness selector d_{t,s} for each pair t < s.
      - 'pairwise': full z_{i,j,t} <=> a_{i,t} & b_{j,t} + pairwise ~z_{i,j,t} | ~z_{i,j,s}.
      - 'both': both d_{t,s} and pairwise z constraints.
    """
    n, m = validate_binary_matrix(M)
    next_var = [1]

    def alloc() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    a = [[alloc() for _ in range(k)] for _ in range(n)]
    b = [[alloc() for _ in range(k)] for _ in range(m)]
    clauses: List[List[int]] = []

    # 1. Zero entries forbidden
    for i in range(n):
        for j in range(m):
            if M[i][j] == 0:
                ai = a[i]
                bj = b[j]
                for t in range(k):
                    clauses.append([-ai[t], -bj[t]])

    # 2. One entries covered
    z_map: Dict[Tuple[int, int], List[int]] = {}
    need_z_rev = mode in ("pairwise", "both")
    for i in range(n):
        for j in range(m):
            if M[i][j] == 1:
                zs = [alloc() for _ in range(k)]
                z_map[(i, j)] = zs
                clauses.append(zs)
                ai = a[i]
                bj = b[j]
                for t in range(k):
                    clauses.append([-zs[t], ai[t]])
                    clauses.append([-zs[t], bj[t]])
                    if need_z_rev:
                        clauses.append([-ai[t], -bj[t], zs[t]])
                if need_z_rev:
                    for t in range(k):
                        for s in range(t + 1, k):
                            clauses.append([-zs[t], -zs[s]])

    # 3. Pairwise rectangle disjointness via d_{t,s}: R_t \cap R_s = empty OR C_t \cap C_s = empty
    if mode in ("dts", "both"):
        for t in range(k):
            for s in range(t + 1, k):
                d_ts = alloc()
                for i in range(n):
                    clauses.append([-d_ts, -a[i][t], -a[i][s]])
                for j in range(m):
                    clauses.append([d_ts, -b[j][t], -b[j][s]])

    # 4. Isolation-set anchoring
    L = 0
    if iso_set:
        L = len(iso_set)
        assert L <= k, f"iso_set size {L} > k={k}"
        for t, (rt, ct) in enumerate(iso_set):
            clauses.append([a[rt][t]])
            clauses.append([b[ct][t]])
            zs = z_map[(rt, ct)]
            clauses.append([zs[t]])
            for s in range(k):
                if s != t:
                    clauses.append([-zs[s]])

    # 5. Lex symmetry breaking on unanchored rectangles t = L .. k-1
    if sym_break and k - L >= 2:
        for t in range(L, k - 1):
            v1 = [a[i][t] for i in range(n)] + [b[j][t] for j in range(m)]
            v2 = [a[i][t + 1] for i in range(n)] + [b[j][t + 1] for j in range(m)]
            _add_lex_leq(clauses, next_var, v1, v2)

    return clauses, next_var[0] - 1, a, b


def _extract_ab(model: Sequence[int], a: List[List[int]], b: List[List[int]]) -> Tuple[Matrix, Matrix]:
    pos = set(v for v in model if v > 0)
    n = len(a)
    k = len(a[0]) if n else 0
    m = len(b)
    A = [[1 if a[i][t] in pos else 0 for t in range(k)] for i in range(n)]
    B = [[1 if b[j][t] in pos else 0 for j in range(m)] for t in range(k)]
    return A, B


def check_bool_rank_le(
    M: Matrix,
    k: int,
    iso_set: Optional[Sequence[Tuple[int, int]]] = None,
    solver_name: str = "cadical195",
    with_proof: bool = False,
) -> Tuple[bool, Optional[Tuple[Matrix, Matrix]], Optional[List[str]]]:
    """Decide R_bool(M) <= k exactly. Returns (sat, (A, B) or None, drat_proof or None)."""
    if k == 0:
        if all(x == 0 for r in M for x in r):
            return True, ([[] for _ in M], []), None
        return False, None, None
    if iso_set and len(iso_set) > k:
        return False, None, None
    clauses, _, a, b = build_bool_cnf(M, k, iso_set=iso_set)
    with Solver(name=solver_name, bootstrap_with=clauses, with_proof=with_proof) as s:
        sat = s.solve()
        if sat:
            model = s.get_model()
            A, B = _extract_ab(model, a, b)
            verify_bool_factorization(M, A, B)
            return True, (A, B), None
        proof = s.get_proof() if with_proof else None
        return False, None, proof


def check_bin_rank_le(
    M: Matrix,
    k: int,
    iso_set: Optional[Sequence[Tuple[int, int]]] = None,
    solver_name: str = "cadical195",
    mode: str = "dts",
    with_proof: bool = False,
) -> Tuple[bool, Optional[Tuple[Matrix, Matrix]], Optional[List[str]]]:
    """Decide R_bin(M) <= k exactly. Returns (sat, (A, B) or None, drat_proof or None)."""
    if k == 0:
        if all(x == 0 for r in M for x in r):
            return True, ([[] for _ in M], []), None
        return False, None, None
    if iso_set and len(iso_set) > k:
        return False, None, None
    clauses, _, a, b = build_bin_cnf(M, k, iso_set=iso_set, mode=mode)
    with Solver(name=solver_name, bootstrap_with=clauses, with_proof=with_proof) as s:
        sat = s.solve()
        if sat:
            model = s.get_model()
            A, B = _extract_ab(model, a, b)
            verify_bin_factorization(M, A, B)
            return True, (A, B), None
        proof = s.get_proof() if with_proof else None
        return False, None, proof


def solve_all_invariants(
    M: Matrix,
    known_real_rank: Optional[int] = None,
    solver_name: str = "cadical195",
    bin_mode: str = "dts",
    record_unsat_proofs: bool = False,
) -> Dict:
    """Compute exact (R_real, i, R_bool, R_bin) with verified certificates."""
    n, m = validate_binary_matrix(M)
    r_real = known_real_rank if known_real_rank is not None else real_rank_exact(M)
    if r_real == 0:
        return {
            "n": n, "m": m,
            "r_real": 0, "iso": 0, "r_bool": 0, "r_bin": 0,
            "iso_set": [],
            "bool_factor": ([[] for _ in range(n)], []),
            "bin_factor": ([[] for _ in range(n)], []),
            "sat_calls": 0,
        }

    iso_sz, iso_set, iso_nodes = solve_iso_exact(M)
    ub_bin, ub_A, ub_B = fast_bin_upper_bound(M)
    sat_calls = 0
    unsat_proofs: Dict[str, List[str]] = {}

    # Fast path 1: ub_bin == iso_sz => ALL THREE EQUAL IMMEDIATELY (0 SAT calls!)
    if ub_bin == iso_sz:
        assert r_real <= ub_bin
        verify_bool_factorization(M, ub_A, ub_B)
        verify_bin_factorization(M, ub_A, ub_B)
        return {
            "n": n, "m": m,
            "r_real": r_real, "iso": iso_sz, "r_bool": iso_sz, "r_bin": iso_sz,
            "iso_set": iso_set,
            "bool_factor": (ub_A, ub_B),
            "bin_factor": (ub_A, ub_B),
            "iso_nodes": iso_nodes,
            "sat_calls": 0,
        }

    # Fast path 2: if iso_sz >= r_real, test R_bin <= iso_sz first.
    # If SAT, it certifies R_bin == R_bool == iso in ONE SAT call!
    r_bool: Optional[int] = None
    bool_factor: Optional[Tuple[Matrix, Matrix]] = None
    r_bin: Optional[int] = None
    bin_factor: Optional[Tuple[Matrix, Matrix]] = None
    bin_lb = max(iso_sz, r_real)

    if iso_sz >= r_real:
        sat_calls += 1
        sat, fac, proof = check_bin_rank_le(
            M, iso_sz, iso_set=iso_set, solver_name=solver_name,
            mode=bin_mode, with_proof=record_unsat_proofs
        )
        if sat and fac is not None:
            r_bool = iso_sz
            bool_factor = fac
            r_bin = iso_sz
            bin_factor = fac
        else:
            if record_unsat_proofs and proof is not None:
                unsat_proofs[f"bin_le_{iso_sz}"] = proof
            bin_lb = iso_sz + 1

    # Solve R_bool if not yet determined
    if r_bool is None:
        for k in range(iso_sz, ub_bin):
            sat_calls += 1
            sat, fac, proof = check_bool_rank_le(
                M, k, iso_set=iso_set, solver_name=solver_name,
                with_proof=record_unsat_proofs
            )
            if sat and fac is not None:
                r_bool = k
                bool_factor = fac
                break
            elif record_unsat_proofs and proof is not None:
                unsat_proofs[f"bool_le_{k}"] = proof
        if r_bool is None:
            r_bool = ub_bin
            bool_factor = (ub_A, ub_B)

    # Check if the Boolean witness already happens to be a valid binary factorization!
    if r_bin is None and bool_factor is not None and r_bool >= bin_lb:
        if is_valid_bin_factorization(M, bool_factor[0], bool_factor[1]):
            r_bin = r_bool
            bin_factor = bool_factor

    # Solve R_bin if not yet determined
    if r_bin is None:
        start_k = max(bin_lb, r_bool)
        for k in range(start_k, ub_bin):
            sat_calls += 1
            sat, fac, proof = check_bin_rank_le(
                M, k, iso_set=iso_set, solver_name=solver_name,
                mode=bin_mode, with_proof=record_unsat_proofs
            )
            if sat and fac is not None:
                r_bin = k
                bin_factor = fac
                break
            elif record_unsat_proofs and proof is not None:
                unsat_proofs[f"bin_le_{k}"] = proof
        if r_bin is None:
            r_bin = ub_bin
            bin_factor = (ub_A, ub_B)

    # Final strict invariants check
    assert iso_sz <= r_bool <= r_bin <= min(n, m)
    assert r_real <= r_bin
    assert bool_factor is not None and bin_factor is not None
    verify_isolation_set(M, iso_set)
    verify_bool_factorization(M, bool_factor[0], bool_factor[1])
    verify_bin_factorization(M, bin_factor[0], bin_factor[1])

    out = {
        "n": n, "m": m,
        "r_real": r_real, "iso": iso_sz, "r_bool": r_bool, "r_bin": r_bin,
        "iso_set": iso_set,
        "bool_factor": bool_factor,
        "bin_factor": bin_factor,
        "iso_nodes": iso_nodes,
        "sat_calls": sat_calls,
    }
    if record_unsat_proofs:
        out["unsat_proofs"] = unsat_proofs
    return out


# ---------------------------------------------------------------------------
# Exact canonicalization up to row/col permutation and transpose
# ---------------------------------------------------------------------------
def _canonical_no_transpose(M: Matrix) -> Tuple[int, int, Tuple[int, ...]]:
    """Exact lexicographically smallest row-bitmask tuple over all row & col perms."""
    n, m = validate_binary_matrix(M)
    row_masks = [sum((M[i][j] << j) for j in range(m)) for i in range(n)]
    full_col_mask = (1 << m) - 1
    best_tuple: Optional[Tuple[int, ...]] = None

    def dfs(rem_rows: int, col_groups: Tuple[Tuple[int, int], ...],
            cur_rows: List[int], strictly_better: bool) -> None:
        nonlocal best_tuple
        if rem_rows == 0:
            t = tuple(cur_rows)
            if best_tuple is None or t < best_tuple:
                best_tuple = t
            return

        depth = len(cur_rows)
        min_val = None
        cands: List[int] = []
        x = rem_rows
        while x:
            lsb = x & -x
            r = lsb.bit_length() - 1
            x ^= lsb
            rm = row_masks[r]
            val = 0
            for g_mask, g_sz in col_groups:
                c1 = _popcount(rm & g_mask)
                val = (val << g_sz) | ((1 << c1) - 1)
            if min_val is None or val < min_val:
                min_val = val
                cands = [r]
            elif val == min_val:
                cands.append(r)

        assert min_val is not None
        next_better = strictly_better
        if not strictly_better and best_tuple is not None:
            if min_val > best_tuple[depth]:
                return
            if min_val < best_tuple[depth]:
                next_better = True

        # Prune trivially equivalent candidates (swapping r1 and r2 + cols within groups
        # when all other remaining rows are constant on (r1 XOR r2) inside each group).
        filtered_cands: List[int] = []
        if len(cands) > 1:
            for r in cands:
                rm = row_masks[r]
                dup = False
                for prev in filtered_cands:
                    diff = rm ^ row_masks[prev]
                    # Check if swapping cols of (rm & diff) with (row_masks[prev] & diff)
                    # within each col_group leaves every other remaining row invariant.
                    # Sufficient exact condition: for every other row u in rem_rows \ {r, prev},
                    # within every col_group g, (u & diff & g) is either 0 or (diff & g).
                    ok = True
                    y = rem_rows ^ (1 << r) ^ (1 << prev)
                    for g_mask, _ in col_groups:
                        dg = diff & g_mask
                        if dg == 0:
                            continue
                        # Verify both r and prev have equal number of 1s in dg (true since min_val tied)
                        # Check every other remaining row is constant on dg
                        z = y
                        while z:
                            lsb2 = z & -z
                            u = lsb2.bit_length() - 1
                            z ^= lsb2
                            ud = row_masks[u] & dg
                            if ud != 0 and ud != dg:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        dup = True
                        break
                if not dup:
                    filtered_cands.append(r)
        else:
            filtered_cands = cands

        cur_rows.append(min_val)
        for r in filtered_cands:
            rm = row_masks[r]
            new_groups = []
            for g_mask, g_sz in col_groups:
                ones = g_mask & rm
                zeros = g_mask ^ ones
                if zeros:
                    new_groups.append((zeros, _popcount(zeros)))
                if ones:
                    new_groups.append((ones, _popcount(ones)))
            dfs(rem_rows ^ (1 << r), tuple(new_groups), cur_rows, next_better)
        cur_rows.pop()

    dfs((1 << n) - 1, ((full_col_mask, m),), [], False)
    assert best_tuple is not None
    return (n, m, best_tuple)


def canonical_form(M: Matrix) -> Tuple[int, int, Tuple[int, ...]]:
    """Exact canonical form of M up to row permutation, col permutation, and transpose."""
    c1 = _canonical_no_transpose(M)
    c2 = _canonical_no_transpose(transpose(M))
    return c1 if c1 <= c2 else c2


def are_equivalent(M1: Matrix, M2: Matrix) -> bool:
    """Return True iff M1 and M2 are equivalent up to row/col perm and transpose."""
    n1, m1 = validate_binary_matrix(M1)
    n2, m2 = validate_binary_matrix(M2)
    if sorted((n1, m1)) != sorted((n2, m2)):
        return False
    return canonical_form(M1) == canonical_form(M2)


# ---------------------------------------------------------------------------
# Standard matrix constructors from realrank.tex
# ---------------------------------------------------------------------------
def circulant_C(n: int) -> Matrix:
    """Circulant matrix C_{2k} (n = 2k) with k consecutive ones followed by k zeros."""
    assert n >= 2 and n % 2 == 0
    k = n // 2
    return [[1 if ((j - i) % n) < k else 0 for j in range(n)] for i in range(n)]


def augmented_circulant_odd(k: int) -> Matrix:
    """(2k+1) x (2k+1) basic matrix from Lemma Realkplus1Bin2k1 (k >= 3)."""
    assert k >= 3
    n = 2 * k
    C = circulant_C(n)
    # Add row: row 0 + row k = all ones
    M = [list(r) for r in C] + [[1] * n]
    # Add col: Y_{2k} - Y_{2k-1} + Y_{2k-2} (0-indexed: col n-1 - col n-2 + col n-3)
    for i in range(n + 1):
        val = M[i][n - 1] - M[i][n - 2] + M[i][n - 3]
        assert val in (0, 1)
        M[i].append(val)
    return M


def derangement_D(n: int) -> Matrix:
    """n x n matrix J_n - I_n (0 on main diagonal, 1 elsewhere)."""
    return [[0 if i == j else 1 for j in range(n)] for i in range(n)]
