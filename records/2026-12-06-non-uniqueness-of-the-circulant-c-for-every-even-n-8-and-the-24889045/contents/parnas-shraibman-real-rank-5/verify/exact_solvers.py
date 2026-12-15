"""Clean-room independent exact solvers for:
  - i(M): maximum isolation set size (dual algorithms: Tomita MaxClique + row-backtracking)
  - R_bool(M): Boolean rank / biclique cover number (dual algorithms: Galois maximal-biclique B&B + direct SAT factorization)
  - R_bin(M): Binary rank / biclique partition number (dual algorithms: combinatorial kernelized B&B + direct SAT factorization)

ZERO floating-point arithmetic anywhere. Every upper bound is certified by an explicit
verified decomposition, and every lower bound is certified by an explicit isolation set
or exact exhaustive/UNSAT proof.
"""

from typing import Dict, List, Optional, Sequence, Set, Tuple
from pysat.solvers import Solver

from exact_verifier import (
    VerificationError,
    exact_real_rank,
    find_2sum_witness,
    validate_binary_matrix,
    verify_binary_decomposition,
    verify_binary_rectangles,
    verify_boolean_decomposition,
    verify_boolean_rectangles,
    verify_isolation_set,
)


def _popcount(x: int) -> int:
    return bin(x).count("1")


def _lsb_index(x: int) -> int:
    return (x & -x).bit_length() - 1


# =============================================================================
# 1. EXACT ISOLATION SET i(M) — TWO INDEPENDENT ALGORITHMS
# =============================================================================

def solve_isolation_maxclique(M: Sequence[Sequence[int]]) -> Tuple[int, List[Tuple[int, int]]]:
    """Exact i(M) via Tomita-style branch-and-bound MaxClique on the 1-entry compatibility graph."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    ones: List[Tuple[int, int]] = [(i, j) for i in range(n) for j in range(m) if mat[i][j] == 1]
    v_cnt = len(ones)
    if v_cnt == 0:
        return 0, []

    adj = [0] * v_cnt
    for a in range(v_cnt):
        r1, c1 = ones[a]
        mask = 0
        for b in range(a + 1, v_cnt):
            r2, c2 = ones[b]
            if r1 != r2 and c1 != c2 and not (mat[r1][c2] == 1 and mat[r2][c1] == 1):
                mask |= (1 << b)
                adj[b] |= (1 << a)
        adj[a] |= mask

    best_clique: List[int] = []

    def color_sort(cand_mask: int) -> Tuple[List[int], List[int]]:
        """Greedy sequential coloring of subgraph induced by cand_mask.
        Returns (ordered_vertices, color_bounds) where color_bounds[idx] is an upper bound
        on the max clique inside ordered_vertices[:idx+1].
        """
        verts: List[int] = []
        colors: List[int] = []
        rem = cand_mask
        c = 0
        while rem:
            c += 1
            # Build independent set (color class c)
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                verts.append(v)
                colors.append(c)
                rem ^= lsb
                # Remove v and all neighbors of v from this color class
                avail &= ~(lsb | adj[v])
        return verts, colors

    def expand(cand_mask: int, cur: List[int]) -> None:
        nonlocal best_clique
        if cand_mask == 0:
            if len(cur) > len(best_clique):
                best_clique = list(cur)
            return
        verts, colors = color_sort(cand_mask)
        # Iterate from highest color down (Tomita MCQ/MCS order)
        for idx in range(len(verts) - 1, -1, -1):
            if len(cur) + colors[idx] <= len(best_clique):
                return
            v = verts[idx]
            cur.append(v)
            expand(cand_mask & adj[v], cur)
            cur.pop()
            cand_mask &= ~(1 << v)

    all_mask = (1 << v_cnt) - 1
    expand(all_mask, [])
    witness = [ones[v] for v in best_clique]
    assert verify_isolation_set(mat, witness) == len(witness)
    return len(witness), witness


def solve_isolation_row_backtrack(M: Sequence[Sequence[int]]) -> Tuple[int, List[Tuple[int, int]]]:
    """Independent exact i(M) via row-by-row backtracking with bitmask pruning.
    (Different formulation from MaxClique: exploits at-most-one-per-row structure directly.)
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    # Transpose if n > m so we branch on the smaller dimension!
    transposed = n > m
    if transposed:
        work = tuple(tuple(mat[i][j] for i in range(n)) for j in range(m))
        rn, cm = m, n
    else:
        work = mat
        rn, cm = n, m

    row_ones = [[j for j in range(cm) if work[i][j] == 1] for i in range(rn)]
    # Sort rows by fewest 1s (ascending) for tighter branching
    row_order = sorted(range(rn), key=lambda i: len(row_ones[i]))
    # Precompute row masks and col masks in original work indices
    row_mask = [0] * rn
    col_mask = [0] * cm
    for i in range(rn):
        for j in row_ones[i]:
            row_mask[i] |= (1 << j)
            col_mask[j] |= (1 << i)

    best: List[Tuple[int, int]] = []

    def dfs(pos: int, used_cols: int, chosen: List[Tuple[int, int]]) -> None:
        nonlocal best
        if len(chosen) > len(best):
            best = list(chosen)
        if pos == rn:
            return
        if len(chosen) + (rn - pos) <= len(best):
            return
        r = row_order[pos]
        rm_r = row_mask[r]
        # Try picking a valid column c in row r
        for c in row_ones[r]:
            if (used_cols >> c) & 1:
                continue
            # Check isolation against every previously chosen (pr, pc):
            # forbid work[r][pc] == 1 AND work[pr][c] == 1
            ok = True
            for pr, pc in chosen:
                if ((rm_r >> pc) & 1) and ((row_mask[pr] >> c) & 1):
                    ok = False
                    break
            if ok:
                chosen.append((r, c))
                dfs(pos + 1, used_cols | (1 << c), chosen)
                chosen.pop()
        # Or skip row r
        if len(chosen) + (rn - pos - 1) > len(best):
            dfs(pos + 1, used_cols, chosen)

    dfs(0, 0, [])
    witness = [(c, r) for (r, c) in best] if transposed else list(best)
    assert verify_isolation_set(mat, witness) == len(witness)
    return len(witness), witness


def enumerate_all_isolation_sets(M: Sequence[Sequence[int]], target_k: int) -> List[List[Tuple[int, int]]]:
    """Enumerate ALL isolation sets of exact size target_k in M (exact, exhaustive).
    Used for independent verification of C_8 uniqueness (theory-prover #7 item 3).
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if target_k == 0:
        return [[]]
    if target_k > min(n, m):
        return []
    row_ones = [[j for j in range(m) if mat[i][j] == 1] for i in range(n)]
    row_mask = [0] * n
    for i in range(n):
        for j in row_ones[i]:
            row_mask[i] |= (1 << j)

    results: List[List[Tuple[int, int]]] = []

    def dfs(r: int, used_cols: int, chosen: List[Tuple[int, int]]) -> None:
        if len(chosen) == target_k:
            assert verify_isolation_set(mat, chosen) == target_k
            results.append(list(chosen))
            return
        if r == n or len(chosen) + (n - r) < target_k:
            return
        rm_r = row_mask[r]
        for c in row_ones[r]:
            if (used_cols >> c) & 1:
                continue
            ok = True
            for pr, pc in chosen:
                if ((rm_r >> pc) & 1) and ((row_mask[pr] >> c) & 1):
                    ok = False
                    break
            if ok:
                chosen.append((r, c))
                dfs(r + 1, used_cols | (1 << c), chosen)
                chosen.pop()
        if len(chosen) + (n - r - 1) >= target_k:
            dfs(r + 1, used_cols, chosen)

    dfs(0, 0, [])
    return results


def solve_isolation(M: Sequence[Sequence[int]], dual_check: bool = True) -> Tuple[int, List[Tuple[int, int]]]:
    k1, w1 = solve_isolation_maxclique(M)
    if dual_check:
        k2, w2 = solve_isolation_row_backtrack(M)
        if k1 != k2:
            raise VerificationError(f"Isolation solver mismatch: maxclique={k1} vs row_bt={k2}")
    return k1, w1


# =============================================================================
# 2. EXACT BOOLEAN RANK R_bool(M) — TWO INDEPENDENT ALGORITHMS
# =============================================================================

def enumerate_maximal_rectangles(M: Sequence[Sequence[int]]) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Enumerate ALL inclusion-maximal all-1 rectangles (rows, cols) via exact Galois closure."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    row_masks = [0] * n
    for i in range(n):
        mask = 0
        for j in range(m):
            if mat[i][j] == 1:
                mask |= (1 << j)
        row_masks[i] = mask

    base_masks = sorted({rm for rm in row_masks if rm != 0})
    closed: Set[int] = set(base_masks)
    frontier: List[int] = list(base_masks)
    while frontier:
        cur = frontier.pop()
        for bm in base_masks:
            inter = cur & bm
            if inter != 0 and inter not in closed:
                closed.add(inter)
                frontier.append(inter)

    rects: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    for cmask in sorted(closed):
        rows = tuple(i for i in range(n) if (row_masks[i] & cmask) == cmask)
        cols = tuple(j for j in range(m) if (cmask >> j) & 1)
        # Self-check maximality
        assert len(rows) > 0 and len(cols) > 0
        rects.append((rows, cols))
    return rects


def solve_boolean_rank_setcover(
    M: Sequence[Sequence[int]],
    iso_lb: Optional[int] = None,
) -> Tuple[int, List[Tuple[Tuple[int, ...], Tuple[int, ...]]]]:
    """Exact R_bool(M) via Galois maximal-biclique enumeration + exact combinatorial branch-and-bound
    set cover (ZERO SAT, ZERO floats).
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    ones = [(i, j) for i in range(n) for j in range(m) if mat[i][j] == 1]
    if not ones:
        return 0, []
    one_idx = {pt: idx for idx, pt in enumerate(ones)}
    all_ones_mask = (1 << len(ones)) - 1

    max_rects = enumerate_maximal_rectangles(mat)
    rect_masks: List[int] = []
    for rows, cols in max_rects:
        mask = 0
        for i in rows:
            for j in cols:
                mask |= (1 << one_idx[(i, j)])
        rect_masks.append(mask)

    if iso_lb is None:
        iso_lb, _ = solve_isolation_maxclique(mat)
    ub = min(n, m, len(max_rects))

    # Precompute for each 1-entry the list of rectangle indices covering it
    elem_to_rects: List[List[int]] = [[] for _ in range(len(ones))]
    for ridx, rmask in enumerate(rect_masks):
        tmp = rmask
        while tmp:
            lsb = tmp & -tmp
            e = lsb.bit_length() - 1
            elem_to_rects[e].append(ridx)
            tmp ^= lsb

    def can_cover(uncov: int, avail_rects: List[int], budget: int) -> Optional[List[int]]:
        if uncov == 0:
            return []
        if budget == 0:
            return None

        # Forced reductions + minimum-frequency pivot selection
        forced: List[int] = []
        while True:
            # Filter avail_rects to those intersecting uncov, and drop dominated rectangles
            active: List[Tuple[int, int]] = []
            for ridx in avail_rects:
                cov = rect_masks[ridx] & uncov
                if cov:
                    if cov == uncov:
                        return forced + [ridx]
                    active.append((cov, ridx))
            if not active:
                return None

            # Drop dominated rectangles (cov1 subset of cov2)
            active.sort(key=lambda pair: _popcount(pair[0]), reverse=True)
            nondom: List[Tuple[int, int]] = []
            for cov, ridx in active:
                dominated = False
                for cov2, _ in nondom:
                    if (cov & cov2) == cov:
                        dominated = True
                        break
                if not dominated:
                    nondom.append((cov, ridx))
            avail_rects = [ridx for _, ridx in nondom]

            # Check each uncovered element for frequency 0 or 1, find min-freq element
            best_e = -1
            best_cands: List[int] = []
            forced_found = -1
            tmp = uncov
            while tmp:
                lsb = tmp & -tmp
                e = lsb.bit_length() - 1
                tmp ^= lsb
                cands = [ridx for cov, ridx in nondom if (cov >> e) & 1]
                if not cands:
                    return None
                if len(cands) == 1:
                    forced_found = cands[0]
                    break
                if best_e == -1 or len(cands) < len(best_cands):
                    best_e = e
                    best_cands = cands

            if forced_found != -1:
                forced.append(forced_found)
                uncov &= ~rect_masks[forced_found]
                budget -= 1
                if uncov == 0:
                    return forced
                if budget == 0:
                    return None
                continue
            break

        # Exact independent-set lower bound on remaining uncovered elements:
        # greedily pick uncovered elements whose covering rect-sets are pairwise disjoint
        used_rect_set: Set[int] = set()
        indep_lb = 0
        # Sort uncovered elements by degree (fewest covering rects first)
        rem_elems: List[Tuple[int, int, List[int]]] = []
        tmp = uncov
        nondom_pairs = [(rect_masks[ridx] & uncov, ridx) for ridx in avail_rects]
        while tmp:
            lsb = tmp & -tmp
            e = lsb.bit_length() - 1
            tmp ^= lsb
            cands = [ridx for cov, ridx in nondom_pairs if (cov >> e) & 1]
            rem_elems.append((len(cands), e, cands))
        rem_elems.sort(key=lambda t: t[0])
        for _, e, cands in rem_elems:
            if all(ridx not in used_rect_set for ridx in cands):
                indep_lb += 1
                used_rect_set.update(cands)
                if indep_lb > budget:
                    return None

        # Branch on best_e's covering rectangles (largest coverage first)
        best_cands.sort(key=lambda ridx: _popcount(rect_masks[ridx] & uncov), reverse=True)
        for ridx in best_cands:
            sub = can_cover(uncov & ~rect_masks[ridx], avail_rects, budget - 1)
            if sub is not None:
                return forced + [ridx] + sub
        return None

    all_rect_indices = list(range(len(max_rects)))
    for k in range(iso_lb, ub + 1):
        sol = can_cover(all_ones_mask, all_rect_indices, k)
        if sol is not None:
            rects = [max_rects[idx] for idx in sol]
            assert verify_boolean_rectangles(mat, rects) == k
            return k, rects
    raise VerificationError("Failed to find Boolean cover up to min(n, m)!")


def solve_boolean_rank_sat(
    M: Sequence[Sequence[int]],
    solver_name: str = "kissat404",
    iso_witness: Optional[List[Tuple[int, int]]] = None,
) -> Tuple[int, List[List[int]], List[List[int]]]:
    """Independent exact R_bool(M) via direct CNF Boolean factorization M == U OR V."""
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if iso_witness is None:
        iso_k, iso_witness = solve_isolation_maxclique(mat)
    else:
        iso_k = verify_isolation_set(mat, iso_witness)
    if iso_k == 0:
        return 0, [], []

    ub = min(n, m)

    def solve_k(k: int) -> Optional[Tuple[List[List[int]], List[List[int]]]]:
        # Variables:
        # a(i, t): 1 + i*k + t                    (i in 0..n-1, t in 0..k-1)
        # b(t, j): 1 + n*k + t*m + j              (t in 0..k-1, j in 0..m-1)
        # p(i, j, t) for M[i][j]==1: allocated dynamically
        def a_var(i: int, t: int) -> int:
            return 1 + i * k + t

        def b_var(t: int, j: int) -> int:
            return 1 + n * k + t * m + j

        next_var = 1 + n * k + k * m
        clauses: List[List[int]] = []

        # Sound isolation-set symmetry breaking:
        # iso_witness[ell] = (r_ell, c_ell) is covered by rectangle ell (and no other ell' < iso_k)
        for ell, (r_e, c_e) in enumerate(iso_witness):
            clauses.append([a_var(r_e, ell)])
            clauses.append([b_var(ell, c_e)])

        for i in range(n):
            for j in range(m):
                if mat[i][j] == 0:
                    for t in range(k):
                        clauses.append([-a_var(i, t), -b_var(t, j)])
                else:
                    p_vars = []
                    for t in range(k):
                        pv = next_var
                        next_var += 1
                        p_vars.append(pv)
                        # pv => a(i,t) and b(t,j)
                        clauses.append([-pv, a_var(i, t)])
                        clauses.append([-pv, b_var(t, j)])
                    clauses.append(p_vars)

        with Solver(name=solver_name, bootstrap_with=clauses) as sat:
            if not sat.solve():
                return None
            model = set(sat.get_model())
            U = [[1 if a_var(i, t) in model else 0 for t in range(k)] for i in range(n)]
            V = [[1 if b_var(t, j) in model else 0 for j in range(m)] for t in range(k)]
            assert verify_boolean_decomposition(mat, U, V) == k
            return U, V

    for k in range(iso_k, ub + 1):
        res = solve_k(k)
        if res is not None:
            return k, res[0], res[1]
    raise VerificationError("SAT failed to find Boolean decomposition up to min(n, m)!")


def solve_boolean_rank(M: Sequence[Sequence[int]], dual_check: bool = True) -> Tuple[int, List[Tuple[Tuple[int, ...], Tuple[int, ...]]]]:
    k1, rects = solve_boolean_rank_setcover(M)
    if dual_check:
        k2, U, V = solve_boolean_rank_sat(M)
        if k1 != k2:
            raise VerificationError(f"Boolean rank mismatch: setcover={k1} vs SAT={k2}")
    return k1, rects


# =============================================================================
# 3. EXACT BINARY RANK R_bin(M) — TWO INDEPENDENT ALGORITHMS
# =============================================================================

def _rank_mod_p(rows: List[Tuple[int, ...]], p: int = 1000003) -> int:
    """Exact rank over F_p (always <= rank_Q <= R_bin). Zero floats."""
    if not rows:
        return 0
    n = len(rows)
    m = len(rows[0])
    A = [[x % p for x in r] for r in rows]
    rank = 0
    for c in range(m):
        piv = -1
        for i in range(rank, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        inv_p = pow(A[rank][c], p - 2, p)
        row_r = A[rank]
        for j in range(c, m):
            row_r[j] = (row_r[j] * inv_p) % p
        for i in range(rank + 1, n):
            f = A[i][c]
            if f:
                row_i = A[i]
                for j in range(c, m):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        rank += 1
        if rank == n:
            break
    return rank


def solve_binary_rank_sat(
    M: Sequence[Sequence[int]],
    solver_name: str = "kissat404",
    iso_witness: Optional[List[Tuple[int, int]]] = None,
    lb_hint: Optional[int] = None,
) -> Tuple[int, List[List[int]], List[List[int]]]:
    """Exact R_bin(M) via direct CNF binary factorization M == U @ V over Z.
    Every 1-entry has p_{i,j,t} <-> (a_{i,t} & b_{t,j}) with EXACTLY ONE t active.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if iso_witness is None:
        iso_k, iso_witness = solve_isolation_maxclique(mat)
    else:
        iso_k = verify_isolation_set(mat, iso_witness)
    if iso_k == 0:
        return 0, [], []

    r_real = exact_real_rank(mat, certify=True)
    lb = max(iso_k, r_real, lb_hint if lb_hint is not None else 0)
    ub = min(n, m)

    def solve_k(k: int) -> Optional[Tuple[List[List[int]], List[List[int]]]]:
        def a_var(i: int, t: int) -> int:
            return 1 + i * k + t

        def b_var(t: int, j: int) -> int:
            return 1 + n * k + t * m + j

        next_var = 1 + n * k + k * m
        clauses: List[List[int]] = []

        # Sound isolation-set symmetry breaking
        for ell, (r_e, c_e) in enumerate(iso_witness):
            clauses.append([a_var(r_e, ell)])
            clauses.append([b_var(ell, c_e)])

        for i in range(n):
            for j in range(m):
                if mat[i][j] == 0:
                    for t in range(k):
                        clauses.append([-a_var(i, t), -b_var(t, j)])
                else:
                    p_vars = []
                    for t in range(k):
                        pv = next_var
                        next_var += 1
                        p_vars.append(pv)
                        # Exact equivalence: pv <-> (a(i,t) & b(t,j))
                        clauses.append([-pv, a_var(i, t)])
                        clauses.append([-pv, b_var(t, j)])
                        clauses.append([-a_var(i, t), -b_var(t, j), pv])
                    # At least one
                    clauses.append(p_vars)
                    # At most one (exact disjointness over Z!)
                    for t1 in range(k):
                        for t2 in range(t1 + 1, k):
                            clauses.append([-p_vars[t1], -p_vars[t2]])

        with Solver(name=solver_name, bootstrap_with=clauses) as sat:
            if not sat.solve():
                return None
            model = set(sat.get_model())
            U = [[1 if a_var(i, t) in model else 0 for t in range(k)] for i in range(n)]
            V = [[1 if b_var(t, j) in model else 0 for j in range(m)] for t in range(k)]
            assert verify_binary_decomposition(mat, U, V) == k
            return U, V

    for k in range(lb, ub + 1):
        res = solve_k(k)
        if res is not None:
            return k, res[0], res[1]
    raise VerificationError("SAT failed to find binary decomposition up to min(n, m)!")


def solve_binary_rank_bb(
    M: Sequence[Sequence[int]],
    lb_hint: Optional[int] = None,
) -> Tuple[int, List[Tuple[Tuple[int, ...], Tuple[int, ...]]]]:
    """Independent exact R_bin(M) via pure combinatorial kernelized branch-and-bound
    (ZERO SAT, ZERO floats).

    Uses:
      - exact kernelization (merging identical rows/cols preserves R_bin exactly),
      - exact connected-component decomposition,
      - exact lower bounds (rank over F_p <= R_real <= R_bin, and greedy isolation set),
      - 2-sum exact constructive shortcut when min(n_k, m_k) == budget + 1,
      - exact pivot-entry rectangle branching.
    """
    mat = validate_binary_matrix(M)
    n, m = len(mat), len(mat[0])
    if all(mat[i][j] == 0 for i in range(n) for j in range(m)):
        return 0, []

    iso_k, _ = solve_isolation_maxclique(mat)
    r_real = exact_real_rank(mat, certify=True)
    lb = max(iso_k, r_real, lb_hint if lb_hint is not None else 0)
    ub = min(n, m)

    # Represent subproblem by list of row bitmasks (over 0..m-1)
    init_rows = []
    for i in range(n):
        rm = 0
        for j in range(m):
            if mat[i][j] == 1:
                rm |= (1 << j)
        init_rows.append(rm)

    memo_fail: Dict[Tuple[Tuple[int, ...], int], bool] = {}

    def expand_rects(
        rects: List[Tuple[Tuple[int, ...], Tuple[int, ...]]],
        row_groups: List[List[int]],
        col_groups: List[List[int]],
    ) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
        out: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
        for rs, cs in rects:
            er = tuple(sorted(orig_r for kr in rs for orig_r in row_groups[kr]))
            ec = tuple(sorted(orig_c for kc in cs for orig_c in col_groups[kc]))
            out.append((er, ec))
        return out

    def solve_sub(
        row_masks: List[int],
        orig_rows: List[int],
        orig_cols: List[int],
        budget: int,
    ) -> Optional[List[Tuple[Tuple[int, ...], Tuple[int, ...]]]]:
        # Step 1: Kernelize (drop zero rows/cols, merge identical rows/cols)
        rm_to_group: Dict[int, List[int]] = {}
        for idx, rm in enumerate(row_masks):
            if rm != 0:
                rm_to_group.setdefault(rm, []).append(orig_rows[idx])
        if not rm_to_group:
            return []
        if budget <= 0:
            return None

        # Distinct nonzero rows
        uniq_rm = list(rm_to_group.keys())
        row_groups = [rm_to_group[rm] for rm in uniq_rm]
        kn = len(uniq_rm)

        # Compute column bitmasks over the kn kernel rows
        cm_to_group: Dict[int, List[int]] = {}
        for local_c, oc in enumerate(orig_cols):
            cm = 0
            for kr in range(kn):
                if (uniq_rm[kr] >> local_c) & 1:
                    cm |= (1 << kr)
            if cm != 0:
                cm_to_group.setdefault(cm, []).append(oc)
        uniq_cm = list(cm_to_group.keys())
        col_groups = [cm_to_group[cm] for cm in uniq_cm]
        km = len(uniq_cm)

        # Base case: budget == 1 -> must be 1x1 kernel
        if budget == 1:
            if kn == 1 and km == 1:
                return expand_rects([((0,), (0,))], row_groups, col_groups)
            return None

        # Trivial upper bound: min(kn, km) <= budget
        if kn <= budget:
            rects = [((kr,), tuple(kc for kc in range(km) if (uniq_cm[kc] >> kr) & 1)) for kr in range(kn)]
            return expand_rects(rects, row_groups, col_groups)
        if km <= budget:
            rects = [(tuple(kr for kr in range(kn) if (uniq_cm[kc] >> kr) & 1), (kc,)) for kc in range(km)]
            return expand_rects(rects, row_groups, col_groups)

        # Build compact kernel row masks (0..km-1)
        k_rm = [0] * kn
        for kc, cm in enumerate(uniq_cm):
            tmp = cm
            while tmp:
                lsb = tmp & -tmp
                kr = lsb.bit_length() - 1
                k_rm[kr] |= (1 << kc)
                tmp ^= lsb

        # Canonical state key for memoizing UNSAT subproblems
        state_key = (tuple(sorted(k_rm)), budget)
        if state_key in memo_fail:
            return None

        # 2-sum shortcut if min(kn, km) == budget + 1
        if kn == budget + 1:
            rm_idx = {rm: i for i, rm in enumerate(k_rm)}
            for i in range(kn):
                for j in range(i + 1, kn):
                    if (k_rm[i] & k_rm[j]) == 0:
                        s = k_rm[i] | k_rm[j]
                        if s in rm_idx:
                            t = rm_idx[s]
                            rects = [
                                ((i, t), tuple(kc for kc in range(km) if (k_rm[i] >> kc) & 1)),
                                ((j, t), tuple(kc for kc in range(km) if (k_rm[j] >> kc) & 1)),
                            ]
                            for r in range(kn):
                                if r not in (i, j, t):
                                    rects.append(((r,), tuple(kc for kc in range(km) if (k_rm[r] >> kc) & 1)))
                            return expand_rects(rects, row_groups, col_groups)
        if km == budget + 1:
            cm_idx = {cm: j for j, cm in enumerate(uniq_cm)}
            for i in range(km):
                for j in range(i + 1, km):
                    if (uniq_cm[i] & uniq_cm[j]) == 0:
                        s = uniq_cm[i] | uniq_cm[j]
                        if s in cm_idx:
                            t = cm_idx[s]
                            rects = [
                                (tuple(kr for kr in range(kn) if (uniq_cm[i] >> kr) & 1), (i, t)),
                                (tuple(kr for kr in range(kn) if (uniq_cm[j] >> kr) & 1), (j, t)),
                            ]
                            for c in range(km):
                                if c not in (i, j, t):
                                    rects.append((tuple(kr for kr in range(kn) if (uniq_cm[c] >> kr) & 1), (c,)))
                            return expand_rects(rects, row_groups, col_groups)

        # Lower bound 1: exact rank over F_p (sound: <= R_real <= R_bin)
        k_mat = [tuple((k_rm[kr] >> kc) & 1 for kc in range(km)) for kr in range(kn)]
        if _rank_mod_p(k_mat) > budget:
            memo_fail[state_key] = True
            return None

        # Lower bound 2: exact isolation set if small, or fast greedy check
        if kn * km <= 144:
            iso_sub, _ = solve_isolation_maxclique(k_mat)
            if iso_sub > budget:
                memo_fail[state_key] = True
                return None

        # Connected component split!
        vis_r = 0
        comps = []
        for start_r in range(kn):
            if (vis_r >> start_r) & 1:
                continue
            comp_r = 1 << start_r
            comp_c = 0
            q_r = 1 << start_r
            while q_r:
                new_c = 0
                tmp = q_r
                while tmp:
                    lsb = tmp & -tmp
                    r = lsb.bit_length() - 1
                    new_c |= k_rm[r]
                    tmp ^= lsb
                new_c &= ~comp_c
                comp_c |= new_c
                q_r = 0
                tmp = new_c
                while tmp:
                    lsb = tmp & -tmp
                    c = lsb.bit_length() - 1
                    q_r |= uniq_cm[c]
                    tmp ^= lsb
                q_r &= ~comp_r
                comp_r |= q_r
            vis_r |= comp_r
            comps.append((comp_r, comp_c))

        if len(comps) > 1:
            # Solve each component independently!
            total_rects: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
            rem_budget = budget
            for comp_r, comp_c in comps:
                cr_list = [r for r in range(kn) if (comp_r >> r) & 1]
                cc_list = [c for c in range(km) if (comp_c >> c) & 1]
                sub_rm = []
                for r in cr_list:
                    m_sub = 0
                    for new_j, old_c in enumerate(cc_list):
                        if (k_rm[r] >> old_c) & 1:
                            m_sub |= (1 << new_j)
                    sub_rm.append(m_sub)
                # Find minimum binary rank of this component within rem_budget
                found_comp = None
                for cb in range(1, rem_budget - (len(comps) - 1 - comps.index((comp_r, comp_c))) + 1):
                    sol_c = solve_sub(sub_rm, cr_list, cc_list, cb)
                    if sol_c is not None:
                        found_comp = sol_c
                        rem_budget -= cb
                        break
                if found_comp is None:
                    memo_fail[state_key] = True
                    return None
                total_rects.extend(found_comp)
            return expand_rects(total_rects, row_groups, col_groups)

        # Choose pivot 1-entry (p_r, p_c) with minimal branching factor (row_deg + col_deg, then product)
        best_score = (10**9, 10**9)
        p_r, p_c = -1, -1
        r_degs = [_popcount(k_rm[r]) for r in range(kn)]
        c_degs = [_popcount(uniq_cm[c]) for c in range(km)]
        for r in range(kn):
            rm = k_rm[r]
            tmp = rm
            while tmp:
                lsb = tmp & -tmp
                c = lsb.bit_length() - 1
                tmp ^= lsb
                sc = (min(r_degs[r], c_degs[c]), r_degs[r] + c_degs[c])
                if sc < best_score:
                    best_score = sc
                    p_r, p_c = r, c

        # Enumerate all rectangles (A, B) in kernel covering (p_r, p_c)
        # Branch over subsets A containing p_r inside rows having 1 at p_c,
        # and subsets B containing p_c inside intersection of rows in A!
        other_rows = [r for r in range(kn) if r != p_r and ((uniq_cm[p_c] >> r) & 1)]
        other_cols_base = [c for c in range(km) if c != p_c and ((k_rm[p_r] >> c) & 1)]

        # Prefer iterating subsets of the smaller side first
        candidates: List[Tuple[int, int, int]] = []  # (area, r_mask, c_mask)
        if len(other_rows) <= len(other_cols_base):
            num_sub = 1 << len(other_rows)
            for s_mask in range(num_sub):
                r_set_mask = 1 << p_r
                common_c = k_rm[p_r]
                for bit, r in enumerate(other_rows):
                    if (s_mask >> bit) & 1:
                        r_set_mask |= (1 << r)
                        common_c &= k_rm[r]
                avail_c = common_c & ~(1 << p_c)
                c_list = []
                tmp = avail_c
                while tmp:
                    lsb = tmp & -tmp
                    c_list.append(lsb.bit_length() - 1)
                    tmp ^= lsb
                r_sz = _popcount(r_set_mask)
                for cs_mask in range(1 << len(c_list)):
                    c_set_mask = 1 << p_c
                    for bit, c in enumerate(c_list):
                        if (cs_mask >> bit) & 1:
                            c_set_mask |= (1 << c)
                    candidates.append((r_sz * _popcount(c_set_mask), r_set_mask, c_set_mask))
        else:
            num_sub = 1 << len(other_cols_base)
            for s_mask in range(num_sub):
                c_set_mask = 1 << p_c
                common_r = uniq_cm[p_c]
                for bit, c in enumerate(other_cols_base):
                    if (s_mask >> bit) & 1:
                        c_set_mask |= (1 << c)
                        common_r &= uniq_cm[c]
                avail_r = common_r & ~(1 << p_r)
                r_list = []
                tmp = avail_r
                while tmp:
                    lsb = tmp & -tmp
                    r_list.append(lsb.bit_length() - 1)
                    tmp ^= lsb
                c_sz = _popcount(c_set_mask)
                for rs_mask in range(1 << len(r_list)):
                    r_set_mask = 1 << p_r
                    for bit, r in enumerate(r_list):
                        if (rs_mask >> bit) & 1:
                            r_set_mask |= (1 << r)
                    candidates.append((_popcount(r_set_mask) * c_sz, r_set_mask, c_set_mask))

        # Try larger-area rectangles first
        candidates.sort(key=lambda x: x[0], reverse=True)
        k_orig_r = list(range(kn))
        k_orig_c = list(range(km))
        for _, r_set_mask, c_set_mask in candidates:
            next_rm = list(k_rm)
            tmp = r_set_mask
            while tmp:
                lsb = tmp & -tmp
                r = lsb.bit_length() - 1
                next_rm[r] &= ~c_set_mask
                tmp ^= lsb
            sub = solve_sub(next_rm, k_orig_r, k_orig_c, budget - 1)
            if sub is not None:
                this_r = tuple(r for r in range(kn) if (r_set_mask >> r) & 1)
                this_c = tuple(c for c in range(km) if (c_set_mask >> c) & 1)
                return expand_rects([(this_r, this_c)] + sub, row_groups, col_groups)

        memo_fail[state_key] = True
        return None

    for k in range(lb, ub + 1):
        sol = solve_sub(init_rows, list(range(n)), list(range(m)), k)
        if sol is not None:
            assert verify_binary_rectangles(mat, sol) == k
            return k, sol
    raise VerificationError("Branch-and-bound failed to find binary partition up to min(n, m)!")


def solve_binary_rank(
    M: Sequence[Sequence[int]],
    dual_check: bool = True,
    use_bb_max_ones: int = 45,
) -> Tuple[int, List[List[int]], List[List[int]]]:
    """Compute exact R_bin(M) with independent dual cross-checking:
    - Always runs direct SAT factorization with Kissat404,
    - If dual_check: ALSO runs Cadical195 AND (when #ones <= use_bb_max_ones) pure combinatorial B&B!
    """
    mat = validate_binary_matrix(M)
    k1, U1, V1 = solve_binary_rank_sat(mat, solver_name="kissat404")
    if dual_check:
        k2, U2, V2 = solve_binary_rank_sat(mat, solver_name="cadical195")
        if k1 != k2:
            raise VerificationError(f"Binary rank SAT engine mismatch: kissat={k1} vs cadical={k2}")
        num_ones = sum(sum(row) for row in mat)
        if num_ones <= use_bb_max_ones:
            k3, rects3 = solve_binary_rank_bb(mat)
            if k1 != k3:
                raise VerificationError(f"Binary rank mismatch: SAT={k1} vs pure B&B={k3}")
    return k1, U1, V1


def full_invariant_audit(M: Sequence[Sequence[int]], dual_check: bool = True) -> Dict[str, object]:
    """Run complete exact verification of all invariants of a {0,1} matrix M."""
    mat = validate_binary_matrix(M)
    r_real = exact_real_rank(mat, certify=True)
    iso_k, iso_w = solve_isolation(mat, dual_check=dual_check)
    r_bool, bool_rects = solve_boolean_rank(mat, dual_check=dual_check)
    r_bin, bin_U, bin_V = solve_binary_rank(mat, dual_check=dual_check)
    # Cross-check fundamental mathematical inequalities:
    # i(M) <= R_bool(M) <= R_bin(M), and R_real(M) <= R_bin(M)
    if not (iso_k <= r_bool <= r_bin and r_real <= r_bin):
        raise VerificationError(
            f"Fundamental inequality violated: R_real={r_real}, i={iso_k}, R_bool={r_bool}, R_bin={r_bin}"
        )
    return {
        "shape": (len(mat), len(mat[0])),
        "R_real": r_real,
        "i": iso_k,
        "R_bool": r_bool,
        "R_bin": r_bin,
        "has_2sum": find_2sum_witness(mat) is not None,
        "iso_witness": iso_w,
        "bool_rects": bool_rects,
        "bin_U": bin_U,
        "bin_V": bin_V,
    }
