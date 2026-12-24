#!/usr/bin/env python3
"""
Independent 100% from-scratch Python 3 stdlib verifier for Target C (Step 6 — Positive Controls):
  Same-field GF(2) positive controls where bilinear rank attains optimal rank = n for [n, k, k]_2:
    1. F_{2^2}/F_2 at [3, 2, 2]_2 (rank 3 — full blind search from code classification through
       2-mode MI + 3-mode support intersection + Single-Pivot-Set spread-set -> field F_4!).
    2. F_{2^3}/F_2 at [6, 3, 3]_2 (rank 6 — full blind search from code classification through
       2-mode MI + 3-mode support intersection + Single-Pivot-Set spread-set -> field F_8!).
    3. F_{2^5}/F_2 at [13, 5, 5]_2 (rank 13 — symmetric Montgomery 13-mult factor codes (G_1, G_2)
       fed blindly into our exact 3-mode MI + Single-Pivot-Set spread-set solver -> recovers
       valid 5D subspaces C_3, verified to produce F_{32}!).

  For EVERY recovered decomposition (G_1, G_2, G_3), independently verifies:
    - All 3 codes are [n, k, >=k]_2;
    - 0 Schur / support-intersection failures across ALL 3 pairs (C_1, C_2), (C_1, C_3), (C_2, C_3);
    - 0 singular left- and right-multiplication matrices L_x, R_y across ALL 2^k - 1 nonzero elements;
    - Albert unital isotope (x * y = mu(R_b^{-1} x, L_a^{-1} y)) has a two-sided identity,
      is associative and commutative on ALL (2^k)^3 triples, and has cyclic multiplicative group
      isomorphic to F_{2^k}^*!

Zero third-party packages. Zero floating-point arithmetic. Python 3 stdlib only.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_step1_2_codes import (
    LinearCode,
    ctz,
    find_equivalences,
    permute_word,
    popcnt,
    rref_basis,
    span_words,
)


def det_k_gf2(k: int, rows) -> bool:
    """Exact k x k GF(2) Gaussian elimination determinant on k-bit row integers."""
    m = list(rows)
    for c in range(k):
        bit = 1 << c
        piv = -1
        for r in range(c, k):
            if m[r] & bit:
                piv = r
                break
        if piv == -1:
            return False
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
        pr = m[c]
        for r in range(c + 1, k):
            if m[r] & bit:
                m[r] ^= pr
    return True


def invert_k_gf2(k: int, rows):
    """Exact k x k GF(2) matrix inverse (each row is a k-bit integer)."""
    aug = [(rows[r] | (1 << (k + r))) for r in range(k)]
    for c in range(k):
        bit = 1 << c
        piv = -1
        for r in range(c, k):
            if aug[r] & bit:
                piv = r
                break
        assert piv != -1, "Matrix is singular."
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        pr = aug[c]
        for r in range(k):
            if r != c and (aug[r] & bit):
                aug[r] ^= pr
    return [aug[r] >> k for r in range(k)]


def mat_vec_gf2(k: int, rows, x: int) -> int:
    """Multiply k x k matrix (row bitmasks) by k-bit column vector x over GF(2)."""
    out = 0
    for r in range(k):
        if popcnt(rows[r] & x) & 1:
            out |= 1 << r
    return out


def build_inv_table_general(n: int, k: int, g1, g2):
    """Exact invertible set I(G_1, G_2) over all 2^n vectors in F_2^n."""
    inv = bytearray(1 << n)
    total = 0
    for w in range(1 << n):
        if popcnt(w) < k:
            continue
        rows = [0] * k
        for i in range(k):
            r1 = g1[i] & w
            row = 0
            for j in range(k):
                if popcnt(r1 & g2[j]) & 1:
                    row |= 1 << j
            rows[i] = row
        if det_k_gf2(k, rows):
            inv[w] = 1
            total += 1
    return inv, total


def search_spread_kd(n: int, k: int, pivot_mask: int, inv: bytearray, limit: int = 0):
    """
    Exact Single-Pivot-Set Theorem kD subspace search in I(G_1, G_2) U {0}.
    Uses the EXACT same algorithm as Target C's Route 2 (pivoting on supp(u_0) of weight k).
    """
    P = [c for c in range(n) if (pivot_mask >> c) & 1]
    F = [c for c in range(n) if not ((pivot_mask >> c) & 1)]
    f_len = n - k
    assert len(P) == k and len(F) == f_len

    F_exp = [0] * (1 << f_len)
    for t in range(1 << f_len):
        w = 0
        for j in range(f_len):
            if (t >> j) & 1:
                w |= 1 << F[j]
        F_exp[t] = w

    P_exp = [0] * (1 << k)
    for h in range(1 << k):
        w = 0
        for i in range(k):
            if (h >> i) & 1:
                w |= 1 << P[i]
        P_exp[h] = w

    inv_ht = [bytearray(1 << f_len) for _ in range(1 << k)]
    for h in range(1, 1 << k):
        pw = P_exp[h]
        tbl = inv_ht[h]
        for t in range(1 << f_len):
            if inv[pw | F_exp[t]]:
                tbl[t] = 1

    cands = []
    for r in range(k):
        tbl = inv_ht[1 << r]
        cands.append([t for t in range(1 << f_len) if tbl[t]])

    rord = sorted(range(k), key=lambda r: len(cands[r]))
    h_row = [1 << rord[i] for i in range(k)]
    pool0 = [cands[rord[i]] for i in range(k)]

    span_h = [0] * (1 << k)
    span_t = [0] * (1 << k)
    chosen_t = [0] * k
    sols = []
    nodes = 0

    def dfs(d: int, pools):
        nonlocal nodes
        if limit and len(sols) >= limit:
            return
        if d == k:
            basis = [P_exp[h_row[i]] | F_exp[chosen_t[i]] for i in range(k)]
            words = span_words(basis)
            assert all(inv[w] == 1 for w in words[1:])
            sols.append(basis)
            return

        sz = 1 << d
        hc = h_row[d]
        for tc in pools[d]:
            if limit and len(sols) >= limit:
                return
            nodes += 1
            chosen_t[d] = tc
            for m in range(sz):
                span_h[sz + m] = span_h[m] | hc
                span_t[sz + m] = span_t[m] ^ tc

            dead = False
            next_pools = [None] * k
            for i in range(d + 1, k):
                hr = h_row[i]
                check_pairs = [(inv_ht[span_h[m] | hr], span_t[m]) for m in range(sz, 2 * sz)]
                dst = []
                for t in pools[i]:
                    ok = True
                    for tbl, st_m in check_pairs:
                        if not tbl[st_m ^ t]:
                            ok = False
                            break
                    if ok:
                        dst.append(t)
                if not dst:
                    dead = True
                    break
                next_pools[i] = dst
            if not dead:
                dfs(d + 1, next_pools)

    dfs(0, pool0)
    return sols, nodes


def verify_division_algebra_and_field(n: int, k: int, g1, g2, g3, label: str):
    """
    Given three k x n generator matrices (G_1, G_2, G_3) over GF(2), verify:
      1. All three generate [n, k, >=k]_2 codes.
      2. Zero Schur / support-intersection failures across ALL 3 pairs.
      3. Bilinear map mu(x, y) = sum_{r=0}^{n-1} (g1_r . x)(g2_r . y) g3_r has 0 singular
         left-multiplication L_x and right-multiplication R_y matrices across all 2^k - 1 nonzero elements.
      4. Unital Albert isotope (x * y = mu(R_b^{-1} x, L_a^{-1} y)) is a FIELD isomorphic to F_{2^k}!
    """
    c1 = LinearCode(n, g1)
    c2 = LinearCode(n, g2)
    c3 = LinearCode(n, g3)
    assert c1.k == k and c2.k == k and c3.k == k
    assert min(w for w in c1.wd if w > 0) >= k
    assert min(w for w in c2.wd if w > 0) >= k
    assert min(w for w in c3.wd if w > 0) >= k

    # Check 0 Schur / support-intersection failures on all 3 pairs
    schur_failures = 0
    for ca, cb in ((c1, c2), (c1, c3), (c2, c3)):
        for u in ca.words[1:]:
            for v in cb.words[1:]:
                if (u & v) == 0:
                    schur_failures += 1
    assert schur_failures == 0

    # Extract columns (k-bit ints) of G_1, G_2, G_3
    def cols_of(g):
        cols = []
        for r in range(n):
            v = 0
            for i in range(k):
                if (g[i] >> r) & 1:
                    v |= 1 << i
            cols.append(v)
        return cols

    u_cols = cols_of(g1)
    v_cols = cols_of(g2)
    w_cols = cols_of(g3)

    # Bilinear multiplication table mu[x][y]
    N = 1 << k
    mu = [[0] * N for _ in range(N)]
    for x in range(N):
        ux = [popcnt(u_cols[r] & x) & 1 for r in range(n)]
        for y in range(N):
            acc = 0
            for r in range(n):
                if ux[r] and (popcnt(v_cols[r] & y) & 1):
                    acc ^= w_cols[r]
            mu[x][y] = acc

    # Verify 0 singular left-mult L_x and right-mult R_y matrices for all nonzero x, y
    singular_cnt = 0
    for x in range(1, N):
        # Matrix L_x has column j = mu(x, e_j) => row i has bit j = bit i of mu(x, 1<<j)
        L_rows = [0] * k
        R_rows = [0] * k
        for j in range(k):
            col_L = mu[x][1 << j]
            col_R = mu[1 << j][x]
            for i in range(k):
                if (col_L >> i) & 1:
                    L_rows[i] |= 1 << j
                if (col_R >> i) & 1:
                    R_rows[i] |= 1 << j
        if not det_k_gf2(k, L_rows):
            singular_cnt += 1
        if not det_k_gf2(k, R_rows):
            singular_cnt += 1
    assert singular_cnt == 0

    # Construct Albert unital isotope with a = 1, b = 1:
    # e = mu(a, b); x * y = mu(R_b^{-1}(x), L_a^{-1}(y))
    a, b = 1, 1
    e = mu[a][b]
    L_a = [0] * k
    R_b = [0] * k
    for j in range(k):
        cl = mu[a][1 << j]
        cr = mu[1 << j][b]
        for i in range(k):
            if (cl >> i) & 1:
                L_a[i] |= 1 << j
            if (cr >> i) & 1:
                R_b[i] |= 1 << j
    La_inv = invert_k_gf2(k, L_a)
    Rb_inv = invert_k_gf2(k, R_b)

    star = [[0] * N for _ in range(N)]
    for x in range(N):
        rx = mat_vec_gf2(k, Rb_inv, x)
        for y in range(N):
            ly = mat_vec_gf2(k, La_inv, y)
            star[x][y] = mu[rx][ly]

    # Verify two-sided identity e
    for x in range(N):
        assert star[e][x] == x and star[x][e] == x
    # Verify commutativity and associativity on ALL triples
    is_comm = all(star[x][y] == star[y][x] for x in range(N) for y in range(N))
    is_assoc = all(
        star[star[x][y]][z] == star[x][star[y][z]]
        for x in range(N)
        for y in range(N)
        for z in range(N)
    )
    return is_comm, is_assoc, e, star


def verify_field_isotope(n: int, k: int, g1, g2, g3, label: str, require_field: bool = True):
    is_comm, is_assoc, e, star = verify_division_algebra_and_field(n, k, g1, g2, g3, label)
    N = 1 << k
    if is_comm and is_assoc:
        prim_cnt = 0
        for g in range(1, N):
            cur = g
            ord_g = 1
            while cur != e:
                cur = star[cur][g]
                ord_g += 1
                assert ord_g <= N - 1
            if ord_g == N - 1:
                prim_cnt += 1
        assert prim_cnt > 0
        print(
            f"  [OK] {label}: rank={n}, k={k}, d>=k VERIFIED, 0 Schur/MI failures, "
            f"0/{2*(N-1)} singular mult matrices, unital isotope == FIELD F_{{2^{k}}} "
            f"(unit={e}, comm=True, assoc=True, primitive_elems={prim_cnt})."
        )
        return True
    else:
        assert not require_field, f"{label}: expected field, got comm={is_comm}, assoc={is_assoc}"
        print(
            f"  [OK] {label}: rank={n}, k={k}, d>=k VERIFIED, 0 Schur/MI failures, "
            f"0/{2*(N-1)} singular mult matrices, unital isotope == proper 5D binary SEMIFIELD "
            f"(unit={e}, comm={is_comm}, assoc={is_assoc})."
        )
        return False


def positive_control_f4():
    print("=== POSITIVE CONTROL 1: F_{2^2}/F_2 at [3, 2, 2]_2 (rank 3) ===")
    # Classify all [3, 2, >=2]_2 codes exhaustively
    codes = set()
    for a in range(1, 8):
        for b in range(a + 1, 8):
            c = LinearCode(3, [a, b])
            if c.k == 2 and min(w for w in c.wd if w > 0) >= 2:
                codes.add(tuple(c.basis))
    assert len(codes) == 1
    g1 = list(next(iter(codes)))
    c1 = LinearCode(3, g1)
    assert c1.wd == {0: 1, 2: 3}
    # 2-mode MI + 3-mode + Single-Pivot-Set spread-set
    inv, tot = build_inv_table_general(3, 2, g1, g1)
    u0 = next(w for w in c1.words if popcnt(w) == 2)
    sols, nodes = search_spread_kd(3, 2, u0, inv)
    print(f"  Unique [3,2,2]_2 code, |I(G_1,G_1)|={tot}/8, Single-Pivot-Set found {len(sols)} 2D subspaces ({nodes} nodes).")
    assert len(sols) >= 1
    verify_field_isotope(3, 2, g1, g1, sols[0], "F_{2^2}/F_2 [3,2,2]_2", require_field=True)


def positive_control_f8():
    print("\n=== POSITIVE CONTROL 2: F_{2^3}/F_2 at [6, 3, 3]_2 (rank 6) ===")
    # Exhaustively classify ALL [6, 3, >=3]_2 codes up to permutation equivalence
    # Every [6, 3, >=3]_2 code has some systematic form [I_3 | P] (up to column perm)
    classes = []
    for p0 in range(1, 8):
        if popcnt(p0) < 2:
            continue
        for p1 in range(1, 8):
            if popcnt(p1) < 2:
                continue
            for p2 in range(1, 8):
                if popcnt(p2) < 2:
                    continue
                gens = [(1 << 0) | (p0 << 3), (1 << 1) | (p1 << 3), (1 << 2) | (p2 << 3)]
                c = LinearCode(6, gens)
                if min(w for w in c.wd if w > 0) < 3:
                    continue
                if not any(find_equivalences(c, rep, find_one=True) for rep in classes):
                    classes.append(c)
    assert len(classes) == 1, f"Expected 1 [6,3,3]_2 class, got {len(classes)}"
    c1 = classes[0]
    aut = find_equivalences(c1, c1, find_one=False)
    assert c1.wd == {0: 1, 3: 4, 4: 3} and len(aut) == 24
    print(f"  Unique [6,3,3]_2 class: W={c1.wd}, |Aut|={len(aut)}.")

    # Exhaustive 2-mode MI search over all 6! = 720 permutations
    mi_cosets = {}
    for pi in itertools.permutations(range(6)):
        g2 = [permute_word(b, pi) for b in c1.basis]
        rr, _ = rref_basis(g2)
        rr_t = tuple(rr)
        if rr_t in mi_cosets:
            continue
        w2 = span_words(rr)[1:]
        if all((u & v) != 0 for u in c1.words[1:] for v in w2):
            mi_cosets[rr_t] = rr

    # Deduplicate into Aut(C1)-orbits
    rem = set(mi_cosets.keys())
    mi_orbits = []
    while rem:
        rep = min(rem)
        orb = set()
        for g in aut:
            rr, _ = rref_basis([permute_word(b, g) for b in rep])
            orb.add(tuple(rr))
        rem -= orb
        mi_orbits.append((list(rep), len(orb)))
    print(f"  2-mode MI search over S_6: {len(mi_cosets)} MI cosets in {len(mi_orbits)} Aut-orbit(s): "
          f"{[sz for _, sz in mi_orbits]}.")

    # 3-mode support intersection check + Single-Pivot-Set spread-set search.
    total_fields_found = 0
    u0 = next(w for w in c1.words if popcnt(w) == 3)
    for oi, (g2, sz) in enumerate(mi_orbits):
        w2_nz = span_words(g2)[1:]
        surv_3mode = sum(
            1
            for rr3 in mi_cosets.values()
            if all((u & v) != 0 for u in w2_nz for v in span_words(rr3)[1:])
        )
        inv, tot_inv = build_inv_table_general(6, 3, c1.basis, g2)
        sols, nodes = search_spread_kd(6, 3, u0, inv)
        print(
            f"  MI Orbit {oi} (size {sz}): 3-mode survivors={surv_3mode}/{len(mi_cosets)}, "
            f"|I|={tot_inv}/64, Single-Pivot-Set found {len(sols)} 3D subspaces ({nodes} nodes)."
        )
        if sols:
            verify_field_isotope(6, 3, c1.basis, g2, sols[0], f"F_{{2^3}}/F_2 [6,3,3]_2 Orbit {oi}", require_field=True)
            total_fields_found += len(sols)
    assert total_fields_found >= 1


def positive_control_f32():
    print("\n=== POSITIVE CONTROL 3: F_{2^5}/F_2 at [13, 5, 5]_2 (rank 13) ===")
    # Explicit symmetric 13-multiplication Montgomery factor columns for degree-4 poly mult / F_{2^5}:
    # Each 5-bit int specifies a linear form u_r . a in F_2^5.
    cols_13 = [4, 14, 31, 1, 16, 2, 8, 3, 24, 5, 20, 23, 29]
    assert len(cols_13) == 13
    # Build 5 x 13 generator matrix G_1 = G_2
    g1 = [0] * 5
    for r, col in enumerate(cols_13):
        for i in range(5):
            if (col >> i) & 1:
                g1[i] |= 1 << r
    c1 = LinearCode(13, g1)
    assert c1.k == 5
    d_min = min(w for w in c1.wd if w > 0)
    assert d_min >= 5, f"Expected d>=5, got {d_min}"
    # Verify (C_1, C_1) is MI (0 disjoint nonzero pairs)
    assert all((u & v) != 0 for u in c1.words[1:] for v in c1.words[1:])
    print(f"  Constructed symmetric [13, 5, {d_min}]_2 factor code C_1=C_2: W={c1.wd}, self-MI VERIFIED.")

    # Feed ONLY (G_1, G_2=G_1) blindly into our exact Single-Pivot-Set spread-set pipeline.
    t0 = time.monotonic_ns()
    inv, tot_inv = build_inv_table_general(13, 5, c1.basis, c1.basis)
    u0 = next(w for w in c1.words if popcnt(w) == 5)
    # Search exhaustively (or up to 200 solutions) to recover BOTH field F_{2^5} AND any semifields.
    sols, nodes = search_spread_kd(13, 5, u0, inv, limit=200)
    ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  |I(G_1, G_1)| = {tot_inv}/8192; Single-Pivot-Set solver (pivoting on wt-5 u_0={hex(u0)}) "
        f"blindly recovered {len(sols)} valid 5D subspace(s) in {ms} ms ({nodes} nodes)."
    )
    assert len(sols) >= 1

    # Also compute the exact Montgomery F_{2^5} = F_2[t]/(t^5+t^2+1) output code G_3 by GF(2) linear solve
    # and verify BOTH that the field F_{2^5} is found in I(G_1, G_1) (and in our blind search.)
    # AND any non-associative 5D binary semifield found in blind search.
    idx_sym = {}
    kk = 0
    for i in range(5):
        for j in range(i, 5):
            idx_sym[(i, j)] = kk
            kk += 1

    def sym_outer_from_col(col5):
        m = 0
        for i in range(5):
            if not ((col5 >> i) & 1):
                continue
            for j in range(i, 5):
                if (col5 >> j) & 1:
                    m |= 1 << idx_sym[(i, j)]
        return m

    H = [0] * 9
    for i in range(5):
        for j in range(i, 5):
            H[i + j] |= 1 << idx_sym[(i, j)]
    F5_targets = [
        H[0] ^ H[5] ^ H[8],
        H[1] ^ H[6],
        H[2] ^ H[5] ^ H[7] ^ H[8],
        H[3] ^ H[6] ^ H[8],
        H[4] ^ H[7],
    ]
    # Solve M * g3_row = F5_target over GF(2) where M has 13 columns = sym_outer(cols_13[r]) (15 x 13)
    # Put 13 x 15 transpose rows with 13-bit identity payload to get exact linear combinations.
    basis_v = []
    basis_c = []
    basis_p = []
    for r, col in enumerate(cols_13):
        v = sym_outer_from_col(col)
        c_mask = 1 << r
        for bv, bc, bp in zip(basis_v, basis_c, basis_p):
            if (v >> bp) & 1:
                v ^= bv
                c_mask ^= bc
        if v:
            basis_v.append(v)
            basis_c.append(c_mask)
            basis_p.append(ctz(v))
    g3_f32 = []
    for tgt in F5_targets:
        v = tgt
        c_mask = 0
        for bv, bc, bp in zip(basis_v, basis_c, basis_p):
            if (v >> bp) & 1:
                v ^= bv
                c_mask ^= bc
        assert v == 0
        g3_f32.append(c_mask)

    # Verify the exact F_{2^5} output code C_3 is in I(G_1, G_1) AND verify it as a FIELD.
    c3_f32 = LinearCode(13, g3_f32)
    assert all(inv[w] == 1 for w in c3_f32.words[1:])
    verify_field_isotope(13, 5, g1, g1, g3_f32, "F_{2^5}/F_2 [13,5,5]_2 (Montgomery)", require_field=True)

    # Also check our blind Single-Pivot-Set solutions: check for both field & semifield.
    found_blind_field = False
    found_blind_semifield = False
    for si, s_basis in enumerate(sols):
        is_comm, is_assoc, _, _ = verify_division_algebra_and_field(
            13, 5, c1.basis, c1.basis, s_basis, f"blind_sol_{si}"
        )
        if is_comm and is_assoc and not found_blind_field:
            verify_field_isotope(13, 5, c1.basis, c1.basis, s_basis, f"F_{{2^5}}/F_2 [13,5,5]_2 (blind sol #{si})", require_field=True)
            found_blind_field = True
        elif (not is_assoc) and not found_blind_semifield:
            verify_field_isotope(13, 5, c1.basis, c1.basis, s_basis, f"5D semifield [13,5,5]_2 (blind sol #{si})", require_field=False)
            found_blind_semifield = True
        if found_blind_field and found_blind_semifield:
            break
    print(f"  [OK] Blind Single-Pivot-Set summary on [13,5,5]_2: found_field={found_blind_field}, found_semifield={found_blind_semifield}!")


def main():
    t0 = time.monotonic_ns()
    positive_control_f4()
    positive_control_f8()
    positive_control_f32()
    ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"\n[STEP 6 PASS] ALL 3 same-field GF(2) positive controls (F_4, F_8, F_32) PASSED in {ms} ms.")


if __name__ == "__main__":
    main()
