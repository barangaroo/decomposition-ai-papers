"""Independent verification of Stage B/C algebraic & combinatorial checks for d=19 (arXiv:2611.34855):
1. Pure A_1^11 (no quintet, Sec. 3.4.4): enumerate the 4 matching-size vectors on K_6,
   all signed residual Gram matrices with spanning-forest + triangle-rule reductions,
   and verify rank >= 9 over F_3 for every matrix.
2. Small glue codes A_3^8 and A_2^12 (Sec. 3.6.2): verify order, even minimum norm,
   minimum norm >= 4 for nonzero words, ternary Golay weights {0,6,9,12}.
3. The 7 ANALYTIC ternary Golay cases (Sec. 3.6.2): this script computes exactly two numbers, the
   maximum antichain sizes of the posets [2]x[3]x[3] (5) and [2]x[3] (2). Nothing else of that
   argument is computed here: the identification of the 7 marking orbits, the k and z case analysis,
   the 15 pair cells and the Lemma 3.4 saturation step were only read, not machine-checked.

Not covered by this script at all: the A_1^24 argument of Sec. 3.6.1 (Golay code / S(5,8,24) counts,
hypergraph and degree bounds) and the shell and clique enumerations of Sec. 3.6.2-3.6.3.

Exact integer/GF(3) arithmetic throughout. Exits nonzero on any failure.
"""
import sys
from collections import Counter, deque
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path

ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok &= bool(cond)


# ---------- 1. Pure A_1^11 (Sec. 3.4.4) ----------
def rank_f3(mat):
    """Exact rank over GF(3) of a square/rectangular matrix with entries in {-1, 0, 1, 2}."""
    M = [[x % 3 for x in row] for row in mat]
    nr, nc = len(M), len(M[0])
    rk = 0
    for c in range(nc):
        piv = next((i for i in range(rk, nr) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = M[rk][c]  # in F_3, 1^-1=1, 2^-1=2
        for i in range(rk + 1, nr):
            if M[i][c] != 0:
                f = (M[i][c] * inv) % 3
                row_rk = M[rk]
                row_i = M[i]
                for j in range(c, nc):
                    row_i[j] = (row_i[j] - f * row_rk[j]) % 3
        rk += 1
    return rk


def all_matchings_k6():
    """All matchings of size 1, 2, 3 on K_6 = {0..5}."""
    edges = list(combinations(range(6), 2))
    m1 = [(e,) for e in edges]
    m2 = []
    m3 = []
    for i, e1 in enumerate(edges):
        s1 = set(e1)
        for j in range(i + 1, len(edges)):
            e2 = edges[j]
            if s1 & set(e2):
                continue
            m2.append((e1, e2))
            s12 = s1 | set(e2)
            for k in range(j + 1, len(edges)):
                e3 = edges[k]
                if not (s12 & set(e3)):
                    m3.append((e1, e2, e3))
    return {1: m1, 2: m2, 3: m3}


def check_pure_a1_11():
    ms = all_matchings_k6()
    m0 = ((0, 1), (2, 3), (4, 5))
    m0_set = set(m0)
    # Matchings disjoint from m0
    avail = {k: [m for m in ms[k] if not (set(m) & m0_set)] for k in (1, 2, 3)}
    targets = [(3, 3, 3, 3, 3), (3, 3, 3, 3, 2), (3, 3, 3, 3, 1), (3, 3, 3, 2, 2)]
    expected_recs = {(3, 3, 3, 3, 3): 2, (3, 3, 3, 3, 2): 24, (3, 3, 3, 3, 1): 24, (3, 3, 3, 2, 2): 288}
    expected_mats = {(3, 3, 3, 3, 3): 128, (3, 3, 3, 3, 2): 768, (3, 3, 3, 3, 1): 384, (3, 3, 3, 2, 2): 13248}

    for vec in targets:
        rem = vec[1:]  # 4 remaining matchings (ordered)
        # Enumerate ordered tuples (M1, M2, M3, M4) of edge-disjoint matchings of sizes rem[0..3], disjoint from m0
        # Wait: paper says "counts of matching records are 2, 24, 24, 288" — let's check if ordered by color!
        recs = []

        def rec_m(idx, used_edges, cur):
            if idx == 4:
                recs.append(tuple(cur))
                return
            sz = rem[idx]
            for m in avail[sz]:
                if idx > 0 and rem[idx - 1] == sz and m <= cur[-1]:
                    continue
                sm = set(m)
                if not (sm & used_edges):
                    cur.append(m)
                    rec_m(idx + 1, used_edges | sm, cur)
                    cur.pop()

        rec_m(0, set(), [])
        check(f"Pure A1^11 {vec} matching records == {expected_recs[vec]} (got {len(recs)})",
              len(recs) == expected_recs[vec])

        mat_count = 0
        min_rk = 99
        for r in recs:
            # Build list of (color, edge) vertices
            verts = [(0, e) for e in m0]
            for c_idx, m in enumerate(r, 1):
                for e in m:
                    verts.append((c_idx, e))
            nv = len(verts)
            # Adjacency in residual nonzero-pairing graph: disjoint edges of distinct colors
            adj = [[] for _ in range(nv)]
            for i in range(nv):
                ci, ei = verts[i]
                si = set(ei)
                for j in range(i + 1, nv):
                    cj, ej = verts[j]
                    if ci != cj and not (si & set(ej)):
                        adj[i].append(j)
                        adj[j].append(i)
            # Spanning forest edges -> sign +1
            vis = [False] * nv
            tree_edges = set()
            for s in range(nv):
                if not vis[s]:
                    vis[s] = True
                    q = deque([s])
                    while q:
                        u = q.popleft()
                        for v in adj[u]:
                            if not vis[v]:
                                vis[v] = True
                                tree_edges.add((min(u, v), max(u, v)))
                                q.append(v)
            non_tree = [(i, j) for i in range(nv) for j in adj[i] if i < j and (i, j) not in tree_edges]
            # Triangles whose product is forced to +1: another vertex w adjacent to exactly 1 of {a,b,c}
            adj_sets = [set(a) for a in adj]
            forced_tris = []
            for a in range(nv):
                for b in adj[a]:
                    if b <= a:
                        continue
                    for c in adj[b]:
                        if c <= b or c not in adj_sets[a]:
                            continue
                        # triangle (a, b, c)
                        forced = False
                        for w in range(nv):
                            if w in (a, b, c):
                                continue
                            cnt = (w in adj_sets[a]) + (w in adj_sets[b]) + (w in adj_sets[c])
                            if cnt == 1:
                                forced = True
                                break
                        if forced:
                            forced_tris.append((a, b, c))
            # Enumerate sign assignments on non_tree edges satisfying forced_tris
            nt_idx = {e: idx for idx, e in enumerate(non_tree)}
            # Represent each forced triangle as (mask_of_non_tree_edges) -> product == +1 (even # of -1s)
            tri_masks = []
            for a, b, c in forced_tris:
                es = [(a, b), (b, c), (a, c)]
                mask = 0
                for u, v in es:
                    e = (min(u, v), max(u, v))
                    if e in nt_idx:
                        mask ^= (1 << nt_idx[e])
                if mask != 0:
                    tri_masks.append(mask)
            # Gaussian elimination over F_2 on tri_masks gives the affine/linear subspace of valid sign assignments
            # Build linear equations mask . x = 0 over F_2
            m_nt = len(non_tree)
            basis_eqs = []
            for mask in tri_masks:
                x = mask
                for piv, eq in basis_eqs:
                    if (x >> piv) & 1:
                        x ^= eq
                if x:
                    piv = x.bit_length() - 1
                    basis_eqs.append((piv, x))
                    basis_eqs.sort(key=lambda t: -t[0])
            # Nullspace basis over F_2
            piv_cols = {piv for piv, _ in basis_eqs}
            free_cols = [c for c in range(m_nt) if c not in piv_cols]
            # Back-substitute to express each pivot in terms of free cols
            null_vecs = []
            for fc in free_cols:
                vec_bits = [0] * m_nt
                vec_bits[fc] = 1
                for piv, eq in sorted(basis_eqs, key=lambda t: t[0]):
                    s = 0
                    for col in range(m_nt):
                        if col != piv and ((eq >> col) & 1):
                            s ^= vec_bits[col]
                    vec_bits[piv] = s
                null_vecs.append(vec_bits)
            # Enumerate all 2^len(free_cols) solutions
            base_mat = [[2 if i == j else (1 if j in adj_sets[i] else 0) for j in range(nv)] for i in range(nv)]
            for bits in product((0, 1), repeat=len(null_vecs)):
                assign = [0] * m_nt
                for b_val, nv_bits in zip(bits, null_vecs):
                    if b_val:
                        for idx in range(m_nt):
                            assign[idx] ^= nv_bits[idx]
                mat = [row[:] for row in base_mat]
                for idx, (u, v) in enumerate(non_tree):
                    if assign[idx]:
                        mat[u][v] = 2  # -1 mod 3
                        mat[v][u] = 2
                rk = rank_f3(mat)
                if rk < min_rk:
                    min_rk = rk
                mat_count += 1
        check(f"Pure A1^11 {vec} signed matrices == {expected_mats[vec]} (got {mat_count}), min rank_F3 >= 9 (got {min_rk})",
              mat_count == expected_mats[vec] and min_rk >= 9)


# ---------- 2. Small glue codes A_3^8 and A_2^12 (Sec. 3.6.2) ----------
def check_glue_codes():
    # A_3^8: kernel of H_4 mod 4
    H4 = [
        [3, 3, 2, 3, 1, 0, 0, 0],
        [3, 0, 3, 2, 3, 1, 0, 0],
        [3, 0, 0, 3, 2, 3, 1, 0],
        [3, 0, 0, 0, 3, 2, 3, 1],
    ]
    c4 = []
    for x0, x1, x2, x3 in product(range(4), repeat=4):
        # First 4 coords: x0..x3, solve for x4..x7 sequentially since H4 has lower-triangular 1s on cols 4..7!
        x4 = (-(3 * x0 + 3 * x1 + 2 * x2 + 3 * x3)) % 4
        x5 = (-(3 * x0 + 3 * x2 + 2 * x3 + 3 * x4)) % 4
        x6 = (-(3 * x0 + 3 * x3 + 2 * x4 + 3 * x5)) % 4
        x7 = (-(3 * x0 + 3 * x4 + 2 * x5 + 3 * x6)) % 4
        w = (x0, x1, x2, x3, x4, x5, x6, x7)
        if not all(sum(H4[r][c] * w[c] for c in range(8)) % 4 == 0 for r in range(4)):
            raise ArithmeticError(f"{w} is not in the kernel of H4 mod 4")  # explicit, survives python -O
        c4.append(w)
    norms4 = [Fr(sum(ci * (4 - ci) for ci in w), 4) for w in c4]
    check("A3^8 glue code: |C|=256, all min norms even, nonzero min >= 4",
          len(c4) == 256 and all(n.denominator == 1 and n.numerator % 2 == 0 for n in norms4)
          and all(n >= 4 for w, n in zip(c4, norms4) if any(w)))

    # A_2^12: row code of (I_6 | P_3) over F_3
    P3 = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, 1, 2, 2],
        [1, 1, 0, 2, 1, 2],
        [1, 1, 2, 0, 2, 1],
        [1, 2, 1, 2, 0, 1],
        [1, 2, 2, 1, 1, 0],
    ]
    G3 = [[1 if i == j else 0 for j in range(6)] + P3[i] for i in range(6)]
    c3 = []
    for coeffs in product(range(3), repeat=6):
        w = tuple(sum(coeffs[i] * G3[i][j] for i in range(6)) % 3 for j in range(12))
        c3.append(w)
    wts3 = Counter(sum(1 for x in w if x != 0) for w in c3)
    norms3 = [Fr(sum(ci * (3 - ci) for ci in w), 3) for w in c3]
    check("A2^12 ternary Golay code: |C|=729, weights {0,6,9,12}, even min norms >= 4",
          len(c3) == 729 and set(wts3.keys()) == {0, 6, 9, 12}
          and all(n.denominator == 1 and n.numerator % 2 == 0 for n in norms3)
          and all(n >= 4 for w, n in zip(c3, norms3) if any(w)))

    # Check 7 analytic ternary Golay cases: antichain widths of [2]x[3]x[3] and [2]x[3]
    def max_antichain(dims):
        elems = list(product(*[range(d) for d in dims]))
        # poset: a <= b iff all(ai <= bi)
        comp = {a: {b for b in elems if a != b and (all(x <= y for x, y in zip(a, b)) or all(x >= y for x, y in zip(a, b)))} for a in elems}
        best = 0

        def rec(i, chosen):
            nonlocal best
            if len(chosen) + len(elems) - i <= best:
                return
            best = max(best, len(chosen))
            for j in range(i, len(elems)):
                if all(elems[j] not in comp[c] for c in chosen):
                    rec(j + 1, chosen + [elems[j]])

        rec(0, [])
        return best

    check("Analytic A2^12: max antichain in [2]x[3]x[3] == 5 and [2]x[3] == 2",
          max_antichain((2, 3, 3)) == 5 and max_antichain((2, 3)) == 2)


if __name__ == "__main__":
    check_pure_a1_11()
    check_glue_codes()
    print("STAGE B/C ALGEBRAIC AUDIT", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
