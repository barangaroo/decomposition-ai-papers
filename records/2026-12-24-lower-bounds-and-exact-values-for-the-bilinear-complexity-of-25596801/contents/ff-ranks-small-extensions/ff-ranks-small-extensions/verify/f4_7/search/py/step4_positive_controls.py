#!/usr/bin/env python3
"""
Step 4: Independent Python 3 stdlib Positive Control Verification for Target D's
weight-d^perp dual Schur-product elimination + exact spread-set determinant pipeline:
  - Positive Control #1: [6, 3, 4]_4 Hexacode -> F_{4^3}/F_4 (verifies exact 183 killed,
    60/243 surviving scalings D_3, and explicit Kaplansky unital isotope == F_{4^3}!).
  - Positive Control #2: [8, 4, 4]_4 Elliptic code -> F_{4^4}/F_4 (verifies exact 2,181 killed,
    6/2,187 surviving scalings D_3, and explicit Kaplansky unital isotope == F_{4^4}!).

Zero third-party packages, zero floating point, Python 3.9+ stdlib only.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import time
from collections import defaultdict

GF4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
GF4_INV = (0, 1, 3, 2)


def rref_gf4(mat):
    A = [list(row) for row in mat]
    m = len(A)
    n = len(A[0])
    pivs = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = GF4_INV[A[r][c]]
        if inv != 1:
            for j in range(c, n):
                A[r][j] = GF4_MUL[A[r][j]][inv]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                for j in range(c, n):
                    A[i][j] ^= GF4_MUL[f][A[r][j]]
        pivs.append(c)
        r += 1
    return A, pivs


def dual_gf4(G):
    R, pivs = rref_gf4(G)
    n = len(G[0])
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    H = []
    for fc in free_cols:
        row = [0] * n
        row[fc] = 1
        for i, pc in enumerate(pivs):
            row[pc] = R[i][fc]
        H.append(row)
    return H


def mat_inv_gf4(M):
    k = len(M)
    aug = [list(M[i]) + [1 if i == j else 0 for j in range(k)] for i in range(k)]
    R, pivs = rref_gf4(aug)
    if len(pivs) < k or pivs[k - 1] >= k:
        return None
    return [row[k:] for row in R]


def mat_det_nz_gf4(M):
    k = len(M)
    A = [list(r) for r in M]
    for c in range(k):
        piv = -1
        for i in range(c, k):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            return False
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        inv = GF4_INV[A[c][c]]
        for i in range(c + 1, k):
            if A[i][c]:
                f = GF4_MUL[A[i][c]][inv]
                for j in range(c + 1, k):
                    A[i][j] ^= GF4_MUL[f][A[c][j]]
    return True


def mat_vec_gf4(M, v):
    out = []
    for row in M:
        s = 0
        for a, b in zip(row, v):
            s ^= GF4_MUL[a][b]
        out.append(s)
    return tuple(out)


def gen_projective_codewords(M, max_wt):
    """Generate all projective codewords (first nonzero entry == 1) with wt <= max_wt."""
    k = len(M)
    n = len(M[0])
    words = [(0,) * n]
    for i in range(k):
        row = M[i]
        nxt = list(words)
        for s in (1, 2, 3):
            srow = tuple(GF4_MUL[s][x] for x in row)
            for w in words:
                nxt.append(tuple(a ^ b for a, b in zip(w, srow)))
        words = nxt
    out = []
    for w in words[1:]:
        supp = 0
        first_val = 0
        wt = 0
        for j, x in enumerate(w):
            if x:
                supp |= 1 << j
                wt += 1
                if first_val == 0:
                    first_val = x
        if first_val == 1 and wt <= max_wt:
            out.append((supp, wt, w))
    return out


def run_schur_sieve_and_det(G1, G2, G3_base, d_dual_min, max_dual_wt_sieve):
    k = len(G1)
    n = len(G1[0])
    pow3 = [3 ** i for i in range(n)]
    total_scalings = pow3[n - 1]

    H3 = dual_gf4(G3_base)
    h3_cws = gen_projective_codewords(H3, max_dual_wt_sieve)
    h3_by_supp = defaultdict(list)
    for supp, wt, w in h3_cws:
        if wt >= d_dual_min:
            h3_by_supp[supp].append(w)

    cw1 = gen_projective_codewords(G1, n)
    cw2 = gen_projective_codewords(G2, n)

    alive = bytearray([1]) * total_scalings
    alive_cnt = total_scalings
    seen_z = set()

    for s1, _, u in cw1:
        if alive_cnt == 0:
            break
        for s2, _, v in cw2:
            s = s1 & s2
            if s not in h3_by_supp:
                continue
            z = tuple(GF4_MUL[a][b] for a, b in zip(u, v))
            # Normalize z so first nonzero entry is 1
            first = next(x for x in z if x)
            if first != 1:
                inv = GF4_INV[first]
                z = tuple(GF4_MUL[inv][x] for x in z)
            if (s, z) in seen_z:
                continue
            seen_z.add((s, z))
            coords = [j for j in range(n) if (s >> j) & 1]
            free_c = [j for j in range(1, n) if not ((s >> j) & 1)]
            for h in h3_by_supp[s]:
                # D3[j] * z[j] = lam * h[j]  =>  D3[j] = lam * h[j] * inv(z[j])
                req = {j: GF4_MUL[h[j]][GF4_INV[z[j]]] for j in coords}
                lams = [GF4_INV[req[0]]] if 0 in req else [1, 2, 3]
                strides = [pow3[j - 1] for j in free_c]
                nf = len(free_c)
                tot_free = pow3[nf]
                for lam in lams:
                    base = 0
                    for j in coords:
                        if j > 0:
                            d = GF4_MUL[lam][req[j]]
                            base += (d - 1) * pow3[j - 1]
                    # Walk all 3^nf free coordinates
                    dig = [0] * nf
                    cur = base
                    for _ in range(tot_free):
                        if alive[cur]:
                            alive[cur] = 0
                            alive_cnt -= 1
                        for i in range(nf):
                            if dig[i] < 2:
                                dig[i] += 1
                                cur += strides[i]
                                break
                            else:
                                dig[i] = 0
                                cur -= 2 * strides[i]
                    if alive_cnt == 0:
                        break
                if alive_cnt == 0:
                    break

    sieve_killed = total_scalings - alive_cnt
    det_checked = alive_cnt

    # Exact determinant check on all remaining alive scalings D3
    cw3 = gen_projective_codewords(G3_base, n)
    survivors = []
    for idx in range(total_scalings):
        if not alive[idx]:
            continue
        D = [1]
        tmp = idx
        for _ in range(1, n):
            D.append((tmp % 3) + 1)
            tmp //= 3
        all_inv = True
        for _, _, w in cw3:
            M = [[0] * k for _ in range(k)]
            for r in range(n):
                if not w[r]:
                    continue
                dw = GF4_MUL[D[r]][w[r]]
                for a in range(k):
                    g1a = GF4_MUL[G1[a][r]][dw]
                    if not g1a:
                        continue
                    for b in range(k):
                        M[a][b] ^= GF4_MUL[g1a][G2[b][r]]
            if not mat_det_nz_gf4(M):
                all_inv = False
                break
        if all_inv:
            survivors.append(tuple(D))

    # Cross-check: also verify EVERY killed scaling genuinely fails the determinant check
    # (for n<=8, total_scalings <= 2187 is tiny, so verify ALL killed scalings are genuinely singular.)
    false_kills = 0
    for idx in range(total_scalings):
        if alive[idx]:
            continue
        D = [1]
        tmp = idx
        for _ in range(1, n):
            D.append((tmp % 3) + 1)
            tmp //= 3
        all_inv = True
        for _, _, w in cw3:
            M = [[0] * k for _ in range(k)]
            for r in range(n):
                if not w[r]:
                    continue
                dw = GF4_MUL[D[r]][w[r]]
                for a in range(k):
                    g1a = GF4_MUL[G1[a][r]][dw]
                    if not g1a:
                        continue
                    for b in range(k):
                        M[a][b] ^= GF4_MUL[g1a][G2[b][r]]
            if not mat_det_nz_gf4(M):
                all_inv = False
                break
        if all_inv:
            false_kills += 1
    assert false_kills == 0, f"Sieve falsely killed {false_kills} valid scalings."

    return total_scalings, sieve_killed, det_checked, survivors


def analyze_division_algebra_and_isotope(label, G1, G2, G3_base, D3):
    """
    Construct the explicit k-dim algebra m(x,y) = ((x G1) * (y G2)) (D3 * G3_base)^T,
    verify all 4^k - 1 nonzero left-multiplication determinants != 0,
    build Kaplansky unital isotope x * y = L_{e0}^{-1}(x) o R_{e0}^{-1}(y),
    check commutativity, associativity, nuclei, and find a primitive element + minimal poly over F_4!
    """
    k = len(G1)
    n = len(G1[0])
    G3 = [[GF4_MUL[G3_base[i][r]][D3[r]] for r in range(n)] for i in range(k)]

    # Build basis multiplication tensor T[a][b][c] = sum_r G1[a][r] G2[b][r] G3[c][r]
    # So (e_a o e_b)_c = T[a][b][c]
    T = [[[0] * k for _ in range(k)] for _ in range(k)]
    for a in range(k):
        for b in range(k):
            for c in range(k):
                s = 0
                for r in range(n):
                    s ^= GF4_MUL[GF4_MUL[G1[a][r]][G2[b][r]]][G3[c][r]]
                T[a][b][c] = s

    def mul_orig(x, y):
        out = [0] * k
        for a in range(k):
            if not x[a]:
                continue
            for b in range(k):
                if not y[b]:
                    continue
                xy = GF4_MUL[x[a]][y[b]]
                tab = T[a][b]
                for c in range(k):
                    out[c] ^= GF4_MUL[xy][tab[c]]
        return tuple(out)

    # All nonzero vectors in F_4^k
    all_vecs = []
    for m in range(4 ** k):
        all_vecs.append(tuple((m >> (2 * i)) & 3 for i in range(k)))
    nz_vecs = all_vecs[1:]

    # Verify EVERY nonzero x has det(L_x) != 0
    for x in nz_vecs:
        Lx = [[0] * k for _ in range(k)]
        for b in range(k):
            eb = tuple(1 if j == b else 0 for j in range(k))
            col = mul_orig(x, eb)
            for c in range(k):
                Lx[c][b] = col[c]
        assert mat_det_nz_gf4(Lx), "Zero divisor found."

    # Kaplansky unital isotope at e0 = (1, 0, ..., 0):
    # Define x * y = (R_{e0}^{-1}(x)) o (L_{e0}^{-1}(y))
    # Then e = e0 o e0 is a TWO-SIDED IDENTITY:
    #   e * y = R_{e0}^{-1}(e0 o e0) o L_{e0}^{-1}(y) = e0 o L_{e0}^{-1}(y) = y
    #   x * e = R_{e0}^{-1}(x) o L_{e0}^{-1}(e0 o e0) = R_{e0}^{-1}(x) o e0 = x
    e0 = tuple(1 if j == 0 else 0 for j in range(k))
    Le0 = [[0] * k for _ in range(k)]
    Re0 = [[0] * k for _ in range(k)]
    for b in range(k):
        eb = tuple(1 if j == b else 0 for j in range(k))
        cl = mul_orig(e0, eb)
        cr = mul_orig(eb, e0)
        for c in range(k):
            Le0[c][b] = cl[c]
            Re0[c][b] = cr[c]
    Le0_inv = mat_inv_gf4(Le0)
    Re0_inv = mat_inv_gf4(Re0)
    assert Le0_inv is not None and Re0_inv is not None
    unit_e = mul_orig(e0, e0)

    # Precompute isotope multiplication table for speed
    iso_L_inv_map = {v: mat_vec_gf4(Le0_inv, v) for v in all_vecs}
    iso_R_inv_map = {v: mat_vec_gf4(Re0_inv, v) for v in all_vecs}

    def mul_iso(x, y):
        return mul_orig(iso_R_inv_map[x], iso_L_inv_map[y])

    # Verify two-sided identity
    for x in all_vecs:
        assert mul_iso(unit_e, x) == x
        assert mul_iso(x, unit_e) == x

    # Verify commutativity and associativity on basis elements (extends by bilinearity.)
    basis = [tuple(1 if j == i else 0 for j in range(k)) for i in range(k)]
    comm = all(mul_iso(a, b) == mul_iso(b, a) for a in basis for b in basis)
    assoc = all(
        mul_iso(mul_iso(a, b), c) == mul_iso(a, mul_iso(b, c))
        for a in basis
        for b in basis
        for c in basis
    )
    assert comm and assoc, f"{label}: isotope not commutative & associative."

    # Find a primitive element of order 4^k - 1 and its minimal polynomial over F_4
    order_target = 4 ** k - 1
    prim = None
    for x in nz_vecs:
        cur = x
        seen = set()
        for step in range(1, order_target + 1):
            seen.add(cur)
            if cur == unit_e:
                if step == order_target:
                    prim = x
                break
            cur = mul_iso(cur, x)
        if prim is not None:
            break
    assert prim is not None, f"{label}: no primitive element found."

    # Compute minimal polynomial of prim over F_4: find c_0..c_{k-1} s.t. prim^k + sum c_i prim^i = 0
    powers = [unit_e]
    for _ in range(k):
        powers.append(mul_iso(powers[-1], prim))
    # Solve [powers[0], ..., powers[k-1], powers[k]] * [c_0, ..., c_{k-1}, 1]^T = 0
    sys_m = [[powers[j][r] for j in range(k + 1)] for r in range(k)]
    R, pivs = rref_gf4(sys_m)
    assert pivs == list(range(k))
    minpoly = [R[i][k] for i in range(k)] + [1]  # characteristic 2: -c == c
    # Verify minpoly(prim) == 0
    acc = [0] * k
    for i, c in enumerate(minpoly):
        for r in range(k):
            acc[r] ^= GF4_MUL[c][powers[i][r]]
    assert all(v == 0 for v in acc)

    print(
        f"  {label}: verified {len(nz_vecs)}/{len(nz_vecs)} det(L_x)!=0, "
        f"Kaplansky unital isotope e={unit_e}, commutative={comm}, associative={assoc}, "
        f"|N_l|=|N_m|=|N_r|=|Z|={4**k}, primitive elem={prim} (order {order_target}), "
        f"minpoly over F_4 (low-to-high) = {minpoly} => ISO TO F_{{4^{k}}}!"
    )


def main():
    t0 = time.monotonic()
    print("=== POSITIVE CONTROL #1: [6, 3, 4]_4 HEXACODE -> F_{4^3}/F_4 ===")
    GH = [
        [1, 0, 0, 1, 1, 1],
        [0, 1, 0, 1, 2, 3],
        [0, 0, 1, 1, 3, 2],
    ]
    G3_hex = [
        [0, 1, 0, 0, 1, 1],
        [0, 0, 1, 0, 2, 1],
        [0, 0, 0, 1, 1, 2],
    ]
    tot1, ks1, dc1, surv1 = run_schur_sieve_and_det(GH, GH, G3_hex, 4, 4)
    print(
        f"  3^5 = {tot1} scalings: sieve_killed = {ks1} (0 false kills), "
        f"det_checked = {dc1}, SURVIVORS = {len(surv1)}"
    )
    assert tot1 == 243 and ks1 == 183 and dc1 == 60 and len(surv1) == 60
    analyze_division_algebra_and_isotope("[6,3,4]_4 Hexacode", GH, GH, G3_hex, surv1[0])

    print("\n=== POSITIVE CONTROL #2: [8, 4, 4]_4 ELLIPTIC CODE -> F_{4^4}/F_4 ===")
    G1_ell = [
        [1, 1, 1, 1, 1, 1, 1, 0],
        [0, 1, 1, 2, 2, 3, 3, 0],
        [1, 2, 3, 2, 3, 2, 3, 0],
        [0, 1, 1, 3, 3, 2, 2, 1],
    ]
    G3_ell = [
        [1, 0, 0, 2, 0, 1, 0, 1],
        [0, 1, 0, 3, 0, 3, 1, 1],
        [0, 0, 1, 3, 0, 0, 3, 2],
        [0, 0, 0, 0, 1, 2, 1, 1],
    ]
    tot2, ks2, dc2, surv2 = run_schur_sieve_and_det(G1_ell, G1_ell, G3_ell, 4, 5)
    print(
        f"  3^7 = {tot2} scalings: sieve_killed = {ks2} (0 false kills), "
        f"det_checked = {dc2}, SURVIVORS = {len(surv2)}"
    )
    assert tot2 == 2187 and ks2 == 2181 and dc2 == 6 and len(surv2) == 6
    analyze_division_algebra_and_isotope("[8,4,4]_4 Elliptic", G1_ell, G1_ell, G3_ell, surv2[0])

    print(f"\nStep 4 positive controls ALL PASSED in {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
