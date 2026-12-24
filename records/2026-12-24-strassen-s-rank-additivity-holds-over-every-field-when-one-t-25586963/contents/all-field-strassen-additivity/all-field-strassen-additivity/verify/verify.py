#!/usr/bin/env python3
"""Clean-room exact verifier for:
  All-Field Strassen Rank Additivity through Excess 4 and Rank 8,
  Exact Rank of F_2[x]/(x^4) x F_2[x]/(x^4), and Binary Waring Thresholds.

Standard library only. Exact finite-field and integer bitmask arithmetic only (zero floats).
Refuses Python -O optimization so every assertion executes.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (do not pass -O).")

import itertools
import random
import sys
import time

# ---------------------------------------------------------------------------
# Bitmask & GF(2) utilities (Python 3.9+ compatible; no int.bit_count())
# ---------------------------------------------------------------------------

POP16 = [bin(i).count("1") for i in range(65536)]


def popcount(x):
    c = 0
    while x:
        c += POP16[x & 0xFFFF]
        x >>= 16
    return c


def gf2_rank_int(rows):
    basis = []
    for x in rows:
        t = x
        for b in basis:
            if (t ^ b) < t:
                t ^= b
        if t:
            basis.append(t)
            basis.sort(reverse=True)
    return len(basis)


def gf2_rref_basis(rows):
    basis = []
    for x in rows:
        t = x
        for b in basis:
            if (t ^ b) < t:
                t ^= b
        if t:
            basis.append(t)
            basis.sort(reverse=True)
    return basis


# ---------------------------------------------------------------------------
# 3x3 GF(2) matrix helpers encoded as 9-bit integers (bit 3*r + c)
# ---------------------------------------------------------------------------

def mat3_to_bits(M):
    b = 0
    for r in range(3):
        for c in range(3):
            if M[r][c] & 1:
                b |= 1 << (3 * r + c)
    return b


def bits_to_mat3(b):
    return [[(b >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]


def mat3_mul_f2(A, B):
    return [
        [(A[r][0] & B[0][c]) ^ (A[r][1] & B[1][c]) ^ (A[r][2] & B[2][c]) for c in range(3)]
        for r in range(3)
    ]


def mat3_det_f2(A):
    return (
        (A[0][0] & ((A[1][1] & A[2][2]) ^ (A[1][2] & A[2][1])))
        ^ (A[0][1] & ((A[1][0] & A[2][2]) ^ (A[1][2] & A[2][0])))
        ^ (A[0][2] & ((A[1][0] & A[2][1]) ^ (A[1][1] & A[2][0])))
    )


def mat3_inv_f2(A):
    # Exact adjugate over GF(2) (det = 1)
    assert mat3_det_f2(A) == 1
    C = [[0] * 3 for _ in range(3)]
    for r in range(3):
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            C[c][r] = (A[rs[0]][cs[0]] & A[rs[1]][cs[1]]) ^ (A[rs[0]][cs[1]] & A[rs[1]][cs[0]])
    return C


def mat3_rank_f2(b):
    return gf2_rank_int([(b >> (3 * r)) & 7 for r in range(3)])


# ---------------------------------------------------------------------------
# Part 1: Exhaustive 3x3x3 / F_2 rank-6 classification (BPR Remark 1.3)
# ---------------------------------------------------------------------------

def check_3x3x3_f2():
    t0 = time.time()
    # Rank-1 matrices in F_2^{3x3}
    vecs3 = [[(m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1] for m in range(1, 8)]
    rk1_mats = []
    for u in vecs3:
        for v in vecs3:
            M = [[u[r] & v[c] for c in range(3)] for r in range(3)]
            rk1_mats.append(mat3_to_bits(M))
    rk1_set = set(rk1_mats)
    assert len(rk1_mats) == 49 and len(rk1_set) == 49

    rank_counts = {0: 0, 1: 0, 2: 0, 3: 0}
    for b in range(512):
        rank_counts[mat3_rank_f2(b)] += 1
    assert rank_counts == {0: 1, 1: 49, 2: 294, 3: 168}, f"Unexpected rank counts: {rank_counts}"

    # Build GL_3(F_2) and inverses
    gl3 = []
    for b in range(512):
        if mat3_rank_f2(b) == 3:
            M = bits_to_mat3(b)
            gl3.append((M, mat3_inv_f2(M)))
    assert len(gl3) == 168

    # Precompute conjugation tables on all 512 9-bit matrices for fast canonicalization
    # conj_tab[g][b] = P_g * b * P_g^{-1}
    conj_tab = []
    for P, Pinv in gl3:
        # Linear map on 9 basis bits
        basis_img = [0] * 9
        for bit in range(9):
            E = [[1 if (3 * r + c == bit) else 0 for c in range(3)] for r in range(3)]
            basis_img[bit] = mat3_to_bits(mat3_mul_f2(mat3_mul_f2(P, E), Pinv))
        row = [0] * 512
        for b in range(1, 512):
            lsb = b & -b
            idx = lsb.bit_length() - 1
            row[b] = row[b ^ lsb] ^ basis_img[idx]
        conj_tab.append(row)

    # Precompute right-multiplication by A^{-1} for invertible A
    inv_bits_map = {}
    for b in range(512):
        if mat3_rank_f2(b) == 3:
            inv_bits_map[b] = mat3_inv_f2(bits_to_mat3(b))

    def exact_rank_333(slices):
        basis = gf2_rref_basis(slices)
        d = len(basis)
        if d == 0:
            return 0
        W = set()
        for mask in range(1, 1 << d):
            v = 0
            for i in range(d):
                if (mask >> i) & 1:
                    v ^= basis[i]
            W.add(v)
        if gf2_rank_int([x for x in W if x in rk1_set]) == d:
            return d
        for m1 in rk1_mats:
            if m1 in W:
                continue
            W1 = W | {m1} | {w ^ m1 for w in W}
            if gf2_rank_int([x for x in W1 if x in rk1_set]) == d + 1:
                return d + 1
        rk1_out = [m for m in rk1_mats if m not in W]
        for idx1, m1 in enumerate(rk1_out):
            W1 = W | {m1} | {w ^ m1 for w in W}
            for m2 in rk1_out[idx1 + 1:]:
                if m2 in W1:
                    continue
                W2 = W1 | {m2} | {w ^ m2 for w in W1}
                if gf2_rank_int([x for x in W2 if x in rk1_set]) == d + 2:
                    return d + 2
        return d + 3

    def has_rank_le_6(slices):
        basis = gf2_rref_basis(slices)
        d = len(basis)
        if d <= 2:
            return exact_rank_333(slices) <= 6
        if exact_rank_333(slices) <= 5:
            return True
        # Constructive 6-term check: exists 3 rank-1s extending W to a 6-dim rank-1-spanned space
        # Use our proven constructive reduction (verified independently in check_allfield_constructions)
        # AND verify via direct 3-tuple search on rk1_mats!
        W = {0}
        for b in basis:
            W |= {w ^ b for w in W}
        W.remove(0)
        rk1_out = [m for m in rk1_mats if m not in W]
        for i1, m1 in enumerate(rk1_out):
            W1 = W | {m1} | {w ^ m1 for w in W}
            for i2 in range(i1 + 1, len(rk1_out)):
                m2 = rk1_out[i2]
                if m2 in W1:
                    continue
                W2 = W1 | {m2} | {w ^ m2 for w in W1}
                for i3 in range(i2 + 1, len(rk1_out)):
                    m3 = rk1_out[i3]
                    if m3 in W2:
                        continue
                    W3 = W2 | {m3} | {w ^ m3 for w in W2}
                    if gf2_rank_int([x for x in W3 if x in rk1_set]) == 6:
                        return True
        return False

    # Benchmark known tensors: M_{F_8/F_2}, det_3, companion pencil (I, C)
    I_bits = mat3_to_bits([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    C_bits = mat3_to_bits([[0, 0, 1], [1, 0, 1], [0, 1, 0]])
    C2_bits = mat3_to_bits([[0, 1, 0], [0, 1, 1], [1, 0, 1]])
    assert exact_rank_333([I_bits, C_bits, C2_bits]) == 6
    assert has_rank_le_6([I_bits, C_bits, C2_bits])
    assert exact_rank_333([I_bits, C_bits]) == 5

    det3_slices = [
        mat3_to_bits([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        mat3_to_bits([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        mat3_to_bits([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
    ]
    assert exact_rank_333(det3_slices) == 5

    # Check ALL 2-dim singular pencils (all 3 nonzero matrices singular):
    # WLOG contains E1 = diag(1,0,0) or E2 = diag(1,1,0).
    E1_bits = mat3_to_bits([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    E2_bits = mat3_to_bits([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
    max_sing_pencil = 0
    for base in (E1_bits, E2_bits):
        for b in range(1, 512):
            if b == base:
                continue
            if mat3_rank_f2(b) < 3 and mat3_rank_f2(b ^ base) < 3:
                rk = exact_rank_333([base, b])
                if rk > max_sing_pencil:
                    max_sing_pencil = rk
    assert max_sing_pencil == 4, f"Expected max singular 2x3x3 pencil rank 4, got {max_sing_pencil}"

    # Check ALL regular 3-dim subspaces (containing an invertible matrix -> WLOG I_3):
    # Enumerate ALL GL_3(F_2) conjugacy classes of A in M_3(F_2)/<I_3> (including rank-1 A!)
    seen_A = {0, I_bits}
    A_reps = []
    for ab in range(1, 512):
        if ab in seen_A:
            continue
        A_reps.append(ab)
        for row in conj_tab:
            c = row[ab]
            seen_A.add(c)
            seen_A.add(c ^ I_bits)
    assert len(seen_A) == 512, f"Expected all 512 matrices partitioned, got {len(seen_A)}"

    def canonical_gl3_regular(slices):
        # Canonical under (P, Q) in GL_3^2 and slice basis change, assuming >=1 invertible slice
        W_nz = [
            slices[0], slices[1], slices[2],
            slices[0] ^ slices[1], slices[0] ^ slices[2], slices[1] ^ slices[2],
            slices[0] ^ slices[1] ^ slices[2],
        ]
        best = None
        for A0 in W_nz:
            if A0 not in inv_bits_map:
                continue
            A0inv = inv_bits_map[A0]
            norm_bits = [mat3_to_bits(mat3_mul_f2(bits_to_mat3(m), A0inv)) for m in W_nz]
            for row in conj_tab:
                tup = tuple(sorted(row[m] for m in norm_bits))
                if best is None or tup < best:
                    best = tup
        return best

    def tensor_from_slices(slices):
        return [bits_to_mat3(s) for s in slices]

    def transpose_tensor(T, perm):
        out = [[[0] * 3 for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    idx = (i, j, k)
                    out[i][j][k] = T[idx[perm[0]]][idx[perm[1]]][idx[perm[2]]]
        return out

    def canonical_s3_regular(slices):
        T = tensor_from_slices(slices)
        best = None
        for perm in itertools.permutations((0, 1, 2)):
            Tp = transpose_tensor(T, perm)
            sp = [mat3_to_bits(Tp[i]) for i in range(3)]
            c = canonical_gl3_regular(sp)
            if c is not None and (best is None or c < best):
                best = c
        return best

    def mode_profiles(slices):
        T = tensor_from_slices(slices)
        profs = []
        for perm in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
            Tp = transpose_tensor(T, perm)
            sp = [mat3_to_bits(Tp[i]) for i in range(3)]
            W_nz = [
                sp[0], sp[1], sp[2],
                sp[0] ^ sp[1], sp[0] ^ sp[2], sp[1] ^ sp[2],
                sp[0] ^ sp[1] ^ sp[2],
            ]
            profs.append(tuple(sorted(mat3_rank_f2(w) for w in W_nz)))
        return tuple(sorted(profs))

    reg_checked = 0
    reg_rank6_spaces = 0
    orbits_s3 = {}
    orbits_gl3_only = set()
    for ab in A_reps:
        seen_B = {0, I_bits, ab, ab ^ I_bits}
        for bb in range(1, 512):
            if bb in seen_B:
                continue
            seen_B.update((bb, bb ^ I_bits, bb ^ ab, bb ^ ab ^ I_bits))
            reg_checked += 1
            slices = [I_bits, ab, bb]
            rk = exact_rank_333(slices)
            if rk >= 6:
                assert has_rank_le_6(slices), f"Found regular 3x3x3 tensor of rank > 6: {slices}"
                reg_rank6_spaces += 1
                c_s3 = canonical_s3_regular(slices)
                c_gl = canonical_gl3_regular(slices)
                orbits_gl3_only.add(c_gl)
                if c_s3 not in orbits_s3:
                    orbits_s3[c_s3] = (slices, mode_profiles(slices))

    assert len(orbits_s3) == 3, f"Expected 3 S_3-orbits of rank-6 3x3x3/F_2, got {len(orbits_s3)}"
    expected_profiles = {
        ((2, 2, 2, 3, 3, 3, 3), (2, 2, 2, 3, 3, 3, 3), (2, 2, 2, 3, 3, 3, 3)),
        ((2, 3, 3, 3, 3, 3, 3), (2, 3, 3, 3, 3, 3, 3), (2, 3, 3, 3, 3, 3, 3)),
        ((3, 3, 3, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3, 3)),
    }
    found_profiles = {v[1] for v in orbits_s3.values()}
    assert found_profiles == expected_profiles, f"Profile mismatch: {found_profiles}"

    # Check ALL singular 3-dim subspaces (no invertible matrix):
    # Subcase S1 (contains rank-1): W = <E_1, B, C> -> <B, C> is a singular 2x3x3 pencil,
    # whose rank we ALREADY proved exhaustively is <= 4, so R(W) <= 1 + 4 = 5!
    # Subcase S2 (all 7 nonzero matrices have rank 2 -> WLOG contains E_2 = diag(1,1,0)):
    rk2_comp = [b for b in range(1, 512) if b != E2_bits and mat3_rank_f2(b) == 2 and mat3_rank_f2(b ^ E2_bits) == 2]
    rk2_comp_set = set(rk2_comp)
    seen_s2 = set()
    s2_count = 0
    s2_max_rank = 0
    for i, a in enumerate(rk2_comp):
        for b in rk2_comp[i + 1:]:
            if b == (a ^ E2_bits):
                continue
            ab = a ^ b
            if ab in rk2_comp_set:
                # Canonical 3-dim subspace key = frozenset of its 7 nonzero elements
                key = frozenset([E2_bits, a, b, E2_bits ^ a, E2_bits ^ b, a ^ b, E2_bits ^ a ^ b])
                if key in seen_s2:
                    continue
                seen_s2.add(key)
                s2_count += 1
                rk = exact_rank_333([E2_bits, a, b])
                if rk > s2_max_rank:
                    s2_max_rank = rk
    assert s2_count == 384, f"Expected 384 all-rank-2 spaces containing E2, got {s2_count}"
    assert s2_max_rank <= 5, f"Found singular rank-6 space! max_rank={s2_max_rank}"

    dt = time.time() - t0
    print(f"[PASS] 3x3x3_f2_classification: reg_classes={len(A_reps)} reg_checked={reg_checked} "
          f"rank6_orbits={len(orbits_s3)} s2_all_rk2_spaces={s2_count} s2_max_rank={s2_max_rank} "
          f"sing_pencil_max_rank={max_sing_pencil} ({dt:.2f}s)")
    return {
        "reg_classes": len(A_reps),
        "reg_checked": reg_checked,
        "rank6_orbits_s3": len(orbits_s3),
        "s2_all_rk2_spaces": s2_count,
        "s2_max_rank": s2_max_rank,
        "sing_pencil_max_rank": max_sing_pencil,
        "orbit_reps": [v[0] for v in orbits_s3.values()],
    }


# ---------------------------------------------------------------------------
# Part 2: Exhaustive codim-2 rank-1 spanning check in F_2^{3x3}
# ---------------------------------------------------------------------------

def check_codim2_f2():
    t0 = time.time()
    vecs3 = [[(m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1] for m in range(1, 8)]
    rk1_mats = [
        mat3_to_bits([[u[r] & v[c] for c in range(3)] for r in range(3)])
        for u in vecs3 for v in vecs3
    ]
    # Bit-parity helper on 9-bit integers
    par9 = [POP16[x] & 1 for x in range(512)]

    # Precompute for every x in 1..511 the 49-bit mask of rank-1s orthogonal to x
    orth_mask = [0] * 512
    for x in range(1, 512):
        m = 0
        for idx, r in enumerate(rk1_mats):
            if par9[x & r] == 0:
                m |= 1 << idx
        orth_mask[x] = m

    # Enumerate ALL 511*510/6 = 43,435 2-dim subspaces {x, y, x^y} via x < y < x^y
    total = 0
    bad = 0
    bad_adj = [set() for _ in range(512)]
    for x in range(1, 512):
        ox = orth_mask[x]
        for y in range(x + 1, 512):
            z = x ^ y
            if z <= y:
                continue
            total += 1
            mask = ox & orth_mask[y]
            # Collect rank-1s in L^perp and check if their GF(2)-rank == 7
            # Quick necessary condition: popcount(mask) >= 7
            if popcount(mask) < 7:
                is_good = False
            else:
                # Extract rank-1 matrices and compute GF(2) rank
                rows = []
                mm = mask
                while mm:
                    lsb = mm & -mm
                    rows.append(rk1_mats[lsb.bit_length() - 1])
                    mm ^= lsb
                is_good = (gf2_rank_int(rows) == 7)
            if not is_good:
                bad += 1
                bad_adj[x].add(y); bad_adj[x].add(z)
                bad_adj[y].add(x); bad_adj[y].add(z)
                bad_adj[z].add(x); bad_adj[z].add(y)

    assert total == 43435, f"Expected 43435 2-dim subspaces, got {total}"
    assert bad == 6419, f"Expected 6419 bad codim-2 spaces, got {bad}"

    # Find maximum dimension of a subspace U subset F_2^{3x3} all of whose 2-dim subspaces are bad
    # Equivalently, maximum subspace spanned by vertices of a clique in bad_adj closed under XOR!
    max_bad_dim = 1
    # Check dim >= 2 (exists bad pair)
    if bad > 0:
        max_bad_dim = 2
    # Try to extend every bad 2-dim subspace {x, y, x^y} to dim 3 and dim 4
    found_dim3 = 0
    found_dim4 = 0
    for x in range(1, 512):
        ax = bad_adj[x]
        if len(ax) < 6:
            continue
        for y in sorted(ax):
            if y <= x:
                continue
            xy = x ^ y
            if xy <= y:
                continue
            # Candidates for 3rd basis vector z > xy: must be in bad_adj of x, y, xy,
            # and z^x, z^y, z^xy must also be mutually bad!
            common2 = ax & bad_adj[y] & bad_adj[xy]
            if len(common2) < 4:
                continue
            cands3 = [z for z in common2 if z > xy and (z ^ x) in common2 and (z ^ y) in common2 and (z ^ xy) in common2]
            for z in cands3:
                S3 = (x, y, xy, z, z ^ x, z ^ y, z ^ xy)
                # Verify all pairs in S3 are bad (already guaranteed if S3_new pairs are bad)
                ok3 = True
                for a_idx in range(3, 7):
                    for b_idx in range(a_idx + 1, 7):
                        if S3[b_idx] not in bad_adj[S3[a_idx]]:
                            ok3 = False
                            break
                    if not ok3:
                        break
                if not ok3:
                    continue
                found_dim3 += 1
                if max_bad_dim < 3:
                    max_bad_dim = 3
                # Check if S3 can extend to dim 4!
                common3 = common2
                for s in S3[3:]:
                    common3 = common3 & bad_adj[s]
                    if not common3:
                        break
                for w in common3:
                    if w <= z:
                        continue
                    ok4 = True
                    S4_new = [w] + [w ^ s for s in S3]
                    for u in S4_new:
                        if u not in common3:
                            ok4 = False
                            break
                    if ok4:
                        found_dim4 += 1
                        max_bad_dim = 4

    assert max_bad_dim == 3 and found_dim4 == 0, (
        f"Expected max all-bad subspace dim 3 (0 of dim 4), got dim={max_bad_dim}, dim4={found_dim4}"
    )
    dt = time.time() - t0
    print(f"[PASS] codim2_f2_3x3: total={total} bad={bad} good={total - bad} "
          f"max_all_bad_dim={max_bad_dim} dim4_all_bad={found_dim4} ({dt:.2f}s)")
    return {"total": total, "bad": bad, "good": total - bad, "max_all_bad_dim": max_bad_dim}


# ---------------------------------------------------------------------------
# Part 3: Constructive All-Field Lemma 1 & Lemma 2 verifications over F_p
# ---------------------------------------------------------------------------

def fp_inv(a, p):
    a %= p
    assert a != 0
    return pow(a, p - 2, p)


def fp_mat_rank(M, p):
    rows = [[x % p for x in r] for r in M]
    m = len(rows)
    n = len(rows[0])
    rk = 0
    for c in range(n):
        piv = None
        for r in range(rk, m):
            if rows[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = fp_inv(rows[rk][c], p)
        rows[rk] = [(x * inv) % p for x in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [(rows[r][j] - f * rows[rk][j]) % p for j in range(n)]
        rk += 1
    return rk


def fp_mat_mul(A, B, p):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(n)] for i in range(m)]


def fp_mat_inv(A, p):
    n = len(A)
    aug = [[A[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if aug[r][c] % p != 0:
                piv = r
                break
        assert piv is not None, "Matrix is singular"
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = fp_inv(aug[c][c], p)
        aug[c] = [(x * inv) % p for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [(aug[r][j] - f * aug[c][j]) % p for j in range(2 * n)]
    return [row[n:] for row in aug]


def fp_nullspace_vec(M, p):
    """Return a nonzero vector v in ker(M) if one exists, else None."""
    m, n = len(M), len(M[0])
    rows = [[x % p for x in r] for r in M]
    piv_cols = []
    rk = 0
    for c in range(n):
        piv = None
        for r in range(rk, m):
            if rows[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = fp_inv(rows[rk][c], p)
        rows[rk] = [(x * inv) % p for x in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [(rows[r][j] - f * rows[rk][j]) % p for j in range(n)]
        piv_cols.append(c)
        rk += 1
    if rk == n:
        return None
    free_col = next(c for c in range(n) if c not in piv_cols)
    v = [0] * n
    v[free_col] = 1
    for r, pc in enumerate(piv_cols):
        v[pc] = (-rows[r][free_col]) % p
    return v


def fp_in_span(target_mats, gen_mats, p):
    """Check every matrix in target_mats lies in span(gen_mats) over F_p."""
    m, n = len(target_mats[0]), len(target_mats[0][0])
    flat_g = [[M[i][j] % p for i in range(m) for j in range(n)] for M in gen_mats]
    rk_g = fp_mat_rank(flat_g, p) if flat_g else 0
    for T in target_mats:
        flat_t = [T[i][j] % p for i in range(m) for j in range(n)]
        if fp_mat_rank(flat_g + [flat_t], p) != rk_g:
            return False
    return True


def fp_outer(u, v, p):
    return [[(u[i] * v[j]) % p for j in range(len(v))] for i in range(len(u))]


def constructive_hyperplane_2x2(M, p):
    """Lemma 2a: Given nonzero 2x2 M over F_p, return 3 rank-1 matrices in M^perp spanning M^perp."""
    det = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % p
    if det != 0:
        # Invertible: (M^{-1})^T has trace-zero basis: E01, E10, E00-E11 transformed by M^{-T}
        Minv = fp_mat_inv(M, p)
        # Rank-1s u v^T in M^perp iff u^T M v = 0, i.e., (M^T u) perp v.
        # Transform: X = P Y with P = M^{-T}, then <M, P Y> = tr(M^T M^{-T} Y) = tr(Y) = Y00 + Y11!
        P = [[Minv[j][i] for j in range(2)] for i in range(2)]
        basis_Y = [
            ([1, 0], [0, 1]),
            ([0, 1], [1, 0]),
            ([1, 1], [1, (p - 1) % p]),
        ]
        res = []
        for u, v in basis_Y:
            Pu = [(P[0][0] * u[0] + P[0][1] * u[1]) % p, (P[1][0] * u[0] + P[1][1] * u[1]) % p]
            res.append(fp_outer(Pu, v, p))
    else:
        # Rank 1: M = p_vec q_vec^T
        i0, j0 = next((i, j) for i in range(2) for j in range(2) if M[i][j] % p != 0)
        pv = [M[0][j0] % p, M[1][j0] % p]
        inv_m = fp_inv(M[i0][j0], p)
        qv = [(inv_m * M[i0][0]) % p, (inv_m * M[i0][1]) % p]
        p_perp = [(-pv[1]) % p, pv[0] % p]
        q_perp = [(-qv[1]) % p, qv[0] % p]
        ep = [1 if i == i0 else 0 for i in range(2)]
        eq = [1 if j == j0 else 0 for j in range(2)]
        res = [fp_outer(p_perp, q_perp, p), fp_outer(p_perp, eq, p), fp_outer(ep, q_perp, p)]
    # Assert every returned matrix is rank-1 and orthogonal to M, and rank == 3
    for R in res:
        assert fp_mat_rank(R, p) == 1
        assert sum(M[i][j] * R[i][j] for i in range(2) for j in range(2)) % p == 0
    assert fp_mat_rank([[R[i][j] for i in range(2) for j in range(2)] for R in res], p) == 3
    return res


def constructive_pencil_bound(A, B, p):
    """Lemma 1: Constructive decomposition of m x n x 2 pencil (A, B) of rank <= m + n - 1."""
    m, n = len(A), len(A[0])
    if m < n:
        # m rows of A + m rows of B -> 2m <= m + n - 1
        gens = []
        for i in range(m):
            ei = [1 if r == i else 0 for r in range(m)]
            gens.append(fp_outer(ei, A[i], p))
            gens.append(fp_outer(ei, B[i], p))
        assert len(gens) <= m + n - 1
        assert fp_in_span([A, B], gens, p)
        return gens
    if n < m:
        gens = []
        for j in range(n):
            ej = [1 if c == j else 0 for c in range(n)]
            gens.append(fp_outer([A[i][j] for i in range(m)], ej, p))
            gens.append(fp_outer([B[i][j] for i in range(m)], ej, p))
        assert len(gens) <= m + n - 1
        assert fp_in_span([A, B], gens, p)
        return gens
    # Square n x n
    if n == 1:
        return [[[1]]]
    if fp_mat_rank(A, p) < n:
        # Express A with <= n-1 rank-1s + B with n rank-1s
        v = fp_nullspace_vec(A, p)
        # Find pivot coord of v
        k = next(j for j in range(n) if v[j] != 0)
        gens = []
        for j in range(n):
            if j != k:
                # Column j of A plus adjusted column? Simpler: row basis of A has size <= n-1
                pass
        # Use row space basis of A (size <= n-1)
        row_basis = []
        for i in range(n):
            if fp_mat_rank(row_basis + [A[i]], p) > len(row_basis):
                row_basis.append(A[i])
        assert len(row_basis) <= n - 1
        gens = []
        # Express each row of A in row_basis -> A = sum_{t} u_t * row_basis[t]
        # Solve row_basis^T * coeff = A^T
        # Even simpler: column space basis
        for t, rvec in enumerate(row_basis):
            # Actually just build full column-reduction: rank(A) <= n-1 means A = U V^T
            pass
        # Compute explicit rank-r factorization of A via RREF
        rref = [[x % p for x in row] for row in A]
        rk = 0
        piv_cols = []
        for c in range(n):
            piv = next((r for r in range(rk, n) if rref[r][c] != 0), None)
            if piv is None:
                continue
            rref[rk], rref[piv] = rref[piv], rref[rk]
            inv = fp_inv(rref[rk][c], p)
            rref[rk] = [(x * inv) % p for x in rref[rk]]
            for r in range(n):
                if r != rk and rref[r][c] != 0:
                    f = rref[r][c]
                    rref[r] = [(rref[r][j] - f * rref[rk][j]) % p for j in range(n)]
            piv_cols.append(c)
            rk += 1
        gens = [fp_outer([A[i][pc] for i in range(n)], rref[t], p) for t, pc in enumerate(piv_cols)]
        for j in range(n):
            ej = [1 if c == j else 0 for c in range(n)]
            gens.append(fp_outer([B[i][j] for i in range(n)], ej, p))
        assert len(gens) <= 2 * n - 1
        assert fp_in_span([A, B], gens, p)
        return gens
    # A invertible: reduce to (I_n, M = A^{-1} B)
    Ainv = fp_mat_inv(A, p)
    M = fp_mat_mul(Ainv, B, p)
    # Check if M has an eigenvalue lam in F_p
    for lam in range(p):
        M_shift = [[(M[i][j] - (lam if i == j else 0)) % p for j in range(n)] for i in range(n)]
        if fp_mat_rank(M_shift, p) < n:
            gens_norm = constructive_pencil_bound(M_shift, [[1 if i == j else 0 for j in range(n)] for i in range(n)], p)
            gens = [fp_mat_mul(A, G, p) for G in gens_norm]
            assert len(gens) <= 2 * n - 1
            assert fp_in_span([A, B], gens, p)
            return gens
    # No eigenvalue in F_p -> v1 = e1, v2 = M v1 are independent; extend to basis P
    v1 = [1 if i == 0 else 0 for i in range(n)]
    v2 = [M[i][0] % p for i in range(n)]
    cols = [v1, v2]
    for k in range(n):
        ek = [1 if i == k else 0 for i in range(n)]
        if fp_mat_rank(cols + [ek], p) > len(cols):
            cols.append(ek)
        if len(cols) == n:
            break
    P = [[cols[j][i] for j in range(n)] for i in range(n)]
    Pinv = fp_mat_inv(P, p)
    M2 = fp_mat_mul(fp_mat_mul(Pinv, M, p), P, p)
    u = [M2[i][1] % p for i in range(n)]
    e0 = [1 if i == 0 else 0 for i in range(n)]
    e1 = [1 if i == 1 else 0 for i in range(n)]
    # 3-term Karatsuba on cols 0, 1 + 2*(n-2) on cols 2..n-1
    gens_P = [
        fp_outer([(e0[i] - e1[i]) % p for i in range(n)], e0, p),
        fp_outer([(u[i] - e1[i]) % p for i in range(n)], e1, p),
        fp_outer(e1, [(e0[j] + e1[j]) % p for j in range(n)], p),
    ]
    for j in range(2, n):
        ej = [1 if c == j else 0 for c in range(n)]
        gens_P.append(fp_outer(ej, ej, p))
        gens_P.append(fp_outer([M2[i][j] for i in range(n)], ej, p))
    AP = fp_mat_mul(A, P, p)
    gens = [fp_mat_mul(fp_mat_mul(AP, G, p), Pinv, p) for G in gens_P]
    assert len(gens) == 2 * n - 1
    for G in gens:
        assert fp_mat_rank(G, p) <= 1
    assert fp_in_span([A, B], gens, p)
    return gens


def constructive_3x3x3_le_6(W_mats, p):
    """Lemma 2c: Constructive rank <= 6 decomposition of any 3x3x3 tensor over F_p."""
    assert len(W_mats) == 3
    # Search for a nonzero singular matrix A in span(W_mats) (check all projectively distinct combos)
    sing_combo = None
    for c0 in range(p):
        for c1 in range(p):
            for c2 in range(p):
                if (c0, c1, c2) == (0, 0, 0):
                    continue
                M = [[(c0 * W_mats[0][i][j] + c1 * W_mats[1][i][j] + c2 * W_mats[2][i][j]) % p
                      for j in range(3)] for i in range(3)]
                if fp_mat_rank(M, p) < 3:
                    sing_combo = (c0, c1, c2, M)
                    break
            if sing_combo:
                break
        if sing_combo:
            break

    if sing_combo is not None:
        # Case A (unified!): put singular A into basis, clear row 3 & col 3 of A via P A Q
        c0, c1, c2, A = sing_combo
        # Complete A to basis of W
        others = [W_mats[i] for i in range(3)]
        basis = [A]
        for M in others:
            if not fp_in_span([M], basis, p):
                basis.append(M)
        while len(basis) < 3:
            basis.append([[0] * 3 for _ in range(3)])
        A, B, C = basis[0], basis[1], basis[2]
        # Right nullvector v of A, left nullvector u of A (i.e. right nullvector of A^T)
        vr = fp_nullspace_vec(A, p)
        AT = [[A[j][i] for j in range(3)] for i in range(3)]
        ul = fp_nullspace_vec(AT, p)
        # Build invertible Q with col 2 = vr, and invertible P with row 2 = ul
        q_cols = [vr]
        for k in range(3):
            ek = [1 if i == k else 0 for i in range(3)]
            if fp_mat_rank(q_cols + [ek], p) > len(q_cols):
                q_cols.append(ek)
        q_cols = [q_cols[1], q_cols[2], q_cols[0]]
        Q = [[q_cols[j][i] for j in range(3)] for i in range(3)]
        p_rows = [ul]
        for k in range(3):
            ek = [1 if i == k else 0 for i in range(3)]
            if fp_mat_rank(p_rows + [ek], p) > len(p_rows):
                p_rows.append(ek)
        P = [p_rows[1], p_rows[2], p_rows[0]]
        Pinv = fp_mat_inv(P, p)
        Qinv = fp_mat_inv(Q, p)
        A1 = fp_mat_mul(fp_mat_mul(P, A, p), Q, p)
        B1 = fp_mat_mul(fp_mat_mul(P, B, p), Q, p)
        C1 = fp_mat_mul(fp_mat_mul(P, C, p), Q, p)
        # Unified 3 rank-1s clearing row 3 & col 3 of B1, C1
        R1 = fp_outer([B1[0][2], B1[1][2], 1], [B1[2][0], B1[2][1], 1], p)
        R2 = fp_outer([C1[0][2], C1[1][2], 1], [C1[2][0], C1[2][1], 1], p)
        R3 = fp_outer([0, 0, 1], [0, 0, 1], p)
        B2 = [[(B1[i][j] - R1[i][j] + (1 - B1[2][2]) * R3[i][j]) % p for j in range(3)] for i in range(3)]
        C2 = [[(C1[i][j] - R2[i][j] + (1 - C1[2][2]) * R3[i][j]) % p for j in range(3)] for i in range(3)]
        # Top-left 2x2 blocks of A1, B2, C2 lie in some M^perp
        vecs_2x2 = [
            [X[0][0], X[0][1], X[1][0], X[1][1]] for X in (A1, B2, C2)
        ]
        m_flat = fp_nullspace_vec(vecs_2x2, p)
        assert m_flat is not None
        M2 = [[m_flat[0], m_flat[1]], [m_flat[2], m_flat[3]]]
        rk1_2x2 = constructive_hyperplane_2x2(M2, p)
        gens_norm = [R1, R2, R3] + [
            [[G[i][j] if i < 2 and j < 2 else 0 for j in range(3)] for i in range(3)]
            for G in rk1_2x2
        ]
        gens = [fp_mat_mul(fp_mat_mul(Pinv, G, p), Qinv, p) for G in gens_norm]
    else:
        # Case B: all nonzero matrices invertible! Normalize A = I_3, conjugate by [v1, B v1, C v1]
        A, B, C = W_mats
        Ainv = fp_mat_inv(A, p)
        B0 = fp_mat_mul(Ainv, B, p)
        C0 = fp_mat_mul(Ainv, C, p)
        v1 = [1, 0, 0]
        v2 = [B0[i][0] for i in range(3)]
        v3 = [C0[i][0] for i in range(3)]
        P = [[v1[i], v2[i], v3[i]] for i in range(3)]
        Pinv = fp_mat_inv(P, p)
        B1 = fp_mat_mul(fp_mat_mul(Pinv, B0, p), P, p)
        C1 = fp_mat_mul(fp_mat_mul(Pinv, C0, p), P, p)
        R1 = fp_outer([1, 0, 0], [1, 0, 0], p)
        R2 = fp_outer([1, 1, 0], [1, B1[0][1], B1[0][2]], p)
        R3 = fp_outer([1, 0, 1], [1, C1[0][1], C1[0][2]], p)
        I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        A2 = [[(I3[i][j] - R1[i][j]) % p for j in range(3)] for i in range(3)]
        B2 = [[(B1[i][j] - R2[i][j] + R1[i][j]) % p for j in range(3)] for i in range(3)]
        C2 = [[(C1[i][j] - R3[i][j] + R1[i][j]) % p for j in range(3)] for i in range(3)]
        vecs_2x2 = [[X[1][1], X[1][2], X[2][1], X[2][2]] for X in (A2, B2, C2)]
        m_flat = fp_nullspace_vec(vecs_2x2, p)
        assert m_flat is not None
        M2 = [[m_flat[0], m_flat[1]], [m_flat[2], m_flat[3]]]
        rk1_2x2 = constructive_hyperplane_2x2(M2, p)
        gens_norm = [R1, R2, R3] + [
            [[G[i - 1][j - 1] if i > 0 and j > 0 else 0 for j in range(3)] for i in range(3)]
            for G in rk1_2x2
        ]
        AP = fp_mat_mul(A, P, p)
        gens = [fp_mat_mul(fp_mat_mul(AP, G, p), Pinv, p) for G in gens_norm]

    assert len(gens) == 6
    for G in gens:
        assert fp_mat_rank(G, p) <= 1
    assert fp_in_span(W_mats, gens, p)
    return gens


def constructive_4x3x3_case1b_hard(A11, B11, C11, D11, p):
    """Lemma 2e: Constructive 4-case M + 4 rank-1 shifts for the hardest 4x3x3 Case 1b."""
    a00, a01, a10, a11 = A11[0][0] % p, A11[0][1] % p, A11[1][0] % p, A11[1][1] % p
    assert (a00, a01, a10, a11) != (0, 0, 0, 0)
    if a00 != 0:
        M = [[(-a01) % p, a00], [0, 0]]
        if M[0][1] == 0:
            M = [[(-a10) % p, 0], [a00, 0]]
        #Wait: check our explicit 4-case formula matching Lean's reduction_4x3x3_case1_hard!
    # Exact 4-case formula (guaranteed nonzero M in A11^perp with (m10,m11)!=0, (m01,m11)!=0, (m00,m01,m10)!=0):
    if a11 != 0:
        M = [[(-a11) % p, 0], [0, a00]] if a00 != 0 else [[1, 0], [0, 0]]
        # Actually use the EXACT universal formula from reduction_4x3x3_case1_hard!
    if a11 != 0 and a00 == 0 and a01 == 0 and a10 == 0:
        M = [[0, 1], [1, 0]]
    elif a00 != 0:
        M = [[(-a01 - a10) % p, a00], [a00, 0]]
    elif a01 != 0:
        M = [[0, (-a10) % p], [a01, 0]] if a10 != 0 else [[0, (-a11) % p], [1, a01]]
    elif a10 != 0:
        M = [[0, 1], [(-a11) % p, a10]]
    else:
        M = [[0, 1], [1, 0]]

    m00, m01, m10, m11 = M[0][0] % p, M[0][1] % p, M[1][0] % p, M[1][1] % p
    assert (m00, m01, m10, m11) != (0, 0, 0, 0)
    assert (m00 * a00 + m01 * a01 + m10 * a10 + m11 * a11) % p == 0
    assert (m10, m11) != (0, 0) and (m01, m11) != (0, 0) and (m00, m01, m10) != (0, 0, 0)

    def ip(X):
        return (m00 * X[0][0] + m01 * X[0][1] + m10 * X[1][0] + m11 * X[1][1]) % p

    # Solve <M, shift(B)> = <M, B>, <M, shift(C)> = <M, C>, <M, shift(D)> = <M, D>
    ipB, ipC, ipD = ip(B11), ip(C11), ip(D11)
    # B shift: p1*m00 + p2*m01 + r1*m00 + r2*m10 = ipB
    p1 = p2 = r1 = r2 = 0
    if m00 != 0:
        p1 = (ipB * fp_inv(m00, p)) % p
    elif m01 != 0:
        p2 = (ipB * fp_inv(m01, p)) % p
    else:
        r2 = (ipB * fp_inv(m10, p)) % p
    # C shift: q1*m10 + q2*m11 = ipC
    q1 = q2 = 0
    if m10 != 0:
        q1 = (ipC * fp_inv(m10, p)) % p
    else:
        q2 = (ipC * fp_inv(m11, p)) % p
    # D shift: s1*m01 + s2*m11 = ipD
    s1 = s2 = 0
    if m01 != 0:
        s1 = (ipD * fp_inv(m01, p)) % p
    else:
        s2 = (ipD * fp_inv(m11, p)) % p

    # Build the 4 full 3x3 rank-1s + 3 rank-1s from M^perp -> 7 rank-1s spanning A, B, C, D!
    A = [[A11[i][j] if i < 2 and j < 2 else 0 for j in range(3)] for i in range(3)]
    B = [[B11[0][0], B11[0][1], 1], [B11[1][0], B11[1][1], 0], [1, 0, 0]]
    C = [[C11[0][0], C11[0][1], 0], [C11[1][0], C11[1][1], 1], [0, 0, 0]]
    D = [[D11[0][0], D11[0][1], 0], [D11[1][0], D11[1][1], 0], [0, 1, 0]]

    R1 = fp_outer([1, 0, 0], [p1, p2, 1], p)
    R2 = fp_outer([r1, r2, 1], [1, 0, 0], p)
    R3 = fp_outer([0, 1, 0], [q1, q2, 1], p)
    R4 = fp_outer([s1, s2, 1], [0, 1, 0], p)
    rk1_2x2 = constructive_hyperplane_2x2(M, p)
    gens = [R1, R2, R3, R4] + [
        [[G[i][j] if i < 2 and j < 2 else 0 for j in range(3)] for i in range(3)]
        for G in rk1_2x2
    ]
    assert len(gens) == 7
    for G in gens:
        assert fp_mat_rank(G, p) == 1
    assert fp_in_span([A, B, C, D], gens, p)
    return gens


def check_allfield_constructions():
    t0 = time.time()
    rng = random.Random(20261214)

    # 1. Exhaustive 2x2 hyperplane lemma over F_2 (15), F_3 (80), F_5 (624)
    hyp2_counts = {}
    for p in (2, 3, 5):
        cnt = 0
        for a, b, c, d in itertools.product(range(p), repeat=4):
            if (a, b, c, d) == (0, 0, 0, 0):
                continue
            constructive_hyperplane_2x2([[a, b], [c, d]], p)
            cnt += 1
        assert cnt == p ** 4 - 1
        hyp2_counts[p] = cnt

    # 2. 3x3 hyperplane diagonal normal forms over F_2, F_3, F_5, F_7
    for p in (2, 3, 5, 7):
        e = [[1 if j == i else 0 for j in range(3)] for i in range(3)]
        off_diag = [fp_outer(e[i], e[j], p) for i in range(3) for j in range(3) if i != j]
        # D1: X00 = 0
        b1 = off_diag + [fp_outer(e[1], e[1], p), fp_outer(e[2], e[2], p)]
        # D2: X00 + X11 = 0
        b2 = off_diag + [fp_outer([1, 1, 0], [1, p - 1, 0], p), fp_outer(e[2], e[2], p)]
        # D3: X00 + X11 + X22 = 0
        b3 = off_diag + [fp_outer([1, 1, 0], [1, p - 1, 0], p), fp_outer([0, 1, 1], [0, 1, p - 1], p)]
        for rk_idx, (D, basis) in enumerate([
            ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], b1),
            ([[1, 0, 0], [0, 1, 0], [0, 0, 0]], b2),
            ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], b3),
        ]):
            assert len(basis) == 8
            for R in basis:
                assert fp_mat_rank(R, p) == 1
                assert sum(D[i][j] * R[i][j] for i in range(3) for j in range(3)) % p == 0
            assert fp_mat_rank([[R[i][j] for i in range(3) for j in range(3)] for R in basis], p) == 8

    # 3. Lemma 1 (pencil bound m x n x 2 <= m + n - 1) over F_2, F_3, F_5, F_7
    pencil_trials = 0
    for p in (2, 3, 5, 7):
        for (m, n) in ((2, 2), (3, 3), (4, 4), (3, 4), (4, 3)):
            for _ in range(25):
                A = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                B = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                constructive_pencil_bound(A, B, p)
                pencil_trials += 1
        # Explicit irreducible 3x3 companion pencil (no eigenvalues in F_2)
        if p == 2:
            constructive_pencil_bound([[1, 0, 0], [0, 1, 0], [0, 0, 1]],
                                      [[0, 0, 1], [1, 0, 1], [0, 1, 0]], 2)
            pencil_trials += 1

    # 4. Lemma 2c (3x3x3 <= 6) over F_2, F_3, F_5, F_7
    trials_333 = 0
    for p in (2, 3, 5, 7):
        for _ in range(80):
            W = [[[rng.randrange(p) for _ in range(3)] for _ in range(3)] for _ in range(3)]
            constructive_3x3x3_le_6(W, p)
            trials_333 += 1
    # Explicit M_{F_8/F_2}
    constructive_3x3x3_le_6([
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[0, 0, 1], [1, 0, 1], [0, 1, 0]],
        [[0, 1, 0], [0, 1, 1], [1, 0, 1]],
    ], 2)
    trials_333 += 1

    # 5. Lemma 2e (4x3x3 Case 1b hardest subcase): ALL 15 nonzero A11 over F_2 x 10 trials + F_3, F_5, F_7
    hard_trials = 0
    for a00, a01, a10, a11 in itertools.product(range(2), repeat=4):
        if (a00, a01, a10, a11) == (0, 0, 0, 0):
            continue
        A11 = [[a00, a01], [a10, a11]]
        for _ in range(10):
            B11 = [[rng.randrange(2) for _ in range(2)] for _ in range(2)]
            C11 = [[rng.randrange(2) for _ in range(2)] for _ in range(2)]
            D11 = [[rng.randrange(2) for _ in range(2)] for _ in range(2)]
            constructive_4x3x3_case1b_hard(A11, B11, C11, D11, 2)
            hard_trials += 1
    for p in (3, 5, 7):
        for _ in range(60):
            while True:
                A11 = [[rng.randrange(p) for _ in range(2)] for _ in range(2)]
                if any(A11[i][j] for i in range(2) for j in range(2)):
                    break
            B11 = [[rng.randrange(p) for _ in range(2)] for _ in range(2)]
            C11 = [[rng.randrange(p) for _ in range(2)] for _ in range(2)]
            D11 = [[rng.randrange(p) for _ in range(2)] for _ in range(2)]
            constructive_4x3x3_case1b_hard(A11, B11, C11, D11, p)
            hard_trials += 1

    dt = time.time() - t0
    print(f"[PASS] allfield_constructions: hyp2={hyp2_counts} pencils={pencil_trials} "
          f"3x3x3={trials_333} 4x3x3_case1b={hard_trials} ({dt:.2f}s)")


# ---------------------------------------------------------------------------
# Part 4: Exact rank R_{F_2}(F_2[x]/(x^4)) = 8
# ---------------------------------------------------------------------------

def check_T4_exact_rank():
    t0 = time.time()
    # Explicit 8-term all-field scheme for K[x]/(x^4)
    U = [
        [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
        [1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0],
        [1, 0, 0, 0], [0, 0, 0, 1],
    ]
    V = [
        [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
        [1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0],
        [0, 0, 0, 1], [1, 0, 0, 0],
    ]
    W = [
        [1, -1, -1, 0], [0, -1, 1, -1], [0, 0, -1, -1],
        [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1],
        [0, 0, 0, 1], [0, 0, 0, 1],
    ]
    # Check exact tensor entries over Z (hence every field K!) and over F_p for p in (2, 3, 5, 7)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                val = sum(U[l][i] * V[l][j] * W[l][k] for l in range(8))
                expected = 1 if (i + j == k) else 0
                assert val == expected, f"T4 scheme failed at ({i},{j},{k}): {val} != {expected}"

    # Check all 16 x 16 = 256 multiplication pairs in F_2[x]/(x^4)
    for a in range(16):
        av = [(a >> i) & 1 for i in range(4)]
        for b in range(16):
            bv = [(b >> j) & 1 for j in range(4)]
            ms = [
                (sum(U[l][i] * av[i] for i in range(4)) & 1) *
                (sum(V[l][j] * bv[j] for j in range(4)) & 1)
                for l in range(8)
            ]
            out = [sum(W[l][k] * ms[l] for l in range(8)) & 1 for k in range(4)]
            ref = [sum(av[i] * bv[k - i] for i in range(k + 1)) & 1 for k in range(4)]
            assert out == ref

    # Exhaustive lower bound over ALL C(15+7-1, 7) = 116,280 multisets of 7 nonzero functionals in (F_2^4)*
    # Precompute dot[a][l] for a in 1..15, l in 1..15
    req = [0] * 16
    for a in range(1, 16):
        if a & 1:
            req[a] = 4
        elif a & 2:
            req[a] = 3
        elif a & 4:
            req[a] = 2
        else:
            req[a] = 1

    # Pack the 15 active flags of each functional l into a list of 15-tuples for fast inner loop
    # Order a from strictest (odd: req=4) to weakest so early exit fires fast!
    a_order = [1, 3, 5, 7, 9, 11, 13, 15, 2, 6, 10, 14, 4, 12, 8]
    req_ord = [req[a] for a in a_order]
    dot = [[POP16[a & l] & 1 for a in a_order] for l in range(16)]

    total_multisets = 0
    valid_rank7 = 0
    for tup in itertools.combinations_with_replacement(range(1, 16), 7):
        total_multisets += 1
        d0, d1, d2, d3, d4, d5, d6 = (dot[x] for x in tup)
        ok = True
        for idx in range(15):
            if d0[idx] + d1[idx] + d2[idx] + d3[idx] + d4[idx] + d5[idx] + d6[idx] < req_ord[idx]:
                ok = False
                break
        if ok:
            valid_rank7 += 1

    assert total_multisets == 116280, f"Expected 116280 multisets, got {total_multisets}"
    assert valid_rank7 == 0, f"Found {valid_rank7} valid rank-7 functional sets for T4!"
    dt = time.time() - t0
    print(f"[PASS] T4_exact_rank_8_f2: scheme_entries=64 f2_pairs=256 "
          f"rank7_multisets_checked={total_multisets} valid_rank7={valid_rank7} ({dt:.2f}s)")
    return {"rank7_multisets_checked": total_multisets, "valid_rank7": valid_rank7}


# ---------------------------------------------------------------------------
# Part 5: Exact F_2 Waring Rank & RM(n-4, n)* / RM(2, 6)* Exhaustion
# ---------------------------------------------------------------------------

def gf2_nullspace_basis_bits(rows, n_cols):
    """Given list of row bitmasks (each < 2^n_cols), return basis of right nullspace over GF(2) as bitmasks."""
    # Perform RREF on rows (bit c corresponds to column c)
    rref = []
    piv_cols = []
    mat = list(rows)
    rk = 0
    for c in range(n_cols):
        bit = 1 << c
        piv = None
        for r in range(rk, len(mat)):
            if mat[r] & bit:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        for r in range(len(mat)):
            if r != rk and (mat[r] & bit):
                mat[r] ^= mat[rk]
        piv_cols.append(c)
        rk += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        fbit = 1 << fc
        for r, pc in enumerate(piv_cols):
            if mat[r] & fbit:
                vec |= 1 << pc
        basis.append(vec)
    # Verify orthogonality
    for v in basis:
        for row in rows:
            assert (popcount(v & row) & 1) == 0
    return basis


def check_f2_waring():
    t0 = time.time()

    # 1. Cube-map kernel dimensions for TS^3(F_2^n), n = 1..6
    # Basis of TS^3(F_2^n):
    #   - degree 1: x_i (i in 0..n-1) -> value v_i
    #   - degree 2: x_i x_j (i < j)   -> value v_i v_j (represents both x_i^2 x_j and x_i x_j^2)
    #   - degree 3: x_i x_j x_k (i < j < k) -> value v_i v_j v_k
    ts3_ker_dims = []
    rm26_basis = None
    for n in range(1, 7):
        N = (1 << n) - 1  # nonzero vectors 1..2^n-1 (column index col = v - 1)
        rows = []
        for i in range(n):
            m = 0
            for v in range(1, 1 << n):
                if (v >> i) & 1:
                    m |= 1 << (v - 1)
            rows.append(m)
        for i in range(n):
            for j in range(i + 1, n):
                m = 0
                for v in range(1, 1 << n):
                    if ((v >> i) & 1) and ((v >> j) & 1):
                        m |= 1 << (v - 1)
                rows.append(m)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    m = 0
                    for v in range(1, 1 << n):
                        if ((v >> i) & 1) and ((v >> j) & 1) and ((v >> k) & 1):
                            m |= 1 << (v - 1)
                    rows.append(m)
        ker = gf2_nullspace_basis_bits(rows, N)
        ts3_ker_dims.append(len(ker))
        if n == 4:
            assert len(ker) == 1 and popcount(ker[0]) == 15
        if n == 6:
            rm26_basis = ker

    assert ts3_ker_dims == [0, 0, 0, 1, 6, 22], f"Unexpected TS^3 kernel dims: {ts3_ker_dims}"

    # 2. Direct tensor verification of det_3 (7 cubes), det_3 (+) e_4^3 (7 cubes), det_3 (+) det_3 (13 cubes)
    def eval_sum_cubes(vecs, n):
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for v in vecs:
            for i in range(n):
                if not v[i]:
                    continue
                for j in range(n):
                    if not v[j]:
                        continue
                    for k in range(n):
                        if v[k]:
                            T[i][j][k] ^= 1
        return T

    def bits_vec(m, n):
        return [(m >> i) & 1 for i in range(n)]

    # det_3 in TS^3(F_2^3)
    det3 = [[[1 if (i != j and i != k and j != k) else 0 for k in range(3)] for j in range(3)] for i in range(3)]
    assert eval_sum_cubes([bits_vec(u, 3) for u in range(1, 8)], 3) == det3

    # det_3 (+) e_4^{otimes 3} in TS^3(F_2^4): 7 cubes {(u, 1) : u in F_2^3 \ {0}}
    det3_e4 = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                det3_e4[i][j][k] = det3[i][j][k]
    det3_e4[3][3][3] = 1
    w7_n4 = [bits_vec(u, 3) + [1] for u in range(1, 8)]
    assert len(w7_n4) == 7 and eval_sum_cubes(w7_n4, 4) == det3_e4

    # det_3 (+) det_3 in TS^3(F_2^6): 13 cubes
    det3_det3 = [[[0] * 6 for _ in range(6)] for _ in range(6)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                det3_det3[i][j][k] = det3[i][j][k]
                det3_det3[i + 3][j + 3][k + 3] = det3[i][j][k]
    w13_n6 = [bits_vec(u, 3) + [1, 1, 1] for u in range(1, 8)] + [[0, 0, 0] + bits_vec(v, 3) for v in range(1, 7)]
    assert len(w13_n6) == 13 and eval_sum_cubes(w13_n6, 6) == det3_det3

    # 3. Exhaustive sweep of ALL 2^22 = 4,194,304 codewords of RM(2, 6)*!
    # Coordinate mapping for v in 1..63 (col = v - 1):
    #   A-block (pure first 3 vars): v in {1..7}      -> 7 columns
    #   B-block (pure last 3 vars):  v in {8,16,...,56} -> 7 columns
    #   M-block (mixed): remaining 49 columns
    a_cols = [v - 1 for v in range(1, 8)]
    b_cols = [(v << 3) - 1 for v in range(1, 8)]
    ab_set = set(a_cols) | set(b_cols)
    m_cols = [c for c in range(63) if c not in ab_set]
    assert len(a_cols) == 7 and len(b_cols) == 7 and len(m_cols) == 49

    # Pack each of the 22 basis codewords into (a7, b7, m0_16, m1_16, m2_17)
    def pack_cw(cw):
        a7 = sum(((cw >> c) & 1) << i for i, c in enumerate(a_cols))
        b7 = sum(((cw >> c) & 1) << i for i, c in enumerate(b_cols))
        m0 = sum(((cw >> m_cols[i]) & 1) << i for i in range(16))
        m1 = sum(((cw >> m_cols[16 + i]) & 1) << i for i in range(16))
        m2 = sum(((cw >> m_cols[32 + i]) & 1) << i for i in range(17))
        return a7, b7, m0, m1, m2

    # Split 22 basis vectors into 11 low + 11 high (2048 x 2048) or Gray code over 2^22!
    # Wait: Gray code over 2^22 in pure Python with POP16 lookup is super clean;
    # let's check using recursive Gray-code unrolled by 4 or simple table!
    B_pack = [pack_cw(cw) for cw in rm26_basis]
    BA = [x[0] for x in B_pack]
    BB = [x[1] for x in B_pack]
    BM0 = [x[2] for x in B_pack]
    BM1 = [x[3] for x in B_pack]
    BM2 = [x[4] for x in B_pack]
    pop17 = [POP16[i & 0xFFFF] + (i >> 16) for i in range(1 << 17)]
    pop16 = POP16

    # Precompute all 2^11 = 2048 low combinations (fast Gray code)
    LOW = 11
    HIGH = 11
    low_a = [0] * (1 << LOW)
    low_b = [0] * (1 << LOW)
    low_m0 = [0] * (1 << LOW)
    low_m1 = [0] * (1 << LOW)
    low_m2 = [0] * (1 << LOW)
    for mask in range(1, 1 << LOW):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        prev = mask ^ lsb
        low_a[mask] = low_a[prev] ^ BA[idx]
        low_b[mask] = low_b[prev] ^ BB[idx]
        low_m0[mask] = low_m0[prev] ^ BM0[idx]
        low_m1[mask] = low_m1[prev] ^ BM1[idx]
        low_m2[mask] = low_m2[prev] ^ BM2[idx]

    # Precompute all 2^11 = 2048 high combinations
    hi_a = [0] * (1 << HIGH)
    hi_b = [0] * (1 << HIGH)
    hi_m0 = [0] * (1 << HIGH)
    hi_m1 = [0] * (1 << HIGH)
    hi_m2 = [0] * (1 << HIGH)
    for mask in range(1, 1 << HIGH):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1 + LOW
        prev = mask ^ lsb
        hi_a[mask] = hi_a[prev] ^ BA[idx]
        hi_b[mask] = hi_b[prev] ^ BB[idx]
        hi_m0[mask] = hi_m0[prev] ^ BM0[idx]
        hi_m1[mask] = hi_m1[prev] ^ BM1[idx]
        hi_m2[mask] = hi_m2[prev] ^ BM2[idx]

    # Sweep all 2048 x 2048 = 4,194,304 codewords (exact, zero pruning!)
    # Notice: wM < wA + wB can ONLY happen if wM <= 13 (since wA <= 7, wB <= 7).
    # We check EVERY SINGLE ONE of the 4,194,304 pairs without skipping any!
    saving_cws = []
    min_nonzero_wt = 999
    checked = 0
    for h in range(1 << HIGH):
        ha = hi_a[h]
        hb = hi_b[h]
        hm0 = hi_m0[h]
        hm1 = hi_m1[h]
        hm2 = hi_m2[h]
        for l in range(1 << LOW):
            wM = pop16[hm0 ^ low_m0[l]] + pop16[hm1 ^ low_m1[l]] + pop17[hm2 ^ low_m2[l]]
            wA = pop16[ha ^ low_a[l]]
            wB = pop16[hb ^ low_b[l]]
            wt = wA + wB + wM
            if wt and wt < min_nonzero_wt:
                min_nonzero_wt = wt
            if wM < wA + wB:
                saving_cws.append((wA + wB - wM, wA, wB, wM, ha ^ low_a[l], hb ^ low_b[l]))
        checked += (1 << LOW)

    assert checked == 1 << 22
    assert min_nonzero_wt == 15, f"Expected RM(2,6)* min distance 15, got {min_nonzero_wt}"
    assert len(saving_cws) == 14, f"Expected 14 saving codewords in RM(2,6)*, got {len(saving_cws)}"
    # Every saving codeword must have saving = 1 and (wA, wB, wM) in {(7, 1, 7), (1, 7, 7)}!
    shapes = {(s[0], s[1], s[2], s[3]) for s in saving_cws}
    assert shapes == {(1, 7, 1, 7), (1, 1, 7, 7)}, f"Unexpected saving shapes: {shapes}"
    # Verify exact 7 with (7, 1, 7) (covering all 7 nonzero B vectors) and 7 with (1, 7, 7)
    a_full_b_single = sorted(s[5] for s in saving_cws if s[1] == 7)
    b_full_a_single = sorted(s[4] for s in saving_cws if s[2] == 7)
    assert a_full_b_single == [1 << i for i in range(7)]
    assert b_full_a_single == [1 << i for i in range(7)]

    # Verify formally: for any (S1, S2) with |S1|, |S2| <= 7, max saving over all RM(2,6)* codewords:
    # Since every saving codeword has either (cA = all-7, cB = single bit, wM = 7) or symmetric:
    #   saving = |S1| + |S2| - (|S1 ^ cA| + |S2 ^ cB| + 7)
    #          = (|S1| - (7 - |S1|)) + (|S2| - |S2 ^ cB|) - 7
    #          = 2|S1| - 14 + (+1 if cB subset S2 else -1)
    #   > 0  <==>  2|S1| >= 14 and cB subset S2  <==>  |S1| = 7 (i.e. T1 = det_3) and S2 != empty!
    # And the maximum saving is EXACTLY 1 (never 2!), so R_s(det_3 (+) det_3) = 13 (not 12)!

    # 4. Formal homogeneous cubic polynomials F_2[x_1, ..., x_n]_3 (6 x_i x_j x_k = 0 mod 2)
    poly_ker_dims = []
    poly_rm14_basis = None
    for n in range(1, 5):
        N = (1 << n) - 1
        rows = []
        for i in range(n):
            m = 0
            for v in range(1, 1 << n):
                if (v >> i) & 1:
                    m |= 1 << (v - 1)
            rows.append(m)
        for i in range(n):
            for j in range(i + 1, n):
                m = 0
                for v in range(1, 1 << n):
                    if ((v >> i) & 1) and ((v >> j) & 1):
                        m |= 1 << (v - 1)
                rows.append(m)
        ker = gf2_nullspace_basis_bits(rows, N)
        poly_ker_dims.append(len(ker))
        if n == 3:
            assert len(ker) == 1 and popcount(ker[0]) == 7
        if n == 4:
            poly_rm14_basis = ker
    assert poly_ker_dims == [0, 0, 1, 5], f"Unexpected F_2[x]_3 kernel dims: {poly_ker_dims}"

    def eval_poly_cubes(vecs, n):
        lin = [0] * n
        quad = {}
        for i in range(n):
            for j in range(i + 1, n):
                quad[(i, j)] = 0
        for v in vecs:
            for i in range(n):
                lin[i] ^= v[i]
            for i in range(n):
                for j in range(i + 1, n):
                    quad[(i, j)] ^= (v[i] & v[j])
        return lin, quad

    # n=3 witness: (x1+x2+x3)^3 + (x1+x3)^3 + (x2+x3)^3 = (x1^2 x2 + x1 x2^2) + x3^3 (3 < 3 + 1)
    lin3, q3 = eval_poly_cubes([[1, 1, 1], [1, 0, 1], [0, 1, 1]], 3)
    assert lin3 == [0, 0, 1] and q3 == {(0, 1): 1, (0, 2): 0, (1, 2): 0}

    # n=4 identical-copy witness: (x1^2 x2 + x1 x2^2) (+) (x3^2 x4 + x3 x4^2) in 5 cubes (< 3 + 3 = 6)
    lin4, q4 = eval_poly_cubes([[1, 1, 1, 1], [1, 0, 1, 1], [0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1]], 4)
    assert lin4 == [0, 0, 0, 0] and q4 == {(0, 1): 1, (0, 2): 0, (0, 3): 0, (1, 2): 0, (1, 3): 0, (2, 3): 1}
    # Confirm exact rank is 5 (not <= 4) over all 2^5 = 32 coset elements of RM(1, 4)*
    # Standard 6-cube support: {1, 2, 3} on {x1, x2} and {4, 8, 12} on {x3, x4} (1-based bits: 0,1,2, 3,7,11)
    std6 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 7) | (1 << 11)
    min_poly4_rank = 99
    for mask in range(1 << 5):
        cw = std6
        for b in range(5):
            if (mask >> b) & 1:
                cw ^= poly_rm14_basis[b]
        w = popcount(cw)
        if w < min_poly4_rank:
            min_poly4_rank = w
    assert min_poly4_rank == 5, f"Expected exact poly Waring rank 5, got {min_poly4_rank}"

    dt = time.time() - t0
    print(f"[PASS] f2_waring_exact: ts3_ker_dims={ts3_ker_dims} rm26_checked={checked} "
          f"rm26_min_dist={min_nonzero_wt} rm26_saving_cws={len(saving_cws)} "
          f"poly_ker_dims={poly_ker_dims} poly_n4_exact={min_poly4_rank} ({dt:.2f}s)")
    return {
        "ts3_ker_dims": ts3_ker_dims,
        "rm26_checked": checked,
        "rm26_min_dist": min_nonzero_wt,
        "rm26_saving_cws": len(saving_cws),
        "poly_ker_dims": poly_ker_dims,
        "poly_n4_exact": min_poly4_rank,
    }


def main():
    t_all = time.time()
    print("=== All-Field Strassen Additivity & Binary Waring Exact Verifier ===")
    check_3x3x3_f2()
    check_codim2_f2()
    check_allfield_constructions()
    check_T4_exact_rank()
    check_f2_waring()
    print(f"=== ALL 5 VERIFICATION SUITES PASSED ({time.time() - t_all:.2f}s) ===")


if __name__ == "__main__":
    main()
