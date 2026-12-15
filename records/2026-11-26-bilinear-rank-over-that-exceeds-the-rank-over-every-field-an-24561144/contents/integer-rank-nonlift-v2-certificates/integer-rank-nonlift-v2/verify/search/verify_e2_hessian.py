#!/usr/bin/env python3
"""
Standalone, zero-dependency, pure-Python, zero-float verifier for Ramified e<=2
Zero-Hessian Dual Obstruction bundles.

For each bundle JSON:
  1. Verifies base_scheme is exact over GF(2) (0 tensor errors) and computes s^(1) mod 2.
  2. Verifies dual witness w satisfies w^T J == 0 (mod 2) and w^T s^(1) == 1 (mod 2).
  3. Computes full exact ker(J) basis over GF(2) (via exact Python bitset RREF of J).
  4. Evaluates the quadratic form q_w(X1) = w^T Q(X0; X1) (diagonal) AND its polar bilinear
     form B_w(X1, Y1) = q_w(X1+Y1)+q_w(X1)+q_w(Y1) (all pairs) on the ENTIRE basis of ker(J),
     asserting diag_nz == 0 and bilin_nz == 0!
"""
import json, os
import sys
import time


def verify_e2_bundle(bundle_path):
    t0 = time.time()
    bundle = json.load(open(bundle_path))
    assert bundle["proof_type"] == "hensel_obstruction"
    assert bundle["base_ring"] == "GF(2)"
    sc = json.load(open(os.path.join(os.path.dirname(os.path.abspath(bundle_path)), bundle["base_scheme_path"])))
    n, m, p = sc["format"]
    R = sc["rank"]
    assert sc["field"] == "GF(2)"
    D0, D1, D2 = n * m, m * p, p * n
    Neq = D0 * D1 * D2
    stride = D0 + D1 + D2
    Nvar = R * stride

    A, B, C = [], [], []
    for t in sc["terms"]:
        a = [int(x) for row in t["a"] for x in row]
        b = [int(x) for row in t["b"] for x in row]
        c = [int(x) for row in t["c"] for x in row]
        assert all(x in (0, 1) for x in a + b + c)
        A.append(a); B.append(b); C.append(c)

    # 1. Exact F_Z and s^(1) mod 2
    F_int = [0] * Neq
    for r in range(R):
        nza = [u for u, x in enumerate(A[r]) if x]
        nzb = [v for v, x in enumerate(B[r]) if x]
        nzc = [w for w, x in enumerate(C[r]) if x]
        for u in nza:
            uo = u * D1 * D2
            for v in nzb:
                uvo = uo + v * D2
                for w in nzc:
                    F_int[uvo + w] += 1
    T = [0] * Neq
    for i in range(n):
        for j in range(m):
            for l in range(p):
                T[((i * m + j) * D1 + (j * p + l)) * D2 + (l * n + i)] = 1
    s1 = [0] * Neq
    for idx in range(Neq):
        diff = F_int[idx] - T[idx]
        assert (diff & 1) == 0, f"GF(2) tensor error at {idx}"
        s1[idx] = (diff >> 1) & 1

    # Build Jacobian J rows (Neq rows, Nvar bits)
    J_rows = [0] * Neq
    for r in range(R):
        base = r * stride
        nza = [u for u, x in enumerate(A[r]) if x]
        nzb = [v for v, x in enumerate(B[r]) if x]
        nzc = [w for w, x in enumerate(C[r]) if x]
        for u in range(D0):
            bit = 1 << (base + u)
            uo = u * D1 * D2
            for v in nzb:
                uvo = uo + v * D2
                for w in nzc:
                    J_rows[uvo + w] ^= bit
        for v in range(D1):
            bit = 1 << (base + D0 + v)
            for u in nza:
                uvo = (u * D1 + v) * D2
                for w in nzc:
                    J_rows[uvo + w] ^= bit
        for w in range(D2):
            bit = 1 << (base + D0 + D1 + w)
            for u in nza:
                uo = u * D1 * D2
                for v in nzb:
                    J_rows[uo + v * D2 + w] ^= bit

    # 2. Verify dual witness w
    w_xor_J = 0
    w_dot_s1 = 0
    W_supp = []
    seen = set()
    for i_idx, j_idx, k_idx, l_idx, q_idx, s_idx, val in bundle["dual_certificate"]:
        assert val == 1
        u = i_idx * m + j_idx
        v = k_idx * p + l_idx
        ww = q_idx * n + s_idx
        flat = (u * D1 + v) * D2 + ww
        assert flat not in seen
        seen.add(flat)
        W_supp.append((u, v, ww))
        w_xor_J ^= J_rows[flat]
        w_dot_s1 ^= s1[flat]
    assert w_xor_J == 0, "w^T J != 0 mod 2!"
    assert w_dot_s1 == 1, "w^T s^(1) != 1 mod 2!"

    # 3. Exact bitset RREF of J to get full basis of ker(J) (row-pivot by LSB for speed on sparse rows!)
    # Use pivot dictionary keyed by pivot col -> row bitset
    piv_by_col = {}
    for row in J_rows:
        x = row
        while x:
            lsb = x & -x
            col = lsb.bit_length() - 1
            pr = piv_by_col.get(col)
            if pr is None:
                piv_by_col[col] = x
                break
            x ^= pr
    # Back-substitute so piv_by_col is in exact RREF!
    piv_cols_sorted = sorted(piv_by_col.keys(), reverse=True)
    for col in piv_cols_sorted:
        row = piv_by_col[col]
        # Clear higher pivot bits in row
        tmp = row ^ (1 << col)
        while tmp:
            lsb = tmp & -tmp
            c2 = lsb.bit_length() - 1
            if c2 in piv_by_col:
                row ^= piv_by_col[c2]
                tmp = row ^ (1 << col)
            else:
                tmp ^= lsb
        piv_by_col[col] = row

    rk_J = len(piv_by_col)
    free_cols = [c for c in range(Nvar) if c not in piv_by_col]
    ker_dim = len(free_cols)

    # Extract ker(J) basis as list of (A_k, B_k, C_k) bitsets per term r!
    # Wait: even faster — build exact block-diagonal upper-triangular bilinear matrix U_w per term r!
    # For each term r:
    #   M_bc[r][v] = bitmask over w of (sum_u a0[r,u] W[u,v,w] mod 2)
    #   M_ac[r][u] = bitmask over w of (sum_v b0[r,v] W[u,v,w] mod 2)
    #   M_ab[r][u] = bitmask over v of (sum_w c0[r,w] W[u,v,w] mod 2)
    M_bc = [[0] * D1 for _ in range(R)]
    M_ac = [[0] * D0 for _ in range(R)]
    M_ab = [[0] * D0 for _ in range(R)]
    for u, v, ww in W_supp:
        bw = 1 << ww
        bv = 1 << v
        for r in range(R):
            if A[r][u]: M_bc[r][v] ^= bw
            if B[r][v]: M_ac[r][u] ^= bw
            if C[r][ww]: M_ab[r][u] ^= bv

    # Build ker(J) basis vectors as per-term (a_bits, b_bits, c_bits)
    # First map each pivot col to its row bitset restricted to free cols? Easier: build each basis vec directly!
    ker_a = [[0] * R for _ in range(ker_dim)]
    ker_b = [[0] * R for _ in range(ker_dim)]
    ker_c = [[0] * R for _ in range(ker_dim)]

    def set_var(bi, col):
        r, off = divmod(col, stride)
        if off < D0:
            ker_a[bi][r] |= (1 << off)
        elif off < D0 + D1:
            ker_b[bi][r] |= (1 << (off - D0))
        else:
            ker_c[bi][r] |= (1 << (off - D0 - D1))

    free_idx = {fc: bi for bi, fc in enumerate(free_cols)}
    for bi, fc in enumerate(free_cols):
        set_var(bi, fc)
    for pc, row in piv_by_col.items():
        tmp = row ^ (1 << pc)
        while tmp:
            lsb = tmp & -tmp
            fc = lsb.bit_length() - 1
            set_var(free_idx[fc], pc)
            tmp ^= lsb

    # 4. Evaluate P[alpha, beta] = sum_r (b_a^T M_bc c_b + a_a^T M_ac c_b + a_a^T M_ab b_b) mod 2!
    # Precompute for each alpha and r:
    #   Mb_c_vec[alpha][r] = M_bc[r]^T b_a (bitmask over D2)
    #   Ma_c_vec[alpha][r] = M_ac[r]^T a_a (bitmask over D2)
    #   Ma_b_vec[alpha][r] = M_ab[r]^T a_a (bitmask over D1)
    Mb_c = [[0] * R for _ in range(ker_dim)]
    Ma_c = [[0] * R for _ in range(ker_dim)]
    Ma_b = [[0] * R for _ in range(ker_dim)]
    for al in range(ker_dim):
        for r in range(R):
            ba = ker_b[al][r]
            if ba:
                acc = 0
                tmp = ba
                while tmp:
                    lsb = tmp & -tmp
                    acc ^= M_bc[r][lsb.bit_length() - 1]
                    tmp ^= lsb
                Mb_c[al][r] = acc
            aa = ker_a[al][r]
            if aa:
                ac1 = 0; ac2 = 0
                tmp = aa
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    ac1 ^= M_ac[r][u]
                    ac2 ^= M_ab[r][u]
                    tmp ^= lsb
                Ma_c[al][r] = ac1
                Ma_b[al][r] = ac2

    diag_nz = 0
    bilin_nz = 0
    for al in range(ker_dim):
        # Diagonal q_w(v_al)
        acc = 0
        for r in range(R):
            acc ^= (Mb_c[al][r] & ker_c[al][r]) ^ (Ma_c[al][r] & ker_c[al][r]) ^ (Ma_b[al][r] & ker_b[al][r])
        if bin(acc).count("1") & 1:
            diag_nz += 1
        # Off-diagonal B_w(v_al, v_be) = P[al, be] ^ P[be, al]
        for be in range(al + 1, ker_dim):
            acc = 0
            for r in range(R):
                acc ^= (Mb_c[al][r] & ker_c[be][r]) ^ (Ma_c[al][r] & ker_c[be][r]) ^ (Ma_b[al][r] & ker_b[be][r])
                acc ^= (Mb_c[be][r] & ker_c[al][r]) ^ (Ma_c[be][r] & ker_c[al][r]) ^ (Ma_b[be][r] & ker_b[al][r])
            if bin(acc).count("1") & 1:
                bilin_nz += 1

    assert diag_nz == 0 and bilin_nz == 0, f"Hessian NOT identically zero on ker(J): diag_nz={diag_nz}, bilin_nz={bilin_nz}"
    return {
        "bundle": bundle_path,
        "scheme": sc.get("metadata", {}).get("name", bundle["base_scheme_path"]),
        "status": "PASS_E2_RAMIFIED_NON_LIFTABILITY",
        "format": [n, m, p],
        "rank": R,
        "rank_J": rk_J,
        "dim_ker_J": ker_dim,
        "dual_witness_weight": len(W_supp),
        "hessian_diag_nz": diag_nz,
        "hessian_bilin_nz": bilin_nz,
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    for bp in sys.argv[1:]:
        print(json.dumps(verify_e2_bundle(bp)), flush=True)
