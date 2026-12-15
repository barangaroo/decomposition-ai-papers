#!/usr/bin/env python3
"""
Standalone, zero-dependency, pure-Python, zero-float independent verifier for
Universal Non-Liftability Certificates (Infinitesimal Rigidity + Hensel Gauge-Slicing).

Verifies for each certificate bundle JSON:
  1. Base scheme is an exact GF(2) scheme for T_{n,m,p} (0 tensor errors out of (nm)(mp)(pn)).
  2. Exact integer parity residual s^(1) = (F_Z(X0) - T) // 2 (mod 2).
  3. Exact identity J(X0) * D_Phi(X0) == 0 (mod 2).
  4. Certified d x d gauge-slice minor M_gauge = D_Phi[I_gauge, J_lie] has det == 1 (mod 2).
  5. I_free == {0..Nvar-1} \ I_gauge, and certified (Nvar-d) x (Nvar-d) transversal minor
     A_trans = J[R_piv, I_free] has det == 1 (mod 2) -> proves ker(J) == im(D_Phi) over F_2!
  6. Certified dual witness w in {0,1}^Neq satisfies w^T J == 0 (mod 2) and w^T s^(1) == 1 (mod 2).
"""
import json, os
import sys
import time


def gf2_is_invertible_square(row_bitsets, dim):
    """Exact GF(2) determinant == 1 check via Gaussian elimination on Python int bitsets."""
    rows = list(row_bitsets)
    if len(rows) != dim:
        return False
    for col in range(dim):
        bit = 1 << col
        pr = -1
        for i in range(col, dim):
            if rows[i] & bit:
                pr = i
                break
        if pr == -1:
            return False
        if pr != col:
            rows[col], rows[pr] = rows[pr], rows[col]
        piv = rows[col]
        for i in range(col + 1, dim):
            if rows[i] & bit:
                rows[i] ^= piv
    return True


def verify_bundle(bundle_path):
    t0 = time.time()
    with open(bundle_path, "r") as f:
        bundle = json.load(f)

    assert bundle["proof_type"] == "hensel_obstruction"
    assert bundle["base_ring"] == "GF(2)"
    cert = bundle["universal_rigidity_certificate"]

    with open(os.path.join(os.path.dirname(os.path.abspath(bundle_path)), bundle["base_scheme_path"]), "r") as f:
        sc = json.load(f)

    n, m, p = sc["format"]
    R = sc["rank"]
    assert sc["field"] == "GF(2)"
    assert len(sc["terms"]) == R
    D0, D1, D2 = n * m, m * p, p * n
    Neq = D0 * D1 * D2
    stride = D0 + D1 + D2
    Nvar = R * stride
    Nlie = n * n + m * m + p * p + 2 * R

    # Unpack exact {0, 1} matrices
    A = []
    B = []
    C = []
    for t in sc["terms"]:
        a = [int(x) for row in t["a"] for x in row]
        b = [int(x) for row in t["b"] for x in row]
        c = [int(x) for row in t["c"] for x in row]
        assert len(a) == D0 and len(b) == D1 and len(c) == D2
        assert all(x in (0, 1) for x in a + b + c)
        A.append(a)
        B.append(b)
        C.append(c)

    # 1 & 2. Exact integer tensor evaluation F_Z(X0) and parity residual s^(1) mod 2
    F_int = [0] * Neq
    for r in range(R):
        nz_a = [u for u, v in enumerate(A[r]) if v]
        nz_b = [v for v, x in enumerate(B[r]) if x]
        nz_c = [w for w, x in enumerate(C[r]) if x]
        for u in nz_a:
            u_off = u * D1 * D2
            for v in nz_b:
                uv_off = u_off + v * D2
                for w in nz_c:
                    F_int[uv_off + w] += 1

    T = [0] * Neq
    for i in range(n):
        for j in range(m):
            for l in range(p):
                u = i * m + j
                v = j * p + l
                w = l * n + i
                T[(u * D1 + v) * D2 + w] = 1

    s1_mod2 = [0] * Neq
    gf2_errors = 0
    for idx in range(Neq):
        diff = F_int[idx] - T[idx]
        if diff & 1:
            gf2_errors += 1
        s1_mod2[idx] = (diff >> 1) & 1
    assert gf2_errors == 0, f"Base scheme has {gf2_errors} GF(2) tensor errors!"

    # Build exact Jacobian J rows as Python int bitsets (Nvar bits per row)
    J_rows = [0] * Neq
    for r in range(R):
        base = r * stride
        nz_a = [u for u, x in enumerate(A[r]) if x]
        nz_b = [v for v, x in enumerate(B[r]) if x]
        nz_c = [w for w, x in enumerate(C[r]) if x]
        # da_r[u]
        for u in range(D0):
            bit = 1 << (base + u)
            u_off = u * D1 * D2
            for v in nz_b:
                uv_off = u_off + v * D2
                for w in nz_c:
                    J_rows[uv_off + w] ^= bit
        # db_r[v]
        for v in range(D1):
            bit = 1 << (base + D0 + v)
            for u in nz_a:
                uv_off = (u * D1 + v) * D2
                for w in nz_c:
                    J_rows[uv_off + w] ^= bit
        # dc_r[w]
        for w in range(D2):
            bit = 1 << (base + D0 + D1 + w)
            for u in nz_a:
                u_off = u * D1 * D2
                for v in nz_b:
                    J_rows[u_off + v * D2 + w] ^= bit

    # Build exact infinitesimal gauge columns D_Phi (Nlie columns, each an Nvar-bit int)
    DPhi_cols = []
    # GL_n_U
    for i in range(n):
        for j in range(n):
            col_bits = 0
            for r in range(R):
                base = r * stride
                for k in range(m):
                    if A[r][j * m + k]:
                        col_bits ^= (1 << (base + i * m + k))
                for k in range(p):
                    if C[r][k * n + i]:
                        col_bits ^= (1 << (base + D0 + D1 + k * n + j))
            DPhi_cols.append(col_bits)
    # GL_m_V
    for i in range(m):
        for j in range(m):
            col_bits = 0
            for r in range(R):
                base = r * stride
                for k in range(n):
                    if A[r][k * m + i]:
                        col_bits ^= (1 << (base + k * m + j))
                for k in range(p):
                    if B[r][j * p + k]:
                        col_bits ^= (1 << (base + D0 + i * p + k))
            DPhi_cols.append(col_bits)
    # GL_p_W
    for i in range(p):
        for j in range(p):
            col_bits = 0
            for r in range(R):
                base = r * stride
                for k in range(m):
                    if B[r][k * p + i]:
                        col_bits ^= (1 << (base + D0 + k * p + j))
                for k in range(n):
                    if C[r][j * n + k]:
                        col_bits ^= (1 << (base + D0 + D1 + i * n + k))
            DPhi_cols.append(col_bits)
    # scale_alpha
    for r in range(R):
        col_bits = 0
        base = r * stride
        for u in range(D0):
            if A[r][u]:
                col_bits ^= (1 << (base + u))
        for w in range(D2):
            if C[r][w]:
                col_bits ^= (1 << (base + D0 + D1 + w))
        DPhi_cols.append(col_bits)
    # scale_beta
    for r in range(R):
        col_bits = 0
        base = r * stride
        for v in range(D1):
            if B[r][v]:
                col_bits ^= (1 << (base + D0 + v))
        for w in range(D2):
            if C[r][w]:
                col_bits ^= (1 << (base + D0 + D1 + w))
        DPhi_cols.append(col_bits)
    assert len(DPhi_cols) == Nlie

    # 3. Check J * D_Phi == 0 (mod 2) identically
    for col_bits in DPhi_cols:
        for jr in J_rows:
            if bin(jr & col_bits).count("1") & 1:
                raise AssertionError("J * D_Phi != 0 mod 2!")

    # 4. Check M_gauge = D_Phi[I_gauge, J_lie] is d x d invertible over GF(2)
    I_gauge = cert["gauge_slice_coords_I_gauge"]
    J_lie = cert["gauge_generator_indices"]
    I_free = cert["free_coords_I_free"]
    R_piv = cert["transversal_eq_rows_R_piv"]
    d = len(I_gauge)
    assert len(J_lie) == d
    assert len(set(I_gauge)) == d and all(0 <= x < Nvar for x in I_gauge)
    assert len(set(J_lie)) == d and all(0 <= x < Nlie for x in J_lie)
    assert sorted(I_gauge + I_free) == list(range(Nvar)), "I_gauge and I_free do not partition {0..Nvar-1}!"
    assert len(R_piv) == len(I_free) == Nvar - d
    assert len(set(R_piv)) == len(R_piv) and all(0 <= x < Neq for x in R_piv)

    M_gauge_rows = []
    for var_i in I_gauge:
        rb = 0
        for local_j, gen_j in enumerate(J_lie):
            if (DPhi_cols[gen_j] >> var_i) & 1:
                rb |= (1 << local_j)
        M_gauge_rows.append(rb)
    assert gf2_is_invertible_square(M_gauge_rows, d), "M_gauge is NOT invertible over GF(2)!"

    # 5. Check A_trans = J[R_piv, I_free] is (Nvar-d) x (Nvar-d) invertible over GF(2)
    # Build fast map from global var index to local free index
    free_idx_map = {v: idx for idx, v in enumerate(I_free)}
    A_trans_rows = []
    for eq_r in R_piv:
        jr = J_rows[eq_r]
        rb = 0
        # Iterate over set bits of jr
        tmp = jr
        while tmp:
            lsb = tmp & -tmp
            col = lsb.bit_length() - 1
            loc = free_idx_map.get(col)
            if loc is not None:
                rb |= (1 << loc)
            tmp ^= lsb
        A_trans_rows.append(rb)
    assert gf2_is_invertible_square(A_trans_rows, len(I_free)), "A_trans is NOT invertible over GF(2)!"

    # 6. Check dual witness w in {0,1}^Neq: w^T J == 0 (mod 2) and w^T s^(1) == 1 (mod 2)
    w_xor_J = 0
    w_dot_s1 = 0
    seen_eq = set()
    for entry in bundle["dual_certificate"]:
        i_idx, j_idx, k_idx, l_idx, q_idx, s_idx, val = entry
        assert val == 1
        u = i_idx * m + j_idx
        v = k_idx * p + l_idx
        ww = q_idx * n + s_idx
        flat = (u * D1 + v) * D2 + ww
        assert flat not in seen_eq, "Duplicate equation in dual_certificate!"
        seen_eq.add(flat)
        w_xor_J ^= J_rows[flat]
        w_dot_s1 ^= s1_mod2[flat]
    assert w_xor_J == 0, "Dual witness failed w^T J == 0 (mod 2)!"
    assert w_dot_s1 == 1, "Dual witness failed w^T s^(1) == 1 (mod 2)!"

    return {
        "bundle": bundle_path,
        "scheme": sc.get("metadata", {}).get("name", bundle["base_scheme_path"]),
        "status": "PASS_UNIVERSAL_NON_LIFTABILITY",
        "d_orb": d,
        "rank_J": len(I_free),
        "M_gauge_invertible_F2": True,
        "A_trans_invertible_F2": True,
        "J_DPhi_zero_F2": True,
        "dual_witness_weight": len(seen_eq),
        "dual_witness_valid_F2": True,
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_universal_rigidity.py <proof_universal_*.json> ...", file=sys.stderr)
        sys.exit(2)
    for bp in sys.argv[1:]:
        print(json.dumps(verify_bundle(bp)), flush=True)
