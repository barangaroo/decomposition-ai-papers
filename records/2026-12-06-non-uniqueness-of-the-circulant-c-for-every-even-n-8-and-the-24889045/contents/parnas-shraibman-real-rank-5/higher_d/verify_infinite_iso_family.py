import numpy as np
from fractions import Fraction

def exact_rank(M):
    A = [[Fraction(int(x)) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0: piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n):
                    A[i][j] -= fac * A[r][j]
        r += 1
    return r

def is_basic(M):
    n, m = M.shape
    rows = [tuple(r.tolist()) for r in M]
    cols = [tuple(M[:, j].tolist()) for j in range(m)]
    return (len(set(rows)) == n and len(set(cols)) == m and
            all(any(r) for r in rows) and all(any(c) for c in cols))

def check_diag_iso(M):
    n = M.shape[0]
    return bool(np.all(np.diag(M) == 1) and not np.any((M & M.T) - np.eye(n, dtype=int) > 0))

def make_C(m):
    p = m // 2
    C = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(p):
            C[i, (i + j) % m] = 1
    return C

def shift_cols(A, s):
    # Right cyclic shift of columns by s: (S^s A)_{i, j} = A_{i, (j - s) mod m}
    # Wait: if A has 1s at (i, i+t), shifting by s puts 1s at (i, i+t+s), which corresponds to omega^{xi*s}!
    return np.roll(A, s, axis=1)

def build_M_plus(k, p):
    # k >= 3 odd, p >= 2, m = 2p
    # Block (a, a) = C_m
    # Block (a, (a+1)%k) = shift_cols(C_m, s_a) with sum s_a = p (e.g., s_0 = p, others = 0!)
    # Wait: verify sum s_a = p: e.g. s_0 = p, s_1 = 0, ..., s_{k-1} = 0!
    # Plus 1 border vertex: row = (1_m, 0, ..., 0 | 1), col = (0, ..., 0, 1_m | 1)^T!
    m = 2 * p
    C = make_C(m)
    N = k * m + 1
    M = np.zeros((N, N), dtype=int)
    for a in range(k):
        M[a*m:(a+1)*m, a*m:(a+1)*m] = C
        b = (a + 1) % k
        s = p if a == 0 else 0
        M[a*m:(a+1)*m, b*m:(b+1)*m] = shift_cols(C, s)
    # Border vertex at index k*m:
    # row has 1s on block 0 and diag; col has 1s on block k-1 and diag!
    M[k*m, 0:m] = 1
    M[(k-1)*m:k*m, k*m] = 1
    M[k*m, k*m] = 1
    return M

print("=== VERIFYING INFINITE FAMILY M^+_{k, 2p} ===")
for k in [3, 5]:
    for p in range(2, 7 if k == 3 else 5):
        M = build_M_plus(k, p)
        N = M.shape[0]
        er = exact_rank(M.tolist())
        expected_d = k + p * (k - 1)
        assert er == expected_d, f"Rank mismatch: {er} != {expected_d}"
        assert check_diag_iso(M), "Diag isolation failed!"
        assert is_basic(M), "Not basic!"
        print(f"M^+_{k},{2*p}: N={N:2d}, exact R_real={er:2d}, R_bin=R_bool=i={N:2d}, 2d-2={2*er-2:2d}, gain over (2d-2)=+{N-(2*er-2)}")

# Now test applying the N_{2m+2} bordering trick (+1 rank, +2 isolation) to M^+_{3, 2p} to get EVEN d = 2p + 4!
# We need u in rowspan(M), v in colspan(M) both {0,1} with u_i * v_i == 0 and u^T M^+ v == -1!
# Wait: for M^+_{3, 2p}, let's search for such (u, v) directly on p = 2, 3, 4!
print("\n=== CHECKING +1 RANK / +2 ISO BORDERING ON M^+_{3, 2p} FOR EVEN d = 2p + 4 ===")
for p in [2, 3, 4]:
    M = build_M_plus(3, p)
    N = M.shape[0]
    m = 2 * p
    # Try simple sparse linear combos of rows/cols of M!
    # Look at C_m rows r_0 - r_1 + r_2 inside block 0 (wait: in M^+_{3,2p}, block 0 has C_m in col-block 0 and S^p C_m in col-block 1).
    # In fact, row r_0 - r_1 + r_2 in block 0 gives u in {0,1} on BOTH block 0 and block 1 (because S^p C_m is ALSO a cyclic shift of C_m!!)!
    # Let's check ALL 3-term alternating combos r_a - r_b + r_c inside block 0,1,2!
    # Compute exact pseudoinverse via pivot submatrix
    A = [[Fraction(int(x)) for x in row] for row in M]
    # Find d pivot cols and pivot rows
    d = exact_rank(M.tolist())
    # Use numpy float to screen, then Fraction to prove!
    M_f = M.astype(float)
    Mp = np.linalg.pinv(M_f)
    # Candidate rows u: 3-term combos r_i - r_j + r_k within same block
    cand_u = []
    for blk in range(3):
        base = blk * m
        for i in range(m):
            for j in range(m):
                if j == i: continue
                for k2 in range(i + 1, m):
                    if k2 == j: continue
                    u = M[base + i] - M[base + j] + M[base + k2]
                    if np.all((u == 0) | (u == 1)) and u.sum() > 0:
                        cand_u.append((f"r({blk}:{i}-{j}+{k2})", u))
    cand_v = []
    for blk in range(3):
        base = blk * m
        for i in range(m):
            for j in range(m):
                if j == i: continue
                for k2 in range(i + 1, m):
                    if k2 == j: continue
                    v = M[:, base + i] - M[:, base + j] + M[:, base + k2]
                    if np.all((v == 0) | (v == 1)) and v.sum() > 0:
                        cand_v.append((f"c({blk}:{i}-{j}+{k2})", v))
    found = None
    for un, u in cand_u:
        # u Mp
        uMp = u.astype(float) @ Mp
        for vn, v in cand_v:
            val = float(uMp @ v.astype(float))
            if abs(val + 1.0) < 1e-6:
                # Build N+2 x N+2 matrix: [[M, v, 0], [u^T, 0, 1], [0, 1, 1]] and swap last two cols
                M2 = np.zeros((N + 2, N + 2), dtype=int)
                M2[:N, :N] = M
                M2[:N, N + 1] = v  # swapped cols N and N+1 so diag is 1!
                M2[N, :N] = u
                M2[N, N] = 1
                M2[N + 1, N] = 1
                M2[N + 1, N + 1] = 1
                if check_diag_iso(M2):
                    er2 = exact_rank(M2.tolist())
                    if er2 == d + 1:
                        found = (un, vn, M2, er2)
                        break
        if found: break
    if found:
        un, vn, M2, er2 = found
        print(f"p={p}: FOUND EVEN-d LIFT! {un}, {vn} -> size={N+2}x{N+2}, exact R_real={er2}, i={N+2} (2d-2={2*er2-2}, gain=+{N+2-(2*er2-2)})")
        np.save(f"./higher_d/results/family_even_d{er2}_n{N+2}.npy", M2)
    else:
        print(f"p={p}: No 3-term lift found (|cand_u|={len(cand_u)}, |cand_v|={len(cand_v)})")
