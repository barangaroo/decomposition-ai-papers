#!/usr/bin/env python3
"""Generate explicit exact {0,1} binary factorizations A*B == M*(Y) of width <= 12
for ALL 26 maximal basic real-rank-5 matrices Y with s >= 8 and t >= 14.

Used to certify the Rank-6 All-Ones-Column Lemma (R_bin(K) <= 14 for all basic n_K x t
real-rank-6 matrices with n_K >= 15 containing 1_{n_K}), which yields b_7 <= 26.
"""
import json
from pysat.solvers import Cadical195

def build_Mstar(Y, include_h=True):
    s, t = len(Y), len(Y[0])
    M = [[0]*s + [1]*s + ([1] if include_h else [])]
    for u in range(t):
        M.append([Y[i][u] for i in range(s)] + [1 - Y[i][u] for i in range(s)] + ([1] if include_h else []))
    return M

def solve_rbin_exact(mat, k):
    n, m = len(mat), len(mat[0])
    vid = 0
    def newv():
        nonlocal vid
        vid += 1
        return vid
    A = [[newv() for _ in range(k)] for _ in range(n)]
    B = [[newv() for _ in range(m)] for _ in range(k)]
    clauses = []
    for r in range(n):
        for c in range(m):
            if mat[r][c] == 0:
                for q in range(k):
                    clauses.append([-A[r][q], -B[q][c]])
            else:
                zs = [newv() for _ in range(k)]
                for q in range(k):
                    clauses.append([-zs[q], A[r][q]])
                    clauses.append([-zs[q], B[q][c]])
                    clauses.append([-A[r][q], -B[q][c], zs[q]])
                clauses.append(zs)
                for q1 in range(k):
                    for q2 in range(q1 + 1, k):
                        clauses.append([-zs[q1], -zs[q2]])
    with Cadical195(bootstrap_with=clauses) as solver:
        if solver.solve():
            model = set(solver.get_model())
            A_sol = [[1 if A[r][q] in model else 0 for q in range(k)] for r in range(n)]
            B_sol = [[1 if B[q][c] in model else 0 for c in range(m)] for q in range(k)]
            for r in range(n):
                for c in range(m):
                    val = sum(A_sol[r][q] * B_sol[q][c] for q in range(k))
                    assert val == mat[r][c], f"Mismatch at ({r},{c}): {val} != {mat[r][c]}"
            return A_sol, B_sol
    return None

def main():
    data = json.load(open("./rank5/results/rank5_maximal_basic.json"))
    mats = data["matrices"]
    assert all(m["s"] <= m["t"] for m in mats)
    assert max(m["s"] for m in mats) == 11
    maxs = [m for m in mats if m["s"] >= 8 and m["t"] >= 14]
    assert len(maxs) == 26, f"Expected 26 maximals, got {len(maxs)}"

    certs = []
    for m in maxs:
        Y = [[int(ch) for ch in r] for r in m["rows"]]
        M_full = build_Mstar(Y, include_h=True)
        sol = solve_rbin_exact(M_full, 12)
        assert sol is not None, f"Failed width 12 on id={m['id']}"
        A_sol, B_sol = sol
        certs.append({
            "rank5_maximal_id": m["id"],
            "Y_s": m["s"],
            "Y_t": m["t"],
            "Mstar_rows": len(M_full),
            "Mstar_cols": len(M_full[0]),
            "width": 12,
            "A": ["".join(str(x) for x in row) for row in A_sol],
            "B": ["".join(str(x) for x in row) for row in B_sol],
        })
        print(f"  id={m['id']:3d} ({m['s']}x{m['t']:2d}) -> M*(Y) {len(M_full)}x{len(M_full[0]):2d}: width 12 VERIFIED")

    out_path = "./proofs/mstar_rbin_le12_certs.json"
    with open(out_path, "w") as f:
        json.dump({
            "description": "Explicit exact {0,1} binary factorizations A*B == M*(Y) of width 12 for all 26 maximal basic real-rank-5 matrices Y with s >= 8 and t >= 14 (including the all-ones column h).",
            "count": len(certs),
            "max_width": 12,
            "certificates": certs,
        }, f, indent=2)
    print(f"\nSaved {len(certs)} width-12 certificates to {out_path}")

if __name__ == "__main__":
    main()
