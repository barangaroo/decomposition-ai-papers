#!/usr/bin/env python3
"""
Independent Pure Python 3 Stdlib Exact Verifier #1 for:
  THEOREM (2-adic Non-Integrality of AlphaEvolve's <2,4,5>:32 de Groote Orbit):
  AlphaEvolve's rank-32 decomposition of <2,4,5> over (1/2)Z is exact over Q,
  and NO scheme in its entire de Groote + diagonal scaling orbit over ANY
  algebraic extension K/Q_2 has entries in O_K (in particular, none lies in Z or Z_2).

Zero third-party imports (pure stdlib: json, fractions, os, sys).
Includes positive control (Strassen <2,2,2>:7 over Z) and tamper tests.
"""
import json
import os
import sys
from fractions import Fraction


def mm(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][m] * B[m][j] for m in range(k)) for j in range(c)] for i in range(r)]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def v2(f: Fraction):
    if f == 0:
        return None
    n, d = abs(f.numerator), f.denominator
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v


def verify_scheme(U, V, W, n, m, p):
    R = len(U[0])
    assert len(U) == n * m and len(V) == m * p and len(W) == p * n
    bad = 0
    for i in range(n):
        for j in range(m):
            a = i * m + j
            for jp in range(m):
                for k in range(p):
                    b = jp * p + k
                    for kp in range(p):
                        for ip in range(n):
                            c = kp * n + ip
                            exp = Fraction(1 if (i == ip and j == jp and k == kp) else 0)
                            s = sum(U[a][r] * V[b][r] * W[c][r] for r in range(R))
                            if s != exp:
                                bad += 1
    Us = [[[U[i * m + j][r] for j in range(m)] for i in range(n)] for r in range(R)]
    Vs = [[[V[j * p + k][r] for k in range(p)] for j in range(m)] for r in range(R)]
    Ws = [[[W[k * n + i][r] for i in range(n)] for k in range(p)] for r in range(R)]

    bad_v2 = []
    min_v2 = 0
    for r in range(R):
        UVr = mm(Us[r], Vs[r])
        for s in range(r + 1, R):
            UVs = mm(Us[s], Vs[s])
            val = tr(mm(mm(UVr, Ws[s]), mm(UVs, Ws[r])))
            v = v2(val)
            if v is not None and v < 0:
                bad_v2.append((r, s, str(val), v))
                if v < min_v2:
                    min_v2 = v
    return bad, bad_v2, min_v2


def main():
    path = sys.argv[1] if len(sys.argv) >= 2 else os.path.join("data", "alphaevolve_245_exact.json")
    out_json = sys.argv[2] if len(sys.argv) >= 3 else os.path.join("logs", "verify_2adic_py_result.json")
    data = json.load(open(path))
    U = [[Fraction(x) for x in row] for row in data["U"]]
    V = [[Fraction(x) for x in row] for row in data["V"]]
    W = [[Fraction(x) for x in row] for row in data["W"]]

    bad, bad_v2, min_v2 = verify_scheme(U, V, W, 2, 4, 5)
    assert bad == 0, f"Tensor verification failed: {bad} errors"
    print(f"[PASS] AlphaEvolve <2,4,5>:32 exact Q tensor check: 0 / 1600 errors")
    print(f"[PASS] Non-2-adic-integer de Groote invariants I(r,s)=tr(U_r V_r W_s U_s V_s W_r): {len(bad_v2)} pairs, min v2 = {min_v2}")
    print(f"       First witness: (r={bad_v2[0][0]}, s={bad_v2[0][1]}) => I(r,s) = {bad_v2[0][2]} (v2 = {bad_v2[0][3]})")

    # Explicit non-unimodular rational de Groote + diagonal scaling invariance check
    A = [[Fraction(3, 2), Fraction(1, 4)], [Fraction(5, 1), Fraction(7, 2)]]
    Ainv = [[Fraction(7, 8), Fraction(-1, 16)], [Fraction(-5, 4), Fraction(3, 8)]]
    assert mm(A, Ainv) == [[1, 0], [0, 1]]
    r0, s0 = bad_v2[0][0], bad_v2[0][1]
    Ur0 = [[U[i * 4 + j][r0] for j in range(4)] for i in range(2)]
    Vr0 = [[V[j * 5 + k][r0] for k in range(5)] for j in range(4)]
    Wr0 = [[W[k * 2 + i][r0] for i in range(2)] for k in range(5)]
    Us0 = [[U[i * 4 + j][s0] for j in range(4)] for i in range(2)]
    Vs0 = [[V[j * 5 + k][s0] for k in range(5)] for j in range(4)]
    Ws0 = [[W[k * 2 + i][s0] for i in range(2)] for k in range(5)]
    B = [[Fraction(x) if i == j else Fraction(0) for j in range(4)] for i, x in enumerate([Fraction(1, 2), 2, Fraction(1, 4), 4])]
    Binv = [[Fraction(1) / B[i][i] if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    C = [[Fraction(x) if i == j else Fraction(0) for j in range(5)] for i, x in enumerate([4, Fraction(1, 2), 1, 2, Fraction(1, 8)])]
    Cinv = [[Fraction(1) / C[i][i] if i == j else Fraction(0) for j in range(5)] for i in range(5)]
    Ur0p = [[Fraction(2) * x for x in row] for row in mm(mm(A, Ur0), Binv)]
    Vr0p = [[Fraction(1, 8) * x for x in row] for row in mm(mm(B, Vr0), Cinv)]
    Wr0p = [[Fraction(4) * x for x in row] for row in mm(mm(C, Wr0), Ainv)]
    Us0p = [[Fraction(1, 4) * x for x in row] for row in mm(mm(A, Us0), Binv)]
    Vs0p = [[Fraction(8) * x for x in row] for row in mm(mm(B, Vs0), Cinv)]
    Ws0p = [[Fraction(1, 2) * x for x in row] for row in mm(mm(C, Ws0), Ainv)]
    val_orig = tr(mm(mm(mm(Ur0, Vr0), Ws0), mm(mm(Us0, Vs0), Wr0)))
    val_tran = tr(mm(mm(mm(Ur0p, Vr0p), Ws0p), mm(mm(Us0p, Vs0p), Wr0p)))
    assert val_orig == val_tran == Fraction(1, 4)
    print(f"[PASS] Explicit de Groote + scaling invariance check on ({r0},{s0}): {val_orig} == {val_tran}")

    # Positive control: Strassen <2,2,2>:7 over Z
    Us_str = [[1, 0, 1, 0, 1, -1, 0], [0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0], [1, 1, 0, 1, 0, 0, -1]]
    Vs_str = [[1, 1, 0, -1, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 1], [1, 0, -1, 0, 1, 0, 1]]
    Ws_str = [[1, 0, 0, 1, -1, 0, 1], [0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0], [1, -1, 1, 0, 0, 1, 0]]
    b_str, bv_str, mv_str = verify_scheme(
        [[Fraction(x) for x in r] for r in Us_str],
        [[Fraction(x) for x in r] for r in Vs_str],
        [[Fraction(x) for x in r] for r in Ws_str],
        2, 2, 2,
    )
    assert b_str == 0 and len(bv_str) == 0 and mv_str == 0
    print("[PASS] Positive control (Strassen <2,2,2>:7 over Z): 0 tensor errors, 0 non-2-adic invariants")

    # Tamper test
    U_tamp = [list(r) for r in U]
    U_tamp[0][0] += Fraction(1, 2)
    b_tamp, _, _ = verify_scheme(U_tamp, V, W, 2, 4, 5)
    assert b_tamp > 0
    print(f"[PASS] Tamper test (perturb U[0][0] by +1/2): caught {b_tamp} tensor errors")

    os.makedirs(os.path.dirname(out_json) or ".", exist_ok=True)
    out_summary = {
        "scheme": "AlphaEvolve <2,4,5>:32 over (1/2)Z",
        "tensor_errors": bad,
        "non_2adic_pairs_count": len(bad_v2),
        "min_v2": min_v2,
        "v2_counts": {
            "-2": sum(1 for x in bad_v2 if x[3] == -2),
            "-1": sum(1 for x in bad_v2 if x[3] == -1),
        },
        "witness_pairs": bad_v2,
    }
    with open(out_json, "w") as f:
        json.dump(out_summary, f, indent=2)
    print("ALL CHECKS PASSED (Pure Python 3 Stdlib Verifier #1)")


if __name__ == "__main__":
    main()
