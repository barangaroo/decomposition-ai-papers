"""Build explicit bilinear schemes for T_n = F_3[x]/(x^n), 25 <= n <= 60 (k = 3, CRT moduli from plan.py).

Each CRT modulus contributes products u(A) * v(B) of linear forms in the coefficients of A and B:
  * boundary gadget J_{2,3} or J_{3,3}: the P-022 certificate terms for T_9 / T_11 that touch only the
    coordinates {0..2} and {m_core..m_core+2}, moved to {0..2} and {m..m+2};
  * x = 1, x = -1 to order e: A_<m written in powers of (x - a), then the T_e products;
  * infinity to order e: the top e coefficients of A_<m, reversed, then the T_e products;
  * irreducible q of degree d: the coefficients of A_<m mod q, then a Karatsuba full product of d terms.
The output vectors c_r are then found by solving sum_r u_r[i] v_r[j] c_r[k] = [i + j == k] over F_3
(numpy Gaussian elimination). Correctness of every scheme is checked separately by verify/verify.py.
Run from the lab root:  python3 <this file> <out_dir> [n_min n_max]
"""
import json, os, sys
from math import comb
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from plan import plan, QUADS, CUBS, QUARTS, polymod  # noqa: E402

P022 = "02_DISCOVERIES/results/E2-finite-field-rank/f3-truncated-polynomial-ranks/data"
G = {1: [((1,), (1,))],
     2: [((1, 0), (1, 0)), ((1, 1), (1, 1)), ((0, 1), (0, 1))],
     3: [((1, 0, 0),) * 2, ((0, 1, 0),) * 2, ((1, 1, 0),) * 2, ((1, 0, 1),) * 2, ((0, 0, 1),) * 2]}
FULL = {2: G[2],
        3: [((1, 0, 0),) * 2, ((0, 1, 0),) * 2, ((0, 0, 1),) * 2, ((1, 1, 0),) * 2, ((1, 0, 1),) * 2, ((0, 1, 1),) * 2],
        4: [((a[0], a[1], 0, 0),) * 2 for a, _ in G[2]] + [((0, 0, a[0], a[1]),) * 2 for a, _ in G[2]]
           + [((a[0], a[1], a[0], a[1]),) * 2 for a, _ in G[2]]}


def boundary(name, k=3):
    fn, mc = {"J23": ("T9_F3_rank23.json", 6), "J33": ("T11_F3_rank31.json", 8)}[name]
    out = []
    for t in json.load(open(os.path.join(P022, fn)))["terms"]:
        a, b = [x % 3 for x in t["a"]], [x % 3 for x in t["b"]]
        if all(a[i] == 0 and b[i] == 0 for i in range(k, mc)):
            out.append((a[:k] + a[mc:mc + k], b[:k] + b[mc:mc + k]))
    return out


def channels(n):
    cost, g, (e1, e2, e3), nq, nc, n4 = plan(n)
    k, m = 3, n - 3
    ch = []
    for u, v in boundary("J23" if g == 2 else "J33"):
        U, V = [0] * n, [0] * n
        for i in range(k):
            U[i], V[i], U[m + i], V[m + i] = u[i], v[i], u[k + i], v[k + i]
        ch.append((U, V))

    def push(maps, gadget):            # maps[j] = linear form (length n) giving local coordinate j
        for gu, gv in gadget:
            U = [sum(gu[j] * maps[j][i] for j in range(len(gu))) % 3 for i in range(n)]
            V = [sum(gv[j] * maps[j][i] for j in range(len(gv))) % 3 for i in range(n)]
            ch.append((U, V))

    for a, e in ((1, e1), (2, e2)):
        if e:
            push([[comb(i, j) * pow(a, i - j, 3) % 3 if (i < m and i >= j) else 0 for i in range(n)] for j in range(e)], G[e])
    if e3:
        push([[1 if i == m - 1 - j else 0 for i in range(n)] for j in range(e3)], G[e3])
    for q in QUADS[:nq] + CUBS[:nc] + QUARTS[:n4]:
        d = len(q) - 1
        res = [polymod([0] * i + [1], q) + [0] * d for i in range(m)]
        push([[res[i][j] if i < m else 0 for i in range(n)] for j in range(d)], FULL[d])
    assert len(ch) == cost, (n, len(ch), cost)
    return ch


def solve_mod3(M, B):
    """Solve M X = B over F_3 (M: rows x R, B: rows x n). Returns X (R x n) or None."""
    M, B = M.copy() % 3, B.copy() % 3
    rows, R = M.shape
    piv, r = [], 0
    for c in range(R):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        p = r + nz[0]
        M[[r, p]], B[[r, p]] = M[[p, r]], B[[p, r]]
        inv = 1 if M[r, c] == 1 else 2
        M[r] = (M[r] * inv) % 3; B[r] = (B[r] * inv) % 3
        f = M[:, c].copy(); f[r] = 0
        nzr = np.nonzero(f)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - np.outer(f[nzr], M[r])) % 3
            B[nzr] = (B[nzr] - np.outer(f[nzr], B[r])) % 3
        piv.append(c); r += 1
        if r == rows: break
    if np.any(B[r:] % 3): return None
    X = np.zeros((R, B.shape[1]), dtype=np.int64)
    for i, c in enumerate(piv): X[c] = B[i]
    return X


def build(n):
    ch = channels(n)
    U = np.array([u for u, _ in ch], dtype=np.int64)
    V = np.array([v for _, v in ch], dtype=np.int64)
    M = np.einsum("ri,rj->ijr", U, V).reshape(n * n, len(ch)) % 3
    B = np.zeros((n * n, n), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i + j < n: B[i * n + j, i + j] = 1
    X = solve_mod3(M, B)
    assert X is not None, n
    return [{"a": U[r].tolist(), "b": V[r].tolist(), "c": X[r].tolist()} for r in range(len(ch))], plan(n)


if __name__ == "__main__":
    out = sys.argv[1]
    lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (25, 60)
    for n in range(lo, hi + 1):
        terms, p = build(n)
        cost, g, es, nq, nc, n4 = p
        obj = {"algebra": "F_3[x]/(x^%d)" % n, "field": "GF(3)", "dims": [n, n, n], "rank": len(terms),
               "convention": "sum_r a_r[i] b_r[j] c_r[k] = 1 if i+j == k else 0 (mod 3), 0 <= i,j,k < n",
               "construction": {"family": "Coupled CRT-Jet, extended", "m": n - 3, "k": 3,
                                "boundary_gadget": "J_2_3" if g == 2 else "J_3_3",
                                "order_x_minus_1": es[0], "order_x_plus_1": es[1], "order_inf": es[2],
                                "quadratics": nq, "cubics": nc, "quartics": n4},
               "terms": terms}
        json.dump(obj, open(os.path.join(out, "T%02d_F3_rank%d.json" % (n, len(terms))), "w"))
        print(n, len(terms), flush=True)
