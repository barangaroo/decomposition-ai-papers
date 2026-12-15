#!/usr/bin/env python3
"""v8 (added in version 1.1): Krawczyk existence proof for the channels (1,l->l), l=5,6.
Real rank <= 17 and <= 20. Needs NumPy for the float steps; every rigorous step uses exact Python integers.

Written from scratch by the auditor. Does NOT use the V4 ansatz / orbit structure /
x0_num / act_cols of the certificate. It uses only:
  * the integer tensor T (data/tensors/cg_*.json), and
  * the float64 factor matrices A_f64, B_f64, C_f64 stored in the cert (as a starting point).

Method (full, unsymmetrised CP system):
  unknowns x = (A, B, C) in R^{R*(d0+d1+d2)}, equations F(x)_{ijk} = sum_r A_ri B_rj C_rk - T_ijk
  for ALL d0*d1*d2 entries (including the zero entries).  N_eq = d0 d1 d2 < N_var.
  1. Gauss-Newton polish in float64.
  2. Round x0 to dyadic rationals (exact), choose N_eq active columns by QR with column
     pivoting of J(x0); all other coordinates are FIXED at their exact dyadic values.
  3. Y = float inverse of the square Jacobian, rounded to dyadic rationals.
  4. All of  F(x0), J(x0), Y F(x0), I - Y J(x0)  are computed EXACTLY with Python integers.
  5. Lipschitz bound on the cube ||x - x0||_inf <= r over the active coords:
       |J(x)-J(x0)| row sum <= sum_r [2 r (|a|+|b|+|c|) + 3 r^2]   (entries cubic, multilinear)
     (upper-bounded with exact rationals).
  6. Krawczyk/Newton-Kantorovich-type sufficient condition (inf norm):
       kappa := ||I - Y J0|| + ||Y|| (L1 r + L2 r^2) < 1   and   ||Y F(x0)|| + kappa r <= r
     => unique zero of F in the cube (Brouwer / contraction), i.e. an exact REAL rank-R
        decomposition of T exists.
"""
import json, sys, time
from fractions import Fraction as Fr
import numpy as np

import os as _os
ROOT = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data", "spin56")


def load(cert_name, tensor_name):
    c = json.load(open(f"{ROOT}/krawczyk/{cert_name}"))
    t = json.load(open(f"{ROOT}/tensors/{tensor_name}"))
    d = t["dims"]
    T = np.zeros(d, dtype=np.int64)
    for i, j, k, v in t["entries"]:
        T[i, j, k] = v
    A, B, C = (np.array(c[k], dtype=np.float64) for k in ("A_f64", "B_f64", "C_f64"))
    return T, A, B, C


def resid(T, A, B, C):
    return np.einsum("ri,rj,rk->ijk", A, B, C) - T


def jac(A, B, C):
    R, d0 = A.shape
    d1, d2 = B.shape[1], C.shape[1]
    nv = R * (d0 + d1 + d2)
    J = np.zeros((d0 * d1 * d2, nv))
    for r in range(R):
        oa = r * d0
        ob = R * d0 + r * d1
        oc = R * (d0 + d1) + r * d2
        for i in range(d0):
            for j in range(d1):
                for k in range(d2):
                    e = (i * d1 + j) * d2 + k
                    J[e, oa + i] += B[r, j] * C[r, k]
                    J[e, ob + j] += A[r, i] * C[r, k]
                    J[e, oc + k] += A[r, i] * B[r, j]
    return J


def pack(A, B, C):
    return np.concatenate([A.ravel(), B.ravel(), C.ravel()])


def unpack(x, R, d0, d1, d2):
    A = x[: R * d0].reshape(R, d0)
    B = x[R * d0 : R * (d0 + d1)].reshape(R, d1)
    C = x[R * (d0 + d1) :].reshape(R, d2)
    return A, B, C


def main(cert_name, tensor_name):
    t0 = time.time()
    T, A, B, C = load(cert_name, tensor_name)
    R, d0 = A.shape
    d1, d2 = B.shape[1], C.shape[1]
    print(f"{cert_name}: R={R} dims={T.shape} start resid={np.abs(resid(T,A,B,C)).max():.2e}")
    x = pack(A, B, C)
    for it in range(6):
        A, B, C = unpack(x, R, d0, d1, d2)
        F = resid(T, A, B, C).ravel()
        J = jac(A, B, C)
        dx = np.linalg.lstsq(J, -F, rcond=None)[0]
        x = x + dx
    A, B, C = unpack(x, R, d0, d1, d2)
    print(f"  polished resid={np.abs(resid(T,A,B,C)).max():.2e}")
    J = jac(A, B, C)
    neq, nv = J.shape
    # choose active coordinates by greedy column-pivoted Gram-Schmidt (NumPy only; v1.1 used
    # scipy's pivoted QR). The choice only fixes a gauge; the proof below is checked exactly.
    # (np.errstate: NumPy's matmul on Apple Accelerate can raise spurious FP flags; the
    # assertion below checks that every value actually stayed finite.)
    Q = J.copy(); piv = []; nrm = (Q**2).sum(0)
    with np.errstate(all="ignore"):
        for _t in range(neq):
            c = int(np.argmax(nrm)); piv.append(c); q = Q[:, c] / np.sqrt(nrm[c])
            Q -= np.outer(q, q @ Q); nrm = (Q**2).sum(0); nrm[piv] = -1
    assert np.isfinite(Q).all() and len(set(piv)) == neq, "column selection failed"
    piv = np.array(piv)
    act = np.sort(piv[:neq])
    sv = np.linalg.svd(J[:, act], compute_uv=False)
    print(f"  Neq={neq} Nvar={nv} fixed={nv-neq}  sigma_min(J_act)={sv[-1]:.3e} cond={sv[0]/sv[-1]:.3e}")
    # exact dyadic center
    SC = 60
    xi = [int(round(v * 2**SC)) for v in x]        # x0 = xi / 2^SC exactly
    Ai, Bi, Ci = (np.array(z, dtype=object) for z in (
        [xi[r*d0:(r+1)*d0] for r in range(R)],
        [xi[R*d0 + r*d1: R*d0+(r+1)*d1] for r in range(R)],
        [xi[R*(d0+d1) + r*d2: R*(d0+d1)+(r+1)*d2] for r in range(R)]))
    # exact residual, scale 2^(3SC)
    F_int = []
    Tl = T.tolist()
    for i in range(d0):
        for j in range(d1):
            for k in range(d2):
                s = 0
                for r in range(R):
                    s += Ai[r][i] * Bi[r][j] * Ci[r][k]
                F_int.append(s - Tl[i][j][k] * (1 << (3 * SC)))
    # exact Jacobian on active cols, scale 2^(2SC)
    colpos = {c: n for n, c in enumerate(act)}
    J_int = [[0] * neq for _ in range(neq)]
    for r in range(R):
        oa, ob, oc = r * d0, R * d0 + r * d1, R * (d0 + d1) + r * d2
        for i in range(d0):
            for j in range(d1):
                for k in range(d2):
                    e = (i * d1 + j) * d2 + k
                    for col, val in ((oa + i, Bi[r][j] * Ci[r][k]), (ob + j, Ai[r][i] * Ci[r][k]), (oc + k, Ai[r][i] * Bi[r][j])):
                        p = colpos.get(col)
                        if p is not None:
                            J_int[e][p] += val
    Jf = np.array([[float(v) for v in row] for row in J_int]) / 2.0 ** (2 * SC)
    Yf = np.linalg.inv(Jf)
    SY = 40 - int(np.ceil(np.log2(np.abs(Yf).max())))
    Y_int = np.array([[int(round(v * 2**SY)) for v in row] for row in Yf], dtype=object)  # Y = Y_int/2^SY
    Jo = np.array(J_int, dtype=object)
    Fo = np.array(F_int, dtype=object)
    # delta = ||Y F||_inf, exact
    YF = Y_int.dot(Fo)  # scale 2^(SY+3SC)
    delta = max(Fr(abs(int(v)), 1 << (SY + 3 * SC)) for v in YF)
    nY = max(Fr(sum(abs(int(v)) for v in row), 1 << SY) for row in Y_int)
    t1 = time.time()
    YJ = Y_int.dot(Jo)  # scale 2^(SY+2SC)
    one = 1 << (SY + 2 * SC)
    eps0 = Fr(0)
    for a in range(neq):
        row = YJ[a]
        s = sum(abs(int(row[b]) - (one if a == b else 0)) for b in range(neq))
        q = Fr(s, one)
        if q > eps0:
            eps0 = q
    print(f"  exact I-YJ computed in {time.time()-t1:.1f}s")
    # Lipschitz row-sum bounds (exact rationals, radius-independent coefficients)
    absA = [[Fr(abs(int(v)), 1 << SC) for v in row] for row in Ai]
    absB = [[Fr(abs(int(v)), 1 << SC) for v in row] for row in Bi]
    absC = [[Fr(abs(int(v)), 1 << SC) for v in row] for row in Ci]
    L1 = Fr(0)
    for i in range(d0):
        for j in range(d1):
            for k in range(d2):
                s = sum(2 * (absA[r][i] + absB[r][j] + absC[r][k]) for r in range(R))
                if s > L1:
                    L1 = s
    L2 = Fr(3 * R)
    # choose r
    best = None
    for e in range(4, 40):
        r = Fr(1, 10**e)
        kappa = eps0 + nY * (L1 * r + L2 * r * r)
        if kappa < Fr(1, 2) and delta + kappa * r <= r:
            best = (e, kappa)
            break
    f = float
    print(f"  ||F0||_inf={f(max(abs(Fr(int(v),1<<(3*SC))) for v in Fo)):.2e} delta={f(delta):.2e} ||Y||={f(nY):.3e} "
          f"eps0={f(eps0):.2e} L1={f(L1):.2f} L2={f(L2)}")
    if best:
        print(f"  VERIFIED: unique real zero within r=1e-{best[0]} (kappa={f(best[1]):.2e}); exact real rank <= {R}.  [{time.time()-t0:.1f}s]")
    else:
        print("  NOT VERIFIED")
    return bool(best)


if __name__ == "__main__":
    ok = True
    for cert, ten in [("cg_1_5_5_R17_GEN_V4_220bit.json", "cg_1_5_5.json"),
                      ("cg_1_6_6_R20_GEN_V4_220bit.json", "cg_1_6_6.json")]:
        ok &= main(cert, ten)
    print("ALL VERIFIED" if ok else "FAILURE")
