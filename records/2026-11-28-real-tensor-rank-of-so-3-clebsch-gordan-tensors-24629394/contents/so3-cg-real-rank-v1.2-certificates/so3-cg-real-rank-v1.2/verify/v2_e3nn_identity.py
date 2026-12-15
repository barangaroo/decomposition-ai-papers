"""(a) Every integer tensor used by a certificate equals e3nn.o3.wigner_3j(l1,l2,l3) up to
real diagonal rescaling of each mode (fit in log domain + sign propagation; convention-free).
(b) Recount e3nn nonzeros for the 30 channels; (c) float check of the 30 shipped U,V,W.
Uses e3nn only as the reference definition of the CG tensor; no project code imported."""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import json, os, glob, itertools
import numpy as np
import torch
from e3nn import o3
SO = _DATA
CH = _os.path.join(_DATA, "chem")

def load_T(path):
    d = json.load(open(path))
    dims = d["dims"] if isinstance(d["dims"], list) else json.loads(d["dims"])
    ent = d["entries"] if isinstance(d["entries"], list) else json.loads(d["entries"])
    T = np.zeros(dims)
    for i, j, k, v in ent: T[i, j, k] = v
    return int(d["l1"]), int(d["l2"]), int(d["l3"]), T

def diag_equiv(T, W, tol=1e-9):
    if T.shape != W.shape: return False, "shape"
    sT, sW = np.abs(T) > 0, np.abs(W) > 1e-12
    if not np.array_equal(sT, sW): return False, "support differs"
    idx = np.argwhere(sT); n0, n1, n2 = T.shape
    A = np.zeros((len(idx), n0 + n1 + n2)); b = np.zeros(len(idx))
    for r, (i, j, k) in enumerate(idx):
        A[r, i] = A[r, n0 + j] = A[r, n0 + n1 + k] = 1
        b[r] = np.log(abs(W[i, j, k])) - np.log(abs(T[i, j, k]))
    x, *_ = np.linalg.lstsq(A, b, rcond=None)
    res = np.max(np.abs(A @ x - b))
    # signs: sign(W/T) = s_i t_j u_k  (solve by propagation / brute check over GF(2))
    sg = {tuple(p): (np.sign(W[tuple(p)]) * np.sign(T[tuple(p)]) < 0) for p in idx}
    # linear system over GF(2)
    rows = [(i, n0 + j, n0 + n1 + k, int(v)) for (i, j, k), v in sg.items()]
    nv = n0 + n1 + n2; M = [[0]*nv + [v] for (_, _, _, v) in rows]
    for r, (a, bb, c, v) in enumerate(rows):
        M[r][a] ^= 1; M[r][bb] ^= 1; M[r][c] ^= 1
    # gaussian elimination GF(2)
    piv = 0
    for col in range(nv):
        pr = next((r for r in range(piv, len(M)) if M[r][col]), None)
        if pr is None: continue
        M[piv], M[pr] = M[pr], M[piv]
        for r in range(len(M)):
            if r != piv and M[r][col]: M[r] = [x ^ y for x, y in zip(M[r], M[piv])]
        piv += 1
    sign_ok = all(any(row[:nv]) or row[nv] == 0 for row in M)
    return (res < tol and sign_ok), f"logfit_res={res:.2e} signs_consistent={sign_ok}"

files = sorted(glob.glob(f"{SO}/discovery/tensors/cg_*.json") + glob.glob(f"{SO}/discovery/colab_fp64/tensors/cg_*.json")
               + [f"{CH}/tensors/{x}" for x in ("cg_1_1_1.json", "cg_1_1_2.json", "cg_1_2_2_opt.json", "cg_1_3_3_opt.json",
                                                "cg_1_4_4_opt.json", "cg_2_2_2.json", "cg_2_3_3_opt.json", "cg_3_3_3.json")])
allok = True
for f in files:
    l1, l2, l3, T = load_T(f)
    W = o3.wigner_3j(l1, l2, l3, dtype=torch.float64).numpy()
    ok, msg = diag_equiv(T, W)
    allok &= ok
    print(f"{os.path.relpath(f, _DATA):70s} ({l1},{l2}->{l3}) diag-equiv-to-e3nn: {ok}  {msg}")
print("(a) ALL TENSORS DIAGONALLY EQUIVALENT TO e3nn w3j:", allok)

K = json.load(open(f"{SO}/discovery/colab_fp64/certified_kernels_expanded.json"))["kernels"]
tot_nnz = tot_R = 0; worst = 0
for key, k in K.items():
    l1, l2, l3 = k["l1"], k["l2"], k["l3"]
    W = o3.wigner_3j(l1, l2, l3, dtype=torch.float64).numpy()
    nnz = int(np.sum(np.abs(W) > 1e-12)); tot_nnz += nnz; tot_R += k["rank"]
    U, V, Wf = (np.array(k[x]) for x in "UVW")
    rec = np.einsum("ri,rj,rk->ijk", U, V, Wf)
    err = np.max(np.abs(rec - W)); worst = max(worst, err)
    print(f"{key:6s} nnz(e3nn)={nnz:4d} (json {k['nnz_e3nn']:4d})  R={k['rank']:3d}  dims={W.shape} prod={W.size:5d} float-recon err={err:.2e}  cert={k['cert_kind']}")
print(f"(b) total nnz = {tot_nnz}, total rank = {tot_R}, ratio = {tot_nnz/tot_R:.4f}; (c) worst float err = {worst:.2e}")
