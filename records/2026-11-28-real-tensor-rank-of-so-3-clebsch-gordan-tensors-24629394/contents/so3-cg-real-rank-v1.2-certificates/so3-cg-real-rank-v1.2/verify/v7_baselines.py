"""Row 18 honest baselines: for the 30 channels, sum of (a) e3nn nonzeros, (b) distinct (i,j) input pairs
touched (= data x data products of a sparse evaluation), (c) trivial rank bound min(d1*d2, d1*d3, d2*d3)
(slice/flattening bound), vs the certified rank sum."""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import json, numpy as np, torch
from e3nn import o3
K = json.load(open(_os.path.join(_DATA, "discovery", "colab_fp64", "certified_kernels_expanded.json")))["kernels"]
A = B = C = Rs = 0
for key, k in K.items():
    W = o3.wigner_3j(k["l1"], k["l2"], k["l3"], dtype=torch.float64).numpy(); nz = np.abs(W) > 1e-12
    d1, d2, d3 = W.shape
    a = int(nz.sum()); b = int(nz.any(axis=2).sum()); c = min(d1*d2, d1*d3, d2*d3)
    A += a; B += b; C += c; Rs += k["rank"]
    print(f"{key:6s} nnz={a:4d} pairs={b:4d} trivial={c:4d} rank<={k['rank']:3d}")
print(f"TOTAL nnz={A} distinct-pairs={B} trivial-flattening-bound={C} certified-rank-sum={Rs}  ratios {A/Rs:.3f} {B/Rs:.3f} {C/Rs:.3f}")
