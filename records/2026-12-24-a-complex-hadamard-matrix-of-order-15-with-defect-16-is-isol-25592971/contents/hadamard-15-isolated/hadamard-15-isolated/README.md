# A complex Hadamard matrix of order 15 with defect 16 is isolated: an exact computer-assisted proof

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25592971. Preprint, not peer reviewed.

## What this archive contains

Index the rows and columns of a 15 × 15 matrix by the 2-element subsets of {1,…,6} and put H = I + wK − T, where K and T are the adjacency matrices of the Kneser graph KG(6,2) (disjoint pairs) and the triangular graph T(6) (pairs meeting in one point), and w = (5 + √−11)/6. H is a complex Hadamard matrix of defect 16. It is equivalent to Chan's matrix in the Bose–Mesner algebra of the line graph of the Petersen graph (case (40) of Ikuta–Munemasa; the pair A15C/A15D in the Catalog of Complex Hadamard Matrices), whose isolation the catalogue lists as undecided. The paper proves:

- **Theorem 1.** H and its complex conjugate are isolated: every complex Hadamard matrix close enough to them is equivalent to them.

The proof reduces isolation to the absence of nonzero real critical points of the cubic obstruction of Hall and Nicoară on the 16-dimensional space of first-order deformations (Proposition 4, a written proof), and excludes such points with an exact degree-8 certificate symmetric under the symmetric group S6 (Computational results 5–7, checked by the programs below).

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper; `paper/figures/` holds the script and TikZ code of Figure 1. |
| `verify/data/certificate.json.gz` | Basis of the deformation space, 720 sample points, 692 multiplier vectors, Gram block sizes and entries (28 marked free), rounded multipliers (used only for an illustrative comparison). |
| `verify/data/U.txt.gz` | The 413 × 3876 integer matrix of the quartic forms. |
| `verify/common.py` | Exact arithmetic in Q(√−D), the matrix H, linear algebra over Q. |
| `verify/check_matrix.py` | Computational result 5: H H* = 15 I, defect 16, the basis, the S6 action, the invariant cubic. |
| `verify/check_identity.py`, `verify/evalpts.cpp` | Computational result 6: integer evaluation at the sample points (C++), exact solution of the 720 × 720 system (python-flint), exact LDL^T of the Gram blocks. |
| `verify/check_unisolvent.py` | Computational result 7: Molien dimension 720 and full rank of an invariant evaluation matrix. |
| `verify/recompute_identity.py`, `verify/evalnp.py` | Second evaluation of every entry of the 720 × 720 system by a different program (NumPy integers), compared exactly with the C++ output. |
| `verify/check_identification.py` | Proposition 9 (identification with the Petersen line-graph form) and a calibration on the order-13 example of Hall and Nicoară. |
| `verify/stress.py` | Recomputations by other routes, boundary cases and 6 mutations that must be rejected. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with NumPy and python-flint, and a C++17 compiler (clang++ or g++). Do not pass `-O` to Python. Run in this order (later steps read `verify/out/`, written by the first two):

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_matrix.py
python3 check_identity.py
python3 check_unisolvent.py
python3 recompute_identity.py
python3 check_identification.py
python3 stress.py
```

On the development machine (Apple M5 Max) these take about 49, 67, 5, 189, 2 and 40 seconds on an otherwise idle machine; the times in `logs/` come from a run on a shared, loaded machine and are longer (`check_identity.py` uses 8 threads, `recompute_identity.py` 4 processes; set `EVAL_THREADS` and `RECOMPUTE_PROCS` to change this). Their last lines, printed only after all assertions hold, are

```
matrix checks passed: d(H) = 16, basis, S6 action and invariant cubic confirmed
identity check passed: exact multipliers and positive definite Gram blocks exist
unisolvence check passed: evaluation at the 720 points is injective on invariant octics
recomputation passed: two independent programs give the same 720 x 720 system
identification and calibration passed
stress: all 6 mutations rejected, all recomputations agree
```

## What is not checked by code

The programs check Computational results 5–7 and Proposition 9 in exact integer and rational arithmetic. They do not check the written proofs of Lemmas 2, 3 and 8, Proposition 4 and the deduction of Theorem 1, nor the cited statements about earlier work. Lemma 3 is taken, with its proof, from the unrefereed preprint arXiv:2611.20136v2 of Hall and Nicoară.
