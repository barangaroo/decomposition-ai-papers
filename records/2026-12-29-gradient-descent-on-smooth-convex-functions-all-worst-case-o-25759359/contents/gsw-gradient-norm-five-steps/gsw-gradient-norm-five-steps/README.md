# Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026. DOI 10.5281/zenodo.25759359. Preprint, not peer reviewed.

## What this archive contains

N steps of gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with fixed step sizes h = (h_0, ..., h_{N−1}) on convex functions f on ℝ^d with 1-Lipschitz gradient. The worst case of ‖∇f(x_N)‖² / (2(f(x_0) − min f)) is a function of h. The paper proves (computer-assisted):

**Theorem 1.** For 1 ≤ N ≤ 5 and d ≥ N+1 this worst case is smallest, over all h in ℝ^N, exactly at

| N | best step sizes | worst case |
|---|---|---|
| 1 | 3/2 | 1/4 |
| 2 | (3+√(9+8√2))/4, √2 | 0.1318919529 |
| 3 | 3/2, 1+√2, √2 | 0.0857864376 |
| 4 | 3/2, c, √2, b and 3/2, c, b, √2 with b ≈ 1.601232, c ≈ 3.005144 | 0.0623395579 |
| 5 | 3/2, √(7+4√2), √2, 2, √2 | 0.0481413843 |

**Corollary 1.** Conjecture 2 of Grimmer, Shu and Wang (arXiv:2410.16249) holds for up to five steps in these dimensions, and also when the worst case is taken over all dimensions.

The schedules and their worst-case values are due to Grimmer, Shu and Wang (arXiv:2403.14045 for N = 1 and 3, arXiv:2410.16249 for every N) and to Zhang and Jiang (arXiv:2410.12395). For N ≤ 2 and nonnegative steps the result was proved by Agrawal (doi:10.5281/zenodo.25598403). New here: no other schedule is as good for N = 3, 4, 5, and nonpositive steps are not optimal for any N ≤ 5.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `data/fields.json` | For each schedule with N ≥ 2: number field, steps, optimal value, multipliers of Lemma 2. |
| `data/certificates/boxes_N*_*.json` | Gram boxes (Lemma 7; 57, 1,372 and 29,246 for N = 3, 4, 5) and boxes inside the balls, integers. |
| `data/certificates/cones_N*_*.json` | Cones on all faces (Lemmas 8 and 9; 8, 33, 884, 3,310 for N = 2, ..., 5), integers. |
| `verify/verify_py.py` | Python verifier. It runs `check.py` and `cover.py`, which use `exact.py` and `number_field.py`. |
| `verify/verify_cpp.sh`, `verify/verify.cpp` | C++20 verifier with other formulas. |
| `verify/stress.py` | Recomputation at points (`pointwise.py`), corruption tests (`mutate.py`), removal of 40 stored boxes. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-29.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with numpy, a C++20 compiler and GMP with its C++ interface. The script looks for GMP in `/opt/homebrew`; set `GMP=/usr` or another prefix, and `CXX` for another compiler. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify_py.py
bash verify_cpp.sh
python3 stress.py
```

On an Apple M5 Max these take about 70, 62 and 28 seconds. Their last lines, printed only after all checks hold, are

```
PYTHON VERIFIER: ALL CHECKS PASSED
C++ VERIFIER: ALL CHECKS PASSED
stress: all checks passed
```

## What is not checked by code

The interpolation theorem of Taylor, Hendrickx and Glineur (Theorem 4 of arXiv:1502.05666v6) is cited. The lemmas that turn finite checks into statements for whole boxes and cones are proved in the paper. Corollary 1 uses Theorems 2 and 3 of arXiv:2410.16249v2.
