# Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026. DOI 10.5281/zenodo.25751327. Preprint, not peer reviewed.

## What this archive contains

Five steps of gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with fixed step sizes h = (h_0, ..., h_4) on convex functions f on ℝ^d with 1-Lipschitz gradient. The worst case of (f(x_5) − min f)/‖x_0 − x_⋆‖² is a function of h. The paper proves (computer-assisted):

- **Theorem 1.** For d ≥ 6 the minimum over all h in ℝ⁵ is C = 1/(16 + 8√2 + 4√(7+4√2)) ≈ 0.0240706922, attained only at h* = (√2, 2, √2, √(7+4√2), 3/2), the schedule computed to six decimals by Das Gupta, Van Parys and Ryu (arXiv:2203.07305, Table 12, reported as globally optimal by a numerical solver) and constructed exactly by Grimmer, Shu and Wang (arXiv:2410.16249). New here are the exact proof and uniqueness.
- **Corollary 1.** Their conjecture on optimal schedules holds for five steps.
- **Corollary 2.** It also holds for four steps without a sign condition on the steps (using doi:10.5281/zenodo.25593072).

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `certificates/boxes_N5_*of12.json` | 27,952 Gram boxes (Lemma 7) and 108 boxes inside the ball, integers. |
| `certificates/cones_N5_*.json` | 2,095 cones on the ten faces (Lemmas 8 and 9), integers. |
| `certificates/obsf_exact_gram_certificates.json` | Dual certificate of Lemma 2, byte-identical to the file in doi:10.5281/zenodo.24586801 (same author). |
| `verify/verify_py.py` | Python verifier. It runs `check_all.py` and `cover_exact.py`, which use `core.py` and `number_field.py`. |
| `verify/verify_cpp.sh`, `verify/verify.cpp` | C++20 verifier with other formulas. |
| `verify/stress.py` | Pointwise recomputation from the definitions; corruption tests (`mutate_py.py`, `mutate_cpp.py`) and removal of 40 stored boxes. |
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

On an Apple M5 Max these take about 39, 46 and 68 seconds. Their last lines, printed only after all checks hold, are

```
PYTHON VERIFIER: ALL CHECKS PASSED
C++ VERIFIER: ALL CHECKS PASSED
stress: all checks passed
```

## What is not checked by code

The interpolation theorem of Taylor, Hendrickx and Glineur (Theorem 4 of arXiv:1502.05666v6) is cited. The lemmas that turn finite checks into statements for whole boxes and cones are proved in the paper. Corollary 1 uses Theorems 1 and 3 of arXiv:2410.16249v2. Corollary 2 uses the four-step record.
