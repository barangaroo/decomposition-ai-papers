# Four-step gradient descent on smooth convex functions: the two Grimmer–Shu–Wang schedules are the only worst-case optimal nonnegative step sizes (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25593072. Preprint, not peer reviewed.

## What this archive contains

Four steps of gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with a fixed schedule h = (h_0, h_1, h_2, h_3) of nonnegative step sizes, on convex functions f on ℝ^d with 1-Lipschitz gradient. Φ(h) is the worst case of (f(x_4) − min f)/‖x_0 − x_⋆‖². Grimmer, Shu and Wang (arXiv:2410.16249) constructed optimized schedules and conjectured that the minimizers are of their kind; for four steps their construction gives two schedules h_A, h_B with worst case C_4 ≈ 0.0311697790. The paper proves:

- **Theorem 1 (computer-assisted).** For every d ≥ 5, the minimum of Φ over nonnegative schedules is C_4, attained only at h_A and h_B. So the conjecture holds for four steps when the step sizes are restricted to be nonnegative (Corollary 1). Negative step sizes are not treated.
- **Theorem 2 (Lean 4, no hypotheses).** In dimension 1 the schedule h_1D = (1.60277, 1.41421, 3.00522, 1.49869) has worst case at most 62339/2000000 < C_4.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, Figure 1 and PDF of the paper. |
| `certificates/` | Five exact integer certificate files (JSON). `obsf_exact_gram_certificates.json` and `obsf_n4_compact_cover.json` are byte-identical to the files of the same names in doi:10.5281/zenodo.24586801 (same author). |
| `verify/verify_global_py.py` | Verifier in Python 3 (standard library, exact rationals). |
| `verify/verify_global_cpp.cpp` | Verifier in C++20 (exact integers), following the same stages as the Python one. |
| `verify/stress.py` | Independent stress tests: exact identities in ℚ(θ₄), pointwise recomputation of box and cone certificates at random schedules, random 1D functions against Theorem 2, a numerical SDP sanity check (needs numpy and cvxpy; skipped otherwise), corrupted certificate files. |
| `verify/run_all.sh` | Runs the three programs. |
| `lean/` | Lean 4 project (Lean 4.34.1, Mathlib pinned in `lake-manifest.json`): Theorem 2, the soundness of box certificates and of cone certificates without the correction term φ (most stored cones use φ; see Lemma 7 of the paper), and the assembly of Theorem 1. |
| `logs/` | Replay logs from a fresh unzip, Lean build and axiom audit. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

In the program and Lean sources, "Theorem A" is Theorem 1 of the paper and "Theorem B" is Theorem 2.

## How to verify

Needs Python 3.9 or later and a C++20 compiler; `stress.py` uses numpy and cvxpy for its numerical part if present. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify_global_py.py
clang++ -O2 -std=c++20 verify_global_cpp.cpp -o verify_global_cpp && ./verify_global_cpp ../certificates
python3 stress.py
```

On the development machine (one core) these take about 53, 56 and 98 seconds. Their last lines, printed only after all checks hold, contain

```
COMPLETE EXACT VERIFICATION SUCCEEDED
COMPLETE EXACT VERIFICATION SUCCEEDED
stress: all checks passed
```

Lean: `cd lean && lake exe cache get && lake build ObsfN4Global && lake env lean ObsfN4Global.lean` prints the axioms of 12 theorems; each must be `[propext, Classical.choice, Quot.sound]`.

## What is not checked by code

The interpolation theorem of Taylor, Hendrickx and Glineur (Theorem 4 of arXiv:1502.05666v6) is cited, not formalized. The finite certificate collections are checked by the two programs, not in Lean. The one-dimensional bounds of Lemma 5 are proved in the paper; the programs evaluate them on every box.
