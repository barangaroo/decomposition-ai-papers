# $\omega = 9/4$ Audit, Corollary 1.2 Formalization & Rectangular Exposition Kit

Built from a direct audit of [`github.com/openai/math`](https://github.com/openai/math) (Family 379, November 24, 2026) and Rafael Pass's constructive proof ([arXiv:2610.28627](https://arxiv.org/abs/2610.28627)).

## Contents

1. **`lean/MultiplicationGateBound.lean`, `lean/NonscalarGateBound.lean`, `lean/RectangularGateBound.lean`** — Lean 4 modules for `openai/math/lean/OAI/LinearAlgebra/SpectralBooks/` formalizing **Corollary 1.2** (noted as unformalized in `lean/docs/379.md`): every formal circuit with division over a field that multiplies two $n\times n$ matrices ($n\ge2$) has at least $\lceil n^{9/4}/2\rceil$ nonscalar multiplication or division gates (`nonscalarCount_ceil_lower`), and for an $a\times b$ by $b\times c$ product at least $\lceil \exp(U(\ln a,\ln c,\ln b))/2\rceil \ge \lceil (abc)^{3/4}/2\rceil$ (`nonscalarCount_benchmark_ceil_lower`, `nonscalarCount_volume_ceil_lower`). `lean/ComparatorChallenges/NonscalarGateBound.{lean,json}` states all three for Comparator. Compiled against commit `3344da5` with Lean v4.34.1; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.
2. **`scripts/verify_openai_math.sh`** — Linux script that clones `openai/math` at the pinned commit, builds and prints axioms for OpenAI's exponent theorems and for the three Corollary 1.2 modules, runs Comparator on `MatrixExponent.json` if installed, and writes `VERIFICATION_REPORT.md`.
3. **`paper/exact_rectangular_matrix_multiplication.tex`** — Publication-ready arXiv LaTeX manuscript giving a self-contained prose exposition of the unwritten exact rectangular exponent law ($\omega(A; a,b,c) = U(a,b,c)$ over every nonzero commutative ring $A$ and exact $\alpha = 1/2$) proved in OpenAI's Lean library, including the elementary Cauchy–Schwarz polar duality proof, the strong minimum principle for reciprocal tripod defects, exact downstream bounds (APSP, LP, dynamic matrix inverse), and finite-$n$ crossover calculations.

## Fastest Execution Checklist

1. **Independent verification + PR (48–72 hours):**
   - Spin up a 64 GB RAM Ubuntu cloud VM (e.g., AWS `r7i.2xlarge` or Hetzner).
   - Run `bash scripts/verify_openai_math.sh`.
   - Offer the two modules to `openai/math` (the repository locks pull-request discussion, so an issue may be the better route).
2. **arXiv submission (this week):**
   - Add your name/affiliation to `paper/exact_rectangular_matrix_multiplication.tex`, compile via Overleaf or TeX Live (`pdflatex`), verify against the `VERIFICATION_REPORT.md` output, and submit to `cs.CC` (cross-listed `cs.DS`).

## Verification record (2026-11-25)

Commit `3344da59991ed94f9ba711217b29c1d760badfa6`, Lean `v4.34.1`.

| Check | Result |
| --- | --- |
| `lake build` of the 531 needed OAI modules + our 3 modules (macOS arm64, Linux arm64) | success, no `sorry` |
| `#print axioms` for all new theorems | `propext`, `Classical.choice`, `Quot.sound` |
| Comparator `MatrixExponent.json` (OpenAI's), Lean kernel | Your solution is okay! |
| Comparator `MatrixExponent.json` + nanoda | nanoda accepts; Lean kernel accepts |
| Comparator `NonscalarGateBound.json` (ours), Lean kernel | Your solution is okay! |
| Comparator `NonscalarGateBound.json` + nanoda | nanoda accepts; Lean kernel accepts |

Tools: comparator `v4.34.0` and lean4export `v4.34.0`, both rebuilt with Lean 4.34.1; landrun `573aa72`; nanoda_lib `0da9f98`. Comparator ran under `systemd-run --property=RestrictAddressFamilies=~AF_UNIX` as a non-root user. The solution modules had been built before Comparator ran.

Logs: `logs/axioms.txt` (output of `lake env lean logs/axioms_check.lean`) and `logs/comparator.txt` (the four Comparator runs). Licensing: see `LICENSE` (paper CC BY 4.0; Lean and scripts Apache-2.0).
