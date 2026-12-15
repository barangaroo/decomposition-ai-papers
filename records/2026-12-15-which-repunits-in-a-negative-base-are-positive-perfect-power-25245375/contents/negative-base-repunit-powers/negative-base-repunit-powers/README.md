# Which repunits in a negative base are positive perfect powers? Only 1 − 19 + 19² = 7³

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-15. DOI: 10.5281/zenodo.25245375. Preprint, not peer reviewed.

## What this archive contains

The paper proves that for all integers x ≤ −2, n > 2, y > 1 and q > 1, the equation (xⁿ − 1)/(x − 1) = y^q holds only for (x, n, y, q) = (−19, 3, 7, 3). The proof combines a published restriction of Bennett and Levin (doi:10.1007/s00605-015-0748-1), a reduction to length 5 and prime exponents below 127 formalised in Lean 4, a norm argument in the fifth cyclotomic field with an exact finite search for exponents other than 5, and a paper argument for exponent 5. This confirms, for x < 0, the suggestion of Bugeaud and Mignotte (Enseign. Math. 48 (2002), Section 11) that (−19, 3, 7, 3) is the only solution there. Only the reduction is formalised; the rest are proofs on paper with exact computer checks.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/cases.tex` is the TikZ source of Figure 1. |
| `verify/verify.py` | Runs `phase.py`, `offaxis.py` and `direct.py` and checks that the two exact searches cover the same 6,250,352 candidates for all 28 exponents. |
| `verify/phase.py` | Exact rational polynomial division for the phase table of step S4. |
| `verify/offaxis.py` | First search: images of Φ(X) = X⁴+X³+X²+X+1 modulo the odd primes below 200. |
| `verify/direct.py` | Second search: integer fourth roots, testing the single possible base for every candidate. |
| `verify/stress.py` | Independent recomputation of the S4 table by cyclic convolution, the rounding grid of Lemma 5, damaged-input mutations, and the `python3 -O` refusal. |
| `lean/` | `SixLocal`, `SixHeight`, `Lengths`, `Reduction` (main declaration `SixOrbit.reduce`), `replay.sh`, `NOTICE` and the Apache 2.0 licence of the adapted upstream code. |
| `logs/` | Replay logs from a fresh unzip and the `#print axioms` output. |
| `PRIOR_WORK_SWEEP_2026-12-16.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 text, MIT original code, Apache 2.0 adapted Lean code). |

## How to verify

Python checks: Python 3.12 with python-flint 0.9.0, sympy 1.14.0 and joblib 1.6.0, assertions enabled (do not pass `-O`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
```

On Apple M5 Max (18 CPU cores, arm64) these take under ten seconds and under one second. They print, only after their assertions pass,

```
S3 both exclusions agree on all 28 exponents and 6250352 candidates
S4 cyclic convolution, 25 matching and 100 distinct phases, mutations rejected
```

Lean check: use https://github.com/openai/math at revision d8a83e95f2784780115951f4e26343f0de305676 (Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612) and build

```bash
lake build OAI.NumberTheory.Beal.Cyclic.DegreeTwelveBound OAI.NumberTheory.Beal.Cyclic.Bridge OAI.NumberTheory.Beal.Cyclic.LocalEstimate OAI.NumberTheory.Beal.SpectralBound.Inequality
```

Then, with that toolchain on PATH, absolute paths to the built library and its packages on LEAN_PATH, and ripgrep installed, run `bash lean/replay.sh` from the archive root (under half a minute). It scans for `sorry`, `axiom`, `admit` and `native_decide`, compiles the four files and compares the `#print axioms` output with `logs/axioms.log` (only propext, Classical.choice and Quot.sound). `FRESH=1 bash lean/replay.sh` adds a kernel replay of the whole import graph (about seven minutes).
