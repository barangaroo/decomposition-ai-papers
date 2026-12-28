# How Much Data Must Every Algebraic Algorithm Move? Lower Bounds for Matrix, Tensor and Polynomial Computations

*Data movement of at least order $n^{9/4}/M^{1/8}$ words, less $O(M)$, for $n \times n$ matrix multiplication, the determinant and inversion with a fast memory of $M$ words, assuming the unrefereed 9/4 matrix multiplication framework of openai/math; with a Fourier upper bound and an oblivious-RAM client-work bound*

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Version 2. Preprint, not peer reviewed.

Version 2 adds Section 10 (Lemma 21, Proposition 1, Theorem 7, Proposition 2) and the verifiers `complements_exact.py` and `complements_independent.py`; Sections 1–9 state the same results as version 1, and the later sections are renumbered.

## What this archive contains

**Status.** The lower bounds of Theorems 1, 2, 3 and 5, and Proposition 1, depend on the unrefereed `openai/math` release (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`): Theorems 1–3 on its spectral-price development, which gives the matrix multiplication exponent $\omega = 9/4$ (formalized upstream in Lean for rational circuits with divisions), and Theorem 5 on its manuscript Fourier circuit lower bound. The manuscript arguments used for Theorems 4 and 5 are not formalized upstream. Of this paper's own arguments only Lemma 1 is machine-checked.

The paper proves lower bounds on data movement (word I/Os between a fast memory of $M$ words and slow memory, or words communicated per processor) that hold for every algorithm in a formal algebraic model (division-free over any nonzero commutative ring, or formal rational with arbitrary divisions over any field, with recomputation and adaptive algebraic computation trees over the reals and complexes), two upper bounds, and one result in a different model:

1. **Theorem 1:** I/O and communication lower bounds of order $N^{9/4}/M^{1/8}$ for the single scalar $\det(X)$, $\operatorname{tr}(ABC)$, $\operatorname{tr}(X^{-1})$, matrix inversion, LU, $LDL^\top$, Cholesky, Schur complements, linear systems, triangular systems (TRSM) and matrix powers, over every field, with matching block-recursive upper bounds for generic inputs.
2. **Theorem 2:** memory-independent parallel matrix multiplication bounds $W_{\max} \ge (3/2^{2/3})\, n^2/P^{8/9} - D_{\mathrm{gen}}$ (square) and a rectangular version, including border algorithms whose output is $\varepsilon$-regular near a generic point; matched up to $o(1)$ in the exponent of $P$ (square, and special rectangular shapes).
3. **Theorem 3:** $M^{-1/8}$ I/O and $P^{-8/9}$ communication lower bounds for complete-graph tensor contractions, matrix chains, batched matrix multiplication, overcomplete MTTKRP (numerically weak, see the paper) and grouped odd complete-graph contractions.
4. **Theorem 4:** an I/O upper bound $O_{\ell,\varepsilon}(N \max(1, \log_2 N/\log_2(2M))^{1/2+\varepsilon})$ for the Fourier transform of $(\mathbb{Z}/\ell)^k$ (a tensor power, not the cyclic transform of order $\ell^k$), a factor $(\log_2(2M))^{-1/2-\varepsilon}$ below executing the known linear circuits gate by gate.
5. **Theorem 5:** formal rational I/O lower bounds $Q \ge c_3 Jn\sqrt{\log_2 n}/\log_2(4M) - M/2$ for multipoint evaluation, interpolation, polynomial multiplication and division, modular convolution, Toeplitz/Hankel products, the negacyclic NTT and coset Reed–Solomon evaluation ($c_3 = c_1/12$, explicit in terms of one upstream cutoff that is not computed).
6. **Theorem 6 (Section 9, a Boolean model):** for infinitely many astronomically large $W$, every offline ORAM on $W$ words that is perfectly oblivious on all write-then-read sequences (repeated read addresses included) and permutes with success probability at least $2^{1-2W/d}$, and every pure $\varepsilon$-differentially oblivious one with $\varepsilon \le (\ln 2)/(2d)$ and success probability at least $2^{\lceil 2W\varepsilon/\ln 2\rceil+1-2W/d}$, needs client gates plus address bits plus random bits exceeding $(d^4-4)W\log_2 W$, $d \ge (\log_2 W)^\delta$. This bounds client work, not bandwidth; it comes from a circuit lower bound of the unreviewed repository `anthropics/crypto-notes` (commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`) through a trace-conditioned compilation (Lemma 19) and a group-privacy conversion (Lemma 20), not from the spectral functional.
7. **Section 10 (version 2):** Proposition 1, finite-memory constants for purely bilinear algorithms ($Q \ge (16/6^{9/8})\, n^{9/4}/M^{1/8} - 16M$, square; rectangular and $P$-processor versions); Theorem 7, a sequential upper bound $O_{F,y,\varepsilon}(M N^{U(y)+\varepsilon})$ for rectangular matrix multiplication of shape $\lceil s N^{y_i} \rceil$; Proposition 2, a cut-rank bound for an error divisible by any integer $m \ge 2$ (a routine adaptation of an `openai/math` theorem for $m = 2^q$, not used elsewhere).

The lower bounds of Theorems 1–3 and 5 and Proposition 1 use a spectral functional on 3-tensors built from a homogeneous tripod atlas of the `openai/math` release (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`). The existence of that atlas (Lemma 1) is checked in Lean in `lean/TripodExtract.lean`; everything else is proved on paper, and finite identities, traces, constants and tables are checked by the Python verifiers below.

| Path | Content |
|---|---|
| `paper/` | The paper (`io-bounds-linear-algebra-fourier-tensors.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_figures.py`, which draws Figure 1 from `verify/matmul_tensor_roofline.json`. |
| `verify/linalg_transforms_quick.py` | Fast exact checks for Theorems 1, 4, 5 (standard library; base cases and one false variant). |
| `verify/linalg_transforms_exact.py` | Exact `int`/`Fraction`/finite-field checks for Theorems 1, 4, 5: pebbling traces for Lemmas 6–7, the pullbacks of Lemma 8, the base case of Lemma 14, the reductions of Theorem 5, the numerical steps of Lemma 17 (14 false variants). |
| `verify/linalg_transforms_symbolic.py` | SymPy/mpmath checks: Sturm certificate $H_{\max} < 217/100$, Lemma 8 pullbacks over $\mathbb{Q}$, the recurrences of Theorems 1(4) and 4, the line limit of Lemma 18 (6 false variants). |
| `verify/matmul_tensor_exact.py` | Exact checks for Theorems 2, 3: distributed traces for Lemma 9, the identities in the proof of Lemma 10, the recursive protocol of Theorem 2(4), Lemmas 11–13, contractions (14 false variants). |
| `verify/matmul_tensor_independent.py` | Independent SymPy/80-digit mpmath checks for Theorems 2, 3, the Lean file hash and axioms log, the tables of Section 11 (byte comparison with `matmul_tensor_roofline.json`), optional upstream audit (6 false variants). |
| `verify/oram_micro_test.py` | Exact checks for Section 9: Lemma 19 on a toy offline ORAM in four regimes, on every key array (repeated read addresses included); a toy ORAM oblivious on permutation workloads only, for which the bound on F_a fails; gate counts, Lemma 20 on toy mechanisms, the constants of Theorem 6 (9 false variants). |
| `verify/oram_verify_independent.py` | Independent checks for Section 9 on a different toy ORAM (all 256 read-address arrays, each with a sample of 4 or 6 of the 16 stored-data arrays) and mechanism, and an optional audit of the cited `anthropics/crypto-notes` lines (6 false variants; 8 with a clone). |
| `verify/complements_exact.py` | Exact checks for Section 10: constants of Proposition 1, the AM-GM step, thresholds, the algorithm of Theorem 7 on a simulated red-blue pebble machine (26 runs), the divisibility step and inequality of Proposition 2 (8 false variants). |
| `verify/complements_independent.py` | Independent checks for Section 10: golden-section optimum, simplex AM-GM, a second depth-first implementation of Theorem 7 with closed-form I/O count and Freivalds' test, adversarial search against Proposition 2 (7 false variants). |
| `verify/matmul_tensor_roofline.json` | The tables of Section 11 (canonical SHA-256 `acd4e233bdd894b9a04484d7c2c70b36458972b93c3b52a8ce9549dd5dfcd1bd`). |
| `verify/stress.py` | Stress file: independent recomputation of the constants and tables, a second certificate for $H_{\max}$, boundary cases, 12 mutations, `-O` refusal of every script. |
| `lean/` | `TripodExtract.lean` (Lemma 1), `axioms.log`, and `README.md` with replay instructions. |
| `logs/` | Fresh-unzip replay logs of every verifier, the `-O` refusal log, the checksum log, the upstream audit logs for `openai/math` and `anthropics/crypto-notes`, and the Lean axioms log. |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work searches. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences and the Apache-2.0 notice for `lean/TripodExtract.lean`. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`). `linalg_transforms_symbolic.py` and `matmul_tensor_independent.py` need `sympy` and `mpmath` (`pip install sympy mpmath`); the other scripts use the standard library only. The replay logs were produced with `/usr/bin/python3` (Python 3.9.6) on Apple Silicon macOS.

```bash
cd verify
python3 linalg_transforms_quick.py && python3 linalg_transforms_quick.py --base && python3 linalg_transforms_quick.py --audit-mutations
python3 linalg_transforms_exact.py
python3 linalg_transforms_symbolic.py
python3 matmul_tensor_exact.py && python3 matmul_tensor_exact.py --base && python3 matmul_tensor_exact.py --audit-mutations
python3 matmul_tensor_independent.py --check-roofline matmul_tensor_roofline.json && python3 matmul_tensor_independent.py --base && python3 matmul_tensor_independent.py --audit-mutations
python3 oram_micro_test.py && python3 oram_micro_test.py --base && python3 oram_micro_test.py --audit-mutations
python3 oram_verify_independent.py && python3 oram_verify_independent.py --base && python3 oram_verify_independent.py --audit-mutations
python3 complements_exact.py && python3 complements_exact.py --base && python3 complements_exact.py --audit-mutations
python3 complements_independent.py && python3 complements_independent.py --base && python3 complements_independent.py --audit-mutations
python3 stress.py
```

Expected key lines:

```
linalg_transforms_quick: candidate checks verified (Theorems 1, 4, 5)
BASE_CASE: OK
linalg_transforms_quick: MUTATION_AUDIT OK (1/1 false variant rejected)
linalg_transforms_exact: all checks verified (14/14 false variants rejected)
linalg_transforms_symbolic: all checks verified (6/6 false variants rejected)
CANDIDATE: OK (all 8 exact verification suites verified, zero floats)
BASE_CASE: OK (5/5 base cases verified exactly)
MUTATION_AUDIT: OK (14/14 mutants killed)
ROOFLINE_CHECKED: matmul_tensor_roofline.json equals the recomputed tables (canonical_sha256=acd4e233bdd894b9a04484d7c2c70b36458972b93c3b52a8ce9549dd5dfcd1bd)
INDEPENDENT_VERIFIER: OK (SymPy + 80-digit mpmath + pole-free jet + border model + 0 upstream line audits run, 45 skipped + Lean file/axioms check)
BASE_CASE: OK (independent symbolic + 80-digit mpmath square base verified)
INDEPENDENT_MUTATION_AUDIT: OK (6/6 mutants killed)
oram_micro_test: all exact checks hold (Lemmas 19, 20; Theorem 6 constants).
oram_micro_test: base cases hold (4/4).
oram_micro_test: MUTATION_AUDIT OK (9/9 false variants rejected)
oram_verify_independent: all independent checks hold (Lemmas 19, 20; Theorem 6 constants; upstream audit SKIPPED).
oram_verify_independent: base cases hold (3/3).
oram_verify_independent: MUTATION_AUDIT OK (6/6 false variants rejected; 2 skipped without CRYPTO_NOTES_DIR)
complements_exact: all checks verified
complements_exact: base cases hold (square constants, Strassen d=1 at M=3, eps=0 case on 521 matrices)
complements_exact: MUTATION_AUDIT OK (8/8 false variants rejected)
complements_independent: all independent checks hold
complements_independent: base cases hold (constants; Theorem 7 at d <= 2 on 12 runs)
complements_independent: MUTATION_AUDIT OK (7/7 false variants rejected)
H_max < 217/100 certified by exact interval subdivision (215 intervals)
stress checks done: 5362 checks passed, 12 mutations rejected, 10/10 -O refusals verified
```

Runtime: under 40 seconds in total and under 10 seconds per replay line on Apple Silicon (Python 3.9.6, single thread; exact times are the `real` lines of the 10 replay logs in `logs/`).

To also audit the 45 cited upstream declarations, set `OPENAI_MATH_DIR` and `ZIB_LEMMATA_DIR` to clones of `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` and of `ZIB-IOL/lemmata` at `82363ef5b401acd73e20b4b9d54a9257cd5425f3` before running `matmul_tensor_independent.py`; without them the audit lines are printed as `SKIPPED` with the expected file, line and SHA-256. To audit the 26 cited lines and file hashes of `anthropics/crypto-notes`, set `CRYPTO_NOTES_DIR` to a clone at `a9d52cd52f439085d5bcb306a8c318cd258878e9` before running `oram_verify_independent.py`. The Lean replay is described in `lean/README.md`.

## What the programs and the Lean file do and do not check

- **Python:** every success line follows assertions, every script refuses `python3 -O`, and 83 deliberately false variants are rejected. The scripts check finite identities, exact certificates, finite traces and the formulas behind the tables, not the asymptotic proofs, which are on paper.
- **Lean:** only Lemma 1 (existence of the homogeneous tripod atlas over the algebraic closure of each prime field) is checked, inside the pinned `openai/math` Lean project, with axioms `propext`, `Classical.choice`, `Quot.sound` only. The rest of the paper is not formalized.

Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text under CC BY 4.0. `lean/TripodExtract.lean` contains a renamed copy of an Apache-2.0 lemma of `openai/math` and is distributed under the Apache License 2.0; see `LICENSE` (NOTICE section).

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
