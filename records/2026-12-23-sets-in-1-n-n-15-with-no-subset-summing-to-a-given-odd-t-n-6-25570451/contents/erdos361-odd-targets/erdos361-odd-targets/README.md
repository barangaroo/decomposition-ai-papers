# Sets in {1,…,N}, N≥15, with no subset summing to a given odd t∈[N+6,2N−1] have at most ⌊N/2⌋ elements (Lean-verified)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-23. Version 3 (version 1: 10.5281/zenodo.25423405; version 2: 10.5281/zenodo.25426042). DOI of this version: 10.5281/zenodo.25570451. Preprint, not peer reviewed.

## What this archive contains

Let F(N, t) be the largest size of a set A ⊆ {1, …, N} such that t is not a sum of distinct elements of A. The even numbers give F(N, t) ≥ ⌊N/2⌋ for every odd t. The paper proves:

- F(N, t) = N/2 for even N and odd t with N < t ≤ 3N/2 (Theorem 1);
- F(N, t) = (N − 1)/2 for odd N and odd t with N + 6 ≤ t ≤ (3N − 1)/2 (Theorem 2); for odd N the targets t = N + 2 and t = N + 4 are exceptions (Proposition 3);
- F(N, t) = N/2 for even N ≥ 10 and odd t with N < t < 2N (Theorem 5, version 2); the same for N = 8 by computation (Proposition 6);
- new in version 3: F(N, t) = (N − 1)/2 for odd N ≥ 15 and odd t with (3N + 1)/2 ≤ t ≤ 2N − 1 (Theorem 8). It holds for N = 13 by exhaustive computation and fails for N = 11.

Together (Corollary 9): F(N, t) = ⌊N/2⌋ for every N ≥ 15 and every odd t with N + 6 ≤ t ≤ 2N − 1.

Consequence (Corollary 10, new in version 3): for every 1/2 < c < 1, f_c(n) = F(⌊cn⌋, n) = ⌊⌊cn⌋/2⌋ for every odd n with (2c − 1)n ≥ 1, (1 − c)n > 4 and cn ≥ 16. This is Conjecture 9.4 of Matijasevick (arXiv:2611.17205v1) for 1/2 < c < 1 with an explicit threshold; with Theorem 1.1 of that paper (c = 1) it holds for every c in (1/2, 1]. It is not a first proof of the conjecture's formula for large n: C. Davis's unrefereed repository project (a written proof first posted on 11 December 2026, and a Lean formalisation that assumes the sparse case of Freiman's 3k − 3 lemma as a hypothesis) states Conjecture 9.4 for every fixed 0 < c ≤ 1 and all sufficiently large odd n, and the unrefereed Plasma AI Lean project states a Lean proof of an exact formula for f_c(n) for every c > 0 and all large n that gives ⌊⌊cn⌋/2⌋ at odd n for 0 < c ≤ 1; neither has an explicit threshold. The earlier consequences, Corollaries 4 and 7, are kept unchanged.

Theorems 1, 2, 5 and 8, their lemmas, Corollary 9 and Corollary 10 (for c < 1, with the floor arithmetic) are formalised in Lean 4. Propositions 3 and 6, Corollaries 4 and 7, and the case N = 13 of Theorem 8 are not formalised and are checked by code.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from exact searches (`fig1_data.txt`). |
| `verify/check.py` | Compiles and runs the C checkers, `lemmaU_check.py` and `lemmasOH_check.py`, and checks the arithmetic of Corollaries 4, 7 and 10. |
| `verify/check_thmE.c` | All subsets of {1, …, 22}: Lemmas 11 and 12 (P1, L2) and Theorem 1 (E). |
| `verify/brute_thmO.c` | Plain search over sets of size (N+1)/2: Theorem 2 for odd N in [13, 61], and the exceptions t − N ∈ {2, 4}. |
| `verify/mainenum.c` | Search over sets with the structure of Step 2 of Theorem 2: no avoiding set for odd N in [13, 341]. |
| `verify/lemmaU_check.py` | Lemma 13 (Lemma U) for 3 ≤ h ≤ 18. |
| `verify/checkE2.c` | All sets of size N/2+1 in {1, …, N} for even N in [4, 28]: Theorem 5 and Proposition 6. |
| `verify/testR.c` | Lemma 16 (Lemma R) for 6 ≤ M ≤ 34, and its failures for M ≤ 5. |
| `verify/checkOH.c` | Search over sets of size (N+1)/2 for odd N in [13, 45] and every odd t in [N+2, 2N−1]: Theorem 8 (and N = 13), Theorem 2, the exceptions (new in version 3). |
| `verify/lemmasOH_check.py` | Lemmas 18–22 (S, NA, Te, To, Q) in finite ranges, Step 4 of Lemma 19, and the failures at N = 11 and M = 8 (new in version 3). |
| `verify/independent_check.py` | An independent program written by an AI referee agent (not a human referee): exact F(N, t) by branch and bound for odd N ≤ 31, Lemma 13, Proposition 3, Corollary 4. |
| `verify/independent_check_E2.py` | An independent program written by an AI referee agent: exact F(N, t) for even N ≤ 30 and odd t in (N, 2N), Lemmas 14–16 for M ≤ 20, the arithmetic of Corollary 7. |
| `verify/independent_check_OH.py` | A different program from `checkOH.c`: exact F(N, t) with witnesses for odd N ≤ 37 and odd t in [N+2, 2N−1], the failures at N = 11, the arithmetic of Corollary 10, and f_c(n) computed directly (new in version 3). |
| `verify/stress.py` | Independent recomputation for N ≤ 30, boundary cases, 30 mutation tests, and the `python3 -O` refusal. |
| `lean/` | `Erdos361OddN.lean` (version 1, unchanged), `Erdos361E2.lean` (version 2, unchanged), `Erdos361OddHigh.lean` (version 3: `theoremOH`, `exact_value`, `conj94` and the lemmas; self-contained), Lake files with the exact pins, and `replay.sh`. |
| `logs/` | Replay logs from a fresh unzip and the `#print axioms` output (`axioms.log`). |
| `PRIOR_WORK_SEARCH_2026-12-23.md` | Dated log of the three searches for earlier work (19, 20 and 23 December 2026), with the hits read and the verdicts. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs a C compiler and Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
python3 independent_check.py
python3 independent_check_E2.py
python3 independent_check_OH.py
```

On an Apple M5 Max laptop (18 CPU cores, arm64), `check.py` takes under one and a half minutes, `stress.py` under half a minute, `independent_check.py` under one minute, `independent_check_E2.py` under ten seconds and `independent_check_OH.py` under half a minute. They print, only after their assertions pass,

```
all checks passed: E, O, E2, OH, their lemmas, Cor. 4, 7, 10
stress passed: N <= 30 recomputed, boundary cases, 30 mutations
independent check passed: odd N <= 31, Lemma U, sharpness, Cor. 4
independent E2 check passed: even N <= 30, M <= 20, Cor. 7
independent OH check passed: odd N <= 37, N = 11, Cor. 10
```

Lean (4.37.0, Mathlib d9b52be35d67acc443d5524b8c8766ce6c777716): inside `lean/` run `lake exe cache get && lake build`, then from the archive root `bash lean/replay.sh` (under one minute). It scans the three sources for `sorry`, `admit`, `native_decide` and `axiom`, compiles the three files and asserts that the 23 printed declarations depend only on propext, Classical.choice and Quot.sound. `LEAN_PROJECT=<dir>` uses another built Lake project with the same pins instead.

## What is and is not checked

The programs check finite cases and the logic of the checkers; they do not check the proofs on paper. The Lean files check the upper bounds of Theorems 1, 2, 5 and 8, the lower bound (`evens_avoid`), Lemmas 11–16 and 18–22, Corollary 9 for odd N (`exact_value`) and Corollary 10 for c < 1 (`conj94`); they do not define the maximum F itself. Propositions 3 and 6, Corollaries 4 and 7 and the case N = 13 of Theorem 8 are not formalised; Proposition 6 (N = 8) and the case N = 13 rest on computation only. The paper proofs, including those added in version 3, were read by AI referees, not by a human expert.

## Changes in version 3

Version 3 adds Theorem 8, Corollaries 9 and 10, Lemmas 18–22 (Section 7), `lean/Erdos361OddHigh.lean`, `verify/checkOH.c`, `verify/lemmasOH_check.py`, `verify/independent_check_OH.py`, three steps of `check.py`, nine mutations in `stress.py`, a third dated search for earlier work, and the corresponding changes to the title, figure, tables and text. The last sentence of Corollary 7 now points to Corollary 10; its statement is unchanged. The other statements, all proofs and both Lean files of version 2 are unchanged. The lemmas and remark of version 2 (numbered 8–14 there) are now numbered 11–17. The raw outputs of the version 1 and 2 searches stay in those versions' archives; this version ships one search log summarising all three searches.

## Changes in version 2

Version 2 added Theorem 5, Proposition 6, Corollary 7, the lemmas now numbered 14–16, `lean/Erdos361E2.lean`, `verify/checkE2.c`, `verify/testR.c`, `verify/independent_check_E2.py`, three steps of `check.py`, ten mutations in `stress.py` and a second dated search for earlier work. The statements, proofs and Lean file of version 1 were unchanged.
