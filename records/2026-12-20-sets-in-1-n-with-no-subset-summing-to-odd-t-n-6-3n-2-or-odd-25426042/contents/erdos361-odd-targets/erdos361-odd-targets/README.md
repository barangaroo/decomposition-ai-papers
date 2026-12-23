# Sets in {1,…,N} with no subset summing to odd t∈[N+6,3N/2], or odd t∈(N,2N) for even N≥10, have at most ⌊N/2⌋ elements (Lean-verified)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-20. Version 2 (version 1: 10.5281/zenodo.25423405). DOI: reserved when the Zenodo version is created. Preprint, not peer reviewed.

## What this archive contains

Let F(N, t) be the largest size of a set A ⊆ {1, …, N} such that t is not a sum of distinct elements of A. The paper proves F(N, t) = N/2 for even N and odd t with N < t ≤ 3N/2 (Theorem 1), and F(N, t) = (N − 1)/2 for odd N and odd t with N + 6 ≤ t ≤ (3N − 1)/2 (Theorem 2); the even numbers attain the value. For odd N, the targets t = N + 2 and t = N + 4 are exceptions (Proposition 3). As a consequence, Conjecture 9.4 of Matijasevick (arXiv:2611.17205v1) holds for every 2/3 < c < 1 with an explicit threshold (Corollary 4; the case c = 1 is Theorem 1.1 of that paper).

New in version 2: for even N ≥ 10 and every odd t with N < t < 2N, F(N, t) = N/2 (Theorem 5, proved with Lemmas 11–13 and formalised in Lean); an exhaustive computation gives the same for N = 8 and shows that it fails for N = 4 (t = 7) and N = 6 (t = 11) (Proposition 6). Consequently, for 1/2 < c < 1, f_c(n) = ⌊cn⌋/2 for every odd n ≥ max(1/(2c − 1), 8/c) with ⌊cn⌋ even (Corollary 7). For 1/2 < c ≤ 2/3 this covers only the odd n with ⌊cn⌋ even; Conjecture 9.4 is not proved here for any c ≤ 2/3.

Corollaries 4 and 7 are paper proofs that apply the Lean theorems (and, for N = 8, the computation). They are not first proofs of the conjecture's formula for large n: unrefereed repository manuscripts by C. Davis and by Plasma AI state Conjecture 9.4 for every fixed 0 < c ≤ 1 and all sufficiently large odd n, with no explicit threshold. Theorems 1, 2 and 5 and their lemmas are formalised in Lean 4; Propositions 3 and 6 and Corollaries 4 and 7 are not, and are checked by code.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from exact searches (`fig1_data.txt`). |
| `verify/check.py` | Compiles and runs the C checkers and `lemmaU_check.py`, and checks the arithmetic of Corollaries 4 and 7. |
| `verify/check_thmE.c` | All subsets of {1, …, 22}: Lemmas 8 and 9 (P1, L2) and Theorem 1 (E). |
| `verify/brute_thmO.c` | Plain search over sets of size (N+1)/2: Theorem 2 for odd N in [13, 61], and the exceptions t − N ∈ {2, 4}. |
| `verify/mainenum.c` | Search over sets with the structure of Step 2: no avoiding set for odd N in [13, 341]. |
| `verify/lemmaU_check.py` | Lemma 10 (Lemma U) for 3 ≤ h ≤ 18. |
| `verify/checkE2.c` | All sets of size N/2+1 in {1, …, N} for even N in [4, 28]: Theorem 5 and Proposition 6 (new in version 2). |
| `verify/testR.c` | Lemma 13 (Lemma R) for 6 ≤ M ≤ 34, and its failures for M ≤ 5 (new in version 2). |
| `verify/independent_check.py` | An independent program written by an AI referee agent (not a human referee): exact F(N, t) by branch and bound for odd N ≤ 31, Lemma 10, Proposition 3, Corollary 4. |
| `verify/independent_check_E2.py` | An independent program written by an AI referee agent: exact F(N, t) for even N ≤ 30 and odd t in (N, 2N), Lemmas 11–13 for M ≤ 20, the arithmetic of Corollary 7 (new in version 2). |
| `verify/stress.py` | Independent recomputation for N ≤ 30, boundary cases, 21 mutation tests, and the `python3 -O` refusal. |
| `lean/` | `Erdos361OddN.lean` (version 1, unchanged: `theoremE`, `theoremO`, `evens_avoid`), `Erdos361E2.lean` (version 2: `theoremE2`, `lemmaT`, `lemmaR6`, `lemmaR`, `evens_avoid`), Lake files with the exact pins, and `replay.sh`. |
| `logs/` | Replay logs from a fresh unzip and the `#print axioms` output (`axioms.log`). |
| `PRIOR_WORK_SWEEP_2026-12-19.md`, `PRIOR_WORK_SWEEP_2026-12-20.md` | Dated searches for earlier work, with the hits read. |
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
```

On an Apple M5 Max laptop (18 CPU cores, arm64), `check.py` takes under one and a half minutes, `stress.py` under half a minute, `independent_check.py` under one minute and `independent_check_E2.py` under ten seconds. They print, only after their assertions pass,

```
all checks passed: P1, L2, E, O, main case, U, Cor. 4, E2, R, Cor. 7
stress passed: N <= 30 recomputed, boundary cases, 21 mutations
independent check passed: odd N <= 31, Lemma U, sharpness, Cor. 4
independent E2 check passed: even N <= 30, M <= 20, Cor. 7
```

Lean (4.37.0, Mathlib d9b52be35d67acc443d5524b8c8766ce6c777716): inside `lean/` run `lake exe cache get && lake build`, then from the archive root `bash lean/replay.sh` (under one minute). It scans both sources for `sorry`, `admit`, `native_decide` and `axiom`, compiles both files and asserts that the twelve printed declarations depend only on propext, Classical.choice and Quot.sound. `LEAN_PROJECT=<dir>` uses another built Lake project with the same pins instead.

## What is and is not checked

The programs check finite cases and the logic of the checkers; they do not check the proofs on paper. The Lean files check the upper bounds of Theorems 1, 2 and 5, the lower bound (`evens_avoid`) and Lemmas 8–13; they do not define the maximum F itself. Propositions 3 and 6 and Corollaries 4 and 7 are not formalised; Proposition 6 (N = 8) rests on computation only. The paper proofs were read by AI referees, not by a human expert.

## Changes in version 2

Version 2 adds Theorem 5, Proposition 6, Corollary 7, Lemmas 11–13, `lean/Erdos361E2.lean`, `verify/checkE2.c`, `verify/testR.c`, `verify/independent_check_E2.py`, three steps of `check.py`, ten mutations in `stress.py`, a second dated search for earlier work, and the corresponding changes to the title, figure, tables and text. The statements, proofs and Lean file of version 1 are unchanged; its Lemmas 5–7 and Remark 8 are now Lemmas 8–10 and Remark 14.
