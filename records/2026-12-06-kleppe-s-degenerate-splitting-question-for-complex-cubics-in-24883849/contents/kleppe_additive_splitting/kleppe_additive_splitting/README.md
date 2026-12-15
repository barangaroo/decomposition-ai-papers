# Kleppe's degenerate-splitting question for complex cubics in five and eight variables

Supplementary archive for the preprint of the same title (`paper/`). Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. Preprint, not peer reviewed.

## What is proved

* **Theorem A.** The concise cubic F = xu² + yuv + zv² + a³ + b³ + c³ + uab + vbc in eight variables has dim M_F = 5. No polynomial family specializing to F splits into five summands in independent variables over the rational function field. A one-parameter family with four summands exists. So Kleppe's Question 4.1 has a negative answer for (8,3).
* **Theorem B.** Every concise complex cubic in five variables admits the family Kleppe asks for, so the answer for (5,3) is positive.

The pairs (6,3), (7,3), (5,4) and (6,4) are not treated.

## How to verify

Requirements: Python 3.9 or later, standard library only. Run from `verify/` (the scripts also run from any directory and under `python3 -I`):

```
python3 verify_eight.py     # Theorem A: checks A1-A5            (about 0.1-1 s)
python3 replay_modular.py   # Theorem A: independent mod-101 check R1, R2 (about 0.1-1 s)
python3 verify_five.py      # Theorem B: checks B1-B5            (about 0.1-1 s)
python3 mutation_test.py    # three corrupted inputs must fail   (about 0.1-1 s)
```

Expected last lines: `ALL ASSERTIONS HELD (...)` for the two verify scripts, `First flattening rank 8, dimension of cubic gradient space 5 mod 101` for the replay, and `ALL MUTATIONS CAUGHT`. Every verdict comes from an `assert`. The scripts exit if run with `python -O`, and they read no saved results. Runtimes are approximate ranges; the reference runs took under 0.5 s each on an Apple Silicon Mac, single thread, and other machines will differ. Logs of a run from a fresh unzip are in `logs/`.

## What the code checks and what it does not

* `verify_eight.py` (exact rational arithmetic): conciseness of F; the rank of the 64-unknown center system is 59, so dim = 5; the 80×80 projected Koszul flattening has exact rank 58; the sum-of-cubes maps in 2, 3, 4 variables with 2, 4, 5 cubes have Jacobians of full rank, and the partition bound is 9 cubes (6·9 = 54 < 58); the four-summand family has no pole at t = 0, specializes to F, and its eight linear forms are independent.
* `replay_modular.py` (integers mod 101; written separately from finite differences of F): flattening rank 58 mod 101, which implies rational rank ≥ 58, and center dimension ≤ 5.
* `verify_five.py` (exact): the Perazzo cubic (concise, Hessian ≡ 0, center dimension 5, five-cube family); the trace cubics of the two length-5 local Gorenstein algebras with Hilbert functions (1,3,1) and (1,2,1,1), computed from multiplication tables, with their five-cube families; the secant and tangent three-summand families on one instance each; and two illustrative Hessian checks.
* Not checked by code: the lemmas and the case analysis proved in the paper (block lemma, rank bound for a cube, density argument, algebra of an invertible polar, local-algebra classification, the general secant and tangent identities), and the cited results of Kleppe (Lemma 4.2, Theorems 4.5 and 4.9) and Gondim–Russo (Theorem 4.2).

## Files

* `paper/kleppe-cubic-splittings.md`, `.pdf`: the preprint.
* `verify/exact.py`: shared exact polynomial and rank routines.
* `verify/verify_eight.py`, `verify/replay_modular.py`, `verify/verify_five.py`, `verify/mutation_test.py`.
* `logs/`: output of a fresh-unzip run (paths stripped).
* `LICENSE`: paper CC BY 4.0, code MIT.

AI disclosure: text and code were produced with substantial help from AI systems (Anthropic Claude, OpenAI ChatGPT, Google Gemini); the author directed the work.
