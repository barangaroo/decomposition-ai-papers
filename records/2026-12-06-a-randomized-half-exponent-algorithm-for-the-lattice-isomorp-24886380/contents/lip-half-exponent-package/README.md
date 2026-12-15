# A randomized n^(n/2+o(n))-time algorithm for the Lattice Isomorphism Problem, conditional on string canonization

Preprint, Lean 4.36 lemmas and Python verification scripts. Not peer reviewed.

**Result (conditional).** Randomized algorithms for decision, search and automorphism-group generation of the general Lattice Isomorphism Problem on rational lattices, in time and memory $n^{n/2+o(n)}\cdot\mathrm{poly}(b)$ classically and time and QRAM size $n^{n/3+o(n)}\cdot\mathrm{poly}(b)$ in the quantum QRAM model, together with a fractional matroid connectivity-matching theorem proved with Barthe's isotropic position. The $n^{o(n)}$ canonicalization step is conditional on a black box ("Fact B" in Section 3.5) for canonical forms of strings under permutation groups, taken from Babai (STOC 2019, preliminary report, Theorem 2.2; its proof is only sketched there) plus a classical decision-to-stabilizer reduction that is cited and not re-derived.

Best prior general-lattice bounds: $n^{n+o(n)}$ classical and $n^{2n/3+o(n)}$ quantum (Aggarwal, Jiang, Li, Liu, ePrint 2026/1406, read from its abstract page only); $n^{O(n)}$ (Haviv–Regev 2014). This is not a claim of priority.

## Contents
- `paper/lip_half_exponent.md`, `paper/lip_half_exponent.pdf`: the preprint.
- `lean/LipCoreLemmas.lean`: eight elementary scalar/list inequalities (no `sorry`; axioms `propext`, `Quot.sound` or none). It does not formalize matroids, lattices or the algorithm.
- `verify/verify_core_lemmas.py`, `verify/verify_independent.py`, `verify/verify_oracle.py`: finite exact checks; `--mutate` runs corrupted variants that must fail (4 + 3 + 3).
- `logs/`: output of every command below.

## Reproduce
```bash
lean lean/LipCoreLemmas.lean
python3 verify/verify_core_lemmas.py   && python3 verify/verify_core_lemmas.py --mutate
python3 verify/verify_independent.py   && python3 verify/verify_independent.py --mutate
python3 verify/verify_oracle.py        && python3 verify/verify_oracle.py --mutate
```
Python 3 with numpy (for `verify_independent.py`); the others use the standard library. numpy on macOS may print spurious matmul RuntimeWarnings; the assertions still run.

## What the checks do not cover
Theorems 2–4 and Proposition 3.2 in general, the $n/2$ exponent, lattices with positive basis-exchange number at the stated Gaussian scale, Fact B, and the multi-block off-diagonal reduction beyond one 7-dimensional instance. Theorem 5 has had no expert review. Full proofs of Theorems 1–5 are written in the paper but only the elementary lemmas are machine-checked.

## AI disclosure
Text and code were produced with substantial help from AI systems; the author directed the work.
