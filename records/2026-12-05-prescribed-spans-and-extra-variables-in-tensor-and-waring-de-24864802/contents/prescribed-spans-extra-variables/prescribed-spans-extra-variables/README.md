# Prescribed spans and extra variables in tensor and Waring decompositions: verification archive

Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. Preprint, not peer reviewed.

The paper (`paper/prescribed_spans.pdf`, source `.tex`) proves its theorems on paper. This archive holds
exact finite checks of instances and identities used in the paper, and six Lean 4 lemmas for two steps of
the proof of Theorem 1. The scripts do not check the general proofs.

## How to verify

Python 3, standard library only. From `verify/`:

| Command | Checks | Expected last line | Time |
|---|---|---|---|
| `python3 binary_cube.py` | all 255 nonzero tensors in F2^2 x F2^2 x F2^2: minimum spanning irredundant length = rank + total enlargement | `[((1, 3, 4), 27), ((2, 0, 2), 108), ((2, 1, 3), 54), ((3, 0, 3), 66)]` | see logs |
| `python3 replay_compressor.py` | binary disjoint-basis compressor (`compress_binary.py`) against brute-force oracles, seed 6148 | `8 forced exchange chains, 250 decompositions, assigned eliminations 950` | see logs |
| `python3 finite_check.py` | the finite-field examples of Proposition 10 (lengths 2, 6, 5, 13, 11, 12) | line for `F_3 ... weights (1, 2)` listing lengths 2, 12, 12 | see logs |
| `python3 conic_check.py` | interpolation weights of Theorem 9 for 2 <= d <= 12, exact rationals | `All ternary tensor coordinates agree in degrees 2 through 12.` | see logs |
| `python3 replacement_check.py` | line-replacement bases, the explicit cubic identity, chord polynomials (Theorems 3-6) | `collinear deletion: ...` | see logs |

Each output line follows passing `assert` statements; any failure raises `AssertionError` and a nonzero
exit code. No script reads saved results. Logs of a fresh run are in `logs/` (fresh-unzip times on an
Apple-silicon laptop, Python 3.9.6: 0.16, 1.75, 0.37, 0.35, 0.39 s in table order). Run from inside `verify/`
without `python3 -I`, because `replay_compressor.py` imports its sibling `compress_binary.py`.

## Lean

`lean/Concision.lean` (no `sorry`) was checked with Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`:

    LEAN_PATH=<mathlib and dependency build/lib/lean directories> lean Concision.lean

It prints `#print axioms` for six statements; each depends only on `propext`, `Classical.choice`,
`Quot.sound`. Scope: the contracted Hall inequalities at a minimizer of the matroid-union cost and the
strict inequality for proper subsets (under a hypothesis that is the paper's projection step, not
formalized), and the splitting step of the upper bound (independence, sum, span). Runtime 28 s idle, 194 s under heavy load (logs/lean_run.log).

## Files

- `paper/` paper source and PDF
- `verify/` Python verifiers
- `lean/` Lean source
- `logs/` fresh-run logs (paths stripped)
- `LICENSE` paper CC BY 4.0, code MIT
