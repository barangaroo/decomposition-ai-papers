# Green's Problem 12 for sets of density below 2/19 in abelian groups of order at most 788

Archive accompanying the preprint (paper/green12-sparse-order-788.pdf), 2026-12-20. DOI: reserved when the Zenodo record is created. Preprint, not peer reviewed.

**Theorem 1.** For every finite abelian group G of order N ≤ 788 and every A ⊆ G with m = |A| ≥ 1 and 19m < 2N,
m¹⁵ < N⁵L, where L counts (x, y) ∈ G⁵ × G⁵ with x_i + y_{i+d} ∈ A for all i mod 5 and d ∈ {0, 1, 2}.

**Theorem 2.** For N ≤ 779 the same holds for every simple bipartite graph with parts of size N in which every vertex has degree m.

**Corollary 3 (conditional).** Assuming G. H. Liu's Lean theorem `G12.green12_two_over_19` (density at least 2/19;
GitHub GaryHaoyuLiu/green-12, not rebuilt here), the inequality m¹⁵ ≤ N⁵L holds for every abelian group of order at most 788.

The proofs of the operator inequalities are on paper (Sections 2–4 of the paper). The 6762 pairs (N, m) with
279 ≤ N ≤ 788, 19m < 2N and m¹⁰ > N⁶ are each proved by an exact certificate.

## Contents

- `certs/N279.json` … `certs/N788.json`: one file per N; key m → {mode: "gen" or "int", certs: list of intervals with
  rationals y0, y1, a, b, r, al (α), sl (s) as strings}. Extra fields (`npieces`, `err`) are not used by the checkers.
- `verify/check_certs.py`, `verify/author_check.py`: exact checker (sympy rationals, Bernstein bisection) and its driver.
- `verify/ref_check.py`, `verify/referee_check.py`: independent exact checker written by an AI referee (Sturm sequences over
  Fractions; shares no code with the generator or check_certs.py) and its driver.
- `verify/ingredients.py`: symbolic trace identity, exact pair-list checks, floating-point tests of every inequality of the chain on
  120 small graphs, direct counts.
- `verify/stress.py`: mutation tests against both checkers, calibrated mutations, ablations, boundary pair, smoke test, `-O` refusal.
- `generator/`: the programs that produced the certificates (floating-point search proposes rationals; not needed for checking).
- `paper/`: LaTeX source, bibliography, Figure 1 source (`figures/make_fig1.py`) and the PDF.
- `logs/`: logs of the runs below from a fresh unzip. `PRIOR_WORK_SWEEP_2026-12-20.md`: dated prior-work search.

## How to verify

Python 3 with sympy and numpy (we used Python 3.12.13, sympy 1.14.0, numpy 2.5.5). From `verify/`:

```
python3 author_check.py      # about 3 minutes (1750 s of CPU time); last line: author check: all 6762 pairs certified, 207944 polynomial pieces checked
python3 referee_check.py     # about 20 seconds; last line: referee check: all 6762 pairs for 279 <= N <= 788 certified, 70882 y-pieces checked
python3 ingredients.py       # about 20 seconds
python3 stress.py            # about 30 seconds
```

Times on an Apple M5 Max laptop (18 CPU cores, arm64); the two checkers run the values of N in parallel (an optional argument sets the number of
processes). Every verifier refuses to run under `python3 -O`. `shasum -a 256 -c SHA256SUMS` checks the files.

What the code checks: the certificates, the pair list, and that the pairs with N ≤ 779 use only the regular-graph bound.
What it does not check: the operator inequalities, which are proved in the paper and tested numerically by `ingredients.py`.

## Licence

See `LICENSE`: text CC BY 4.0, code MIT.
