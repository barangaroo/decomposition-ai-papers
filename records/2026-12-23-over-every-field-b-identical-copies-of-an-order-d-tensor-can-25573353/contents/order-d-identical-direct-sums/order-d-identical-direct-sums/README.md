# Over every field, b identical copies of an order-d tensor can have rank about the (d−1)th root of b times one copy

Unconditional for every tensor order from three on; at order three it also follows from an earlier record and Coppersmith's thin matrix multiplication bound.

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25573353. Preprint, not peer reviewed.

The paper is `paper/order-d-identical-direct-sums.pdf` (Markdown source `paper/order-d-identical-direct-sums.md`, figure script `paper/figures/make_fig1.py`). Theorem 1: over every field and for every order $d\ge3$, there are order-$d$ tensors of arbitrarily large rank with $R(T^{\oplus b})\le b^{1/(d-1)+\varepsilon}R(T)$ for $1\le b\le B$, also for symmetric tensors under ordinary and weighted symmetric rank; the infimum of $R(T^{\oplus b})/(bR(T))$ over all orders is $1/b$. Theorem 2: the thin order-$d$ star-contraction tensor has rank $L^{d-1}$ up to a polylogarithmic factor over every field; its exponent was known at order 3 (Coppersmith, as reviewed by Lee, arXiv:2612.07975v2) and at order 4 over $\mathbb{C}$ (Christandl and Zuiddam, arXiv:1606.04085v3, Lemma 4.2, the dome tensor). Theorem 3 bounds the rank of $k$ copies of any order-$d$ cube; Theorem 4 gives concise symmetric tensors with two-copy saving of order $n^{d-1}$. No result depends on an unrefereed preprint. At order 3, Theorem 1 is Theorem 1 of doi:10.5281/zenodo.25555845 without the hypothesis on thin matrix multiplication used there; that case, and the polylogarithmic bound of Theorem 2 at order 3, also follow over every field from the earlier record, Coppersmith's bound and restriction of scalars, so the new cases are orders 4 and up. The grid identity behind Theorem 2 follows the template of Construction 4 of Christandl, Gesmundo, Michałek and Zuiddam (arXiv:2007.05458v2), who treat order 4 with a much larger second summand.

## How to verify

Use Python 3.9 or later (tested with 3.9.6 and 3.15.3); the programs need only the standard library. Do not pass `-O`: the programs refuse to run, because every check is an assertion.

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 micro_test.py
python3 micro_test.py --base
python3 micro_test.py --mutate      # negative control: kills 4/4 mutants and exits with code 1
python3 independent_check.py
python3 stress.py                   # includes a fifth mutation, rejected by two checks
python3 -O micro_test.py            # must refuse
```

Each program finishes in under 1 second on an Apple M5 Max (one thread). The outputs of a run from a fresh unpacking of this archive are in `logs/`, including the `--mutate` run and the `-O` refusals of all three programs. The figure script needs `numpy` and `matplotlib`.

## What is checked

- `verify/micro_test.py`: the flag identity (Proposition 8) over the integers for 12 compositions with $d=3,\dots,6$ (2,421 flags), its counts and term bound; for the grid identity (Proposition 5), the frequency conditions modulo $m$ for $d=3,\dots,8$ and both grid sizes, and its character sums in cyclotomic rings by enumeration for $d=3,4$; Lemmas 6 and 7; the symmetrization identity (22); Table 2. `--base` runs $d=3$; `--mutate` applies 4 mutations, each of which must fail.
- `verify/independent_check.py` (no code shared with `micro_test.py`): over $\mathbb{F}_{101}$, $T^{\oplus k}$ rebuilt entry by entry from the flag identity (17) with bundled vectors, the last mode carrying only the flag (1,500,704 entries), and from rank-one terms exactly as in the proof of Theorem 3, including the step through an explicit decomposition of the star-contraction tensor $S_{d-1}(2;u)$ (Strassen's for $d=3$, the defining one for $d=4,5$; 988,480 entries); the grid identity (14) expanded coefficient by coefficient over $\mathbb{F}_{16}$, $\mathbb{F}_8$ and $\mathbb{F}_{25}$ (lower coefficients zero); explicit decompositions over $\mathbb{F}_2$ and $\mathbb{F}_5$ obtained from Proposition 5 by Lagrange extraction and restriction of scalars; the elimination of Theorem 4 over $\mathbb{F}_2$ and $\mathbb{F}_3$; Table 2 in 60-digit decimals.
- `verify/stress.py`: choice of the grid size for every characteristic; the frequency conditions for $d\le8$; the character sums of Proposition 5 for $d=5,\dots,8$, computed by counting exponents; adversarial profiles for the choice of the number of copies in Section 5; tiling thresholds; controls showing that the coordinate bound of the proof fails for a grid that is too small; and a fifth mutation (the first frequency vector set to zero), which both the coefficient expansion and the character sums must reject.

The programs check finite instances; the general statements are proved on paper. `PRIOR_WORK_SEARCH_2026-12-23.md` records the literature search. `SHA256SUMS` covers every other file.

## License and AI disclosure

Code in `verify/` and `paper/figures/` is MIT licensed; the text, figure and logs are CC BY 4.0 (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
