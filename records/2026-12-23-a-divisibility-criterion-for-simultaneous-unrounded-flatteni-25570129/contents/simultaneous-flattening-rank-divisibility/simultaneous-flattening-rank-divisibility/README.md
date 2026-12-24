# A divisibility criterion for simultaneous unrounded flattening ranks under two approximation errors

Aditya Reddy Pullagurla, decomposition.ai. 23 December 2026. DOI 10.5281/zenodo.25570129. Preprint, not peer reviewed.

A tensor of copied indices is approximated as $Y=Z+G+E$, where $\ell^bZ$ is integral, $G$ has entries in $\ell^q\mathbb Z$ and $\|E\|_F\le\epsilon\|Y\|_F$. The paper gives an exact criterion for one approximation $Z$ to attain the unrounded rank fraction $q/(b+q)$ on every cut in a prescribed family. Theorem 1 states the criterion and its error interval for a prime base. Theorem 2 constructs integral matrices attaining the least permitted rank after every subset of digit exchanges. Section 5 counts the cuts for a given denominator. Section 6 treats composite bases. Theorems 11 and 12 give decompositions across individual sites and an ordinary tensor rank limit for bipartite graphs of pair labels. The rank lower bound is asserted only for requested cuts; the example after Theorem 1 shows that it can fail on another cut.

## Contents

- `paper/`: the paper (Markdown source and PDF) and the figure sources in `paper/figures/`.
- `verify/`: exact verifiers in standard-library Python. `mixed.py` is the shared constructor.
- `lean/`: the Lean proof of Lemma 3 and its axiom log.
- `logs/`: output of every verifier from a fresh unzip of this archive.
- `PRIOR_WORK_SWEEP_2026-12-16.md` and `PRIOR_WORK_SEARCH_2026-12-23.md`: the literature comparison and the dated search log.

## Replay

From the extracted directory with Python 3.9 or later run the following. The programs require only the standard library and refuse optimized execution (`python -O`).

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I check.py
python3 -B -I stress.py
python3 -B -I bases.py
python3 -B -I train.py
python3 -B -I products.py
python3 -B -I outside.py
cd ../paper/figures && python3 -B -I support.py --check
```

Expect 1512 pairs and 31490 partial transposes in the first log, 139 scaled matrices and 682 directly computed ranks in the second, 398 binary comparisons and 283 lifted flattenings in the third, 1382 prefix positions in the fourth and 1447 ordinary tensor decompositions with 9600 block parameter checks in the fifth. The sixth checks the example after Theorem 1. Together they take about one minute on one Apple M5 Max core. The checks share the constructor in `mixed.py`; the second uses a separate tuple implementation of the exchange, sparse rational elimination and nearest-multiple arithmetic. The programs check finite instances. The arguments for arbitrary sizes are in the paper, and no theorem depends on a computer search.

For an example, in `verify/` run `python3 -c 'from mixed import scaled; print(scaled((7,7),17,7))'`. The output is the matrix of Figure 1 multiplied by $2^{224}$. Use sorted prime digit sizes for the weighted error guarantee. To avoid dense storage, call `train.scaled_entry(radices,t,i,j,d)` for the integer coefficient and exponent of one entry. The unadjusted version `train.entry(radices,t,i,j,False)` attains (12) and need not satisfy the weighted bound.

## Lean

Lemma 3 is formalized in `lean/RankStep.lean` as `SharedCuts.rankStep`. The other statements are proved on paper. The project pins Lean 4.37.0 and Mathlib commit `d9b52be35d67acc443d5524b8c8766ce6c777716`. With Elan and network access run

```
cd lean
lake update
lake exe cache get
lake env lean RankStep.lean
```

The reported axioms are `propext`, `Classical.choice` and `Quot.sound` (`lean/axioms.log`). The source has no `sorry`, `admit`, `native_decide` or added axiom.

## Licence and credit

See `LICENSE`. Aditya Reddy Pullagurla directed the work. Text and code were produced with substantial help from AI systems, including OpenAI Codex, which developed the recursion, wrote the code and drafted the proofs.
