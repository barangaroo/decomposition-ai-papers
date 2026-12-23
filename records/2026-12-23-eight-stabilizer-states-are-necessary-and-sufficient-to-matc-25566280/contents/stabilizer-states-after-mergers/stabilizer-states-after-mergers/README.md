# Eight stabilizer states are necessary and sufficient to match the remaining flattening ranks of Diao’s sixteen-party tensor after every merger

Aditya Reddy Pullagurla, decomposition.ai, 2026-12-23. DOI 10.5281/zenodo.25566280. Preprint, not peer reviewed. Licence CC BY 4.0 (see `LICENSE`).

## What is proved

Zibo Diao constructed a tensor $C_*$ on 16 labelled parties and eight binary stabilizer codes such that, whenever two or more parties merge, one of the eight matches every flattening rank that stays visible ([Hexagon 2612.01834v1, Theorem C and §6](https://hexagonmath.org/pdf/2612.01834v1#page=11)). He showed that eight is the minimum among his eighteen candidate codes and left the minimum over arbitrary stabilizer states open.

`paper/stabilizer-states-after-mergers.pdf` proves that no family of seven pure complex Pauli stabilizer states, with arbitrary finite abelian local alphabets, does this, even if every visible log rank may be off by less than $\log_2(33/32)$ bits (Theorem 1). The minimum is therefore exactly 8. The family is fixed in advance and the member used may depend on the partition. The proof reduces each state to one set of at most three labels that separates every pair whose merger it covers, using Diao's balanced inequality (reproved with subgroup sums) and 476 indexed rank identities of the target (469 distinct equations). For a wider class of subgroup-sum profiles the bound holds below $1/70$ bit (Corollary 3.2). Corollary 5, which restates the result for Euclidean spectral prices, is conditional on Theorem A and Lemma 4.1 of Diao's unrefereed preprint; nothing else depends on them.

## Reproduce the finite calculations

From the unzipped directory, with Python 3.9 or later and its standard library only:

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B verify/check.py        # about 0.3 s
python3 -I -B verify/stress.py       # about 3 s
python3 -I -B verify/rows.py         # about 4 s
python3 -I -B verify/paper_data.py   # under one second
```

Times are for one core of an Apple M5 Max with Python 3.15.3. Each program uses exact integer arithmetic, stops with an assertion error if a check fails, and refuses to run under `python3 -O`. The logs of a run from a fresh unzip of this archive are in `logs/`.

* `check.py` enumerates the group of order 2,048 and the intersections of its 16 normal kernels. It evaluates the signed inequality on the target, checks both types of rank identities and compares the 8 binary codes with the target on all 65,536 subsets. Their exceptional cuts separate all 120 pairs. Last line: `8 binary codes checked on all 65536 subsets each, 120 pair mergers covered`.
* `stress.py` rebuilds the quotient maps from a separate transcription, uses binary row reduction, regenerates the linear forms along paths, checks 26,236 ordered two-merger cases, compares its profiles with those of `check.py`, and rejects 17 corrupted inputs or unsafe runs. Last line: `17 invalid inputs or unsafe runs rejected, including both -O tests`.
* `rows.py` builds the actual coset tuples from `data/source_masks.json`, counts distinct nonzero matrix rows with disjoint supports without using the projection formula, and compares all 589,824 log ranks. The JSON fields `article`, `sig` and `c` hold Diao's kernel table, the membership words and the cocycle masks.
* `paper_data.py` checks Tables 3 and 4 of the paper and the source of Figure 1 against the inputs of `check.py` and `stress.py`, and rejects 4 altered copies.
* The SHA-256 of the 65,536 target log ranks, as unsigned bytes in increasing subset-mask order with $x_1$ in the low bit, is `5da583bb3ba18e658c6716bc78180324ce02e7c3695355e4708f444303c560fc`.

The programs check the finite data only. The proofs of Lemma 2, Proposition 3 and the integrality step are in the paper.

## Check the Lean proofs

Lean 4.34.1 and the mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` (pinned in `lean/lakefile.lean`). In a fresh environment with Elan, the dependency setup needs internet access:

```sh
cd lean
lake update
lake exe cache get
bash replay.sh
```

`MergerCover.eight_le` proves the eight-member bound of Lemma 2 from explicit hypotheses (the target value $-1$, the rank identities, submodularity, the inequality and pair coverage). `MergerCover.GroupScore.balanced` proves the balanced inequality for all sums of subgroups of a finite abelian group (Lemma 3.1). `MergerCover.Instance.lower_bound` combines them for the 44 signed terms of the inequality (Corollary 3.2). `logs/axioms.log` holds the `#print axioms` output of a replay; only `propext`, `Classical.choice` and `Quot.sound` occur. The stabilizer reduction, the concrete finite tables, the integrality step and the construction are not formalised.

## Layout

`paper/` holds the Markdown source, the PDF and `figures/incidence.tex` (Figure 1, drawn from the triples of Table 4). To rebuild the PDF run `pandoc stabilizer-states-after-mergers.md -o stabilizer-states-after-mergers.pdf --pdf-engine=tectonic` inside `paper/`. `PRIOR_WORK_SEARCH_2026-12-23.md` records the literature search. `LICENSE` gives the licence and the attribution of Diao's data.

Text and code were produced with substantial help from AI systems; the author directed the work.
