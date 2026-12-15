# Recovery from local reports on the 31 quinary [12,6,6] supports

Package for the preprint `paper/recovery-from-local-reports.pdf` (decomposition.ai lab, v1, 2026-12-02).

The 31 supports are the row spaces of the 31 generator matrices G of quinary [12,6,6] codes in
`data/classes.json`, taken from the lab's finite-field multiplication census (Zenodo DOI 10.5281/zenodo.24553239).
Both each code C and its dual have minimum distance 6.

## What is claimed (and only this)

1. **Crosstab minima 7 / 9 / 12.** Population = nonnegative count table on C. Report = the full marginal on
   six of the twelve questions, chosen in advance. A list of reports is *self-certifying* if it determines every
   table on C among all nonnegative tables on the 5^12 response patterns. For each of the 31 supports the
   minimum list size is 7 (no loss), 9 (any one known loss), 12 (any two known losses). 12 is also the minimum
   for one corrupted report at an unknown position, under the same unrestricted-alternative semantics.
   Upper bounds: computer check of `data/menus.json`. Lower bounds: proof in the paper, using the
   Beutelspacher–Heim theorem on smallest nontrivial blocking sets and Blokhuis' bound 3(p+1)/2, plus a
   computer census (5,192 planes with at least 9 normals, 794 covering nines, all of syndrome distance 2).
2. **Seven-site star.** With A = {1,2,3,4,5,8}, the six reduced density matrices on A ∪ {b}, b ∉ A, determine
   every pure state with all 15,625 codeword amplitudes nonzero, among all density matrices, on all 31 supports.
   No menu of five seven-site marginals does this. The menu shape (a fixed half plus each party of the other half)
   is that of Jones and Linden, PRA 71, 012324 (2005), who treat generic states.
3. **Zero amplitudes.** With the star, a pure state on C is determined iff its nonzero amplitudes induce a connected
   subgraph of the Hamming graph H(6,5). Its vertex connectivity is 24 (classical), so any 23 zero amplitudes are
   tolerated, and zeroing the 24 neighbours of one codeword hides its phase.
4. **Hidden labels.** For the stored quadratic phases (`data/quadratic_phases.json`), all 924 six-site marginals are
   diagonal on exactly M_16, M_25 and M_30. There the 15,625 pairwise orthogonal states with phase Q(u)+λ·u and
   the uniform classical mixture share all six-site marginals; 15,625 is the dimension of the code space, so no
   larger orthogonal family can. This is standard stabilizer behaviour (Zhou, PRL 101, 180505, 2008); only the
   list of supports is computed here.
5. **63 states.** The 31 unphased code states, the 31 stored quadratic-phase states and one rational-phase state on
   M_28 are 5-uniform and pairwise inequivalent under SLOCC plus site permutations (63 distinct Schmidt-rank
   fingerprints). The stored quadratic phase reaches the support-permitted Schmidt rank on all 924 cuts on 30
   supports, all except M_28. These are standard code constructions; 6-uniform AME(12,5) states exist
   (Bevins–Bidav, arXiv:2608.05781).
6. **Factorial designs, within the fifth-power translation family** (definitions in the paper, Section 6).
   31 factors: 6 batches × 1,024 runs give rank 4,992 (intercept, mains, 2- and 3-factor interactions), for all
   6 irreducible quintics and both pairings; 6 batches are necessary inside the family; counting gives ≥ 5 for any
   design. 127 factors: a 22-batch design of rank 341,504. Batch-loss frontier d(k) = max{0, ⌊k/2⌋−2, k−16},
   exhaustive over all 2^31 label sets containing 0, attained by one ordering at all 32 prefixes. Six-batch
   worst-group trace: optimum 13/4, worst 19/4, class counts 10/10/5/78/345 in all 12 conventions.
   Generic (unstructured) designs with 4,992 runs are also full rank; nothing here compares against them.
7. **Gradient-noise remark** (elementary, scalar quadratic model only, no training claim):
   Var(A) − Var(B) = (1−λc)²(1−λd)² λ(a−b)[U(2−λa−λb) − 2abG] for the two step orders of the lab's D-054
   schedules (Zenodo DOI 10.5281/zenodo.24586801), with certified-interval values.

What is not claimed: novelty of k-uniform code states, of the star menu shape, of the 23/24 threshold, or of the
hidden-label phenomenon; anything about generic designs; anything about training. The crosstab minima hold only
when alternatives may use any response pattern. If the support is assumed known, one information-set report
recovers the weights.

## How to verify

Standard library only (Python ≥ 3.8), about 1 minute on an Apple M5 Max (about 2 minutes with `--full`):

    cd verify && python3 verify.py          # add --full to check all 16,256 groups of the 127-factor design

Expected last line: `ALL CHECKS PASSED`. Output of our run: `logs/verify.log`; rerun from a fresh unzip:
`logs/verify_fresh_unzip.log`.

Heavier clean-room checks (Python 3 + NumPy, and a C compiler), written without reading the source verifiers;
about 25 minutes on 2 cores in total:

    cd verify/cleanroom
    python3 crosstab.py      # menus; counting; no-line; plane census 5,192 / 794 / all distance 2
    python3 quantum.py       # 5-uniformity; exact Schmidt ranks of the 63 states; hidden labels; star; 168 splits
    python3 design.py        # 31-factor rank in 12 conventions; own 22-batch 127-factor design
    python3 noise.py         # six-batch worst-group trace distribution, 12 conventions
    python3 control.py       # certified-interval variances
    cc -O3 frontier_exhaustive.c -o frontier_ex && ./frontier_ex   # all 2^31 label sets containing 0

Outputs: `logs/cleanroom/*.out`.

Original lab verifiers: `source/` mirrors the lab tree for the scripts and data behind the claims; `bash source/run_replays.sh <logdir>`
re-runs all 24 (NumPy and a C++17 compiler needed; about 1 minute). Their re-run on a byte-identical copy of
the lab files is in `logs/replays/` (commands and timings: `logs/replays/index.txt`, all exit 0). Some of those
scripts also print results that this record does not claim; only items 1–7 above are claimed.

## Layout

- `data/` inputs: `classes.json` (31 generator matrices), `quadratic_phases.json` (21 coefficients q_ij, i ≤ j,
  row-major), `menus.json` (9- and 12-report menus, 1-based question numbers), `obsf_exact_gram_certificates.json`
  (D-054 schedules); result tables: `cut_counts.csv`, `planes.csv`, `nine_covers.csv`, `frontier.csv`,
  `locality.csv`, `two-report-collision.json`
- `verify/verify.py` stdlib verifier; `verify/cleanroom/` clean-room verifiers
- `source/` original lab scripts and their inputs
- `logs/` all outputs, local paths replaced by `<lab>`, `<logdir>`
- `paper/` LaTeX source and PDF

## Credits and license

Author: Aditya Reddy Pullagurla (Independent Researcher). Programs and text were produced with substantial help
from AI assistants, including Claude (Anthropic); the author directed the work. Code: MIT license. Data and text:
CC BY 4.0. See `LICENSE`.
