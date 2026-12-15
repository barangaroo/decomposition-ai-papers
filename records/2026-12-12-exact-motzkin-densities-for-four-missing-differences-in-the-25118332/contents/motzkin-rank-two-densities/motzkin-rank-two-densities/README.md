# Exact Motzkin densities for four missing differences in ℤ²: the set {(1,0), (0,1), (a,a), (a,−a)} gives a/(2a+2), every generating set in [−3,3]² attains the character bound, and odd dilations of rank-two relation lattices

Aditya Reddy Pullagurla (decomposition.ai), 12 December 2026. doi:10.5281/zenodo.25118332. Preprint, not peer reviewed.

## What this archive contains

The paper proves that for every integer $a \ge 1$ the maximal upper density of $A \subset \mathbb{Z}^2$ with no difference in $\pm\{(1,0),(0,1),(a,a),(a,-a)\}$ is $a/(2a+2)$ (Theorem 1); an exact formula for a two-parameter family of rank-two relation lattices (Theorem 3); a comparison inequality for unit-step maps between quotients, additive or not (Theorem 4); a two-direction lemma (Lemma 5); $\delta(gM) = (1-\rho/g)/2$ for large odd dilations $g$ of a rank-two relation matrix $M$ under a slack condition (Theorem 6), and for every odd $g$ when a determining pair has determinant two (Theorem 7); a parity statement related to Question 4.7 of Candela, Chamizo and Córdoba (Theorem 8); certificates from nested floor maps (Theorem 9); a finite test for three signed words (Proposition 10); and a limit of the comparison method (Proposition 11). These are proved on paper.

Computer-assisted, replayed here in exact arithmetic: for each of the 1,437 classes of generating sets of four vectors in $[-3,3]^2$ the density equals the character bound $\kappa$ (Computational result 12), and for 1,424 of them $\delta(gM) = (1-\rho/g)/2$ for every odd $g$ (Computational result 13). Four classes have one undecided $g$ each; nine are decided at $g = 1$ and at the odd multiples of a divisor $D$ (none for two classes with $D = 10$).

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and PDF. |
| `verify/rank_two.py`, `verify/certify.py`, `verify/directions.py`, `verify/nonlinear.py` | Character bound, determining pairs, certificates (signed words, varied directions, nested floors), parity bases. |
| `verify/replay_box.py`, `verify/certificates.jsonl`, `verify/balanced_windows.jsonl` | Census at $g = 1$: canonical classes and exact replay of every window certificate. |
| `verify/extend.py`, `verify/extensions.jsonl`, `verify/replay_extensions.py`, `verify/test_maps.py` | The 287 small pairs and nine divisibility tests: generation, independent replay, map tests. |
| `verify/panel.py`, `verify/gale.py`, `verify/panel.csv`, `verify/census2_B3_N44.tsv` | The census of 1,437 inputs and the recomputed panel of certificates. |
| `verify/replay.py` | Separate standard-library replay of every certificate and cutoff in the panel. |
| `verify/check_constructions.py` | Exhaustive checks on 133 finite quotients; parity bases; signed-word decompositions. |
| `verify/diamond_window.py` | Exact independence number of the window of Theorem 1 for $a \le 5$ (or more). |
| `verify/replay.sh`, `verify/mutation.sh` | Run everything; mutation tests. |
| `logs/` | Logs of the runs below, from a fresh unzip of this archive. |
| `PRIOR_WORK.md`, `PRIOR_WORK_2.md` | Dated prior-work search logs (12 December 2026). |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later (assertions enabled, i.e. not `-O`); standard library only; no network.

```bash
sh verify/replay.sh
sh verify/mutation.sh
```

Expected output of `sh verify/replay.sh`:

```
certify: king graph, both relations scaled by 3: density 5/12
certify: row 5 at scale 3 (nested floors): density 13/30
1437 classes covering 9158 generating sets, 397 distinct weighted classes
panel.py reproduces panel.csv byte for byte
extend.py reproduces extensions.jsonl byte for byte
{'lines': 23, 'diamond': 21, 'rectangle': 9, 'split': 335, 'odd walk': 678, 'unresolved': 9, 'even': 362} 2036 split residues
1286 from g=1, 1428 eventually
finite MIS matches 133
basis pairs and signed word plans (1075, 2036)
238 divisor 10
253 divisor 5
258 divisor 13
300 divisor 11
333 divisor 5
357 divisor 13
678 divisor 13
686 divisor 10
730 divisor 13
{'excluded': 52, 'nonlinear': 48, 'signed words': 191, 'variable directions': 44, 'rigidity': 9}
remaining odd scales beyond one for rows with a cutoff {9: [3], 11: [3], 12: [3], 255: [5]}
48 nonlinear maps, 16586 grid samples, 292 mutations rejected
a=1: window of 4 points, independence number 1, stripe density 1/4
a=2: window of 12 points, independence number 4, stripe density 2/6
a=3: window of 24 points, independence number 9, stripe density 3/8
a=4: window of 40 points, independence number 16, stripe density 4/10
a=5: window of 60 points, independence number 25, stripe density 5/12
DIAMOND WINDOWS OK for a = 1..5
ALL CHECKS COMPLETED
```

`mutation.sh` ends with `MUTATION TESTS OK: 5 corrupted inputs rejected`. Runtimes: 45 s for `sh verify/replay.sh` and about 5 s for `sh verify/mutation.sh` on an Apple M5 Max, one core (logs/replay.log, logs/mutation.log).

## What the checks do and do not cover

- The theorems rest on the proofs in the paper. The scripts prove Computational results 12 and 13 (given the theorems) and check finitely many further instances: 133 finite quotients, 48 nested-floor maps on sample points, and the diamond windows for $a \le 5$.
- Theorems 4, 6 and 9 and Computational result 13 use earlier results on two and three differences (paper, Section 1.2), including our own preprint doi:10.5281/zenodo.25078174 and unrefereed work of Davis and GPT-6.2 Astra.
- All arithmetic is integer or exact rational. Nothing is formalized in a proof assistant. Machine paths in `logs/` are replaced by `<...>`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
