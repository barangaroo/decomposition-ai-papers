# Exact Motzkin density for almost all sets of d+2 missing differences in ℤ^d

Aditya Reddy Pullagurla (decomposition.ai), 12 December 2026. doi:10.5281/zenodo.25127751. Preprint, not peer reviewed.

## What this archive contains

The paper proves: for fixed $d \ge 1$ and $r = d+2$, among the ordered $r$-tuples $D$ of vectors in $[-B,B]^d \cap \mathbb{Z}^d$, all but $O_d(B^{dr-1/20})$ satisfy $\delta(D) = \max_\theta \min_{a \in D} \|a \cdot \theta\|$, where $\delta(D)$ is the supremal upper density of a set with no difference in $D$; in these cases a rational character and an interval of residues give a periodic set attaining it. The proof is on paper (Section 3). Whether the equality holds for every set of four differences generating $\mathbb{Z}^2$ is open.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and PDF. |
| `verify/sanity.py` | Illustrative finite checks of two combinatorial steps (not part of the proof). |
| `verify/mutation.sh` | Checks that two corrupted variants of `sanity.py` fail. |
| `logs/` | Logs of the runs below, from a fresh unzip of this archive. |
| `PRIOR_WORK.md`, `PRIOR_WORK_2.md` | Dated prior-work search logs (12 December 2026). |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to run the illustrative checks

Requirements: Python 3.9 or later (assertions enabled), standard library only.

```bash
python3 verify/sanity.py
sh verify/mutation.sh
```

Expected output of `sanity.py`:

```
disagreement bound: minimum equals A in 11 grids (A <= 6)
pair inequality: checked on 34719 independent sets of small tori
SANITY CHECKS OK
```

`mutation.sh` ends with `MUTATION TESTS OK: 2 corrupted variants rejected`. Runtime: about 1 minute on an Apple M5 Max.

## What the checks do and do not cover

The theorem rests on the proof in the paper. The script checks, in exact arithmetic and on small cases only, the lower bound on disagreements in Section 3.2 (exhaustively on the 11 grids with $A \le 6$, where the minimum is exactly $A$) and the identities $p(e_i) = h$ and $p(e_i+e_j) + p(e_i-e_j) \le 2h$ of Section 3.1 on small tori. Nothing is formalized in a proof assistant. Machine paths in `logs/` are replaced by `<...>`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
