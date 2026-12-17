# Largest odd independent sets in even-dimensional hypercubes times odd cycles and in 4×n and 4×4×n tori

Aditya Reddy Pullagurla (decomposition.ai), 17 December 2026. doi:10.5281/zenodo.25298169. Preprint, not peer reviewed.

## What this archive contains

A set of vertices is odd independent if it is independent and every vertex outside it has no neighbour or an odd number of neighbours in it. The paper proves, for Cartesian products: $\alpha_{\rm od}(Q_r\square C_n)=2^r\lfloor n/3\rfloor$ for even $r\ge2$ and odd $n\ge3$; $\alpha_{\rm od}(C_4\square C_n)=3n/2$ if $4\mid n$ and $4\lfloor n/3\rfloor$ otherwise; and $\alpha_{\rm od}(C_4\square C_4\square C_n)=6n$ for even $n$ and $16\lfloor n/3\rfloor$ for odd $n$. Parts were known: the case $4\mid n$ of the second formula is due to Gonzalez (doi:10.5281/zenodo.21994869, Corollary 8); Caro, Petruševski, Škrekovski and Tuza (arXiv:2510.01897, arXiv:2509.20763) give $C_3\square C_4$, $Q_6$ and a product construction whose proof gives the lower bounds other than $3n/2$, and the case $n=3$. See Section 1 of the paper.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source, PDF, and the script and TikZ source of Figure 1. |
| `verify/check.py` | Constructions, exact values of $C_4\square C_n$ for $n\le60$ by the closed-walk transfer formula, the four-layer window lemma, the examples outside the hypotheses. |
| `verify/stress.py` | Independent code: brute-force window lemma on $Q_4$, exhaustive values on 17 whole graphs, boundary cases, 1992 rejected mutations (plus eleven repeated-vertex lists). |
| `lean/` | `CycleSpacing.lean`: the parity identity and the odd-cycle counting bound (Lean 4.34.1, Mathlib). |
| `logs/` | Logs of the runs below from a fresh unzip of this archive, and the Lean axiom report. |
| `PRIOR_WORK_SWEEP_2026-12-16.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`), standard library only.

```bash
cd verify
python3 check.py
python3 stress.py
```

Expected output of `check.py`:

```
even common-neighbour counts: Q_1..Q_8, C4, C4xC4, K2; not C8
Theorem 2 constructions checked: 217
Theorem 4 construction 6n checked, even n = 4..60
Theorem 3 values alpha_od(C4 x C_n) checked, n = 3..60
Lemma 5: layers 743 middle pairs 214347 max window 24
C8 x C5: alpha_od = 10 > 8 = spacing value
K2 x C_n, odd n = 3..21: 1 2 3 4 5 6 7 8 9 10
  below 2 floor(n/3) for n = 3 7 9 11 13 15 17 19 21
check.py: all assertions held
```

Expected output of `stress.py`:

```
Lemma 5 by brute force on Q4: max window 24 (witness of size 24)
exhaustive alpha_od on whole graphs: 17 cases agree
boundary: C8 x C5 = 10 > 8; K2 x C3 = 1 < 2; K2 x C7 = 3 < 4
mutations rejected: 1992 (530 additions, 1440 swaps, 22 bogus-vertex sets)
stress.py: all assertions held
```

Runtime: check.py about 3 s, stress.py about five minutes, on an Apple M5 Max (one thread); see `logs/`.

Lean (optional; downloads Mathlib): `cd lean && lake exe cache get && lake build`. The file ends with `#print axioms CycleSpacing.bound`, which should report `[propext, Classical.choice, Quot.sound]`.

## What the programs do and do not check

All arithmetic is on integers. Every success line follows assertions, and the scripts refuse to run under `python3 -O`. The programs check the constructions for the ranges in the code (listed in Section 4 of the paper), the window lemma (Lemma 5) exhaustively, and finite cases of all formulas. They do not check the paper proofs of Theorems 1–4. The Lean file proves the parity identity and counting bound from stated layer hypotheses; that odd independent sets satisfy those hypotheses is proved in the paper, not in Lean. Machine paths in `logs/` are replaced by `<...>`.

## Licence

Code (`verify/`, `lean/`, `paper/figures/`): MIT. Text and figures: CC BY 4.0.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
