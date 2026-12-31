# When does a random graph contain a given graph? The second Kahn–Kalai bound with coefficient 51.4

Aditya Reddy Pullagurla (decomposition.ai), 31 December 2026. Preprint, not peer reviewed.

## What this archive contains

For a finite simple graph $H$ with $h\ge1$ edges and at most $n$ vertices, $n\ge2$, let $p_c(n,H)$ be the least edge density at which the random graph $G(n,p)$ contains a copy of $H$ with probability at least $1/2$, and $p_E(n,H)$ the least density at which every subgraph of $H$ has at least $1/2$ expected copies. The paper proves

$$p_c(n,H)\le\min\{1,\;60\,p_E(n,H)\max(1,\lfloor\log_2 h\rfloor)\},$$

and, for $h\ge2$,

$$p_c(n,H)\le p_E(n,H)\Big(49\log_2h+\sqrt{363.3\log_2h+87}+11.72\Big).$$

Together with the case $h=1$ this gives $p_c\le51.4\,p_E(1+\log_2h)$ for every $h\ge1$. The first bound gives $p_c\le 60\,p_E(1+\log_2 h)$ and $p_c\le120\,p_E\log_2|V(H)|\le120\,p_E\log_2 n$. OpenAI's Theorem 1.1 (openai/math, commit 0364b3e0) has the coefficient $2048e^{50}$, and a later public draft (acprk/openai-math-remarks, R13) reports $99\,379$. The second bound is smaller than $60\,p_E\lfloor\log_2h\rfloor$ for every $h\ge4096$. The proofs are written in the paper. The programs check their finite inequalities only.

Version 2 adds the second bound (Theorem 2, Section 4), Figure 2, `certify49.py`, `recheck49.py`, `tree_test.py` and `rows.json`. Theorem 1 and its proof are unchanged.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figures 1 and 2 and their scripts. |
| `verify/` | `checkpoints.txt` (the table of the Appendix), `rows.json` (the rows for Theorem 2) and nine Python programs, standard library only. |
| `logs/` | Output of every replay step from a fresh unpacking of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-31.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later. Do not pass `-O`: every program refuses to run.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B verify.py
python3 -B audit.py
python3 -B recheck.py
python3 -B micro_test.py
python3 -B stress.py
python3 -B certify49.py
python3 -B recheck49.py
python3 -B tree_test.py
python3 -B make_table.py --emit | cmp - checkpoints.txt
```

All steps together take under a minute on one core. Expected last lines are in `logs/`.

| Program | What it checks |
|---|---|
| `verify.py` | (7), (11) and the polynomial test for (12) in the 26 rows; the tail beyond them; the moments (15); the recurrence (16) rounded down at scale $10^8$ (least value 66,416,018 at $l=30j$). |
| `audit.py` | The same inequalities by polynomial multiplication and series bounds for the logarithm; the exact minimum of $\Pr(S_j\le30j)$, $j\le99$, rounded down at $10^8$: 66,416,019. |
| `recheck.py` | A third program, written from the paper alone: (7), monotonicity, (11), (12), tail constants, moments, variance argument for $100\le s<5000$, recurrence at scale $10^{30}$. `--mutate` halves one table entry and must fail. |
| `micro_test.py` | Exact enumeration of small trees for the two intersection regimes of Lemma 4. `--base` runs the single-arc control; `--mutate` must fail. |
| `stress.py` | Identity (2) on all four-vertex graphs, capacity boundaries, a tree with repeated labels, the sampling schedule; 11 expected rejections of mutated programs and damaged tables; 4 refusals under `python -O`. |
| `certify49.py` | Theorem 2: level sizes, growth, (20) at 372 checkpoints, (19) in every row, final constants, with upward rounding. `--mutate` must fail. |
| `recheck49.py` | The same constants with integers and fractions only, written from the text of Section 4. |
| `tree_test.py` | Exact enumeration of the key inequality of Lemma 10 on 4000 random small trees; leaving out one term must fail. |
| `make_table.py` | Optional: regenerates `checkpoints.txt` from the design inputs. |

## What is not checked by code

The graph reduction, the probabilistic inequalities (Lemmas 2–5 and 9–12), the inductions and the time domination (Lemma 7) are written arguments. They were checked by the author and by independent AI referees; they have not been peer reviewed or formalised in a proof assistant. None of these coefficients is claimed to be optimal; the least coefficient for $p_E(1+\log_2 h)$ lies between $2\log 2$ and 51.4.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work and selected the problem.
