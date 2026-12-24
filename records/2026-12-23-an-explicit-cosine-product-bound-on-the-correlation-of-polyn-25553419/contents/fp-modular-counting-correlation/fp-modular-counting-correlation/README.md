# An explicit cosine-product bound on the correlation of polynomials over any finite field with non-uniform phases and coprime modular counting

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25553419. Preprint, not peer reviewed.

Read the paper in `paper/fp-modular-counting-correlation.pdf` (Markdown source `paper/fp-modular-counting-correlation.md`, figure script `paper/figures/make_fig1.py`). The paper extends the cosine bound of Hosseini and Viola (arXiv:2612.35411v1, Theorem 1) for polynomials over $\mathbb{F}_2$. A section commented out of the arXiv source of Hosseini and Viola (file main.tex of arXiv:2612.35411v1, section "Parity against polynomials over odd prime fields"; not in the compiled PDF) already proves, for odd $p$ and the uniform phase, the bound of Theorem 1 with all weights equal to one and the Parity case of Theorem 2; Section 1 of the paper says exactly what is there. New here: non-uniform phases and the full envelope $\rho_m$, the near-grid lower bound for odd $p$, $\mathrm{MOD}_r$ for $r \ge 3$, extension fields $\mathbb{F}_{p^s}$, and the $\mathrm{AC}^0[p^s]$ corollary. The bound stays small for degrees up to a small multiple of $\sqrt n/p^2$, whereas the classical exponentially small bounds need degree below $c\log n$. Theorem 1 gives the bound $\cos^n(\pi/m)$ for weighted coprime phases over $\mathbb{F}_p$, exact for the phase $e^{2\pi i|x|/m}$ when $d < m/p$. Theorem 2 establishes the all-prime, all-angle, non-uniform exponential correlation bound $\prod_{j=1}^n \rho_m(\theta_j) \le \exp(-\frac{1}{8}\sum_{j=1}^n \min(\delta_j^2, 3\pi^2/m^2))$ and the near-grid/away-grid dichotomy, with matching symmetric-polynomial lower bounds up to $\frac{p\sin(\pi/p)}{\pi}$ in the near-grid regime (including the character $e^{2\pi i|x|/(p+1)}$ for every prime $p \ge 2$ and every $d \ge 1$). Corollary 3 extends the bound to every extension field $\mathbb{F}_{p^s}$, bounded output maps, and all coprime $\mathrm{MOD}_r$ indicators. Corollary 4 derives explicit exponential correlation bounds $\frac{2(r-1)}{r}\exp(-c_0 n^{1/(2\Delta+1)})$ for depth-$\Delta$ $\mathrm{AC}^0[p^s]$ circuits of size at most $\exp(c_0 n^{1/(2\Delta+1)})$ for all $n \ge (\ln p)/A$.

## Reproduction

Run from this directory using Python 3.9 or later with NumPy (tested with Python 3.9.6 and NumPy 2.0.2). NumPy is needed by `micro_test.py` and `stress.py`; `independent_check.py` uses the standard library only. Do not pass `-O`: the scripts refuse to run, because every check is an assertion.

```bash
shasum -a 256 -c SHA256SUMS
python3 verify/micro_test.py
python3 verify/micro_test.py --base
python3 verify/micro_test.py --mutate   # negative control: kills 4/4 mutants and exits 1
python3 verify/independent_check.py
python3 verify/stress.py
python3 -O verify/micro_test.py         # must refuse optimized execution
```

Each script finishes in under 1 second on an Apple M5 Max (single-threaded). Archived outputs and timings from a fresh extraction of this archive are stored in `logs/`. The figure script `paper/figures/make_fig1.py` requires `numpy` and `matplotlib`.

## What is checked

- `verify/micro_test.py`: exact modular Gaussian elimination checking the Wilson–Frankl mod-$p$ rank formula and weighted diagonal conjugation ($p \in \{2, 3, 5\}$, $n \le 7$), exact Mobius degree-$(m-1)$ coefficients and support counts, 50-digit `decimal.Decimal` checks of Lemmas 3–4 and Theorem 2, double-precision exhaustive checks over all 59,049 quadratic $\mathbb{F}_3$ polynomials and 625 linear $\mathbb{F}_5$ polynomials ($n = 4$), base controls (`--base`: Hosseini–Viola 0.728553, Green 0.750000 < 0.828967), and 4 independent negative controls (`--mutate`).
- `verify/independent_check.py`: shares no code with `micro_test.py`; verifies full-space $\mathbb{F}_p$-span dimensions of $\{x_A Q_b\}$, exact `fractions.Fraction` rational-interval bounds for $\cos(\pi/m)/\cos(\pi/(2m)) \le \exp(-3\pi^2/(8m^2))$, mixed non-uniform phases, and strictly non-vacuous $\mathbb{F}_9$ $\mathrm{MOD}_r$ indicator biases ($r \in \{2, 4, 5\}$, $n \in \{18, 72\}$).
- `verify/stress.py`: 800 randomized non-uniform polynomial trials, higher-power symmetric bounds, analytic sweep across $p \in \{2, \dots, 17\}$, exact Razborov–Smolensky $\mathrm{OR}$-gate error by enumeration, exhaustive negative/wrapped/boundary recomputation, $k = 1, d = 0$ checks, a smoke test of the Corollary 4 pipeline on a depth-2 $\mathrm{AC}^0[3]$ circuit (not a test of Corollary 4, whose bound exceeds $1/2$ at that size), and 3 embedded mutation rejections.

The scripts verify finite instances and negative controls; the general theorems for all $n$ and all primes $p$ are proved on paper. `SHA256SUMS` covers every other file in the archive, including `logs/`. `PRIOR_WORK_SEARCH_2026-12-23.md` records the literature search: queries, channels, failed channels and relevant hits.

## License and AI disclosure

Code in `verify/` and `paper/figures/make_fig1.py` is MIT licensed; the paper text, figures, and logs are licensed CC BY 4.0 (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
