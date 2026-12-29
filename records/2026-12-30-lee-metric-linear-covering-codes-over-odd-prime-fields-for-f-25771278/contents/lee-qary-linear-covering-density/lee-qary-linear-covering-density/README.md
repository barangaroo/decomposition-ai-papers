# Lee-metric linear covering codes over odd prime fields: for fixed radius R ≥ 2, asymptotic density at most 2ᴿ⁻¹ in every codimension

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. Preprint, not peer reviewed.

## What this archive contains

A linear code ker H ≤ 𝔽_p^N covers 𝔽_p^N at Lee radius R if every syndrome is He with e of Lee weight at most R. The paper proves:

- **Theorem 1.** For every odd prime p and every R ≥ 2, the shortest such codes of codimension s have covering density at most 2^(R−1) + o(1) as s → ∞ through all integers.
- **Theorem 2.** For p = 5 and R = 2: density at most 242/125 = 1.936 in every large codimension, and 1058/625 = 1.6928 in even codimensions, from two explicit seeds in 𝔽_5^3 and 𝔽_5^4.
- **Theorem 3.** For q-ary Hamming coverings (q ≥ 3 a prime power): density at most (q−1)^(R−1) in every large codimension, and (R−1)-saturating sets in PG(s−1, q) of size (1 + o(1))(R! q^s/(q−1))^(1/R).
- **Theorem 4.** An inequality on sums of arbitrary sets meeting hyperplanes. For the scalars ±1 (every odd q) and for R = 2 it indicates, heuristically, why the method loses the factor 2^(R−1) or (q−1)^(R−1); it is not a lower bound.

The construction follows Z. Jian's proof that binary linear codes reach density 1 (https://github.com/Jz-zzz123/Green-open-problem-40), with columns grouped into orbits of the scalars ±1 (Lee) or all nonzero scalars (Hamming). Theorems 1, 3 and 4 are proved on paper. The programs check six parity-check matrices, the seeds of Theorem 2 (with two separately written checkers) and the replication of the even seed, and the numbers in the paper's tables.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/construct_qary_lee.py` | First program: builds the six witness matrices, checks every syndrome, compares with `data/`. |
| `verify/verify_qary_lee.py` | Second program, written separately: rechecks the stored witnesses by up to four routes, rebuilds two seeds. |
| `verify/stress_qary_lee.py` | Comparison of the routes on random matrices, boundary cases, 14 corrupted inputs, `-O` refusal. |
| `verify/tables.py` | The seeds of Theorem 2 and their minimality, the 8×575 replication of the even seed, Lemma 2, Proposition 5, Computational results 6 and 8, and the data of Figure 1. |
| `data/qary_lee_witnesses.json` | The six parity-check matrices (columns) with their statistics. |
| `logs/` | Output of a run from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.9 or later, standard library only. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 construct_qary_lee.py
python3 verify_qary_lee.py
python3 stress_qary_lee.py
python3 tables.py
```

On an Apple M5 Max these take about 1, 12, 1 and 5 seconds (one thread). Their last lines, printed only after all checks hold, begin

```
CONSTRUCT_QARY_LEE_OK: rebuilt witnesses equal qary_lee_witnesses.json | ...
VERIFY_QARY_LEE_OK: independent 11x351 ternary GF(27) lift ...
STRESS_OK: independent 4-engine q-ary & Lee checks passed; 14 mutations rejected; ...
TABLES: all checks passed (35 corrupted seeds rejected)
```

## What is not checked by code

The probabilistic construction (Lemma 7), the general lift and replication lemmas (Lemmas 4 and 8), the asymptotic statements of Theorems 1–3, and Theorem 4 beyond small examples are proved in the paper and checked by AI referees, not by code and not by peer review.
