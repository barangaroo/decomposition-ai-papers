# Constant-width bodies in dimensions 7 and 8 are X-rayed by 45 and 106 lines and illuminated by 90 and 212 directions (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI: 10.5281/zenodo.25544766. Preprint, not peer reviewed.

## What this archive contains

The paper proves that every convex body W of constant width has X-ray number X(W) ≤ 45 and illumination number I(W) ≤ 90 in ℝ⁷, and X(W) ≤ 106 and I(W) ≤ 212 in ℝ⁸ (Theorem 1). The earlier bounds were 56/112 and 120/240, from the spherical coverings of Bondarenko, Prymak and Radchenko (arXiv:2011.06398v3). The method is the averaging argument of the author's ℝ⁵ record (doi:10.5281/zenodo.24834848). Proposition 4 (proved on paper, every d ≥ 4) reduces the theorem to two inequalities about a line set L; the programs here check them for the explicit sets of 45 lines in ℝ⁷ and 106 lines in ℝ⁸.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF, `refs.bib`; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (values copied from `logs/check.log`). |
| `data/d7_k45.txt`, `data/d8_k106.txt` | The line sets as integer vectors (`d k`, then k rows). SHA-256 `c5465767f5986814fa2babd011fe20d60ccfd54d0c44c99000bc28ca946ae003` and `b0d39e1847dc1c3eb1d9c2c106ddca3aeb09a40388510ab9adf0c6edca326bb6`. |
| `data/w7_cert.txt`, `data/w8_cert.txt` | Extra pruning vectors W/D for program B, each with integer coefficients proving W/D ∈ conv(±n_ℓ); `check.py` checks them exactly. |
| `verify/check.py` | Main verifier: rebuilds the line sets from their definitions, checks hashes and the W(B5)×W(B3) invariance of the ℝ⁸ set, exact constants, then compiles and runs both programs and asserts every conclusion. |
| `verify/cw_haar_verify.c`, `verify/zf_arith.h` | Program A: integer arithmetic with outward rounding, exact symmetry check, 16-band comparison (the author's earlier code; two internal labels removed from a comment and an unused message). |
| `verify/refbb.c` | Program B: a separately written program (by another AI instance), no shared code; exact `__int128` pruning, final measure sum in double with 10⁻⁶ inflation. |
| `separate_checks/` | The degree certificate for s₀ by the same AI instance (`degree_cert.py`, needs python-flint and scipy; not run by the replay) and its run log. |
| `verify/capmc.c`, `verify/prunecheck.c` | Used by stress.py: a facet-cap Monte Carlo estimate of P_L(s_max) (floating point, sanity check) and an exact audit of program B's pruning rule on random boxes. |
| `verify/stress.py` | Exact rational holes, sampling sanity checks, boundary cases, 14 mutation tests, the `python3 -O` refusal. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-20.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code and data). |

## How to verify

Needs Python 3 (standard library only) and a C99 compiler `cc` with POSIX threads. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (18 cores, macOS, Apple clang, Python 3) with 8 threads, `check.py` takes 147 s and `stress.py` 119 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: X(W) <= 45 and I(W) <= 90 in R^7; X(W) <= 106 and I(W) <= 212 in R^8 (given Theorem 2, Lemma 3 and Proposition 4 of the paper)
stress checks done: 14 mutations rejected
```

## What is not checked by code

Theorem 2 (taken from doi:10.5281/zenodo.24834848), Lemma 3 and Proposition 4 are proved on paper. The programs check the two inequalities of Proposition 4 for the two line sets.
