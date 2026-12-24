# Smaller upper bounds on independent sets in the (d+1)-th strong power of the cycle of length k·2ᵈ+1, k odd

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI 10.5281/zenodo.25566622. Preprint, not peer reviewed.

## What this archive contains

Let d ≥ 3, k ≥ 1 odd and p = k·2ᵈ + 1. The paper proves (on paper, not formalised):

- Theorem 1: an independent set of C_p^⊠m (p = k′·2^m + 1) within an explicit deficit τ_m ≥ (p/18)^(m−2) − 1 of the maximum determines one affine hyperplane H* from the Bohman–Holzman–Natarajan classification of maximum independent sets: every slice with deficit at most τ_(m−1) has the hole hyperplane cut out of H*, and on every full slice the holes are exactly those of H*.
- Theorem 2: for odd k no independent set of C_p^⊠(d+1) has nearly maximum slices on three axes at once, and
  α(C_p^⊠(d+1)) ≤ k p^d / 2 − (11/32) p^(d−1) / 18^(d−2) (d ≥ 4), α(C_p^⊠4) < k p³/2 − (11/192) p² (d = 3),
  together with an exact integer form (k p^d − Δ*(p, d))/2.
- Proposition 3: each bound is below the bound (k p^d − 3)/2 of Baumert et al. (1971), as described by Bohman, Holzman and Natarajan (Electron. J. Combin. 20(3), 2013, doi:10.37236/2598), and below the Lovász bound; the improvement persists for higher powers through the fractional bound. For k = 1 the bounds imply the bound (p^d − p)/2 of the author's companion record (doi:10.5281/zenodo.25557889).
- Computational result 4: exact values for 17 graphs, e.g. α(C₁₇^⊠5) ≤ 41,731 (41,759 by the bound of Baumert et al., 41,752 by the companion record) and α(C₂₅^⊠4) ≤ 23,381 (previously 23,436).

For C₉^⊠4 the method gives 358, which is weaker than the computer-assisted 352 of the companion record and than the bound 350 that Bohman, Holzman and Natarajan report from unpublished work.

| Path | Content |
|---|---|
| `paper/` | Markdown source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `data/benchmark_tables.md`. |
| `data/benchmark_tables.md` | Tables 2 and 3 with the intermediate quantities (M_exact(p), L, τ_d, closed-form deficit, Δ*, product lower bound). |
| `verify/algebra_exact.py` | Main verifier (integers and `fractions.Fraction` only). |
| `verify/reproduce.sh` | Static scan of `algebra_exact.py` (no floating-point literals or float/trigonometric names, standard-library imports only), then runs it. |
| `verify/cleanroom_check.py` | Separately written recomputation of the lemmas on finite ranges and of every table row (brute force for Δ*, 50-digit decimal interval arithmetic for the Lovász integer parts); shares no code with `algebra_exact.py`. |
| `verify/stress.py` | Third, separately written script: brute-force recomputation of every row, boundary cases, Theorem 1 on random near-maximum independent sets, Theorem 2(1) by enumeration, and 7 mutations that must be caught. |
| `logs/` | Replay logs from a fresh unzip, including the refusal of `python3 -O`. |
| `PRIOR_WORK_SEARCH_2026-12-23.md` | Dated search for earlier work: queries, sources searched, failed channels, what was found and how it relates. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code and data). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python; the scripts refuse it.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
bash reproduce.sh
python3 cleanroom_check.py
python3 stress.py
```

Expected last lines (times vary):

```
ALL 6 VERIFICATION CHECKS PASSED (0 FLOATS, 0 FAILURES).
Clean-room audit completed in ... s.
stress.py: all assertions held (7 mutations caught) in ...s
```

On an Apple M5 Max with Python 3.15.3 (one thread) the three runs took about 6 s, 2 s and 6 s. The scripts check finite instances of the lemmas, random instances of Theorem 1 and every number in the tables. The general proofs of Theorems 1–2 and Proposition 3 are on paper only.

Text and code were produced with substantial help from AI systems; the author directed the work.
