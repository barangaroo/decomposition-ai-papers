# Ordinary and symmetric border rank agree for cubics in n variables of border rank n+1 with a noncommuting nonsingular polar

Version 2, 24 December 2026 (version 1: 5 December 2026, doi:10.5281/zenodo.24864382). Preprint, not peer reviewed. Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. DOI: 10.5281/zenodo.25594953.
Start with `paper/cubic-border-rank-n-plus-one.pdf`.

## What is claimed

`F` is a cubic form in `n` essential variables over K = R or C. A polar `T(e,.,.)` is nonsingular when the Hessian of `F` is not identically zero; the normalized polars are `L_x = T(e,.,.)^{-1} T(x,.,.)`.

| | Statement | Status |
|---|---|---|
| Theorem 1.1(i) = Theorem 3.1 | K = R or C: if `F` has a nonsingular polar whose operators `L_x` do not all commute and ordinary border rank at most `n+1`, then ordinary and symmetric border rank both equal `n+1`; every `n` | proved on paper (new in version 2 beyond the no-common-factor case of version 1, and over R) |
| Theorem 1.1(ii) = Theorem 4.1 | K = C, nonsingular polar, `n <= 13`, ordinary border rank `n+1`: symmetric border rank `n+1` | proved on paper; uses the smoothability of Gorenstein algebras of length at most 13 (Casnati–Jelisiejew–Notari, as stated by Gałązka–Keneshlou–Šivic); version 1 had `n <= 11` |
| Theorem 1.1(iii) = Theorem 5.3 | K = C, `n <= 7`, ordinary border rank `n+1`: symmetric border rank `n+1` | unchanged from version 1 |
| Proposition 3.3 | K = R or C, nonsingular polar, ordinary border rank `n`: symmetric border rank `n` | short proof; over C known (Landsberg, Geometry and Complexity Theory, Prop. 5.6.1.6, as noted by Mańdziuk–Ventura) |
| Corollary 1.2 | consequences for Friedland's Conjecture 8.2 | follows; minimal border rank uses Proposition 3.3 (nonsingular polar) and Koide's preprint (vanishing Hessian, `n <= 7`) |

The scripts run the constructions on explicit cubics; they do not check the general proofs or the cited results.

## Changes in version 2
The no-common-factor hypothesis of version 1, Theorem 1.1(i), is removed and the theorem now holds over R as well; Theorem 1.1(ii) goes from `n <= 11` to `n <= 13`; the common-factor branch of version 1 is omitted because Theorem 3.1 contains it; a short proof of the known minimal-border-rank case with a nonsingular polar (Proposition 3.3), new Figure 1, Tables 1 and 2, a new program `verify/verify_noncommuting.py`, a stress program, the search log of 24 December 2026, and citations of later work. Section 5 (vanishing Hessian) and the version 1 programs are unchanged, apart from a guard that makes each program refuse `python3 -O`.

## Contents

| Path | What it is |
|---|---|
| `paper/cubic-border-rank-n-plus-one.tex`, `.pdf` | the paper (amsart), with Figure 1 in TikZ |
| `verify/exact.py` | exact rational polynomials and matrices (standard library only) |
| `verify/verify_singular_hessian.py` | Terracini ranks of Section 2 and the degenerations of Proposition 5.2 (version 1) |
| `verify/verify_border_examples.py` | Examples 6.1 and 6.2 (version 1) |
| `verify/verify_noncommuting.py` | the construction of Section 3 on Example 6.1 (n = 4) and on a five-term family converging to Example 6.2 at s = 10^-1, ..., 10^-6 |
| `verify/stress.py` | finite-difference recomputation of Example 6.2, evaluation of the Step 6 contraction at 20 points by matrix powers, Step 0 on a sum of four cubes, 9 mutation tests, refusal of `python3 -O` |
| `verify/run_all.sh` | runs everything |
| `PRIOR_WORK_SEARCH_2026-12-24.md` | dated search log |
| `logs/` | output of every program from a fresh unzip of this archive; `mutations.log`, `optimized_refused.log`, `checksums.log` |
| `SHA256SUMS` | checksums of every file |

## How to verify

```
bash verify/run_all.sh        # last line: ALL PROGRAMS EXITED 0
```

Requires Python 3.8 or later, no other packages. On an Apple M5 Max laptop (macOS, Python 3.15, one thread) everything takes about one second. Every printed `ok:` line follows an assertion that raises on failure; every program refuses `python3 -O`.

## Licence

CC BY 4.0 for the text and code (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
