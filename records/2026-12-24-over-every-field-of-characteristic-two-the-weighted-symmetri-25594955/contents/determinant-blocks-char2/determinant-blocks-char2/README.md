# Over every field of characteristic two, the weighted symmetric rank of an order-three symmetric tensor can exceed its rank by any amount

Version 1, 24 December 2026. Preprint, not peer reviewed. Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. DOI: 10.5281/zenodo.25594955.
Start with `paper/determinant-blocks-char2.pdf`.

## What is claimed

`D` is the 3x3 determinant tensor, symmetric in characteristic two; `D_k` is the direct sum of `k` copies. Symmetric rank allows a scalar weight on each cube.

| | Statement | Status |
|---|---|---|
| Theorem 1.1 | every field of characteristic two: weighted symmetric rank `6k` if the field contains F_4, `6k+1` otherwise (known over F_2); rank at most `5k`, with equality for `k = 1` (Krishna–Makam) | proved on paper; decompositions for `k <= 4` and the least counts 7 (F_2), 6 (F_4) for `k = 1` and 13 (F_2) for `k = 2` checked by code |
| Corollary 1.2 | the gap is at least `k` (at least `k+1` without F_4), so unbounded over every field of characteristic two; with the author's earlier record (doi:10.5281/zenodo.25574273), over every field | follows |
| Proposition 1.4 | algebraically closed, characteristic two: border rank and symmetric border rank of `D_k` equal `4k` (case `k = 1` not claimed as new) | proved on paper; identity and flattening ranks checked by code |

Rank `5k` for `k >= 2` is not claimed: the published additivity criterion that would give it (Buczyński–Postinghel–Rupniewski, Theorem 4.17) has a proof step that the author's later records found to fail as written (Remark 1.3 of the paper). The code checks specific identities and small cases, not the general lower bounds.

## Contents

| Path | What it is |
|---|---|
| `paper/determinant-blocks-char2.tex`, `.pdf` | the paper (amsart), Figure 1 in TikZ |
| `verify/verify_char2.py` | decompositions (5 products; 6 cubes over F_4; 7, 13, 19, 25 binary cubes), the isotropy identity, the equality-case relations over F_4, the four-cube identity, folded flattening ranks 8k |
| `verify/stress.py` | least weighted-cube counts by exhaustion (separate F_4 code), the 2^22-element kernel sweep for `D_2` over F_2, boundary cases, 7 mutation tests, refusal of `python3 -O` |
| `verify/run_all.sh` | runs both |
| `PRIOR_WORK_SEARCH_2026-12-24.md` | dated search log |
| `logs/` | output of both programs from a fresh unzip; `mutations.log`, `optimized_refused.log`, `checksums.log` |
| `SHA256SUMS` | checksums of every file |

## How to verify

```
bash verify/run_all.sh        # last line: ALL PROGRAMS EXITED 0
```

Standard library only (Python 3.8 or later). On an Apple M5 Max laptop (macOS, Python 3.15, one thread) it takes about five seconds. Every printed `ok:` line follows an assertion; both programs refuse `python3 -O`.

## Licence

Text: CC BY 4.0. Code: MIT (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
