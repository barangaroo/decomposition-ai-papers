# Generalized Fermat equations with a square term, conditional on two OpenAI preprints (14 December 2026)

Aditya Reddy Pullagurla (decomposition.ai), 16 December 2026. doi:10.5281/zenodo.25246359. Preprint, not peer reviewed.

## What this archive contains

The paper proves three theorems. Each one assumes Hypothesis (H) of Section 1.2: Theorems 2.1, 3.1, 3.3 and Lemmas 2.2, 2.4 of OpenAI, *Absolute spectral height inequalities on the projective line* (preprint, 14 December 2026), and Lemmas 3.1–3.3, 4.1, 4.2, 5.1–5.3, 6.3, 6.5, 7.2 of OpenAI, *Beal's conjecture and primes of order three* (preprint, same date). Theorem A also assumes Corollary 7.3 of the latter. Neither preprint has been peer reviewed, and this archive does not check them.

- **Theorem A.** For all $r \ge 3$ and $k \ge 5$, none of $x^2 + y^{2r} = z^k$, $x^2 + z^k = y^{2r}$, $y^{2r} + z^k = x^2$ has a solution in pairwise coprime positive integers.
- **Theorem B.** For all $j, k \ge 6$, none of $x^2 + y^j = z^k$, $x^2 + z^k = y^j$, $y^j + z^k = x^2$ has such a solution. Every primitive sum $A = B + C$ with $A$ 2-full and $B, C$ 6-full has $\max(|A|,|B|,|C|) < 2^{98}$.
- **Theorem C.** For every $k \ge 13$, $x^2 + y^3 = z^k$ has no such solution, and $x^2 - y^3 = z^k$ has none with $y^3 \le z^k$. For $k \ge 8$ there are explicit bounds (for example $z^{11} < 2^{139}$).

The orientation $x^2 + z^k = y^3$ and the case $y^3 > z^k$ of $y^3 + z^k = x^2$ are not covered.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source, TikZ source of Figure 1, PDF. |
| `covers/certify_all_cutoffs.py` | Interval-arithmetic (`mpmath.iv`, 35 digits) and SymPy certification of every cover identity, local bound and height cutoff; writes `covers/certified_cutoffs.json`. |
| `covers/README.md` | The covers, profiles, weights and local derivations in detail. |
| `finite/*.cpp`, `finite/replay.sh` | Exact 128-bit C++17 enumerators and the script that rebuilds them (also with UBSan/ASan), runs their self-tests and reproduces every log in `finite/logs/`. |
| `finite/crosscheck_small.py`, `finite/DESCENTS.md` | Brute-force cross-check of the enumerators on small ranges; the descent reductions they rely on. |
| `verify/verify_covers.py`, `verify/exactlib.py`, `verify/calib_paper.py` | Independent re-implementation of the height bounds in exact rational and interval arithmetic, and calibration against values printed in the OpenAI preprint. |
| `verify/counts.py` | Recomputes from the definitions the set sizes and exact candidate counts of the three zero-hit searches and of the Lemma 5.5 search `d23_2r`, and compares them with `finite/logs/`. |
| `verify/stress.py`, `verify/fc_enum.py`, `verify/cross_descents.py`, `verify/cross_cpp.py` | Independent enumerator, comparison with the C++ programs, boundary cases and mutation tests. |
| `logs/` | Logs of the replay commands below, run from a fresh unzip of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-15.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to replay

Requirements: Python 3.9 or later with `mpmath` and `sympy`; `clang++` with C++17 and `__int128` (tested on Apple clang, arm64). Assertions must be enabled; the Python scripts refuse `python -O`.

```bash
cd covers && python3 certify_all_cutoffs.py        # 3 to 4 minutes
cd ../verify && python3 verify_covers.py && python3 calib_paper.py && python3 stress.py && python3 counts.py
cd ../finite && bash replay.sh all                  # rebuilds and reruns every enumeration
```

`replay.sh` ends with `=== ALL REPLAY CHECKS PASSED ===` only if every recorded log in `finite/logs/` is reproduced exactly (wall-clock times excepted). Runtimes on an Apple M5 Max with 18 threads are listed in `logs/`.

## What the checks do and do not cover

The programs check the cover identities, the local and archimedean estimates, the interval inequalities that give each height cutoff, and the exhaustive searches below those cutoffs. They do not check the paper's prose arguments that connect these pieces, and they do not check the two OpenAI preprints, whose cited statements are hypotheses. Nothing is formalized in a proof assistant. Machine paths in `logs/` are replaced by `<...>`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## Licence

Paper text: CC BY 4.0. Code: MIT (see `LICENSE`). No third-party code is included.
