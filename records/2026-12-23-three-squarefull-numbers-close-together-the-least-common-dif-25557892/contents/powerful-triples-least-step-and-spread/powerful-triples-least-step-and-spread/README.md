# Three squarefull numbers close together: the least common difference is 24 and the least spread is 5, assuming two unrefereed OpenAI preprints

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. Preprint, not peer reviewed. **Conditional record.**

## What this archive contains

A positive integer is squarefull if every prime dividing it divides it at least twice (1 counts). Assuming statements of two unrefereed OpenAI preprints of 14 December 2026, *Absolute spectral height inequalities on the projective line* [AS] and *The Erdős–Mollin–Walsh conjecture and gaps in power­ful progressions* [EMW] (read at `openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`; the statements used are listed in Section 1.2 and quoted in Appendix A of the paper), the paper proves:

- **Theorem 1.** If n − d, n, n + d are squarefull with n > d ≥ 1, then d ≥ 24, with equality only for 1, 25, 49. ([EMW, Theorem 1.1] gives d ≥ 3.)
- **Theorem 2.** If A < B < C are squarefull, then C − A ≥ 5, with equality only for 4, 8, 9. So five consecutive positive integers never contain three squarefull numbers, and 4, …, 9 is the only run of six that does.

Nothing here is proved unconditionally. The programs check every numerical inequality and every finite exclusion; they do not check the cited preprint statements or the proofs on paper.

| Path | Content |
|---|---|
| `paper/` | Markdown source and PDF; `paper/figures/make_fig1.py` draws Figure 1. |
| `verify/minimum/` | Theorem 1: height constants (`input/`), two C++ lattice searches (`pairs.cpp`, `alternate.cpp`), obstruction list and Pratt certificates, `verify.py`, `stress.py`. |
| `verify/diameter/` | Spread at most 4: loss integrals (`bounds.py`), the two searches (`replay.py`), certificates (`checkpairs.py`), `stress.py`. |
| `verify/span/` | Spread 5: profiles and cutoffs (`margins.py`), lattice searches (`lattice.py`, long), direct searches (`direct.py` with `rough.cpp`, `stepwise.cpp`), certificates (`verify.py`), independent recomputation (`independent.py`), `stress.py`. |
| `verify/run.py` | Runs one step and removes only progress lines, temporary paths, timings and worker counts from its output. |
| `logs/` | Replay logs from a fresh unzip of this archive (all steps except the two long lattice searches). |
| `logs_full/` | Logs of the two long lattice searches, rerun on 23 December 2026 from a copy of `verify/`. |
| `PRIOR_WORK_SEARCH_2026-12-23.md` | Dated search for earlier work: queries, channels, failures and the relevant hits. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT for code, CC BY 4.0 for text. |

## How to verify

Needs Python 3.12 with SymPy and joblib, and a C++20 `clang++` with the undefined-behaviour sanitizer. Set `PY` to that Python. The replay commands set `WORKERS=4` worker processes, as in the archived logs; worker counts are removed from the compared output. Do not pass `-O`.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
WORKERS=4 "$PY" run.py minimum input/cutoff.py        # and the other steps listed in Table 4 of the paper
```

The full list of steps, their expected last lines and their run times on an Apple M5 Max are in Table 4 of the paper and in `logs/`. Every success line is printed only after the assertions before it hold. The two lattice searches `"$PY" run.py span lattice.py pairs` and `... alternate` take about 11 and 17 minutes (662 s and 989 s) with 16 worker processes on an Apple M5 Max and are not part of the routine replay; they recompute every block and assert equality with the archived `span/*.counts` and `span/*.hits`; their logs are in `logs_full/`.

## What is not checked by code

The hypothesis (H): the cited statements of [AS] and [EMW]. The height comparisons and local estimates are proved on paper (Sections 3–5) and were checked by AI referees, not by a human expert.
