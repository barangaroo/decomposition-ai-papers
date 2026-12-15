# x² + y³ = z¹¹ and the signatures {2, 5, k}, {2, j, k}, conditional on two OpenAI preprints (14 December 2026)

Aditya Reddy Pullagurla (decomposition.ai), 16 December 2026. doi:10.5281/zenodo.25249813. Preprint, not peer reviewed. Continues doi:10.5281/zenodo.25246359.

## What this archive contains

Every result assumes Hypothesis (H): Theorems 2.1, 3.1, 3.3 and Lemmas 2.2, 2.4 of OpenAI, *Absolute spectral height inequalities on the projective line*, and Lemmas 3.1–3.3, 4.1, 4.2, 5.1–5.3, 6.3, 6.5, 7.2 of OpenAI, *Beal's conjecture and primes of order three* (both preprints of 14 December 2026, not peer reviewed, not checked here). "Solution" means a solution in pairwise coprime positive integers.

- **Theorem D.** $x^2 + y^3 = z^{11}$ has no solution. **Corollary D.1:** for $k \ge 7$ the only solutions of $x^2 + y^3 = z^k$ are $2213459^2 + 1414^3 = 65^7$, $15312283^2 + 9262^3 = 113^7$, $13^2 + 7^3 = 2^9$.
- **Theorem E.** For $k \ge 7$, none of $x^2 + y^5 = z^k$, $x^2 + z^k = y^5$, $y^5 + z^k = x^2$ has a solution. **Corollary E.1:** for $j, k \ge 4$ the only solutions of $x^2 + y^j = z^k$ in any arrangement are $2^5 + 7^2 = 3^4$ and $3^5 + 11^4 = 122^2$.
- **Theorem F.** No primitive positive sum $A + B = C$ has one $2$-full and two $7$-full terms.

| Path | Content |
|---|---|
| `paper/` | Markdown source, TikZ source of Figure 1, PDF. |
| `extensions/covers_ext/certify_ext.py` | Interval (`mpmath.iv`, 35 digits) and SymPy certification of the covers and height bounds; writes `certified_ext.json`. It also contains computations for results not claimed in the paper (keys `Target_4a_twists`, `Target_4c_CP`, `Target_3_Hall`). |
| `extensions/ext1_k11/` | 256-bit sieve for $x^2 + y^3 = z^{11}$ (Theorem D), cross-check, the five chunk logs of the full run; `indep_k11.c`/`indep_k11.py`, a separately written search with different filter moduli, run at $z = 700, 1821, 2000$ by `replay.sh quick` and at $z = 3000, 5053$ by `replay.sh full` (verbatim output for $z = 3000, 5053$ in `logs/indep_k11_extended.log`). |
| `extensions/ext2_25k/` | Sieve for $\{2, 5, k\}$ in all arrangements (Theorem E), cross-check, log. |
| `extensions/ext4b_full_sums/` | Search for $2$-full plus two $7$-full terms (Theorem F), cross-check, log. |
| `extensions/ext4a_twists/` | Search used only by a result not claimed in the paper; kept because `replay.sh` exercises it. |
| `extensions/verify_ext/` | Independent verifiers (`verify_covers_ext.py`, which uses `verify/exactlib.py`; `verify_ext4b_and_k11.py`) and `stress.py` (independent recomputations and mutation tests, including mutants of the Theorem D search code). |
| `verify/verify_covers.py` | Independent Rouché bound for the degree-24 cover (from doi:10.5281/zenodo.25246359), whose value `verify_covers_ext.py` uses; 2 to 4 minutes. |
| `extensions/replay_full_2026-12-16.log` | Second full run of 16 December 2026 with an earlier version of `replay.sh` (same C++ sources; older section labels and verifier wording, no independent-search step): every Theorem D chunk and the Theorem F search reproduced line by line. |
| `covers/certified_cutoffs.json` | The certified bounds of doi:10.5281/zenodo.25246359 used for Theorem F. |
| `extensions/replay.sh` | Rebuilds everything and replays every log. |
| `logs/` | Logs of the replay commands, run from a fresh unzip of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-16.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to replay

Requirements: Python 3.9 or later with `mpmath` and `sympy`; `clang++` with C++17 and `__int128` (tested on Apple clang, arm64). Assertions must be enabled; the Python scripts refuse `python -O`.

```bash
cd extensions && bash replay.sh quick     # 11 to 13 minutes on 18 cores
bash replay.sh full                        # adds Theorem D for z > 2000, Theorem F, independent search at z = 3000, 5053 (about 80 more minutes)
cd ../verify && python3 verify_covers.py   # 2 to 4 minutes
cd ../extensions/verify_ext && python3 stress.py
```

`replay.sh` ends with `=== ALL REPLAY CHECKS PASSED ===` only if every recorded log line is reproduced (wall-clock times excepted) and the certifier reproduces `certified_ext.json` exactly.

## What the checks do and do not cover

The programs check the polynomial identities, the interval inequalities behind each height bound, the numerical local losses, and the exhaustive searches. They do not check the paper's case analyses of the local bounds (Lemma 3.1(4) and Lemma 5.3 of doi:10.5281/zenodo.25246359), which are on paper, nor the OpenAI preprints. Nothing is formalized in a proof assistant. Machine paths in `logs/` are replaced by `<...>`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## Licence

Paper text: CC BY 4.0. Code: MIT (see `LICENSE`). No third-party code is included.
