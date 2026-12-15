# Bodies of constant width in $\mathbb{R}^4$: X-ray number $4$ and illumination number at most $8$ (computer-assisted)

This archive accompanies the preprint in `paper/`. It proves that every convex body $W \subset \mathbb{R}^4$ of constant width has X-ray number $X(W) = 4$ and illumination number $I(W) \le 8$, hence Hadwiger covering number $c(W) \le 8$. The previous bounds were $X(W) \le 6$ and $I(W) \le 12$ (Bezdek and Kiss, 2009). Preprint, not peer reviewed.

The proof combines a Lean 4 formalization, paper proofs, and three integer-arithmetic C99 certifiers. The Lean main theorem takes two statements as hypotheses: the cone inequality $p_8(C) < 2\tilde{\sigma}_3(C)$ (Theorem 2 of the paper) and the null-set statement $\mu_{\mathrm{SO}(4)}(B_0(W)) = 0$ (Proposition 3.3). Those two are proved on paper and by the C99 certifiers, not in Lean. Section 5 of the paper lists every step that is proved only on paper.

## Contents

- `paper/` — the paper (Markdown source and PDF).
- `reproduce.sh` — runs every check below in order and stops at the first failure.
- `cert/` — C99 certifiers. They use only 64- and 128-bit integer arithmetic with outward rounding, contain no `float` or `double`, include no `<math.h>` and link without `-lm`.
  - `certify_thin.c` — thin-slab bound for $h \in (0, 4/1000]$, $s \in [265/1000, 344/1000]$.
  - `certify_sep2.c` — contact-predicate bound $U_{\mathrm{2ct}}$ on $s \in [265/1000, 3/8]$ (43 bands).
  - `certify_slab.c` — conic-slab bound for the remaining part of $s \in [265/1000, 340/1000]$ (16 bands).
  - `test_mutations.sh` — scans sources and binaries for floating-point tokens and symbols, then checks that four corrupted versions of the certifiers fail.
- `lean/` — Lean 4 `v4.33.1` with Mathlib `v4.33.1`, source only.
  - `ConstantWidth4dX4Challenge.lean` — the 11 statements, using standard Mathlib definitions only (each proof is `sorry`).
  - `ConstantWidth4dX4Solution.lean` and `Solution/*.lean` — the proofs.
  - `scripts/check_clean.py` — checks that the solution files contain no `sorry`, `admit`, `axiom`, `native_decide`, `set_option` or metaprogramming.
- `logs/` — output of `reproduce.sh` run from a fresh unpacking of this archive.
- `LICENSE` — CC BY 4.0 for text, MIT for code.

## How to verify

Requirements: a C compiler with `unsigned __int128` (clang or gcc), POSIX threads, and `elan` for Lean. From the top folder of the archive:

```bash
bash reproduce.sh
```

The script does four things:

1. Compiles each certifier with `clang -O3 -Wall -Wextra -Werror` (adding `-pthread` for the two threaded ones) and runs it.
2. Runs the floating-point scan and the mutation tests.
3. Fetches the prebuilt Mathlib cache (`lake exe cache get`, network access needed the first time), builds the Lean project (`lake build ConstantWidth4dX4Challenge ConstantWidth4dX4Solution`) and runs `check_clean.py`.
4. Prints `#print axioms` for each of the 11 statements, then checks that each statement in the solution file has the same Lean kernel type as in the challenge file.

The last line is `ALL CHECKS COMPLETED WITH EXIT CODE 0.` Each certifier exits non-zero if any band, leaf or volume-conservation check fails.

## Expected output

On an Apple M5 Max (18 cores, 128 GiB, macOS, Apple clang 21.0.0), the full run took about 30 minutes; see `logs/` for the run included here.

- `certify_thin`: `C_thin(h0) * h0 <= 6125 / 1e6 < 10504 / 1e6 <= c_slab(s_min)`, under 0.1 s.
- `certify_sep2`: 43 contiguous bands on $[265/1000, 375/1000]$. All 27 bands in Regime C satisfy $U_{\mathrm{2ct}} < V_{\mathrm{lb}}^{(4)}$. Integer volume bookkeeping is exact on every band. About 18 minutes with 4 threads.
- `certify_slab`: all 16 Regime B bands certified, about 4–5 minutes with 4 threads.
- `test_mutations.sh`: no floating-point tokens or symbols, and 4 of 4 corrupted versions rejected.
- Lean:
  - The build completes (2,790 jobs). Each of the 11 challenge statements reports one `sorry` warning, as intended.
  - `check_clean.py` prints `CLEAN: 7 files, 3310 total lines, 3000 non-comment lines.`
  - Each of the 11 statements depends only on `[propext, Classical.choice, Quot.sound]`, and the last check prints `EXACT KERNEL EXPR MATCH: all 11 Challenge == Solution declarations verified.`

## What is and is not checked

- **What the certifiers do and do not check.** They evaluate the integral bounds of Sections 3.4–3.5 in exact outward-rounded integer arithmetic. They do not check the analytic reductions that lead to those bounds; those are proved in the paper.
- **Hand-copied inputs.** The thresholds $W_*$ in `certify_slab.c` are copied by hand from the `certify_sep2` output, rounded up by $10^{-4}$. $h_0 = 4/1000$ is set separately in `certify_thin.c` and `certify_slab.c`.
- **What Lean checks.** Lean checks the 11 statements in the challenge file. No program checks that the certified inequality is the same as the Lean hypothesis `hPosVol`.
- **Small margins.** Some certified bands pass by small margins; see Section 5 of the paper.
