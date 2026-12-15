# Bodies of constant width in R^3 can be illuminated by four directions

Computer-assisted proof. It is posted as a preprint that has not been peer reviewed, and independent checking is welcome.

**Theorem.** Every convex body of constant width in R^3 is illuminated by four directions. So its illumination
number and its Hadwiger covering number are both 4.

The proof (paper/constant-width-3d-illumination.pdf) has two branches. Each branch depends on a finite check done by
an exact integer-interval C program:

| Branch | Program | What it certifies |
|---|---|---|
| A (normal cones of diameter at most delta_0 = 2 arcsin(105/233)) | `verify/certify_branch_a.c` | 4 pi p_4(C) < 2 sigma(C) over the 4-parameter box R_A (Lemma A3) |
| B (some normal cone has diameter at least delta_0) | `verify/certify_branch_b.c` + `verify/branch_b_witnesses.txt` | one integer direction quadruple per outer leaf illuminates every boundary point (Lemma B2) |

Both programs use only `int64_t`, `__int128` and a 256-bit integer type built from two `__int128` values. They use no
`float`, no `double`, no `math.h` and no libm. They do not need `-lm`.

## How to verify

Requirements: a C compiler that supports `__int128` (clang or gcc) and POSIX threads. Python 3 is optional.

```sh
cd verify
clang -O3 -Wall -Wextra -Werror -pthread certify_branch_a.c -o certify_branch_a
clang -O3 -Wall -Wextra -Werror -pthread certify_branch_b.c -o certify_branch_b
./certify_branch_b 16 branch_b_witnesses.txt     # Branch B
./certify_branch_a 16                            # Branch A
```

The argument `16` is the thread count. Expected output and runtimes come from our runs on an Apple M5 Max (18 cores,
macOS, Apple clang 21.0.0) with 16 threads:

- Branch B: `Outer body boxes certified: 2696`, `Outer FAILURES: 0`, inner 6D leaves 44093231 infeasible + 54154105 type 1
  + 45 type 2, `Outer 3D Volume conserved: EXACT TRUE`, `BRANCH B STATUS: VERIFIED PASS ...`. Wall time 368.0 s
  (run from a fresh unzip of this archive, `logs/branch_b_run_from_zip.log`).
- Branch A: `Infeasible killed: 7342`, `Thin-strip killed: 460`, `Pass (3-param): 28855`, `Pass (4-param): 49081`,
  `FAILURES: 0`, `Volume conserved: EXACT TRUE`, `BRANCH A STATUS: VERIFIED PASS ...`. Wall time 1227.7 s
  (`logs/branch_a_run.log`; this run used a source that differs from `verify/certify_branch_a.c` only in comments,
  and `clang -O3 -S` gives identical assembly for both).

The full logs are in `logs/`, with local absolute paths removed.

Optional: `python3 verify/verify_c4.py --threads 16` rechecks the rational identities of Lemma B1 exactly with Python
`fractions`. It also checks both sources for floating-point tokens, compiles both programs and runs them. It takes
about 25 minutes.

**Not part of the proof:** `verify/empirical_c4.py` (needs numpy) is a floating-point sanity check. It tests five
explicit bodies of constant width and random spherical sets.

## How the Branch B certificate works

`branch_b_witnesses.txt` stores only the outer level: a preorder binary-split tree over the 3D box Q_root with 2,725
leaves. Each leaf is either `I` (no admissible body) or `C` followed by 12 integers, which are four direction vectors.
The inner 6D subdivision, about 98 million leaves, is **not** stored. `certify_branch_b.c` searches it again from
scratch at verification time and checks every inner leaf with the certificates of Lemma B2. It also checks exact
volume conservation at both levels. `verify/gen_branch_b_witnesses.c` is the untrusted program that produced the
outer tree. It is included for reference and is not needed for verification.

## Change relative to the version the referee checked

In `certify_branch_a.c`, `eval_polar_cell_one` (lines 906-919) now computes the angular half-width of a polar cell
as `max(|pm - p0|, |p1 - pm|)` after the midpoint clamp. If a cell is wider than pi/2, the program now aborts. The old
version used `ceil((p1 - p0)/2)` and capped the value at pi/2. Branch A was rerun with the changed program, and the
results are in `logs/branch_a_run.log`. Other changes to the sources affect comments only.

## Layout

- `paper/`: paper (Markdown source and PDF)
- `verify/`: both certifiers, the Branch B witness file, the witness generator, `verify_c4.py`, `empirical_c4.py`
- `logs/`: run logs
- `LICENSE`: CC BY 4.0 for the text, MIT for the code

Text and code were produced with substantial help from AI systems. The author directed the work. Specialists have not
reviewed the proof.
