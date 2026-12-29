# The minimum over local unitaries of the second stabilizer Rényi entropy of bipartite qubit states with equal Schmidt coefficients

Aditya Reddy Pullagurla, decomposition.ai, 29 December 2026. Archive [doi:10.5281/zenodo.25747806](https://doi.org/10.5281/zenodo.25747806).

For a pure state of two qubit registers of any sizes whose $R$ nonzero Schmidt coefficients are equal, the minimum second stabilizer Rényi entropy over local unitaries is $-\log_2(f(R)/R^4)$, with $f$ given by the binary recursion (1) of the paper. The minimizers are exactly the local Clifford images of $R^{-1/2}\sum_{i<R}|i,i\rangle$ up to phase. The paper is `paper/flat-qubit-schmidt-ranks.pdf`, with its source `paper/flat-qubit-schmidt-ranks.md`.

The proof uses three companion results, each with its own paper, proof and exact checks, in `companions/`:

| Folder | Companion | Used for |
|---|---|---|
| `companions/A-fourth-moment/` | [A] The sharp fourth Pauli moment of contractions | sharp bound (7) on the plane count and its equality case |
| `companions/B-flat-leading-block/` | [B] Optimal Schmidt pairing with a flat leading block | ranks just above a power of two, $0<t\le1/16$ |
| `companions/C-differences-of-powers/` | [C] Flat ranks that are differences of two powers of two | cube formula, Bell decomposition, stabilizer inverse, opposite-register argument |

Each companion folder keeps the files it was reviewed with: `PROOF.md`, a PDF, `RESULT.md`, `REPLAY.md`, `claims.json`, its verifiers, its own logs and a `SHA256SUMS` manifest for that folder.

## Setup

Start in the extracted directory containing this file and confirm the manifest.

```sh
shasum -a 256 -c SHA256SUMS
```

Linux systems can use `sha256sum -c SHA256SUMS`. The checks need Python 3.10 or newer with only the standard library, a C++17 compiler for `verify/cover.cpp` and a C++20 compiler for `verify/second/independent.cpp`, both supporting signed 128-bit integers and `-ftrapv`. Set `CXX` to choose the compiler for the second implementation. No check uses floating-point acceptance thresholds, a solver, a GPU or the internet.

## Verification of the main theorem

```sh
cd verify
python3 -B check.py --base
python3 -B rows.py
python3 -B check.py
sh second/replay.sh
python3 -B stress.py
```

Run without `-O` and with `PYTHONOPTIMIZE` unset. Any failed assertion, compiler error or nonzero exit means that run did not verify the result.

* `check.py --base` checks the direct prefix square and cube counts through rank 16, including rank three.
* `rows.py` checks the normalization of (9) and the six-test bound (9a) in exact Gaussian-integer arithmetic on prefix projections and three rotated non-prefix projections, and checks that the obsolete form of (9) fails at $F_9$ in dimension 16. `rows.py --mutate` must fail.
* `check.py` runs `rows.py` and the finite comparisons of Sections 4, 7 and 9 in `patterns.py`, then compiles `cover.cpp` and runs the five interval covers of Section 11 (Table 2 of the paper). It prints the leaves and depth of each mode and asserts the expected counts. Every leaf is eliminated by a proved inequality in exact integer arithmetic with outward rounding to multiples of $2^{-40}$. `check.py --mutate` weakens the final six-site coefficient and must fail on a seven-success pattern.
* `second/replay.sh` runs an implementation written independently from the mathematical argument, without access to the primary programs. `second/finite.py` checks the finite comparisons and the dual rows of (19). `second/independent.cpp` covers the same five domains with its own subdivision rule, mesh $2^{-35}$ and integer root bracketing, in 554514 leaves. The script also checks that the obsolete normalization of (9), a changed row of (19) and a changed narrow-interval bound all fail, and that disabled assertions are refused in both languages. Set `SANITIZE=1` for an additional run with the undefined-behavior sanitizer.
* `stress.py` reruns both implementations. It checks bound (18), on which the boxes incident on $s=0$ rely, exactly in rational arithmetic on the physical grids $1/16$ to $1/256$ (16158 cases), and checks that the coefficient 85 in place of 84 is rejected. It also enumerates all 65536 subsets of $\mathbb F_2^4$ and checks the equality characterization against 7224 separately generated affine images of prefixes. It forces a refusal at zero subdivision depth and checks that both mutations and optimized runs are rejected.

## Verification of the companions

In each companion folder, run the commands listed under `replay` in its `claims.json`, for example:

```sh
cd companions/A-fourth-moment && python3 -B split.py && python3 -B algebra.py && python3 -B blocks.py \
  && python3 -B operators.py && python3 -B stability.py && python3 -B contrast.py && python3 -B stress.py
```

Each companion's `REPLAY.md` describes its checks. The outputs recorded from a fresh extraction of this archive, for the main theorem and all companions, are in `logs/`.

## Files

| Path | Contents |
|---|---|
| `paper/` | Paper (PDF and Markdown source), TeX template and build script |
| `paper/figures/` | Figure 1 and its drawing source |
| `verify/` | Primary checks: `check.py`, `rows.py`, `patterns.py`, `cover.cpp`, `stress.py` |
| `verify/second/` | Independent implementation: `finite.py`, `independent.cpp`, `replay.sh` |
| `companions/` | Companions A, B and C |
| `logs/` | Outputs recorded from fresh extraction |
| `PRIOR_WORK_SWEEP_2026-12-29.md` | Dated literature comparison |
| `LICENSE` | MIT for code, CC BY 4.0 for text |

To rebuild the paper use `bash paper/build.sh` with Pandoc 3.14 and Tectonic. Redrawing Figure 1 with `python3 paper/figures/figure.py` requires matplotlib. Typesetting is independent of verification.
