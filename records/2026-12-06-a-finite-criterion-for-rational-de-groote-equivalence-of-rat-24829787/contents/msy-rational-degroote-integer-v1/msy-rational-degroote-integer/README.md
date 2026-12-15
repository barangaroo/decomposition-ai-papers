# A finite criterion for rational De Groote equivalence of rational matrix multiplication schemes to integer schemes

Preprint, not peer reviewed. DOI: 10.5281/zenodo.24829787. Paper: `paper/msy-rational-degroote-integer.pdf` (source `.md` alongside).

**Main theorem (Theorem 1, proved on paper).** A rational matrix multiplication scheme of format <m,n,k>
with m = min(m,n,k) has an equivalent scheme with integer entries under De Groote actions with rational
matrices and rational scalars if and only if, at every prime p dividing a denominator, a finite integer
linear program in per-term scaling exponents is feasible. Its constraints are the p-adic integrality of the
characteristic-polynomial coefficients of closed-loop products O_{j1} P_{j2} Q_{j3} ... of length at most 2m-1.
Theorem 2 characterizes equivalence over rings of algebraic integers; Theorem 3 gives three <2,2,2> examples
separating rational, complex and algebraic-integer equivalence. Equivalence to Z under complex De Groote
actions is not decided here.

**Computational results (exact certificates, checked by the programs below).** Integer schemes recovered
from a scrambled Strassen <2,2,2;7> scheme and a scrambled <3,4,6;54> scheme; 3 of the 9 denominator primes
of a rational <4,4,4;48> scheme cleared and the other 6 certified unclearable; obstructions at every
denominator prime of six rational schemes, including Perminov's rational <4,4,8;95> scheme and the rational
<4,4,9;104> scheme of the FMM catalogue (smallest localization Z[1/30] for both). The original Strassen and <3,4,6;54> schemes behind the two scrambled examples are not in the archive; the certificate stores the scrambled schemes and their transformations.

## Contents

| Path | What it is |
|---|---|
| `paper/` | Paper (Markdown source and PDF) |
| `data/msy_certificates.json` | All certificates: Theorem 3 examples, transformations, obstruction monomials (no floats) |
| `data/schemes/` | Three of the seven source schemes: the author's two lifted schemes (`cal_*`) and Perminov's `perminov_4x4x8_m95_Q.json` (MIT; notice in `LICENSE_perminov_FastMatrixMultiplication.txt`) |
| `data/schemes/DOWNLOAD.md` | URLs, retrieval date and SHA-256 of the four FMM-catalogue files that are **not redistributed** (no licence stated) |
| `verify/verify_msy_certificates.py` | Exact verifier (Python standard library only) |
| `verify/cleanroom_verify_msy.py` | Second exact verifier, written separately, no shared code (standard library only) |
| `tools/msy_engine.py` | The heuristic search program that found the certificates. **Not needed for verification and not trusted**; needs NumPy and SciPy (floating-point LP/MILP) |
| `logs/` | Logs from a fresh unzip of this archive: without the catalogue files, and with them downloaded |

## How to verify

Requires Python 3 (tested with 3.9.6); no third-party packages. First download the four catalogue files
(network access needed):

```sh
cd data/schemes
for f in 2x4x5 3x3x6 4x4x4 4x4x9; do
  curl -LO https://fmm.univ-lille.fr/${f}_tensor.mpl.bz2; bunzip2 ${f}_tensor.mpl.bz2
done
cd ../..
python3 verify/verify_msy_certificates.py
python3 verify/cleanroom_verify_msy.py
```

Both programs check the SHA-256 of every source file against recorded values before using it.
Expected output with all files present: the first program prints one line per suite (Suites 1-4), six
`[TAMPER REJECTED]` lines, and ends with `ALL SUITES AND TAMPER TESTS PASSED (ZERO FLOATS).`; the second prints
four suite lines, ten `[TAMPER REJECTED]` lines and `CLEAN-ROOM MSY AUDIT COMPLETE`. Both exit with status 0.
Every suite line is printed only after `assert` statements on recomputed quantities; any failed check raises an
exception and a non-zero exit status.

Without the catalogue files, the Suite 4 entries that need them (`ref_2x4x5_R32_Q_alphaevolve`,
`ref_3x3x6_R40_Q_smirnov`, `ref_4x4x4_R48_Q_dps`, `fmm_4x4x9_R104_Q`: six of the ten prime obstructions) are
printed as `SKIPPED` and are **not verified**; everything else is checked, and both programs end with an
`INCOMPLETE` line and exit status 3. A catalogue file with a different SHA-256 makes verification fail.

Runtimes from a fresh unzip on an Apple M5 Max, Python 3.9.6, one thread, all files present:
about 2.5-3.0 s (first program) and 4.4-4.7 s (second program) wall time over three runs on 2026-12-04 and 2026-12-06 (without the catalogue files: 2.1-3.7 s and 2.8-4.4 s, exit status 3); other machines will differ (`logs/fresh_unzip_run.log`).

## What is and is not checked by code

Checked exactly: SHA-256 of every source file; the matrix multiplication identity of every source and scrambled
scheme; every stored transformation (integrality and remaining denominator primes of the result); every
obstruction (recomputed traces, index balance, p-adic valuations, negative total valuation); Examples 1-3 of
Theorem 3; corrupted certificates are rejected.

Not checked by code: Lemma 1 and Theorems 1-3 (proved on paper); completeness or running time of the decision
procedure of Theorem 1(c). The obstruction certificates rely only on the elementary direction (an integral
equivalent would make every balanced trace monomial an integer).

## Changes relative to the working copies

In the certificate file, the `source_file` entries are package-relative; the three catalogue-derived JSON
conversions were replaced by the original catalogue files (same schemes, same term order, checked), so those
entries now have `kind: maple`; the label of the <4,4,9;104> entry is `fmm_4x4x9_R104_Q`. Nothing else in the
certificate changed. Both verifiers were changed only to locate `data/` relative to their own directory, to check
source-file SHA-256 values, and to report entries whose third-party file is absent as SKIPPED with exit status 3.

Text and code were produced with substantial help from AI systems; the author directed the work.
