# No spectral subset of F_13^3 has 91 elements, with Macaulay–apolarity compression for F_p^3 and structural restrictions at sizes 39 and 78

Preprint, not peer reviewed.
Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637.
Date: 2026-12-06. License: CC BY 4.0 (see LICENSE).

## Contents

- `paper/paper.md`, `paper/alg2-f13-fuglede-apolarity.pdf`: the manuscript (Theorems 1-4, proofs, verification, scope and limits, references).
- `run_all.sh`: runs all four verification layers from this directory.
- `generate_certs.py`: regenerates `certs/alg2_certificates.json` (exact integer arithmetic, no floating point).
- `verifier_v1_py.py`: Python standard-library verifier (checks every field of the certificate file; 14 mutation tests).
- `verifier_v2_cpp.cpp`: independent C++17 verifier (10 mutation tests).
- `lean/Alg2Lean.lean`, `lean/audit_axioms.lean`: ten integer and polynomial inequalities in core Lean 4 (v4.36.0, no Mathlib) and an axiom audit.
- `certs/alg2_certificates.json`: certificates produced by the generator and checked by both verifiers.
- `logs/`: logs of the runs described in `SELF_CHECK.md`.
- `SELF_CHECK.md`, `REFEREE.md`, `REFEREE_ROUND2.md`: self-check record and the two independent referee reports.

## Results (see the paper for exact statements and scope)

1. No subset of F_13^3 with 91 elements is spectral (computer-assisted).
2. For every prime p >= 5, a set in F_p^3 whose mixed moments vanish through degree D <= p - 3 satisfies a trace-isotropy bound and an apolarity bound rank Cat_s(F_{D+1}) <= H_E(s); for |E| = p(p+1)/2, D = p - 3 and p >= 13 this gives rank Cat_{(p-3)/2}(F_{p-2}) <= (3p - 11)/2.
3. Structural restrictions on a spectral pair of size 39 in F_13^3 (not contained in three parallel planes; at most 8 uniform normals on a projective line; a unique planar base when a line has 8; moments through degree 5 vanish).
4. All mixed moments through degree 7 vanish for a spectral pair of size 78 in F_13^3.

Cardinalities 39, 52, 65 and 78 in F_13^3 are not excluded.

## How to verify

Requires Python 3, a C++17 compiler (`c++`) and Lean 4 through elan (toolchain `leanprover/lean4:v4.36.0`, no Mathlib; the first `lake build` downloads the toolchain).

```bash
bash run_all.sh
```

Layers: (0) zero-float audit of the Python and C++ sources; (1) certificate generation, Python verifier and 14 mutation tests; (2) C++17 verifier with `-O3 -Wall -Wextra -Werror` and 10 mutation tests; (3) `lake build` and axiom audit of ten theorems. The script stops at the first failing assertion. Timings from the runs are in `SELF_CHECK.md`.

## What is and is not machine-checked

The two verifiers recompute every finite enumeration, rank and integer inequality cited in Theorems 1-4. The Lean file formalises only ten integer and polynomial inequalities, not the finite-field searches, Fourier orthogonality or Macaulay's 1927 theorem. The general arguments are written in prose.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
