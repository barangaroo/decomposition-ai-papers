# Faisal's one-copy certificate for NPT bound entanglement: an exact check, a further Werner state in dimension 8, and no covariant certificate in dimensions 3 to 7

Paper, certificates and verifiers for the note of the same name (A. R. Pullagurla, 2026).

## Background

I. Faisal (arXiv:2611.34921v1, 24 November 2026) announced a proof that the Werner state
(23 I − 3 SWAP)/1448 on C^8 ⊗ C^8 has a negative partial transpose (NPT) and is bound
entangled. The proof reduces the claim to a finite object on one copy: completely positive
maps L, M and a Hermitian matrix Q on (C^8)^{⊗4} with

    J + Q ⪰ 0,   J − Q ⪰ 0,   Q^{Γ_in} ⪰ 0,   (J − Q)(|u⟩ ⊗ I) = 0,

where J is the Choi matrix of L ⊗ M. We call (L, M, Q) a one-copy certificate.

## Results

- **Theorem 3 (exact check).** Faisal's (L, M, Q) satisfies the four conditions exactly.
- **Theorem 4 (a further state).** L(X) = 161 tr(X) I − 100 X^T, M(X) = tr(X) I + 2X and an
  explicit Q with 24 integer coefficients form a one-copy certificate for
  (151 I − 20 SWAP)/9504, the Werner state with α = −20/151 < −3/23.
- **Corollary 5 (conditional).** If Lemmas 4–6 of Faisal's paper are correct, every Werner
  state ∝ I + α·SWAP on C^8 ⊗ C^8 with −20/151 ≤ α < −1/8 is NPT and bound entangled.
- **Theorem 7 (no certificate below dimension 8).** For D = 3, …, 7 there is no one-copy
  certificate with unitarily covariant maps L, M for a Werner state with α ≤ −1/D.

## What this paper does not show

Theorems 3, 4 and 7 are finite statements about rational matrices. Their proofs are in
`paper/main.pdf`; the computations are the certificates in `data/`, checked by a Python
verifier and a C++ port of it. The port repeats the same construction in another language, so
the two are not independent checks of each other.
Corollary 5 rests on Faisal's Lemmas 4–6, a single-author first version that, as far as we
know, has not been refereed; we did not verify those lemmas independently. Theorem 7 concerns
this construction only. It does not say whether NPT bound entangled states exist in
dimensions 3 to 7, and it does not cover other maps or certificates on several copies. The
remark that α = −20/151 is close to the limit of the family is numerical only. This note has
not been refereed.

## Files

| Path | Contents |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `data/exact_certificates_f2.json` | The 24 integers of Theorem 4 and 13 infeasibility certificates for Theorem 7 (integers and [numerator, denominator] pairs; no decimals) |
| `verify/verifier_v1_py.py` | Verifier V1: Python, integers and `fractions` only |
| `verify/verifier_v2_cpp.cpp` | Verifier V2: a C++20 port of V1 with its own big-integer and rational types (same construction, not an independent derivation) |
| `verify/run_verify.sh` | One command that runs both |
| `logs/run_verify.log` | Log of our run of `run_verify.sh` on this archive |

## How to verify

    ./verify/run_verify.sh

Needs `python3` (standard library only) and a C++20 compiler. Expected last line:
`== ALL CHECKS PASSED ==`. Measured runtime: 60 seconds on an Apple M5 Max. Each verifier
prints five lines:

- Suite 1: Theorem 3. Suite 2: Theorem 4. Suite 3: Theorem 7.
- Suite 5: eight deliberately corrupted inputs, each of which must be rejected.
- Suite 4 checks constructions for a different problem (channels related to the PPT-squared
  conjecture). They are not claimed or discussed in this note; the suite is left in so that
  the verifiers are the files that were actually run.

## AI disclosure

The certificates were found by computer search, and the programs and the paper were produced
with substantial help from AI assistants, including Claude (Anthropic) and Gemini (Google).
The claims rest on the exact certificates and the written proofs.

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
