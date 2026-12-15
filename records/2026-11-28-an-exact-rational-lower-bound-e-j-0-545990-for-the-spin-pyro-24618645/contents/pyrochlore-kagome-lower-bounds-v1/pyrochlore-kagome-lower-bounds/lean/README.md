# X82SpinBounds — Core-Lean 4 Formal Verification (`0 Mathlib`, `0 sorry`, `0 native_decide`)

This directory contains a standalone Lean 4 (`leanprover/lean4:v4.34.1`) package with zero external dependencies (Core Lean 4 `Init` only), zero `sorry`, and zero `native_decide`. Every computational certificate theorem is checked directly inside the Lean 4 C++ kernel via `by decide +kernel`.

## Modules

- `X82SpinBounds/Soundness.lean`: Formalizes integer quadratic forms `quadForm M x`, lower-triangular / rectangular integer Gram matrices, and fuel-bounded symmetric diagonally dominant peeling (`peelSdd`). Proves `quadForm_nonneg_of_checkCholeskySdd`: if `0 < q` and `q * M - Gram(L0)` passes `peelSdd`, then `0 ≤ quadForm M x` for all `x : List Int`.
- `X82SpinBounds/LatticeBound.lean`: Formalizes `ClusterCert`, global space-group pairing-orbit balance (`checkOrbitSums`), and the master bridge theorem `soundness_of_checkClusterCert`.
- `X82SpinBounds/KagomeCerts.lean`: Kernel-decided (`decide +kernel`) exact integer certificates for the 2D Kagome spin-$1/2$ Heisenberg antiferromagnet across every symmetry block:
  - 3-site Triangle (`e_0 / J >= -1/2`),
  - 5-site Bowtie (`e_0 / J >= -1/2`),
  - 12-site Star of David 4-body RDM-SDP (`e_0 / J >= -46453/100000 = -0.464530`, all 36 `SU(2) x D_6` blocks up to `52 x 52`),
  - plus negative tamper rejection (`tamper_kagome_psd_rejected`).
- `X82SpinBounds/PyrochloreCerts.lean`: Kernel-decided (`decide +kernel`) exact integer certificates for the 3D Pyrochlore spin-$1/2$ Heisenberg antiferromagnet:
  - 4-site Tetrahedron (`e_0 / J >= -3/4`, all 3/3 blocks),
  - 7-site Hourglass (`e_0 / J >= -9/16`, all 16/16 `SU(2) x D_{3d}` blocks, matching Kránitz & Penc, `arXiv:2601.07800`, Table I),
  - 18-site `Crown18*` 4-body RDM-SDP (`e_0 / J >= -54599/100000 = -0.545990 > -549832/1000000`, verifying the complete 29-term `Fd-3m` zero-sum orbit balance, strict rational inequality over Kránitz & Penc's `-0.549832(8) J`, and `137/232` blocks with `d_b <= 32`),
  - plus negative orbit-balance tamper rejection (`tamper_pyro_orbit_balance_rejected`).
- `audit_x82_axioms.lean`: Programmatic environment auditor confirming that all 20 exported theorems depend solely on `{propext, Classical.choice, Quot.sound}` (or `{}` / `{propext}`) with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `native_decide` constants.

## What this does not show

- The Lean package verifies the cleared-denominator integer positive-semidefiniteness (`0 <= quadForm M_b x`) and global orbit-sum identities (`orbitContributions.map sumListInt = targetOrbitSums`) directly; the microscopic spin-$1/2$ operator-to-matrix construction from lattice coordinates and all 232 blocks (`d_b <= 374`) of `Crown18*` are verified end-to-end by the dual clean-room verifiers `../verifier_v1_py.py` and `../verifier_v2_cpp.cpp`.
- Infinite-volume operator-algebraic limits ($N \to \infty$ $C^*$-algebra state extensions) are treated at the standard finite-cluster translation-invariance level rather than formalized inside Lean.

## How to verify

Run from this directory (`02_DISCOVERIES/campaigns/x82-pyrochlore-kagome-ldlt/lean/`):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build && lake env lean --run audit_x82_axioms.lean
```

Expected output ends with:
`=== ALL 20 TARGET THEOREMS VERIFIED: 0 sorry, 0 native_decide, STANDARD AXIOMS ONLY ===`
