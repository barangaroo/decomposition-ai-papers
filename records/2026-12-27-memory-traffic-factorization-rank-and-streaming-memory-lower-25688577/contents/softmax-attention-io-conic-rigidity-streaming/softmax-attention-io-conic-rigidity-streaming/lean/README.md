# Lean 4.37 Side-Lemmas (`LabWorkspace.AttentionBounds.*`)

Toolchain: `leanprover/lean4:v4.37.0` with Mathlib revision `d9b52be35d67acc443d5524b8c8766ce6c777716`.

`LabWorkspace` is the historical name of the Lean workspace in which these modules were written; it is kept in the module paths and namespaces and has no mathematical meaning.

## Scope

These modules check finite arithmetic and algebraic side-lemmas used in 13 of the 21 proofs of `paper/manuscript.tex`; no lower bound is formalized. Every lower-bound argument, asymptotic reduction and upstream-dependent step is proved on paper only. The two lemmas `core_part2_theorem2_2C2_rank_floor` and `core_part2_theorem2_2C2_guard_necessary` (and the `thm_II2C2_*` lemmas of `Part2_ConicSeparation.lean` behind them) were written for an earlier statement that the paper has withdrawn; no proof in the paper uses them, and their names are kept so that the audited declarations are unchanged. In particular, `core_part3_theorem3_1B_streaming_epochs` takes the per-epoch success bound (at most 1/4, hypothesis `hfast`) as an assumption and checks only the averaging step and the numerical union bound. Section 6.2 and Table 7 of the paper list, statement by statement, what is checked in Lean and what is not.

## Audit Summary (`lean_audit_receipt.json`, `axioms.log`)

- **Modules (5):** `Core`, `Part1_AnalyticJet`, `Part2_ConicSeparation`, `Part3_ApproxRigidity`, `Part4_StreamingPrecision`.
- **Serialized declarations:** `469` total (`396` theorems, `70` definitions, `1` inductive, `1` constructor, `1` recursor), including `7` private helpers; `0` violations.
- **Escape hatches:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` paper-claim hypothesis structures.
- **Axioms (`axioms.log`):** `221/221` public theorems across all 5 modules checked (`106` Part 1 + `31` Part 2 + `33` Part 3 + `32` Part 4 + `19` Core = `221`; `185` strictly within `{propext, Classical.choice, Quot.sound}` plus `36` axiom-free; `0` disallowed axioms).
- **Lean mutation controls (2/2 killed):**
  1. `Part1_AnalyticJet.lean` `thm_I1_crossover_ge_103` (`103 <= d` mutated to `100 <= d`): rejected (`exit 1`; refuted by `thm_I1_crossover_d100_lt`).
  2. `Part4_StreamingPrecision.lean` `theorem4_3_spherical_cap_rational_ineq` (`<` mutated to `>`): rejected (`exit 1`).

## How to Rebuild Locally

```bash
cd lean
lake exe cache get
lake build LabWorkspace.AttentionBounds.Core
lake env lean LabWorkspace/AttentionBounds/Core.lean
```

## SHA-256 Digests

| File | Archive SHA-256 | Notes |
|---|---|---|
| `LabWorkspace/AttentionBounds/Core.lean` | `7f5105b3db2bd84c6455f96b517eb95de9a9b86475b54d30fbf1b514b45781a1` | Identical to the workspace source; revision 9 renamed the top-level bundle theorem to `attention_bounds_core_bundle` (statement and proof unchanged) and the heading comment above it; `lake build LabWorkspace.AttentionBounds.Core` was rerun with no errors, `#print axioms` for all 221 public theorems gives the previous `axioms.log` with only that name changed, and the audit receipt is unchanged (earlier SHA-256 `2a6339ca2724fa90d4bacedf942bdd98275072672f73d2f16ae23f97c7b71501`) |
| `LabWorkspace/AttentionBounds/Part1_AnalyticJet.lean` | `2d53db766142e4c609a897a0cd1b60ab6b89a6eaba67d296dbd5ef909e366064` | Identical to the workspace source; revision 4 changed only documentation comments (obsolete labels of a withdrawn statement and stale file references), `lake build LabWorkspace.AttentionBounds.Core` was rerun with no errors, no code line changed, and `#print axioms` for all 221 public theorems reproduces `axioms.log` exactly |
| `LabWorkspace/AttentionBounds/Part2_ConicSeparation.lean` | `8e471ca1d923348b69b761a4cf1a8962343b568251d45d35c8c67dd1b7286453` | Identical to the workspace source; revision 4 changed only documentation comments (obsolete labels of a withdrawn statement and stale file references), `lake build LabWorkspace.AttentionBounds.Core` was rerun with no errors, no code line changed, and `#print axioms` for all 221 public theorems reproduces `axioms.log` exactly |
| `LabWorkspace/AttentionBounds/Part3_ApproxRigidity.lean` | `cc16ef0c59636f9c8c6ec4c47d5258008fcced93d8e7b664336d2cc2076d2df1` | Identical to the workspace source; revision 4 changed only documentation comments (obsolete labels of a withdrawn statement and stale file references), `lake build LabWorkspace.AttentionBounds.Core` was rerun with no errors, no code line changed, and `#print axioms` for all 221 public theorems reproduces `axioms.log` exactly |
| `LabWorkspace/AttentionBounds/Part4_StreamingPrecision.lean` | `67ba198b5e621200b33e7e3b52348d00f7785c7006a2c91c6787a8b3101a1967` | Identical to the workspace source; revision 4 changed only documentation comments (obsolete labels of a withdrawn statement and stale file references), `lake build LabWorkspace.AttentionBounds.Core` was rerun with no errors, no code line changed, and `#print axioms` for all 221 public theorems reproduces `axioms.log` exactly |
| `axioms.log` | `81a8c6d0aecfb7edd09b39c417a2b167a19dea106fb840c7cc5f7e2ef810ed1e` | Full `#print axioms` output (copied to `logs/axioms.log`); regenerated in revision 9 after the rename above |
| `lean_audit_receipt.json` | `da9ba496112081aa36a148b550e5a8b5b534ff8f6c2c605ad3ca92f8871121a0` | All-owned serialized declaration audit receipt |
| `lake-manifest.json` | `6d4f7ae3f303a3faf90bc269119220fa3087062fadfae7f60dbf405eec7521b3` | Pinned transitive Mathlib dependency manifest |
