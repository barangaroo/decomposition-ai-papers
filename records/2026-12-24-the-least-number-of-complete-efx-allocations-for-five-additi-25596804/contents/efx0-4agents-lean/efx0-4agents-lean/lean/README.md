# `EFX4Lean`: Zero-Mathlib Core-Lean `4.34.1` Formalization

Standalone Core-Lean (`leanprover/lean4:v4.34.1`) package with zero external dependencies (zero Mathlib), `0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, and `0 Lean.trustCompiler`.

## Module Map

| File | Role | Main Theorems |
|---|---|---|
| `EFX4Lean/Basic.lean` | Additive valuations `Val n m`, complete allocations `Alloc n m`, `IsEFX0` vs `IsEFXPlus`, `2^m V + 2^g` perturbation, row scaling, `RatVal n m` | `efxPlus_strictly_weaker_than_efx0`, `perturbedVal_pos`, `perturbedVal_nondegenerate`, `isEFX0_of_perturbed`, `forall_exists_efx0_iff_forall_exists_efxPlus`, `isEFX0_scaleRows_iff` |
| `EFX4Lean/Reductions.lean` | Zero-good padding (`m ≤ M`), all-zero row elimination, $S_n$ equivariance, universal `m ≤ n + 1`, and `arXiv:2608.08590` Lemma L1 (`m ≤ 9`) | `exists_efx0_of_le_goods`, `isEFX0_of_replaceZeroRows`, `isEFX0_relabelAgents`, `exists_efx0_m_le_n_plus_1`, `four_distinct_favorites_efx0_m9`, `four_distinct_favorites_efx0_le_9` |
| `EFX4Lean/FarkasKernel.lean` | `BTree` linear-form lookup table, Motzkin–Farkas cone emptiness, `ConeProof` verifier & soundness, shard composition | `farkas_empty_sound`, `allocWitness_sound`, `checkConeProof_split_stitch`, `exists_efx0_of_coneProof` |
| `EFX4Lean/ChambersData.lean` | Pure-integer `BTree` & `ConeProof` data for 15 chambers (`m = 5 .. 10`, 639 splits, 297 witnesses, 357 Farkas leaves) + 5 tampers | Data definitions |
| `EFX4Lean/ChambersCheck.lean` | Kernel boolean evaluation (`decide +kernel`) of all 15 chambers and 5 tamper rejections | `m10_champion_3mega_dust_kernel_ok`, `m10_champion_3mega_dust_exists_efx0`, `tamper1_zero_strict_rejected` .. `tamper5_missing_witness_rejected` |
| `EFX4Lean/CompleteM6.lean` | Partial allocations `PAlloc m`, minimum preferred sets `mpsOpt`, champion graph, `extractCycle4`, lexicographic termination `lexScore`, unconditional `m ≤ 6` | `checkAllEndomaps4_ok`, `complete_efx0_of_lex_progress`, `exists_complete_efx0_4agents_m_le_6` |
| `EFX4Lean/CompleteM7.lean` | Mahara's two-champion-edge lexicographic progress theorem (`m = 7`) + `m ≤ 7` integer and rational corollaries | `checkClassifyTwoChampAll_ok`, `exists_complete_efx0_4agents_m7`, `exists_complete_efx0_4agents_m_le_7`, `clearRatVal_mul_den`, `exists_complete_efx0_4agents_rat_m_le_7` |
| `EFX4Lean.lean` | Umbrella module + check that the four listed allocations of one concrete `m = 10` profile are `EFX_0` (the count of exactly 4 out of 1,048,576 allocations is checked by the Python counters, not in Lean) | `extremalPos4x10_four_survivors_kernel_ok` |
| `audit_axioms.lean` | Recursive environment & trust-graph auditor over all 46 exported theorems | Executable check (`exit 0`) |

## How to Build and Audit

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake build
lake env lean --run audit_axioms.lean
```

Every `*_kernel_ok` and `tamper*_rejected` theorem has axiom list `[]` (empty), and every remaining theorem depends at most on standard Lean axioms `[Classical.choice, Quot.sound, propext]` (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
