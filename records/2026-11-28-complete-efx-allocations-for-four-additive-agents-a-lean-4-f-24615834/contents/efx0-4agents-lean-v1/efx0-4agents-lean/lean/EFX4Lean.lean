import EFX4Lean.Basic
import EFX4Lean.Reductions
import EFX4Lean.FarkasKernel
import EFX4Lean.ChambersData
import EFX4Lean.ChambersCheck
import EFX4Lean.CompleteM6
import EFX4Lean.CompleteM7

/-!
# `EFX4Lean`: Zero-Mathlib Core-Lean `4.34.1` Package for 4-Agent Additive `EFX_0` (`X-76`)

Top-level umbrella module exporting:
1. **`EFX4Lean.Basic`:** Strong `IsEFX0` vs `IsEFXPlus`, allocation-level separation
   (`efxPlus_strictly_weaker_than_efx0`), finite binary perturbation `2^m V + 2^g`, universal
   existence equivalence (`forall_exists_efx0_iff_forall_exists_efxPlus`), row scaling & rationals.
2. **`EFX4Lean.Reductions`:** Zero-good padding (`exists_efx0_of_le_goods`), all-zero row
   elimination, $S_n$ symmetry, universal `m ≤ n + 1` existence (`exists_efx0_m_le_n_plus_1`),
   and `arXiv:2608.08590` Hand Layer Lemma L1 (`four_distinct_favorites_efx0_le_9`).
3. **`EFX4Lean.FarkasKernel` & `ChambersCheck`:** `BTree` Motzkin–Farkas cone emptiness
   (`farkas_empty_sound`) and `ConeProof` soundness (`exists_efx0_of_coneProof`), plus 15
   `decide +kernel`-verified polyhedral chambers across `m = 5 .. 10` (639 splits, 297 witnesses,
   357 Farkas leaves) and 5 kernel-checked tamper rejections.
4. **`EFX4Lean.CompleteM6` & `CompleteM7`:** Unconditional complete 4-agent `EFX_0` existence for
   all `m ≤ 6` (`exists_complete_efx0_4agents_m_le_6`) and all `m ≤ 7`
   (`exists_complete_efx0_4agents_m_le_7`, `exists_complete_efx0_4agents_rat_m_le_7`), plus
   concrete `m = 10` extremal `#EFX_0 = 4 / 1,048,576` witness checks below.
-/

namespace EFX4Lean

/-- Extremal strictly-positive `4 × 10` valuation matrix achieving the sharp minimum survivor floor
`#EFX_0(V) = 4` out of `4^{10} = 1,048,576` complete allocations (`certs/x76_efx_certs.json`). -/
def extremalPosVal4x10 : Val 4 10 := fun i g ↦
  match i.val, g.val with
  | 0, 0 => 553 | 0, 1 => 661 | 0, 2 => 974 | 0, 3 => 84  | 0, 4 => 124
  | 0, 5 => 33  | 0, 6 => 143 | 0, 7 => 73  | 0, 8 => 102 | 0, _ => 61
  | 1, 0 => 789 | 1, 1 => 531 | 1, 2 => 684 | 1, 3 => 95  | 1, 4 => 6
  | 1, 5 => 82  | 1, 6 => 80  | 1, 7 => 18  | 1, 8 => 20  | 1, _ => 99
  | 2, 0 => 361 | 2, 1 => 679 | 2, 2 => 253 | 2, 3 => 58  | 2, 4 => 112
  | 2, 5 => 87  | 2, 6 => 48  | 2, 7 => 47  | 2, 8 => 222 | 2, _ => 83
  | _, 0 => 693 | _, 1 => 661 | _, 2 => 669 | _, 3 => 115 | _, 4 => 2
  | _, 5 => 67  | _, 6 => 55  | _, 7 => 195 | _, 8 => 140 | _, _ => 128

def extremalPosAlloc4x10_0 : Alloc 4 10 :=
  decodeAlloc 4 (by decide) [1, 2, 0, 3, 0, 3, 3, 3, 3, 3]

def extremalPosAlloc4x10_1 : Alloc 4 10 :=
  decodeAlloc 4 (by decide) [1, 2, 0, 3, 1, 3, 3, 3, 3, 3]

def extremalPosAlloc4x10_2 : Alloc 4 10 :=
  decodeAlloc 4 (by decide) [1, 2, 0, 3, 2, 3, 3, 3, 3, 3]

def extremalPosAlloc4x10_3 : Alloc 4 10 :=
  decodeAlloc 4 (by decide) [1, 2, 0, 3, 3, 3, 3, 3, 3, 3]

theorem extremalPos4x10_four_survivors_kernel_ok :
    (checkEFX0Bool extremalPosVal4x10 extremalPosAlloc4x10_0 &&
     checkEFX0Bool extremalPosVal4x10 extremalPosAlloc4x10_1 &&
     checkEFX0Bool extremalPosVal4x10 extremalPosAlloc4x10_2 &&
     checkEFX0Bool extremalPosVal4x10 extremalPosAlloc4x10_3) = true := by
  decide +kernel

end EFX4Lean
