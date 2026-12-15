import EFX4Lean.ChambersData

/-! ### `decide +kernel` Verification (`0 native_decide`, `0 sorryAx`) Across `m = 5 .. 10` -/

namespace EFX4Lean

theorem m5_diag_discordant_chamber_kernel_ok :
    checkConeProof 4 5 m5_diag_discordant_chamber_rows m5_diag_discordant_chamber_baseP m5_diag_discordant_chamber_baseQ m5_diag_discordant_chamber_proof = true := by
  decide +kernel

theorem m5_diag_discordant_chamber_exists_efx0 (V : Val 4 5) (hV : NonnegVal V)
    (hCone : ConeHolds V m5_diag_discordant_chamber_rows m5_diag_discordant_chamber_baseP m5_diag_discordant_chamber_baseQ) :
    ∃ A : Alloc 4 5, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m5_diag_discordant_chamber_rows m5_diag_discordant_chamber_proof m5_diag_discordant_chamber_baseP m5_diag_discordant_chamber_baseQ V hV hCone m5_diag_discordant_chamber_kernel_ok

theorem m6_diag_full_order_kernel_ok :
    checkConeProof 4 6 m6_diag_full_order_rows m6_diag_full_order_baseP m6_diag_full_order_baseQ m6_diag_full_order_proof = true := by
  decide +kernel

theorem m6_diag_full_order_exists_efx0 (V : Val 4 6) (hV : NonnegVal V)
    (hCone : ConeHolds V m6_diag_full_order_rows m6_diag_full_order_baseP m6_diag_full_order_baseQ) :
    ∃ A : Alloc 4 6, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m6_diag_full_order_rows m6_diag_full_order_proof m6_diag_full_order_baseP m6_diag_full_order_baseQ V hV hCone m6_diag_full_order_kernel_ok

theorem m6_diag_discordant_tail_kernel_ok :
    checkConeProof 4 6 m6_diag_discordant_tail_rows m6_diag_discordant_tail_baseP m6_diag_discordant_tail_baseQ m6_diag_discordant_tail_proof = true := by
  decide +kernel

theorem m6_diag_discordant_tail_exists_efx0 (V : Val 4 6) (hV : NonnegVal V)
    (hCone : ConeHolds V m6_diag_discordant_tail_rows m6_diag_discordant_tail_baseP m6_diag_discordant_tail_baseQ) :
    ∃ A : Alloc 4 6, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m6_diag_discordant_tail_rows m6_diag_discordant_tail_proof m6_diag_discordant_tail_baseP m6_diag_discordant_tail_baseQ V hV hCone m6_diag_discordant_tail_kernel_ok

theorem m7_diag_discordant_plateau_kernel_ok :
    checkConeProof 4 7 m7_diag_discordant_plateau_rows m7_diag_discordant_plateau_baseP m7_diag_discordant_plateau_baseQ m7_diag_discordant_plateau_proof = true := by
  decide +kernel

theorem m7_diag_discordant_plateau_exists_efx0 (V : Val 4 7) (hV : NonnegVal V)
    (hCone : ConeHolds V m7_diag_discordant_plateau_rows m7_diag_discordant_plateau_baseP m7_diag_discordant_plateau_baseQ) :
    ∃ A : Alloc 4 7, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m7_diag_discordant_plateau_rows m7_diag_discordant_plateau_proof m7_diag_discordant_plateau_baseP m7_diag_discordant_plateau_baseQ V hV hCone m7_diag_discordant_plateau_kernel_ok

theorem m7_champion_3mega_dust_kernel_ok :
    checkConeProof 4 7 m7_champion_3mega_dust_rows m7_champion_3mega_dust_baseP m7_champion_3mega_dust_baseQ m7_champion_3mega_dust_proof = true := by
  decide +kernel

theorem m7_champion_3mega_dust_exists_efx0 (V : Val 4 7) (hV : NonnegVal V)
    (hCone : ConeHolds V m7_champion_3mega_dust_rows m7_champion_3mega_dust_baseP m7_champion_3mega_dust_baseQ) :
    ∃ A : Alloc 4 7, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m7_champion_3mega_dust_rows m7_champion_3mega_dust_proof m7_champion_3mega_dust_baseP m7_champion_3mega_dust_baseQ V hV hCone m7_champion_3mega_dust_kernel_ok

theorem m8_diag_heavy_top_vA_kernel_ok :
    checkConeProof 4 8 m8_diag_heavy_top_vA_rows m8_diag_heavy_top_vA_baseP m8_diag_heavy_top_vA_baseQ m8_diag_heavy_top_vA_proof = true := by
  decide +kernel

theorem m8_diag_heavy_top_vA_exists_efx0 (V : Val 4 8) (hV : NonnegVal V)
    (hCone : ConeHolds V m8_diag_heavy_top_vA_rows m8_diag_heavy_top_vA_baseP m8_diag_heavy_top_vA_baseQ) :
    ∃ A : Alloc 4 8, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m8_diag_heavy_top_vA_rows m8_diag_heavy_top_vA_proof m8_diag_heavy_top_vA_baseP m8_diag_heavy_top_vA_baseQ V hV hCone m8_diag_heavy_top_vA_kernel_ok

theorem m8_diag_plateau_vB_kernel_ok :
    checkConeProof 4 8 m8_diag_plateau_vB_rows m8_diag_plateau_vB_baseP m8_diag_plateau_vB_baseQ m8_diag_plateau_vB_proof = true := by
  decide +kernel

theorem m8_diag_plateau_vB_exists_efx0 (V : Val 4 8) (hV : NonnegVal V)
    (hCone : ConeHolds V m8_diag_plateau_vB_rows m8_diag_plateau_vB_baseP m8_diag_plateau_vB_baseQ) :
    ∃ A : Alloc 4 8, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m8_diag_plateau_vB_rows m8_diag_plateau_vB_proof m8_diag_plateau_vB_baseP m8_diag_plateau_vB_baseQ V hV hCone m8_diag_plateau_vB_kernel_ok

theorem m8_champion_3mega_dust_kernel_ok :
    checkConeProof 4 8 m8_champion_3mega_dust_rows m8_champion_3mega_dust_baseP m8_champion_3mega_dust_baseQ m8_champion_3mega_dust_proof = true := by
  decide +kernel

theorem m8_champion_3mega_dust_exists_efx0 (V : Val 4 8) (hV : NonnegVal V)
    (hCone : ConeHolds V m8_champion_3mega_dust_rows m8_champion_3mega_dust_baseP m8_champion_3mega_dust_baseQ) :
    ∃ A : Alloc 4 8, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m8_champion_3mega_dust_rows m8_champion_3mega_dust_proof m8_champion_3mega_dust_baseP m8_champion_3mega_dust_baseQ V hV hCone m8_champion_3mega_dust_kernel_ok

theorem m9_diag_heavy_top_vA_kernel_ok :
    checkConeProof 4 9 m9_diag_heavy_top_vA_rows m9_diag_heavy_top_vA_baseP m9_diag_heavy_top_vA_baseQ m9_diag_heavy_top_vA_proof = true := by
  decide +kernel

theorem m9_diag_heavy_top_vA_exists_efx0 (V : Val 4 9) (hV : NonnegVal V)
    (hCone : ConeHolds V m9_diag_heavy_top_vA_rows m9_diag_heavy_top_vA_baseP m9_diag_heavy_top_vA_baseQ) :
    ∃ A : Alloc 4 9, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m9_diag_heavy_top_vA_rows m9_diag_heavy_top_vA_proof m9_diag_heavy_top_vA_baseP m9_diag_heavy_top_vA_baseQ V hV hCone m9_diag_heavy_top_vA_kernel_ok

theorem m9_diag_plateau_vB_kernel_ok :
    checkConeProof 4 9 m9_diag_plateau_vB_rows m9_diag_plateau_vB_baseP m9_diag_plateau_vB_baseQ m9_diag_plateau_vB_proof = true := by
  decide +kernel

theorem m9_diag_plateau_vB_exists_efx0 (V : Val 4 9) (hV : NonnegVal V)
    (hCone : ConeHolds V m9_diag_plateau_vB_rows m9_diag_plateau_vB_baseP m9_diag_plateau_vB_baseQ) :
    ∃ A : Alloc 4 9, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m9_diag_plateau_vB_rows m9_diag_plateau_vB_proof m9_diag_plateau_vB_baseP m9_diag_plateau_vB_baseQ V hV hCone m9_diag_plateau_vB_kernel_ok

theorem m9_champion_3mega_dust_kernel_ok :
    checkConeProof 4 9 m9_champion_3mega_dust_rows m9_champion_3mega_dust_baseP m9_champion_3mega_dust_baseQ m9_champion_3mega_dust_proof = true := by
  decide +kernel

theorem m9_champion_3mega_dust_exists_efx0 (V : Val 4 9) (hV : NonnegVal V)
    (hCone : ConeHolds V m9_champion_3mega_dust_rows m9_champion_3mega_dust_baseP m9_champion_3mega_dust_baseQ) :
    ∃ A : Alloc 4 9, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m9_champion_3mega_dust_rows m9_champion_3mega_dust_proof m9_champion_3mega_dust_baseP m9_champion_3mega_dust_baseQ V hV hCone m9_champion_3mega_dust_kernel_ok

theorem m10_diag_heavy_top_vA_kernel_ok :
    checkConeProof 4 10 m10_diag_heavy_top_vA_rows m10_diag_heavy_top_vA_baseP m10_diag_heavy_top_vA_baseQ m10_diag_heavy_top_vA_proof = true := by
  decide +kernel

theorem m10_diag_heavy_top_vA_exists_efx0 (V : Val 4 10) (hV : NonnegVal V)
    (hCone : ConeHolds V m10_diag_heavy_top_vA_rows m10_diag_heavy_top_vA_baseP m10_diag_heavy_top_vA_baseQ) :
    ∃ A : Alloc 4 10, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m10_diag_heavy_top_vA_rows m10_diag_heavy_top_vA_proof m10_diag_heavy_top_vA_baseP m10_diag_heavy_top_vA_baseQ V hV hCone m10_diag_heavy_top_vA_kernel_ok

theorem m10_diag_plateau_vB_kernel_ok :
    checkConeProof 4 10 m10_diag_plateau_vB_rows m10_diag_plateau_vB_baseP m10_diag_plateau_vB_baseQ m10_diag_plateau_vB_proof = true := by
  decide +kernel

theorem m10_diag_plateau_vB_exists_efx0 (V : Val 4 10) (hV : NonnegVal V)
    (hCone : ConeHolds V m10_diag_plateau_vB_rows m10_diag_plateau_vB_baseP m10_diag_plateau_vB_baseQ) :
    ∃ A : Alloc 4 10, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m10_diag_plateau_vB_rows m10_diag_plateau_vB_proof m10_diag_plateau_vB_baseP m10_diag_plateau_vB_baseQ V hV hCone m10_diag_plateau_vB_kernel_ok

theorem m10_champion_3mega_dust_kernel_ok :
    checkConeProof 4 10 m10_champion_3mega_dust_rows m10_champion_3mega_dust_baseP m10_champion_3mega_dust_baseQ m10_champion_3mega_dust_proof = true := by
  decide +kernel

theorem m10_champion_3mega_dust_exists_efx0 (V : Val 4 10) (hV : NonnegVal V)
    (hCone : ConeHolds V m10_champion_3mega_dust_rows m10_champion_3mega_dust_baseP m10_champion_3mega_dust_baseQ) :
    ∃ A : Alloc 4 10, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m10_champion_3mega_dust_rows m10_champion_3mega_dust_proof m10_champion_3mega_dust_baseP m10_champion_3mega_dust_baseQ V hV hCone m10_champion_3mega_dust_kernel_ok

theorem m10_diag_discordant_plateau_kernel_ok :
    checkConeProof 4 10 m10_diag_discordant_plateau_rows m10_diag_discordant_plateau_baseP m10_diag_discordant_plateau_baseQ m10_diag_discordant_plateau_proof = true := by
  decide +kernel

theorem m10_diag_discordant_plateau_exists_efx0 (V : Val 4 10) (hV : NonnegVal V)
    (hCone : ConeHolds V m10_diag_discordant_plateau_rows m10_diag_discordant_plateau_baseP m10_diag_discordant_plateau_baseQ) :
    ∃ A : Alloc 4 10, IsEFX0 V A :=
  exists_efx0_of_coneProof (by decide) m10_diag_discordant_plateau_rows m10_diag_discordant_plateau_proof m10_diag_discordant_plateau_baseP m10_diag_discordant_plateau_baseQ V hV hCone m10_diag_discordant_plateau_kernel_ok

/-! ### Kernel-Checked Tamper Rejections (`= false` via `decide +kernel`) -/

theorem tamper1_zero_strict_rejected :
    checkConeProof 4 10 m10_diag_plateau_vB_rows m10_diag_plateau_vB_baseP m10_diag_plateau_vB_baseQ
      tamper1_zero_strict_proof = false := by
  decide +kernel

theorem tamper2_bad_farkas_rejected :
    checkConeProof 4 10 m10_champion_3mega_dust_rows m10_champion_3mega_dust_baseP
      m10_champion_3mega_dust_baseQ tamper2_bad_farkas_proof = false := by
  decide +kernel

theorem tamper3_bad_alloc_rejected :
    checkConeProof 4 10 m10_diag_plateau_vB_rows m10_diag_plateau_vB_baseP m10_diag_plateau_vB_baseQ
      tamper3_bad_alloc_proof = false := by
  decide +kernel

theorem tamper4_bad_split_rejected :
    checkConeProof 4 9 m9_diag_plateau_vB_rows m9_diag_plateau_vB_baseP m9_diag_plateau_vB_baseQ
      tamper4_bad_split_proof = false := by
  decide +kernel

theorem tamper5_missing_witness_rejected :
    checkConeProof 4 10 m10_diag_heavy_top_vA_rows m10_diag_heavy_top_vA_baseP
      m10_diag_heavy_top_vA_baseQ tamper5_missing_witness_proof = false := by
  decide +kernel

end EFX4Lean
