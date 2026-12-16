import Solution.Parallel.Theorems
import Solution.Decoupled.FailureProb

/-!
# Sharpened Unlimited-Randomness Failure-Probability Lower Bounds for Parallel Structures (Theorem 9(d))

Formalizes Section 10.4–10.5 (Theorem 9(d)) of `PROOF.md`, combining Theorem 8 (key-universe
restriction + outer-measure finite union bound over an arbitrary probability space `(Ω, μ)`
with unlimited randomness `R = ∞`) with Proposition 10.1(2) (parallel Delta-Replay):

1. `restrictKeysParIOStructure`, `parLastInsertCellChanges`: key-universe restriction and
   per-insertion external block-change count for `ParMembershipStructure`.
2. `thm9d_unlimited_randomness_par_per_op_failure`: master unlimited-randomness per-operation
   failure lower bound `γ ≥ (1 / 3) * 2 ^ (-(u₀ * (M + 1)))` for any round-width profile `ws`.
3. `thm9d_two_probe_parallel_collapse`: sharp 2-probe parallel (`ws = [2]`, e.g., Cuckoo hashing)
   collapse `γ ≥ 2 ^ (-(log₂ N) ^ (parDepthExp [2] + 2))` where `parDepthExp [2] = 4201`
   (sharpening adaptive `depthExp 2 + 2 = 25061` to `4203`).
4. `thm9d_polylog_long_keys_par_collapse`: arbitrary fixed `ws` (`ws.sum ≥ 1`) long-key
   polylog-cell collapse `γ ≥ 2 ^ (-(log₂ N) ^ (max 1 a * parDepthExp ws + 2))` with
   single-exponential `parDepthExp [d] ≤ (256 * (d + 1)) ^ (d + 2)`.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled
open MeasureTheory
open scoped Classical

/-! ## 1. Key-Universe Restriction & Per-Operation Helpers for `ParMembershipStructure` -/

/-- Restrict a `(u, bCell, S, M_ram)` parallel membership structure to `Fin (2 ^ u₀)` (`u₀ ≤ u`). -/
def restrictKeysParIOStructure {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : ParMembershipStructure u bCell S M_ram) :
    ParMembershipStructure u₀ bCell S M_ram where
  tree c σ := D.tree c (mapOp hu σ)

private lemma par_applyOp_mapOp {u₀ u : ℕ} (hu : u₀ ≤ u) (X : Finset (Fin (2 ^ u₀))) (σ : Op u₀) :
    applyOp (X.map (embedKey hu)) (mapOp hu σ) = (applyOp X σ).map (embedKey hu) := by
  cases σ with
  | insert x =>
      ext y; simp only [applyOp, mapOp, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, rfl | ha, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, rfl⟩
  | delete x =>
      ext y; simp only [applyOp, mapOp, Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hne (by subst h; rfl), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h => hne ((embedKey hu).injective h), a, ha, rfl⟩
  | lookup x => rfl

theorem execParIOSeqFrom_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀)) :
    let r0 := execParIOSeqFrom (restrictKeysParIOStructure hu D) M c X seq
    let r1 := execParIOSeqFrom D M c (X.map (embedKey hu)) (seq.map (mapOp hu))
    r0.1 = r1.1 ∧ r0.2.1 = r1.2.1 ∧ r0.2.2.1.map (embedKey hu) = r1.2.2.1 ∧
      r0.2.2.2.1 = r1.2.2.2.1 ∧ r0.2.2.2.2 = r1.2.2.2.2 := by
  induction seq generalizing M c X with
  | nil => simp [execParIOSeqFrom]
  | cons σ rest ih =>
      have hih := ih (execParIOTree M (D.tree c (mapOp hu σ))).1
        (execParIOTree M (D.tree c (mapOp hu σ))).2.1 (applyOp X σ)
      simp only [List.map_cons, execParIOSeqFrom]
      have htree : (restrictKeysParIOStructure hu D).tree c σ = D.tree c (mapOp hu σ) := rfl
      rw [htree, par_applyOp_mapOp hu X σ]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hih
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · rw [h4]; cases σ <;> simp [mapOp]
      · rw [h5]

theorem parIOCellChangesFrom_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (seq : List (Op u₀)) :
    parIOCellChangesFrom (restrictKeysParIOStructure hu D) M c seq =
      parIOCellChangesFrom D M c (seq.map (mapOp hu)) := by
  induction seq generalizing M c with
  | nil => rfl
  | cons σ rest ih =>
      simp only [List.map_cons, parIOCellChangesFrom, restrictKeysParIOStructure]
      exact congrArg (Internal.hammingDist M _ + ·) (ih _ _)

theorem isParIODeltaValid_zero_iff {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    IsParIODeltaValid D 0 M c X ↔
      ∀ x : Fin (2 ^ u), (execParIOTree M (D.tree c (.lookup x))).2.2.1 = decide (x ∈ X) := by
  constructor
  · rintro ⟨h1, h2⟩ x
    by_cases hx : x ∈ X
    · simp [hx, h1 x hx]
    · simp only [hx, decide_false]
      by_contra hne
      have htrue : (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true := by
        cases h : (execParIOTree M (D.tree c (.lookup x))).2.2.1 <;> simp_all
      have hmem : x ∈ Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execParIOTree M (D.tree c (.lookup y))).2.2.1 = true) := by
        simp [hx, htrue]
      have hpos : 0 < (Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execParIOTree M (D.tree c (.lookup y))).2.2.1 = true)).card :=
        Finset.card_pos.mpr ⟨x, hmem⟩
      have hposR : (0 : ℝ) < ((Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execParIOTree M (D.tree c (.lookup y))).2.2.1 = true)).card : ℝ) := by
        exact_mod_cast hpos
      rw [zero_mul] at h2; linarith
  · intro h
    refine ⟨fun x hx => by simpa [hx] using h x, ?_⟩
    have hemp : (Finset.univ.filter (fun y : Fin (2 ^ u) =>
        y ∉ X ∧ (execParIOTree M (D.tree c (.lookup y))).2.2.1 = true)) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hy, ht⟩; have := h y; simp [hy] at this; rw [this] at ht; cases ht
    simp [hemp]

/-- External block changes caused by the final insertion of a list `ks` in `ParMembershipStructure`. -/
def parLastInsertCellChanges {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (ks : List (Fin (2 ^ u))) : ℕ :=
  match ks.reverse with
  | [] => 0
  | k :: prevRev =>
      let prev := prevRev.reverse
      let rPrev := execParIOSeqFrom D M_init c_init ∅ (prev.map Op.insert)
      let rStep := execParIOTree rPrev.1 (D.tree rPrev.2.1 (.insert k))
      Internal.hammingDist rPrev.1 rStep.1

private lemma parIOCellChangesFrom_snoc_insert {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (prev : List (Fin (2 ^ u))) (k : Fin (2 ^ u)) :
    parIOCellChangesFrom D M_init c_init ((prev ++ [k]).map Op.insert) =
      parIOCellChangesFrom D M_init c_init (prev.map Op.insert) +
        parLastInsertCellChanges D M_init c_init (prev ++ [k]) := by
  rw [List.map_append, List.map_singleton, parIOCellChangesFrom_append D M_init c_init ∅]
  simp [parLastInsertCellChanges, parIOCellChangesFrom]

private lemma par_toFinset_map_embed {u₀ u : ℕ} (hu : u₀ ≤ u) (l : List (Fin (2 ^ u₀))) :
    (l.map (embedKey hu)).toFinset = l.toFinset.map (embedKey hu) := by
  ext y
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]

private lemma par_exists_good_of_finset_outer_measure {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Finset ι) (bad : ι → Set Ω) {γ : ℝ} (_hγ : 0 ≤ γ)
    (hbad : ∀ i ∈ I, μ (bad i) ≤ ENNReal.ofReal γ)
    (hsum : (I.card : ℝ) * γ < 1) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ bad i := by
  by_contra hall
  push Not at hall
  have hcover : (Set.univ : Set Ω) ⊆ ⋃ i ∈ I, bad i := by
    intro ω _
    obtain ⟨i, hi, hmem⟩ := hall ω
    exact Set.mem_biUnion hi hmem
  have h1 : (1 : ENNReal) ≤ ∑ i ∈ I, μ (bad i) := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ i ∈ I, bad i) := measure_mono hcover
      _ ≤ ∑ i ∈ I, μ (bad i) := measure_biUnion_finset_le I bad
  have h2 : ∑ i ∈ I, μ (bad i) ≤ ENNReal.ofReal ((I.card : ℝ) * γ) := by
    calc ∑ i ∈ I, μ (bad i)
        ≤ ∑ _i ∈ I, ENNReal.ofReal γ := Finset.sum_le_sum hbad
      _ = (I.card : ENNReal) * ENNReal.ofReal γ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (I.card : ℝ) * ENNReal.ofReal γ := by rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((I.card : ℝ) * γ) := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  have h3 : ENNReal.ofReal ((I.card : ℝ) * γ) < ENNReal.ofReal 1 :=
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hsum
  rw [ENNReal.ofReal_one] at h3
  exact not_lt_of_ge (le_trans h1 h2) h3

private lemma par_fp_ceil_div_le_mul {S M : ℕ} (hM : 1 ≤ M) :
    S ≤ max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : (S : ℝ) / (M : ℝ) ≤ (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (S : ℝ) ≤ (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) * (M : ℝ) := (div_le_iff₀ hMpos).mp h1
  have h3 : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h4 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) * (M : ℝ) := by nlinarith
  have h5 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact h4
  exact_mod_cast h5

private lemma par_fp_logb_two_pow_nat (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma par_fp_one_third_two_pow_neg_ge {A B : ℝ} (h : A + 2 ≤ B) :
    (2 : ℝ) ^ (-B) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-A) := by
  have h1 : (2 : ℝ) ^ (-B) ≤ (2 : ℝ) ^ (-(A + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(A + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-A) := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub (by norm_num),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
  have hpos : 0 < (2 : ℝ) ^ (-A) := by positivity
  linarith

private lemma par_fp_rpow_log_div_rpow_tendsto_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun N : ℕ => (Real.logb 2 (N : ℝ)) ^ a / (N : ℝ) ^ b) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ a / x ^ b) Filter.atTop (nhds 0) := by
    have hlog := (isLittleO_log_rpow_atTop (by positivity : 0 < b / a)).tendsto_div_nhds_zero
    have hpow := (Real.continuousAt_rpow_const (0 : ℝ) a (Or.inr ha.le)).tendsto.comp hlog
    rw [Real.zero_rpow ha.ne'] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hx_pos : 0 < x := by linarith
    simp only [Function.comp_apply]
    rw [Real.div_rpow hlog_nn (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le, div_mul_cancel₀ b ha.ne']
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have h3 := h2.div_const ((Real.log 2) ^ a)
  rw [zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  simp only [Function.comp_apply, Real.logb]
  rw [Real.div_rpow hlogN_nn hlog2_nn, div_right_comm]

private lemma par_fp_effWidth_le_of_S_le {bCell S M S_hi : ℕ}
    (hM : 1 ≤ M) (hS_hi : S ≤ S_hi) (hM_hi : M ≤ S_hi) :
    effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤
      max 24 (max bCell (2 * Nat.clog 2 (2 * S_hi + 1))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hCM_le : max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M ≤ 2 * S_hi := by
    have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ (S : ℝ) / (M : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) * (M : ℝ) ≤ (S : ℝ) + (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcl hMpos.le
      rwa [add_mul, div_mul_cancel₀ _ hMpos.ne', one_mul] at hm
    have h2 : Nat.ceil ((S : ℝ) / (M : ℝ)) * M ≤ S + M := by exact_mod_cast h1
    rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hclog : Nat.clog 2 (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M + 1) ≤
      Nat.clog 2 (2 * S_hi + 1) :=
    Nat.clog_mono_right 2 (by omega)
  unfold effWidth; omega

private lemma par_fp_C_M_le_two_div {S M : ℕ} {S_hi : ℝ}
    (hM : 1 ≤ M) (hS : (S : ℝ) ≤ S_hi) (hM_le : (M : ℝ) ≤ S_hi) :
    ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * S_hi / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ S_hi / (M : ℝ) := (one_le_div hMpos).mpr hM_le
  have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
  have hdiv : (S : ℝ) / (M : ℝ) ≤ S_hi / (M : ℝ) := div_le_div_of_nonneg_right hS hMpos.le
  have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ 2 * S_hi / (M : ℝ) := by
    have : 2 * S_hi / (M : ℝ) = S_hi / (M : ℝ) + S_hi / (M : ℝ) := by ring
    linarith
  rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
  · rw [max_eq_right h]; exact hcl
  · rw [max_eq_left h]; push_cast
    have : 2 * S_hi / (M : ℝ) = 2 * (S_hi / (M : ℝ)) := by ring
    linarith

private lemma par_fp_two_clog_le_poly_log {N : ℕ} {c : ℝ} (hN : 16 ≤ N) (hc : 1 ≤ c) :
    (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤
      (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (par_fp_logb_two_pow_nat 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
  have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
  set m : ℕ := Nat.ceil ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ))
  have hpow : N ^ (Nat.ceil c) ≤ 2 ^ m := by
    have hr : ((N ^ (Nat.ceil c) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      conv_lhs => rw [hN_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [← Real.rpow_natCast, mul_comm (Real.logb 2 (N : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    exact_mod_cast hr
  have h2p : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hcl : Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) ≤ m + 2 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]; omega
  have hclR : (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hcl
  have hm_lt : (m : ℝ) < (Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

private lemma parEMax_ge_ten : ∀ (ws : List ℕ) (a b c lam : ℕ), 10 ≤ parEMax ws a b c lam
  | [], a, b, c, lam => by simp
  | 0 :: rest, a, b, c, lam => parEMax_ge_ten rest a b c lam
  | (w₁ + 1) :: rest, a, b, c, lam => by
      have h := parEStep_le_parEMax w₁ rest a b c lam
      unfold parEStep at h; omega

/-! ## 2. Theorem 9(d): Master Unlimited-Randomness Parallel Per-Op Lower Bound -/

/-- **Theorem 9(d) (Master unlimited-randomness parallel per-operation failure lower bound):**
For an arbitrary probability space `(Ω, μ)` (unlimited randomness `R = ∞`) and any round-width
profile `ws`, if every lookup (exact membership + `HasIORoundWidths ws`) and every insertion
(`≤ T` external block changes) fails with probability `≤ γ`, then
`γ ≥ (1 / 3) * 2 ^ (-(u₀ * (M + 1)))`. -/
theorem thm9d_unlimited_randomness_par_per_op_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram T β : ℕ) (ws : List ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβM : β ^ parDepthExp ws ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ ws.sum *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u₀)
    (D : Ω → ParMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFailLkp : ∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω |
          let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
          let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
          lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
            ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths ws} ≤ ENNReal.ofReal γ)
    (hFailIns : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M → ks ≠ [] →
      μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤ ENNReal.ofReal γ) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) ≤ γ := by
  by_contra hlt
  push Not at hlt
  let C_M : ℕ := max 1 (Nat.ceil ((S : ℝ) / (M : ℝ)))
  have hCM1 : 1 ≤ C_M := le_max_left 1 _
  have hSCM : S ≤ C_M * M := par_fp_ceil_div_le_mul (by omega)
  let I_ins : Finset (ShortList (Fin (2 ^ u₀)) M) :=
    Finset.univ.filter fun sl => sl.toList.Nodup ∧ sl.toList ≠ []
  let I_lkp : Finset (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀)) :=
    Finset.univ.filter fun p => p.1.toList.Nodup
  let I : Finset (ShortList (Fin (2 ^ u₀)) M ⊕ (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀))) :=
    I_ins.disjSum I_lkp
  let bad : (ShortList (Fin (2 ^ u₀)) M ⊕ (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀))) → Set Ω
    | .inl sl =>
        {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω)
          (sl.toList.map (embedKey hu₀_le))}
    | .inr (sl, x) =>
        {ω : Ω |
          let ks' := sl.toList.map (embedKey hu₀_le)
          let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks'.map Op.insert)
          let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup (embedKey hu₀_le x)))
          lres.2.2.1 ≠ decide (embedKey hu₀_le x ∈ ks'.toFinset) ∨
            ¬ ((D ω).tree res.2.1 (.lookup (embedKey hu₀_le x))).HasIORoundWidths ws}
  have hbad_le : ∀ e ∈ I, μ (bad e) ≤ ENNReal.ofReal γ := by
    intro e he
    cases e with
    | inl sl =>
        have hsl : sl ∈ I_ins := Finset.inl_mem_disjSum.mp he
        obtain ⟨hnd, hne⟩ := (Finset.mem_filter.mp hsl).2
        exact hFailIns _ (hnd.map (embedKey hu₀_le).injective)
          (by simp [ShortList.toList]; exact Nat.lt_succ_iff.mp sl.1.isLt)
          (by simpa using hne)
    | inr p =>
        obtain ⟨sl, x⟩ := p
        have hp : (sl, x) ∈ I_lkp := Finset.inr_mem_disjSum.mp he
        have hnd : sl.toList.Nodup := (Finset.mem_filter.mp hp).2
        exact hFailLkp _ (embedKey hu₀_le x) (hnd.map (embedKey hu₀_le).injective)
          (by simp [ShortList.toList]; exact Nat.lt_succ_iff.mp sl.1.isLt)
  have h2u0 : 2 ≤ 2 ^ u₀ :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hu₀)
  have hcard_sl : Fintype.card (ShortList (Fin (2 ^ u₀)) M) ≤ 2 * (2 ^ u₀) ^ M := by
    simpa [Fintype.card_fin] using card_shortList_le (Fin (2 ^ u₀)) M (by simpa [Fintype.card_fin] using h2u0)
  have hcard : I.card ≤ 3 * 2 ^ (u₀ * (M + 1)) := by
    have h1 : I_ins.card ≤ Fintype.card (ShortList (Fin (2 ^ u₀)) M) := Finset.card_le_univ _
    have h2 : I_lkp.card ≤ Fintype.card (ShortList (Fin (2 ^ u₀)) M) * 2 ^ u₀ := by
      calc I_lkp.card ≤ Fintype.card (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀)) :=
            Finset.card_le_univ _
        _ = Fintype.card (ShortList (Fin (2 ^ u₀)) M) * 2 ^ u₀ := by
            rw [Fintype.card_prod, Fintype.card_fin]
    have hsum_card : I.card = I_ins.card + I_lkp.card := Finset.card_disjSum _ _
    have h3 : 2 * (1 + 2 ^ u₀) ≤ 3 * 2 ^ u₀ := by omega
    calc I.card = I_ins.card + I_lkp.card := hsum_card
      _ ≤ Fintype.card (ShortList (Fin (2 ^ u₀)) M) * (1 + 2 ^ u₀) := by nlinarith
      _ ≤ (2 * (2 ^ u₀) ^ M) * (1 + 2 ^ u₀) := Nat.mul_le_mul_right _ hcard_sl
      _ = (2 ^ u₀) ^ M * (2 * (1 + 2 ^ u₀)) := by ring
      _ ≤ (2 ^ u₀) ^ M * (3 * 2 ^ u₀) := Nat.mul_le_mul_left _ h3
      _ = 3 * ((2 ^ u₀) ^ M * 2 ^ u₀) := by ring
      _ = 3 * 2 ^ (u₀ * (M + 1)) := by rw [← pow_succ, ← pow_mul]
  have hsum_lt : (I.card : ℝ) * γ < 1 := by
    have hcardR : (I.card : ℝ) ≤ 3 * (2 : ℝ) ^ (u₀ * (M + 1)) := by exact_mod_cast hcard
    have hprod : 3 * (2 : ℝ) ^ (u₀ * (M + 1)) *
        ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ))) = 1 := by
      have h2p : (2 : ℝ) ^ (u₀ * (M + 1)) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      linarith [h2p]
    have hstrict : 3 * (2 : ℝ) ^ (u₀ * (M + 1)) * γ < 1 := by
      calc 3 * (2 : ℝ) ^ (u₀ * (M + 1)) * γ
          < 3 * (2 : ℝ) ^ (u₀ * (M + 1)) *
              ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ))) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = 1 := hprod
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcardR hγ) hstrict
  obtain ⟨ω, hω⟩ := par_exists_good_of_finset_outer_measure μ I bad hγ hbad_le hsum_lt
  let D_emb := embedParIOStructure hSCM (D ω)
  let M_emb := padIOMem hSCM (M_init ω)
  let D_res := restrictKeysParIOStructure hu₀_le D_emb
  obtain ⟨ks, hnd, hlen, hnotgood⟩ :=
    par_worst_case_io_lower_bound M u₀ bCell (effWidth bCell (C_M * M)) C_M ws T β M_ram 0
      hM hCM1 hT le_rfl hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) hβW hβT hMram hβM
      (by simpa [C_M] using hβU) D_res M_emb (c_init ω)
  have hgood_res : IsParIOGoodOnInserts D_res M_emb (c_init ω) ws 0 (T * M) ks := by
    refine ⟨?_, ?_⟩
    · intro t ht
      have htk_nd : (ks.take t).Nodup := hnd.sublist (List.take_sublist t ks)
      have htk_len : (ks.take t).length ≤ M := by rw [List.length_take]; omega
      obtain ⟨sl, hsl⟩ := ShortList.exists_repr (ks.take t) htk_len
      have hmap : ((ks.take t).map Op.insert).map (mapOp hu₀_le) =
          ((ks.take t).map (embedKey hu₀_le)).map Op.insert := by
        rw [List.map_map, List.map_map]; rfl
      have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu₀_le) := by
        simp
      have hres_res := execParIOSeqFrom_restrictKeys hu₀_le D_emb M_emb (c_init ω) ∅
        ((ks.take t).map Op.insert)
      have hres_emb := execParIOSeqFrom_embedParIOStructure hSCM (D ω) M_emb (c_init ω) ∅
        (((ks.take t).map (embedKey hu₀_le)).map Op.insert)
      rw [restrictIOMem_padIOMem] at hres_emb
      rw [hmap, ← h0] at hres_res
      have hM_rest : restrictIOMem hSCM (execParIOSeqFrom D_res M_emb (c_init ω) ∅
          ((ks.take t).map Op.insert)).1 =
          (execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
            (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).1 := by
        rw [hres_res.1]; exact hres_emb.1
      have hc_eq : (execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1 =
          (execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
            (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).2.1 := by
        rw [hres_res.2.1]; exact congrArg Prod.fst hres_emb.2
      have hkey_ok : ∀ x : Fin (2 ^ u₀),
          let res := execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)
          (execParIOTree res.1 (D_res.tree res.2.1 (.lookup x))).2.2.1 = decide (x ∈ (ks.take t).toFinset) ∧
            (D_res.tree res.2.1 (.lookup x)).HasIORoundWidths ws := by
        intro x
        have heI : Sum.inr (sl, x) ∈ I :=
          Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsl]⟩)
        have hnot := hω (.inr (sl, x)) heI
        simp only [bad, Set.mem_ofPred_eq] at hnot
        rw [hsl] at hnot
        push Not at hnot
        have htree_emb := execParIOTree_embedParIOTree hSCM
          (execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).1
          ((D ω).tree (execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1
            (.lookup (embedKey hu₀_le x)))
        dsimp only
        have hlres_eq :
            (execParIOTree (execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).1
              (D_res.tree (execParIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1
                (.lookup x))).2 =
            (execParIOTree (execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
                (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).1
              ((D ω).tree (execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
                  (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).2.1
                (.lookup (embedKey hu₀_le x)))).2 := by
          change (execParIOTree _ (embedParIOTree hSCM ((D ω).tree _ (.lookup (embedKey hu₀_le x))))).2 = _
          rw [htree_emb.2.2, hM_rest, hc_eq]
        refine ⟨?_, ?_⟩
        · rw [congrArg (fun p => p.2.1) hlres_eq, hnot.1, par_toFinset_map_embed hu₀_le (ks.take t)]
          simp
        · change (embedParIOTree hSCM ((D ω).tree _ (.lookup (embedKey hu₀_le x)))).HasIORoundWidths ws
          rw [hc_eq]
          exact embedParIOTree_roundWidths hSCM _ hnot.2
      exact ⟨(isParIODeltaValid_zero_iff D_res _ _ _).mpr (fun x => (hkey_ok x).1),
        fun x => (hkey_ok x).2⟩
    · have hcc_eq : parIOCellChangesFrom D_res M_emb (c_init ω) (ks.map Op.insert) =
          parIOCellChangesFrom (D ω) (M_init ω) (c_init ω) ((ks.map (embedKey hu₀_le)).map Op.insert) := by
        rw [parIOCellChangesFrom_restrictKeys hu₀_le D_emb M_emb (c_init ω) (ks.map Op.insert)]
        have hmap : (ks.map Op.insert).map (mapOp hu₀_le) =
            (ks.map (embedKey hu₀_le)).map Op.insert := by
          rw [List.map_map, List.map_map]; rfl
        rw [hmap, parIOCellChangesFrom_embedParIOStructure hSCM (D ω) M_emb (c_init ω),
          restrictIOMem_padIOMem]
      rw [hcc_eq]
      suffices hpref : ∀ t : ℕ, t ≤ ks.length →
          parIOCellChangesFrom (D ω) (M_init ω) (c_init ω)
            (((ks.take t).map (embedKey hu₀_le)).map Op.insert) ≤ T * t by
        have h1 := hpref ks.length le_rfl
        rw [List.take_length] at h1
        exact le_trans h1 (Nat.mul_le_mul_left T hlen)
      intro t ht
      induction t with
      | zero => simp [parIOCellChangesFrom]
      | succ k ih =>
          have htk : ks.take (k + 1) = ks.take k ++ [ks[k]] :=
            List.take_succ_eq_append_getElem (by omega)
          have hmap_snoc : (ks.take (k + 1)).map (embedKey hu₀_le) =
              (ks.take k).map (embedKey hu₀_le) ++ [embedKey hu₀_le ks[k]] := by
            rw [htk, List.map_append, List.map_singleton]
          rw [hmap_snoc, parIOCellChangesFrom_snoc_insert, ← hmap_snoc]
          have htk_nd : (ks.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
          have htk_len : (ks.take (k + 1)).length ≤ M := by rw [List.length_take]; omega
          have htk_ne : ks.take (k + 1) ≠ [] := by
            rw [htk]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
          obtain ⟨sl, hsl⟩ := ShortList.exists_repr (ks.take (k + 1)) htk_len
          have heI : Sum.inl sl ∈ I :=
            Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsl], by rwa [hsl]⟩)
          have hnot := hω (.inl sl) heI
          simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
          rw [hsl] at hnot
          have hprev := ih (by omega)
          rw [Nat.mul_succ]; omega
  exact hnotgood hgood_res

/-! ## 3. Theorem 9(d) Corollaries: `ws = [2]` (`4203`) & General Fixed `ws` Collapse -/

/-- Parameterized helper avoiding kernel unfolding of concrete `parDepthExp [2]`. -/
private theorem thm9d_two_probe_parallel_collapse_aux
    (ws : List ℕ) (hws : ws = [2])
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ 2 * Nat.ceil (Real.logb 2 (N : ℝ)) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → ParMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
                      ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths ws} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (parDepthExp ws + 2)) ≤ γ := by
  set E2 : ℕ := parDepthExp ws
  have hE2_ge10 : 10 ≤ E2 := parEMax_ge_ten ws 0 1 0 0
  have hws_sum : ws.sum = 2 := by rw [hws]; simp
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ ws.sum * (T : ℝ)) (max 24 (2 * (C₀ : ℝ) + 10))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ E2 ≤ (N : ℝ) := by
    have hlim := par_fp_rpow_log_div_rpow_tendsto_zero (E2 : ℝ) 1 (by positivity) zero_lt_one
    set A : ℝ := ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2
    have hA_pos : 0 < A := by positivity
    have hlt := (tendsto_order.mp hlim).2 (1 / A) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hmul := (div_lt_iff₀ (by simpa using hNpos : (0 : ℝ) < (N : ℝ) ^ (1 : ℝ))).mp hdiv
    rw [Real.rpow_one] at hmul
    rw [mul_pow, ← Real.rpow_natCast (Real.logb 2 (N : ℝ)) E2]
    have hm := mul_le_mul_of_nonneg_left hmul.le hA_pos.le
    have heq : A * (1 / A * (N : ℝ)) = (N : ℝ) := by field_simp [hA_pos.ne']
    have hre : ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β ^ E2 * (Real.logb 2 (N : ℝ)) ^ (E2 : ℝ)) =
        A * (Real.logb 2 (N : ℝ)) ^ (E2 : ℝ) := by dsimp [A]; ring
    linarith
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      4 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1) + 2 ≤ Real.logb 2 (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    exact Filter.tendsto_atTop.mp hlog_top _
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ (2 * (C₀ : ℝ) + 10) * Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 16 (2 * C₀))] with N hN
    have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
    have hN2C : 2 * C₀ ≤ N := le_trans (le_max_right _ _) hN
    have h2CN : 2 * (C₀ * N) + 1 ≤ 2 * N ^ 2 + 1 := by
      have hsq : C₀ * N ≤ N ^ 2 := by
        calc C₀ * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
          _ = N ^ 2 := by ring
      omega
    have hclog := Nat.clog_mono_right 2 h2CN
    have hpoly := par_fp_two_clog_le_poly_log (c := 2) hN16 (by norm_num)
    have hc2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    rw [hc2] at hpoly
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hC0 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hleR : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤
        (2 * Nat.clog 2 (2 * N ^ 2 + 1) : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hclog)
    push_cast at hpoly ⊢; nlinarith
  have hevAll := (((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hbu hS1 hSC Ω _ μ _ γ hγ D M_init c_init
    hFailLkp hFailIns => ?_⟩
  obtain ⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (par_fp_logb_two_pow_nat 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  set u₀ : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := by
    have : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by exact_mod_cast le_trans hlogN4 (Nat.le_ceil _)
    dsimp [u₀]; omega
  have hu₀_leR : (u₀ : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.logb 2 (N : ℝ))
    dsimp [u₀]; push_cast; nlinarith
  set β₀ : ℕ := max (1000000 * 21 ^ ws.sum * T) (max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := le_trans (by
    have hmul : 1000000 ≤ 1000000 * (21 ^ ws.sum * T) :=
      Nat.le_mul_of_pos_right 1000000 (Nat.mul_pos (Nat.pow_pos (by norm_num)) hT)
    have hassoc : 1000000 * (21 ^ ws.sum * T) = 1000000 * 21 ^ ws.sum * T := by ring
    exact hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have h1' : (1000000 * (21 : ℝ) ^ ws.sum * (T : ℝ)) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h2' : (24 : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h3' : (u₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK4 : (4 : ℝ) ≤ K_β := le_trans (by norm_num : (4 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hu₀_leR (mul_le_mul_of_nonneg_right hK4 (by linarith))
    have h4' : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans h3 (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith))
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ ws.sum * (T : ℝ))
        (max (24 : ℝ) (max (u₀ : ℝ) (2 * (Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]; exact max_le h1' (max_le h2' (max_le h3' h4'))
  set M : ℕ := (2 * C₀) ^ 2 * β₀ ^ E2
  have hβ₀E_le_M : β₀ ^ E2 ≤ M := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hM16 : 16 ≤ M := by
    have hpow : β₀ ≤ β₀ ^ E2 := Nat.le_self_pow (by omega) β₀
    omega
  have hM_le_N : M ≤ N := by
    have hMR : (M : ℝ) ≤ (N : ℝ) := by
      dsimp [M]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      calc ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2
          ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ E2 := by gcongr
        _ ≤ (N : ℝ) := h1
    exact_mod_cast hMR
  have hM_le_C0N : M ≤ C₀ * N := le_trans hM_le_N (Nat.le_mul_of_pos_left N hC₀)
  have hW_le : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := par_fp_effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := C₀ * N)
      (by omega) hSC hM_le_C0N
    have hmax : max 24 (max bCell (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) ≤
        max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) := by omega
    exact le_trans hw (le_trans hmax (le_max_right _ _))
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ ws.sum *
      (β₀ : ℝ) ^ E2 ≤ (2 : ℝ) ^ u₀ := by
    rw [hws_sum]
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ) :=
      par_fp_C_M_le_two_div (by omega) (by exact_mod_cast hSC) (by exact_mod_cast hM_le_C0N)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLHS : (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ 2 * (β₀ : ℝ) ^ E2 = (N : ℝ) ^ 2 := by
      have hMeq : (M : ℝ) = ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2 := by
        dsimp [M]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have h2CN : 2 * ((C₀ * N : ℕ) : ℝ) = ((2 * C₀ : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
      rw [h2CN, div_pow, mul_pow]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      calc (M : ℝ) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 / (M : ℝ) ^ 2) * (β₀ : ℝ) ^ E2
          = (((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2) * (N : ℝ) ^ 2 / (M : ℝ) := by field_simp [hMne]
        _ = (M : ℝ) * (N : ℝ) ^ 2 / (M : ℝ) := by rw [← hMeq]
        _ = (N : ℝ) ^ 2 := mul_div_cancel_left₀ _ hMne
    have h2u0 : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ u₀ := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      have h1' : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (N : ℝ))) := by
        conv_lhs => rw [hN_rpow]
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      calc (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (Nat.ceil (Real.logb 2 (N : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ hNpos.le h1' 2
        _ = (2 : ℝ) ^ u₀ := by dsimp [u₀]; rw [← pow_mul, mul_comm]
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2
        ≤ (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ 2 * (β₀ : ℝ) ^ E2 := by gcongr
      _ = (N : ℝ) ^ 2 := hLHS
      _ ≤ (2 : ℝ) ^ u₀ := h2u0
  have hlow := thm9d_unlimited_randomness_par_per_op_failure μ M u₀ u bCell S 0 T β₀ ws γ
    hM16 hu₀_ge1 hu hS1 hT hγ h100_le_β₀ hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hβ₀E_le_M hβU D M_init c_init
    (fun ks x hnd hlen => hFailLkp ks x hnd (le_trans hlen hM_le_N))
    (fun ks hnd hlen hne => hFailIns ks hnd (le_trans hlen hM_le_N) hne)
  have hexp : ((u₀ * (M + 1) : ℕ) : ℝ) + 2 ≤ (Real.logb 2 (N : ℝ)) ^ (E2 + 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlogE1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := one_le_pow₀ hlog1
    have hM_le_R : (M : ℝ) + 1 ≤ (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1) * (Real.logb 2 (N : ℝ)) ^ E2 := by
      have h1' : (M : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 * (Real.logb 2 (N : ℝ)) ^ E2 := by
        dsimp [M]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β₀) hβ₀_le E2
        rw [mul_pow] at hp
        have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 by positivity)
        linarith
      have hlogE : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ E2 := one_le_pow₀ hlog1
      linarith
    have hpow_split : (Real.logb 2 (N : ℝ)) ^ (E2 + 2) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := by rw [pow_succ']
    have hpow_split2 : (Real.logb 2 (N : ℝ)) ^ (E2 + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ E2 := by rw [pow_succ']
    have hmul : (u₀ : ℝ) * ((M : ℝ) + 1) ≤
        (4 * Real.logb 2 (N : ℝ)) *
          ((((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1) * (Real.logb 2 (N : ℝ)) ^ E2) :=
      mul_le_mul hu₀_leR hM_le_R (by positivity) (by positivity)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (u₀ : ℝ) * ((M : ℝ) + 1) + 2
        ≤ (4 * Real.logb 2 (N : ℝ)) *
            ((((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1) * (Real.logb 2 (N : ℝ)) ^ E2) + 2 := by linarith
      _ = (4 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1)) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) + 2 := by
          rw [hpow_split2]; ring
      _ ≤ (4 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 + 1) + 2) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := by
          linarith
      _ ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (Real.logb 2 (N : ℝ)) ^ (E2 + 2) := hpow_split.symm
  calc (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (E2 + 2))
      ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) :=
        par_fp_one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

/-- **Theorem 9(d) (Sharp 2-probe parallel collapse to `2 ^ (-(log₂ N) ^ 4203)`):**
For `ws = [2]` (2 non-adaptive parallel probes, e.g., Cuckoo hashing) with unlimited randomness
`R = ∞` and `M_ram = 0`, `γ ≥ 2 ^ (-(log₂ N) ^ (parDepthExp [2] + 2))` where
`parDepthExp_two_eq : parDepthExp [2] = 4201` (improving adaptive `25061` to `4203`). -/
theorem thm9d_two_probe_parallel_collapse
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ 2 * Nat.ceil (Real.logb 2 (N : ℝ)) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → ParMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
                      ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths [2]} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (parDepthExp [2] + 2)) ≤ γ :=
  thm9d_two_probe_parallel_collapse_aux [2] rfl C₀ T hC₀ hT

/-- **Theorem 9(d) (Fixed round-profile `ws` long-key polylog-cell collapse with `R = ∞`):**
For any fixed `ws` (`ws.sum ≥ 1`), `c ≥ 1`, `a ≥ 0`, `η > 0`, `T ≥ 1`, with unlimited randomness,
`γ ≥ 2 ^ (-(log₂ N) ^ (max 1 a * parDepthExp ws + 2))`, where `parDepthExp [d] ≤
(256 * (d + 1)) ^ (d + 2)` and `parDepthExp [1, d] ≤ (256 * (d + 1)) ^ (2 * d + 4)`. -/
theorem thm9d_polylog_long_keys_par_collapse
    (c a η : ℝ) (hc : 1 ≤ c) (_ha : 0 ≤ a) (hη : 0 < η)
    (ws : List ℕ) (hws : 1 ≤ ws.sum) (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → ParMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
                      ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths ws} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (parDepthExp ws : ℝ) + 2)) ≤ γ := by
  set a' : ℝ := max 1 a
  have ha'1 : 1 ≤ a' := le_max_left 1 a
  have ha_le : a ≤ a' := le_max_right 1 a
  set E : ℕ := parDepthExp ws
  set s : ℕ := ws.sum
  have hE_ge10 : 10 ≤ E := parEMax_ge_ten ws 0 1 0 0
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ s * (T : ℝ)) (max 24 (2 * (Nat.ceil c : ℝ) + 4))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (K_β * (Real.logb 2 (N : ℝ)) ^ a') ^ E ≤ (N : ℝ) := by
    have hlim := par_fp_rpow_log_div_rpow_tendsto_zero (a' * (E : ℝ)) 1 (by positivity) zero_lt_one
    have hlt := (tendsto_order.mp hlim).2 (1 / (K_β ^ E + 1)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by simpa using hNpos : (0 : ℝ) < (N : ℝ) ^ (1 : ℝ))).mp hdiv
    rw [Real.rpow_one] at hmul
    rw [mul_pow, ← Real.rpow_natCast ((Real.logb 2 (N : ℝ)) ^ a') E, ← Real.rpow_mul hlognn]
    have hle1 : K_β ^ E * (1 / (K_β ^ E + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))
        ≤ K_β ^ E * (1 / (K_β ^ E + 1) * (N : ℝ)) := mul_le_mul_of_nonneg_left hmul.le (by positivity)
      _ = (K_β ^ E * (1 / (K_β ^ E + 1))) * (N : ℝ) := by ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hle1 hNpos.le
      _ = (N : ℝ) := one_mul _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      (s : ℝ) + (E : ℝ) * Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') + 2 ≤
        η * Real.logb 2 (N : ℝ) := by
    have hlim_log : Filter.Tendsto (fun N : ℕ => Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      have h2 := (h1.comp hlog_top).div_const (Real.log 2)
      rw [zero_div] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N _
      simp only [Function.comp_apply, Real.logb]; ring
    have hlt := (tendsto_order.mp hlim_log).2 (η / (2 * ((E : ℝ) * a' + 1))) (by positivity)
    have hbig := Filter.tendsto_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      ((2 / η) * ((s : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2))
    filter_upwards [Filter.eventually_ge_atTop 16, hlt, hbig] with N hN hdiv hlg
    have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (par_fp_logb_two_pow_nat 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hlog_expand : Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') =
        Real.logb 2 K_β + a' * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      rw [Real.logb_mul hKβ_pos.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hlogpos]
    have hmul := (div_lt_iff₀ hlogpos).mp hdiv
    have hEap : (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      have hEa_le : (E : ℝ) * a' ≤ (E : ℝ) * a' + 1 := by linarith
      have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
      have h1' : (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤
          ((E : ℝ) * a' + 1) * (η / (2 * ((E : ℝ) * a' + 1)) * Real.logb 2 (N : ℝ)) := by
        calc (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ))
            ≤ ((E : ℝ) * a' + 1) * Real.logb 2 (Real.logb 2 (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hEa_le hll_nn
          _ ≤ ((E : ℝ) * a' + 1) * (η / (2 * ((E : ℝ) * a' + 1)) * Real.logb 2 (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul.le (by positivity)
      have heq : ((E : ℝ) * a' + 1) * (η / (2 * ((E : ℝ) * a' + 1)) * Real.logb 2 (N : ℝ)) =
          (η / 2) * Real.logb 2 (N : ℝ) := by
        have hne : ((E : ℝ) * a' + 1) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hlg2 : (s : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      dsimp only [Function.comp_apply] at hlg
      have hlg' : (2 / η) * ((s : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2) ≤ Real.logb 2 (N : ℝ) := by
        simpa [Real.logb] using hlg
      have hm := mul_le_mul_of_nonneg_left hlg' (by positivity : 0 ≤ η / 2)
      have heq : (η / 2) * ((2 / η) * ((s : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2)) =
          (s : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 := by field_simp [hη.ne']
      linarith
    rw [hlog_expand]
    have habs : Real.logb 2 K_β ≤ |Real.logb 2 K_β| := le_abs_self _
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      (c * (s : ℝ) + η + 1) * (K_β ^ E + 1) + 2 ≤ Real.logb 2 (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    exact Filter.tendsto_atTop.mp hlog_top _
  have hevAll := (((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hba hS1 hSc Ω _ μ _ γ hγ D M_init c_init
    hFailLkp hFailIns => ?_⟩
  obtain ⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (par_fp_logb_two_pow_nat 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  have hS_nat : S ≤ N ^ (Nat.ceil c) := by
    have hSc' : (S : ℝ) ≤ ((N ^ (Nat.ceil c) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact le_trans hSc (Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil c))
    exact_mod_cast hSc'
  set β₀ : ℕ := max (1000000 * 21 ^ s * T) (max 24 (max bCell (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := le_trans (by
    have hmul : 1000000 ≤ 1000000 * (21 ^ s * T) :=
      Nat.le_mul_of_pos_right 1000000 (Nat.mul_pos (Nat.pow_pos (by norm_num)) hT)
    have hassoc : 1000000 * (21 ^ s * T) = 1000000 * 21 ^ s * T := by ring
    exact hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlog_a'_ge1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := Real.one_le_rpow hlog_ge1 (by positivity)
    have hlog_le_a' : Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha'1
    have h1' : (1000000 * (21 : ℝ) ^ s * (T : ℝ)) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h2' : (24 : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h3' : (bCell : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hba' : (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' :=
        le_trans hba (Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha_le)
      have hK1 : (1 : ℝ) ≤ K_β := le_trans (by norm_num : (1 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hba' (le_mul_of_one_le_left (by positivity) hK1)
    have h4' : (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hpoly := par_fp_two_clog_le_poly_log hN16 hc
      have hK4 : 2 * (Nat.ceil c : ℝ) + 4 ≤ K_β := le_trans (le_max_right _ _) (le_max_right _ _)
      calc (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)
          ≤ (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) := hpoly
        _ ≤ K_β * Real.logb 2 (N : ℝ) := mul_le_mul_of_nonneg_right hK4 (by linarith)
        _ ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := mul_le_mul_of_nonneg_left hlog_le_a' hKβ_pos.le
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ s * (T : ℝ))
        (max (24 : ℝ) (max (bCell : ℝ) (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)))) := by
      dsimp [β₀]; push_cast; rfl
    rw [hmaxR]; exact max_le h1' (max_le h2' (max_le h3' h4'))
  set M : ℕ := β₀ ^ E
  have hM16 : 16 ≤ M := by
    have hpow : β₀ ≤ β₀ ^ E := Nat.le_self_pow (by omega) β₀
    dsimp [M]; omega
  have hM_le_N : M ≤ N := by
    have hMR : (M : ℝ) ≤ (N : ℝ) := by
      dsimp [M]; push_cast
      exact le_trans (pow_le_pow_left₀ (by positivity) hβ₀_le E) h1
    exact_mod_cast hMR
  have hM_le_Nc : (M : ℝ) ≤ (N : ℝ) ^ c := by
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le_N
    have hNc : (N : ℝ) ≤ (N : ℝ) ^ c := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hc
    exact le_trans hMN hNc
  have hM_le_Nceil : M ≤ N ^ (Nat.ceil c) := by
    have : N ≤ N ^ (Nat.ceil c) := Nat.le_self_pow (Nat.ne_of_gt (Nat.ceil_pos.mpr (by linarith))) N
    omega
  have hW_le : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := par_fp_effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := N ^ (Nat.ceil c))
      (by omega) hS_nat hM_le_Nceil
    exact le_trans hw (le_max_right _ _)
  set u₀ : ℕ := Nat.ceil ((c * (s : ℝ) + η) * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hws
    have hcs : (1 : ℝ) ≤ c * (s : ℝ) := by nlinarith
    positivity)
  have hβ₀_pos : (0 : ℝ) < (β₀ : ℝ) := by positivity
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ s *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) :=
      par_fp_C_M_le_two_div (by omega) hSc hM_le_Nc
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLHS_le : (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ s * (β₀ : ℝ) ^ E ≤
        (2 : ℝ) ^ s * ((N : ℝ) ^ c) ^ s * (β₀ : ℝ) ^ E := by
      rw [div_pow, mul_pow]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMs_ge : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ s := pow_le_pow_right₀ hM_ge1 hws
      rw [pow_one] at hMs_ge
      have hfrac : (M : ℝ) / (M : ℝ) ^ s ≤ 1 := (div_le_one (by positivity)).mpr hMs_ge
      have hre : (M : ℝ) * ((2 : ℝ) ^ s * ((N : ℝ) ^ c) ^ s / (M : ℝ) ^ s) * (β₀ : ℝ) ^ E =
          ((M : ℝ) / (M : ℝ) ^ s) * ((2 : ℝ) ^ s * ((N : ℝ) ^ c) ^ s * (β₀ : ℝ) ^ E) := by ring
      rw [hre]
      exact le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) (by rw [one_mul])
    have hlogβ : Real.logb 2 (β₀ : ℝ) ≤ Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') :=
      Real.logb_le_logb_of_le (by norm_num) hβ₀_pos hβ₀_le
    have hRHS_eq : (2 : ℝ) ^ s * ((N : ℝ) ^ c) ^ s * (β₀ : ℝ) ^ E =
        (2 : ℝ) ^ ((s : ℝ) + c * (s : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      have hβ_rpow : (β₀ : ℝ) = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hβ₀_pos).symm
      have hNc : ((N : ℝ) ^ c) ^ s = (2 : ℝ) ^ (c * (s : ℝ) * Real.logb 2 (N : ℝ)) := by
        calc ((N : ℝ) ^ c) ^ s = ((N : ℝ) ^ c) ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ (c * (s : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (c * (s : ℝ)) := by rw [← hN_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * (c * (s : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (c * (s : ℝ) * Real.logb 2 (N : ℝ)) := by ring_nf
      have hβE : (β₀ : ℝ) ^ E = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
        calc (β₀ : ℝ) ^ E = (β₀ : ℝ) ^ (E : ℝ) := (Real.rpow_natCast _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (β₀ : ℝ)) ^ (E : ℝ) := by rw [← hβ_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ) * (E : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by ring_nf
      rw [hNc, hβE, ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
    have hexp_le : (s : ℝ) + c * (s : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ) ≤ (u₀ : ℝ) := by
      have hu₀_ge : (c * (s : ℝ) + η) * Real.logb 2 (N : ℝ) ≤ (u₀ : ℝ) := Nat.le_ceil _
      have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
      have hEl : (E : ℝ) * Real.logb 2 (β₀ : ℝ) ≤
          (E : ℝ) * Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') :=
        mul_le_mul_of_nonneg_left hlogβ hE_nn
      linarith
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ s * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ s * (β₀ : ℝ) ^ E := by gcongr
      _ ≤ (2 : ℝ) ^ s * ((N : ℝ) ^ c) ^ s * (β₀ : ℝ) ^ E := hLHS_le
      _ = (2 : ℝ) ^ ((s : ℝ) + c * (s : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := hRHS_eq
      _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
  have hlow := thm9d_unlimited_randomness_par_per_op_failure μ M u₀ u bCell S 0 T β₀ ws γ
    hM16 hu₀_ge1 hu hS1 hT hγ h100_le_β₀ hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    le_rfl hβU D M_init c_init
    (fun ks x hnd hlen => hFailLkp ks x hnd (le_trans hlen hM_le_N))
    (fun ks hnd hlen hne => hFailIns ks hnd (le_trans hlen hM_le_N) hne)
  have hexp : ((u₀ * (M + 1) : ℕ) : ℝ) + 2 ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hlog_aE : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) :=
      Real.one_le_rpow hlog1 (by positivity)
    have hlog_aE1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
      Real.one_le_rpow hlog1 (by positivity)
    have hu₀_le : (u₀ : ℝ) ≤ (c * (s : ℝ) + η + 1) * Real.logb 2 (N : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (c * (s : ℝ) + η) * Real.logb 2 (N : ℝ))
      dsimp [u₀]; nlinarith
    have hM_le_R : (M : ℝ) + 1 ≤ (K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      have hM1 : (M : ℝ) ≤ K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
        dsimp [M]; push_cast
        have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β₀) hβ₀_le E
        rwa [mul_pow, ← Real.rpow_natCast ((Real.logb 2 (N : ℝ)) ^ a') E,
          ← Real.rpow_mul hlogpos.le] at hp
      linarith
    have hsplit1 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      rw [Real.rpow_add hlogpos, Real.rpow_one, mul_comm]
    have hsplit2 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
      rw [show a' * (E : ℝ) + 2 = (a' * (E : ℝ) + 1) + 1 by ring, Real.rpow_add hlogpos,
        Real.rpow_one, mul_comm]
    have hmul : (u₀ : ℝ) * ((M : ℝ) + 1) ≤
        ((c * (s : ℝ) + η + 1) * (K_β ^ E + 1)) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
      have hm := mul_le_mul hu₀_le hM_le_R (by positivity) (by positivity)
      calc (u₀ : ℝ) * ((M : ℝ) + 1)
          ≤ ((c * (s : ℝ) + η + 1) * Real.logb 2 (N : ℝ)) *
              ((K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) := hm
        _ = ((c * (s : ℝ) + η + 1) * (K_β ^ E + 1)) *
              (Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) := by ring
        _ = ((c * (s : ℝ) + η + 1) * (K_β ^ E + 1)) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
            rw [hsplit1]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (u₀ : ℝ) * ((M : ℝ) + 1) + 2
        ≤ ((c * (s : ℝ) + η + 1) * (K_β ^ E + 1)) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) + 2 := by
          linarith
      _ ≤ ((c * (s : ℝ) + η + 1) * (K_β ^ E + 1) + 2) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
          linarith
      _ ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := hsplit2.symm
  calc (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2))
      ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) :=
        par_fp_one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

end CellProbeMembership.Parallel
