import Solution.Prelims
import Solution.CacheStruct

/-!
# Dyadic First-Probe Hitting Lemma (Lemma 3.2)

Given a cache-determined `(L, B, ρ)`-structure on `U ⊆ U_w` and a reference cache state `v₀`,
constructs a small queried-cell set `Q` (`|Q| ≤ (w + 1) * s`) and an active key subset
`U' ⊆ F(v₀)` of size `Θ(uTarget)` (up to `w + 1`) whose first probes under `v₀` all lie in `Q`,
and which retains `≥ (ε / (64 * w)) * uTarget` keys hitting `Q` for every cache state `v`
with `|probeAgree v v₀| ≥ ε * |U|`.
-/

namespace CellProbeMembership.Internal

open scoped Classical

/-! ## 1. Elementary Numeric & Bernoulli Helpers -/

private lemma three_mul_add_four_lt_two_pow {w : ℕ} (hw : 24 ≤ w) :
    3 * w + 4 < 2 ^ w := by
  have hgen : ∀ k : ℕ, 5 ≤ k → 3 * k + 4 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have h3 : 3 < 2 ^ m := by
          have : 32 ≤ 2 ^ m := by
            calc
              32 = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          omega
        rw [Nat.pow_succ]
        omega
  exact hgen w (by omega)

private lemma three_mul_succ_add_two_pow_lt {B w : ℕ} (hw : 24 ≤ w) :
    3 * (w + 1) + 2 ^ B < 2 ^ (B + w) := by
  have h2B : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
  have h1 : 3 * (w + 1) + 2 ^ B ≤ (3 * w + 4) * 2 ^ B := by
    calc
      3 * (w + 1) + 2 ^ B ≤ (3 * (w + 1)) * 2 ^ B + 1 * 2 ^ B :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ h2B) (by omega)
      _ = (3 * w + 4) * 2 ^ B := by ring
  have h2 : (3 * w + 4) * 2 ^ B < 2 ^ w * 2 ^ B :=
    Nat.mul_lt_mul_of_pos_right (three_mul_add_four_lt_two_pow hw) h2B
  rw [Nat.pow_add, mul_comm (2 ^ B) (2 ^ w)]
  exact lt_of_le_of_lt h1 h2

private lemma mul_thr_eq (w : ℕ) (ε u : ℝ) :
    ((w + 1 : ℕ) : ℝ) * (ε / (2 * ((w + 1 : ℕ) : ℝ)) * u) = (ε / 2) * u := by
  have hw1 : ((w + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma two_pow_mul_exp_neg_three_lt_one {n : ℕ} (hn : 0 < n) :
    ((2 ^ n : ℕ) : ℝ) * Real.exp (-3 * (n : ℝ)) < 1 := by
  have hpow : ((2 ^ n : ℕ) : ℝ) * Real.exp (-3 * (n : ℝ)) = (2 * Real.exp (-3)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hpow]
  exact pow_lt_one₀ (by positivity) two_mul_exp_neg_three_lt_one (by omega)

private lemma two_pow_mul_exp_neg_four_lt_one {n : ℕ} (hn : 0 < n) :
    ((2 ^ n : ℕ) : ℝ) * Real.exp (-4 * (n : ℝ)) < 1 := by
  have hpow : ((2 ^ n : ℕ) : ℝ) * Real.exp (-4 * (n : ℝ)) = (2 * Real.exp (-4)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hpow]
  exact pow_lt_one₀ (by positivity) two_mul_exp_neg_four_lt_one (by omega)

private lemma sum_bernWeight_filter_mono {α : Type*} [DecidableEq α]
    {A : Finset α} {p : α → ℝ} (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    {P Q : Finset α → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ S ∈ A.powerset, P S → Q S) :
    ∑ S ∈ A.powerset with P S, bernWeight A p S ≤
      ∑ S ∈ A.powerset with Q S, bernWeight A p S := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hPQ S hS.1 hS.2⟩
  · intro S hS _
    rw [Finset.mem_filter] at hS
    exact bernWeight_nonneg hp (Finset.mem_powerset.mp hS.1)

private lemma sum_bernWeight_filter_union_le {α : Type*} [DecidableEq α]
    {A : Finset α} {p : α → ℝ} (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (P Q : Finset α → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred fun S => P S ∨ Q S] :
    ∑ S ∈ A.powerset with P S ∨ Q S, bernWeight A p S ≤
      (∑ S ∈ A.powerset with P S, bernWeight A p S) +
        (∑ S ∈ A.powerset with Q S, bernWeight A p S) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  have hw : 0 ≤ bernWeight A p S := bernWeight_nonneg hp (Finset.mem_powerset.mp hS)
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, hw]

private lemma sum_bernWeight_filter_exists_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {A : Finset α} {p : α → ℝ} (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (I : Finset ι) (P : ι → Finset α → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun S => ∃ i ∈ I, P i S] :
    ∑ S ∈ A.powerset with ∃ i ∈ I, P i S, bernWeight A p S ≤
      ∑ i ∈ I, ∑ S ∈ A.powerset with P i S, bernWeight A p S := by
  rw [Finset.sum_filter]
  have hrhs :
      ∑ i ∈ I, ∑ S ∈ A.powerset with P i S, bernWeight A p S =
        ∑ S ∈ A.powerset, ∑ i ∈ I, if P i S then bernWeight A p S else 0 := by
    trans ∑ i ∈ I, ∑ S ∈ A.powerset, if P i S then bernWeight A p S else 0
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    · exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_le_sum fun S hS => ?_
  have hw : 0 ≤ bernWeight A p S := bernWeight_nonneg hp (Finset.mem_powerset.mp hS)
  let g : ι → ℝ := fun i => if P i S then bernWeight A p S else 0
  have hg_nn : ∀ i ∈ I, 0 ≤ g i := by
    intro i _
    dsimp [g]
    split_ifs <;> linarith
  by_cases hex : ∃ i ∈ I, P i S
  · rw [ite_eq_left hex]
    obtain ⟨i₀, hi₀, hPi₀⟩ := hex
    calc
      bernWeight A p S = g i₀ := by simp [g, hPi₀]
      _ ≤ ∑ i ∈ I, g i := Finset.single_le_sum hg_nn hi₀
  · rw [ite_eq_right hex]
    exact Finset.sum_nonneg hg_nn

private lemma bern_chernoff_lower_sub {α : Type*} [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) {p f : α → ℝ} {p₀ : ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (hpB : ∀ a ∈ B, p a = p₀)
    (hf : ∀ a ∈ B, 0 ≤ f a ∧ f a ≤ 1) :
    ∑ S ∈ A.powerset with ∑ a ∈ S ∩ B, f a ≤ (p₀ * ∑ a ∈ B, f a) / 2, bernWeight A p S ≤
      Real.exp (-(p₀ * ∑ a ∈ B, f a) / 8) := by
  let wt : α → ℝ := fun a => if a ∈ B then f a else 0
  have hwt : ∀ a ∈ A, 0 ≤ wt a ∧ wt a ≤ 1 := by
    intro a _
    dsimp [wt]
    by_cases ha : a ∈ B
    · simp [ha, hf a ha]
    · simp [ha]
  have hsumS : ∀ S : Finset α, ∑ a ∈ S, wt a = ∑ a ∈ S ∩ B, f a := by
    intro S
    dsimp [wt]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hmean : ∑ a ∈ A, p a * wt a = p₀ * ∑ a ∈ B, f a := by
    have h1 : ∑ a ∈ A, p a * wt a = ∑ a ∈ A.filter (fun a => a ∈ B), p a * f a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [wt]
      by_cases ha : a ∈ B <;> simp [ha]
    have hfilt : A.filter (fun a => a ∈ B) = B := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBA]
    rw [h1, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => by rw [hpB a ha]
  have hch := bern_chernoff_lower hp hwt
  rw [hmean] at hch
  refine le_trans ?_ hch
  exact sum_bernWeight_filter_mono hp fun S _ hS => by rwa [hsumS S]

private lemma bern_chernoff_upper_sub {α : Type*} [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) {p f : α → ℝ} {p₀ : ℝ}
    (hp : ∀ a ∈ A, 0 ≤ p a ∧ p a ≤ 1)
    (hpB : ∀ a ∈ B, p a = p₀)
    (hf : ∀ a ∈ B, 0 ≤ f a ∧ f a ≤ 1) :
    ∑ S ∈ A.powerset with 2 * (p₀ * ∑ a ∈ B, f a) ≤ ∑ a ∈ S ∩ B, f a, bernWeight A p S ≤
      Real.exp (-(p₀ * ∑ a ∈ B, f a) / 3) := by
  let wt : α → ℝ := fun a => if a ∈ B then f a else 0
  have hwt : ∀ a ∈ A, 0 ≤ wt a ∧ wt a ≤ 1 := by
    intro a _
    dsimp [wt]
    by_cases ha : a ∈ B
    · simp [ha, hf a ha]
    · simp [ha]
  have hsumS : ∀ S : Finset α, ∑ a ∈ S, wt a = ∑ a ∈ S ∩ B, f a := by
    intro S
    dsimp [wt]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hmean : ∑ a ∈ A, p a * wt a = p₀ * ∑ a ∈ B, f a := by
    have h1 : ∑ a ∈ A, p a * wt a = ∑ a ∈ A.filter (fun a => a ∈ B), p a * f a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [wt]
      by_cases ha : a ∈ B <;> simp [ha]
    have hfilt : A.filter (fun a => a ∈ B) = B := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBA]
    rw [h1, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => by rw [hpB a ha]
  have hch := bern_chernoff_upper hp hwt
  rw [hmean] at hch
  refine le_trans ?_ hch
  exact sum_bernWeight_filter_mono hp fun S _ hS => by rwa [hsumS S]

/-! ## 2. Step 1: Sampling Cells Within Large Active Dyadic Classes -/

private lemma step1_select_cells
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {w S B s : ℕ} {ε uCard uTarget : ℝ}
    (hw24 : 24 ≤ w)
    (hS : 0 < S)
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ S)
    (hU_pos : 0 < uCard)
    (huTarget_eq : uTarget = ε * (s : ℝ) / (64 * (S : ℝ) * (w : ℝ)) * uCard)
    (hε_s : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) ≤ ε * (s : ℝ))
    (F : Fin S → Finset α)
    (hF_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂))
    (Bclass : ℕ → Finset (Fin S))
    (hBclass_bounds : ∀ m, ∀ c ∈ Bclass m, 2 ^ m ≤ (F c).card ∧ (F c).card < 2 ^ (m + 1))
    (hBclass_log : ∀ {m : ℕ} {c : Fin S}, c ∈ Bclass m → Nat.log 2 (F c).card = m)
    (Mact : Finset ℕ) (hMact_card : Mact.card ≤ w + 1)
    (hW_le_U : ∀ m, (((Bclass m).biUnion F).card : ℝ) ≤ uCard)
    (hW_ge_thr : ∀ m ∈ Mact,
      ε / (2 * ((w + 1 : ℕ) : ℝ)) * uCard ≤ (((Bclass m).biUnion F).card : ℝ))
    (Vheavy : Finset ι) (hVheavy_card : Vheavy.card ≤ 2 ^ B)
    (Av : ι → Finset α) (mv : ι → ℕ)
    (hmv_mem : ∀ v ∈ Vheavy, mv v ∈ Mact)
    (hmv_ge : ∀ v ∈ Vheavy,
      ε / (2 * ((w + 1 : ℕ) : ℝ)) * uCard ≤ ((Av v ∩ (Bclass (mv v)).biUnion F).card : ℝ)) :
    ∃ Qclass : ℕ → Finset (Fin S),
      (∀ m, Qclass m ⊆ Bclass m) ∧
      (∀ m ∈ Mact, (Qclass m).card ≤ s) ∧
      (∀ m ∈ Mact, 2 * uTarget ≤ (((Qclass m).biUnion F).card : ℝ)) ∧
      (∀ v ∈ Vheavy,
        ε / (16 * (w : ℝ)) * (((Qclass (mv v)).biUnion F).card : ℝ) ≤
          ((Av v ∩ (Qclass (mv v)).biUnion F).card : ℝ)) := by
  set thr : ℝ := ε / (2 * ((w + 1 : ℕ) : ℝ)) * uCard
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_leR : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hs_le
  have hBw_pos_nat : 0 < B + w := by omega
  have hBw_pos : (0 : ℝ) < ((B + w : ℕ) : ℝ) := by positivity
  have hw1_le : ((w + 1 : ℕ) : ℝ) ≤ 2 * (w : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
    linarith
  have hthr_ge_4w : ε / (4 * (w : ℝ)) * uCard ≤ thr := by
    dsimp [thr]
    refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
    exact div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith)

  have hbiUnion_card : ∀ (T : Finset (Fin S)),
      ((T.biUnion F).card : ℝ) = ∑ c ∈ T, ((F c).card : ℝ) := by
    intro T
    have hnat : (T.biUnion F).card = ∑ c ∈ T, (F c).card :=
      Finset.card_biUnion fun c₁ _ c₂ _ hne => hF_disj c₁ c₂ hne
    exact_mod_cast hnat
  have hW_lower : ∀ m, (Bclass m).card * 2 ^ m ≤ ((Bclass m).biUnion F).card := by
    intro m
    have hnat : ((Bclass m).biUnion F).card = ∑ c ∈ Bclass m, (F c).card :=
      Finset.card_biUnion fun c₁ _ c₂ _ hne => hF_disj c₁ c₂ hne
    rw [hnat]
    calc
      (Bclass m).card * 2 ^ m = ∑ _c ∈ Bclass m, 2 ^ m := by simp
      _ ≤ ∑ c ∈ Bclass m, (F c).card :=
          Finset.sum_le_sum fun c hc => (hBclass_bounds m c hc).1
  have hAv_biUnion_card : ∀ (v : ι) (T : Finset (Fin S)),
      ((Av v ∩ T.biUnion F).card : ℝ) = ∑ c ∈ T, ((Av v ∩ F c).card : ℝ) := by
    intro v T
    have heq : Av v ∩ T.biUnion F = T.biUnion (fun c => Av v ∩ F c) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, c, hc, h2⟩ => ⟨c, hc, h1, h2⟩, fun ⟨c, hc, h1, h2⟩ => ⟨h1, c, hc, h2⟩⟩
    have hnat : (Av v ∩ T.biUnion F).card = ∑ c ∈ T, (Av v ∩ F c).card := by
      rw [heq]
      exact Finset.card_biUnion fun c₁ _ c₂ _ hne =>
        (hF_disj c₁ c₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    exact_mod_cast hnat

  let Mbig : Finset ℕ := Mact.filter (fun m => s < (Bclass m).card)
  let activeBigCells : Finset (Fin S) := Mbig.biUnion Bclass
  let pm : ℕ → ℝ := fun m => (s : ℝ) / (2 * ((Bclass m).card : ℝ))
  let pCell : Fin S → ℝ := fun c => pm (Nat.log 2 (F c).card)

  have hBclass_sub_big : ∀ m ∈ Mbig, Bclass m ⊆ activeBigCells :=
    fun m hm => Finset.subset_biUnion_of_mem Bclass hm
  have hpCell_on_B : ∀ m ∈ Mbig, ∀ c ∈ Bclass m, pCell c = pm m := by
    intro m _ c hc
    dsimp [pCell]
    rw [hBclass_log hc]
  have hpCell : ∀ c ∈ activeBigCells, 0 ≤ pCell c ∧ pCell c ≤ 1 := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨m, hm, hcm⟩ := hc
    rw [hpCell_on_B m hm c hcm]
    rw [Finset.mem_filter] at hm
    have hs_lt : (s : ℝ) < ((Bclass m).card : ℝ) := by exact_mod_cast hm.2
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith

  have hexp_s32 : 3 * ((B + w : ℕ) : ℝ) ≤ (s : ℝ) / 32 := by
    have hs_ge : 400 * (w : ℝ) * ((B + w : ℕ) : ℝ) ≤ (s : ℝ) := by nlinarith
    have hw24R : (24 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw24
    nlinarith
  have hexp_heavy : 3 * ((B + w : ℕ) : ℝ) ≤ ε * (s : ℝ) / (64 * ((w + 1 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h200 : 3 * 64 * ((w + 1 : ℕ) : ℝ) ≤ 200 * (w : ℝ) := by
      push_cast
      have hw24R : (24 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw24
      linarith
    calc
      3 * ((B + w : ℕ) : ℝ) * (64 * ((w + 1 : ℕ) : ℝ))
          = (3 * 64 * ((w + 1 : ℕ) : ℝ)) * ((B + w : ℕ) : ℝ) := by ring
      _ ≤ (200 * (w : ℝ)) * ((B + w : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h200 hBw_pos.le
      _ ≤ ε * (s : ℝ) := hε_s

  let bad1 : ℕ → Finset (Fin S) → Prop := fun m Qbig => s < (Qbig ∩ Bclass m).card
  let bad2L : ℕ → Finset (Fin S) → Prop :=
    fun m Qbig =>
      (((Qbig ∩ Bclass m).biUnion F).card : ℝ) ≤ pm m * (((Bclass m).biUnion F).card : ℝ) / 2
  let bad2U : ℕ → Finset (Fin S) → Prop :=
    fun m Qbig =>
      2 * (pm m * (((Bclass m).biUnion F).card : ℝ)) ≤ (((Qbig ∩ Bclass m).biUnion F).card : ℝ)
  let VheavyBig : Finset ι := Vheavy.filter (fun v => mv v ∈ Mbig)
  let bad3 : ι → Finset (Fin S) → Prop :=
    fun v Qbig =>
      ((Av v ∩ ((Qbig ∩ Bclass (mv v)).biUnion F)).card : ℝ) ≤
        pm (mv v) * ((Av v ∩ (Bclass (mv v)).biUnion F).card : ℝ) / 2

  have hbad1_le : ∀ m ∈ Mbig,
      ∑ Qbig ∈ activeBigCells.powerset with bad1 m Qbig, bernWeight activeBigCells pCell Qbig ≤
        Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
    intro m hm
    have hBm_pos : (0 : ℝ) < ((Bclass m).card : ℝ) := by
      rw [Finset.mem_filter] at hm
      have : 0 < (Bclass m).card := by omega
      positivity
    have hmean : pm m * ∑ _c ∈ Bclass m, (1 : ℝ) = (s : ℝ) / 2 := by
      dsimp [pm]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      field_simp
    have hch := bern_chernoff_upper_sub (hBclass_sub_big m hm) hpCell (hpCell_on_B m hm)
      (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [hmean] at hch
    calc
      ∑ Qbig ∈ activeBigCells.powerset with bad1 m Qbig, bernWeight activeBigCells pCell Qbig
          ≤ ∑ Qbig ∈ activeBigCells.powerset with
              2 * ((s : ℝ) / 2) ≤ ∑ _c ∈ Qbig ∩ Bclass m, (1 : ℝ),
              bernWeight activeBigCells pCell Qbig := by
            refine sum_bernWeight_filter_mono hpCell fun Qbig _ hQ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have : (s : ℝ) < ((Qbig ∩ Bclass m).card : ℝ) := by exact_mod_cast hQ
            linarith
      _ ≤ Real.exp (-((s : ℝ) / 2) / 3) := hch
      _ ≤ Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)

  have hμV_ge : ∀ m ∈ Mbig,
      (s : ℝ) / 4 ≤ pm m * ((((Bclass m).biUnion F).card : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    intro m hm
    have hBm_pos : (0 : ℝ) < ((Bclass m).card : ℝ) := by
      rw [Finset.mem_filter] at hm
      have : 0 < (Bclass m).card := by omega
      positivity
    have hWlow : ((Bclass m).card : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (((Bclass m).biUnion F).card : ℝ) := by
      exact_mod_cast hW_lower m
    have hD_eq : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
      rw [Nat.pow_succ]; push_cast; ring
    have hdiv : ((Bclass m).card : ℝ) / 2 ≤
        (((Bclass m).biUnion F).card : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
      rw [hD_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    calc
      (s : ℝ) / 4 = pm m * (((Bclass m).card : ℝ) / 2) := by dsimp [pm]; field_simp; ring
      _ ≤ pm m * ((((Bclass m).biUnion F).card : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)

  have hbad2L_le : ∀ m ∈ Mbig,
      ∑ Qbig ∈ activeBigCells.powerset with bad2L m Qbig, bernWeight activeBigCells pCell Qbig ≤
        Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
    intro m hm
    let D : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
    have hD_pos : 0 < D := by positivity
    let f : Fin S → ℝ := fun c => ((F c).card : ℝ) / D
    have hf : ∀ c ∈ Bclass m, 0 ≤ f c ∧ f c ≤ 1 := by
      intro c hc
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hD_pos]
      dsimp [D]
      exact_mod_cast (hBclass_bounds m c hc).2.le
    have hsumB : ∑ c ∈ Bclass m, f c = (((Bclass m).biUnion F).card : ℝ) / D := by
      dsimp [f]; rw [← Finset.sum_div, ← hbiUnion_card (Bclass m)]
    have hch := bern_chernoff_lower_sub (hBclass_sub_big m hm) hpCell (hpCell_on_B m hm) hf
    rw [hsumB] at hch
    have hμ := hμV_ge m hm
    calc
      ∑ Qbig ∈ activeBigCells.powerset with bad2L m Qbig, bernWeight activeBigCells pCell Qbig
          ≤ ∑ Qbig ∈ activeBigCells.powerset with
              ∑ c ∈ Qbig ∩ Bclass m, f c ≤ (pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) / 2,
              bernWeight activeBigCells pCell Qbig := by
            refine sum_bernWeight_filter_mono hpCell fun Qbig _ hQ => ?_
            dsimp [f]
            rw [← Finset.sum_div, ← hbiUnion_card (Qbig ∩ Bclass m)]
            have : (pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) / 2 =
                (pm m * (((Bclass m).biUnion F).card : ℝ) / 2) / D := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hQ hD_pos.le
      _ ≤ Real.exp (-(pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) / 8) := hch
      _ ≤ Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)

  have hbad2U_le : ∀ m ∈ Mbig,
      ∑ Qbig ∈ activeBigCells.powerset with bad2U m Qbig, bernWeight activeBigCells pCell Qbig ≤
        Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
    intro m hm
    let D : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
    have hD_pos : 0 < D := by positivity
    let f : Fin S → ℝ := fun c => ((F c).card : ℝ) / D
    have hf : ∀ c ∈ Bclass m, 0 ≤ f c ∧ f c ≤ 1 := by
      intro c hc
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hD_pos]
      dsimp [D]
      exact_mod_cast (hBclass_bounds m c hc).2.le
    have hsumB : ∑ c ∈ Bclass m, f c = (((Bclass m).biUnion F).card : ℝ) / D := by
      dsimp [f]; rw [← Finset.sum_div, ← hbiUnion_card (Bclass m)]
    have hch := bern_chernoff_upper_sub (hBclass_sub_big m hm) hpCell (hpCell_on_B m hm) hf
    rw [hsumB] at hch
    have hμ := hμV_ge m hm
    calc
      ∑ Qbig ∈ activeBigCells.powerset with bad2U m Qbig, bernWeight activeBigCells pCell Qbig
          ≤ ∑ Qbig ∈ activeBigCells.powerset with
              2 * (pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) ≤ ∑ c ∈ Qbig ∩ Bclass m, f c,
              bernWeight activeBigCells pCell Qbig := by
            refine sum_bernWeight_filter_mono hpCell fun Qbig _ hQ => ?_
            dsimp [f]
            rw [← Finset.sum_div, ← hbiUnion_card (Qbig ∩ Bclass m)]
            have : 2 * (pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) =
                (2 * (pm m * (((Bclass m).biUnion F).card : ℝ))) / D := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hQ hD_pos.le
      _ ≤ Real.exp (-(pm m * ((((Bclass m).biUnion F).card : ℝ) / D)) / 3) := hch
      _ ≤ Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)

  have hbad3_le : ∀ v ∈ VheavyBig,
      ∑ Qbig ∈ activeBigCells.powerset with bad3 v Qbig, bernWeight activeBigCells pCell Qbig ≤
        Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvH, hm⟩ := hv
    let m := mv v
    let D : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
    have hD_pos : 0 < D := by positivity
    let f : Fin S → ℝ := fun c => ((Av v ∩ F c).card : ℝ) / D
    have hf : ∀ c ∈ Bclass m, 0 ≤ f c ∧ f c ≤ 1 := by
      intro c hc
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hD_pos]
      have hle : (Av v ∩ F c).card ≤ (F c).card := Finset.card_le_card Finset.inter_subset_right
      dsimp [D]
      exact_mod_cast (hle.trans (hBclass_bounds m c hc).2.le)
    have hsumB : ∑ c ∈ Bclass m, f c = ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D := by
      dsimp [f]; rw [← Finset.sum_div, ← hAv_biUnion_card v (Bclass m)]
    have hμ_ge : ε * (s : ℝ) / (8 * ((w + 1 : ℕ) : ℝ)) ≤
        pm m * (((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D) := by
      have hBm_pos : (0 : ℝ) < ((Bclass m).card : ℝ) := by
        rw [Finset.mem_filter] at hm
        have : 0 < (Bclass m).card := by dsimp only [m]; omega
        positivity
      have hBmD_le : ((Bclass m).card : ℝ) * D ≤ 2 * uCard := by
        have h1 : ((Bclass m).card : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (((Bclass m).biUnion F).card : ℝ) := by
          exact_mod_cast hW_lower m
        have h2 := hW_le_U m
        have hD_eq : D = 2 * ((2 ^ m : ℕ) : ℝ) := by
          dsimp [D]; rw [Nat.pow_succ]; push_cast; ring
        rw [hD_eq]
        linarith
      have hAv_ge : thr ≤ ((Av v ∩ (Bclass m).biUnion F).card : ℝ) := hmv_ge v hvH
      have hpm_eq :
          pm m * (((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D) =
            (s : ℝ) * ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / (2 * (((Bclass m).card : ℝ) * D)) := by
        dsimp [pm]; field_simp
      rw [hpm_eq]
      calc
        ε * (s : ℝ) / (8 * ((w + 1 : ℕ) : ℝ))
            = (s : ℝ) * thr / (2 * (2 * uCard)) := by dsimp [thr]; field_simp; ring
        _ ≤ (s : ℝ) * ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / (2 * (2 * uCard)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAv_ge hs_posR.le) (by positivity)
        _ ≤ (s : ℝ) * ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / (2 * (((Bclass m).card : ℝ) * D)) :=
            div_le_div_of_nonneg_left (mul_nonneg hs_posR.le (Nat.cast_nonneg _))
              (mul_pos two_pos (mul_pos hBm_pos hD_pos)) (by linarith)
    have hch := bern_chernoff_lower_sub (hBclass_sub_big m hm) hpCell (hpCell_on_B m hm) hf
    rw [hsumB] at hch
    calc
      ∑ Qbig ∈ activeBigCells.powerset with bad3 v Qbig, bernWeight activeBigCells pCell Qbig
          ≤ ∑ Qbig ∈ activeBigCells.powerset with
              ∑ c ∈ Qbig ∩ Bclass m, f c ≤
                (pm m * (((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D)) / 2,
              bernWeight activeBigCells pCell Qbig := by
            refine sum_bernWeight_filter_mono hpCell fun Qbig _ hQ => ?_
            dsimp [f]
            rw [← Finset.sum_div, ← hAv_biUnion_card v (Qbig ∩ Bclass m)]
            have : (pm m * (((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D)) / 2 =
                (pm m * ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / 2) / D := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hQ hD_pos.le
      _ ≤ Real.exp (-(pm m * (((Av v ∩ (Bclass m).biUnion F).card : ℝ) / D)) / 8) := hch
      _ ≤ Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have : ε * (s : ℝ) / (64 * ((w + 1 : ℕ) : ℝ)) =
                (ε * (s : ℝ) / (8 * ((w + 1 : ℕ) : ℝ))) / 8 := by ring
            linarith

  let good1 : Finset (Fin S) → Prop := fun Qbig =>
    (∀ m ∈ Mbig, ¬ bad1 m Qbig) ∧
    (∀ m ∈ Mbig, ¬ bad2L m Qbig) ∧
    (∀ m ∈ Mbig, ¬ bad2U m Qbig) ∧
    (∀ v ∈ VheavyBig, ¬ bad3 v Qbig)

  have hStep1_lt :
      ∑ Qbig ∈ activeBigCells.powerset with ¬ good1 Qbig,
        bernWeight activeBigCells pCell Qbig < 1 := by
    let E1 : Finset (Fin S) → Prop := fun Qbig => ∃ m ∈ Mbig, bad1 m Qbig
    let E2L : Finset (Fin S) → Prop := fun Qbig => ∃ m ∈ Mbig, bad2L m Qbig
    let E2U : Finset (Fin S) → Prop := fun Qbig => ∃ m ∈ Mbig, bad2U m Qbig
    let E3 : Finset (Fin S) → Prop := fun Qbig => ∃ v ∈ VheavyBig, bad3 v Qbig
    have hnot : ∀ Qbig ∈ activeBigCells.powerset,
        ¬ good1 Qbig → (E1 Qbig ∨ E2L Qbig) ∨ (E2U Qbig ∨ E3 Qbig) := by
      intro Qbig _ hng
      by_contra h
      exact hng ⟨fun m hm hb => h (Or.inl (Or.inl ⟨m, hm, hb⟩)),
        fun m hm hb => h (Or.inl (Or.inr ⟨m, hm, hb⟩)),
        fun m hm hb => h (Or.inr (Or.inl ⟨m, hm, hb⟩)),
        fun v hv hb => h (Or.inr (Or.inr ⟨v, hv, hb⟩))⟩
    have hsumE1 :
        ∑ Qbig ∈ activeBigCells.powerset with E1 Qbig, bernWeight activeBigCells pCell Qbig ≤
          (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ m ∈ Mbig, ∑ Qbig ∈ activeBigCells.powerset with bad1 m Qbig,
              bernWeight activeBigCells pCell Qbig :=
            sum_bernWeight_filter_exists_le hpCell Mbig bad1
        _ ≤ ∑ _m ∈ Mbig, Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad1_le
        _ = (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumE2L :
        ∑ Qbig ∈ activeBigCells.powerset with E2L Qbig, bernWeight activeBigCells pCell Qbig ≤
          (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ m ∈ Mbig, ∑ Qbig ∈ activeBigCells.powerset with bad2L m Qbig,
              bernWeight activeBigCells pCell Qbig :=
            sum_bernWeight_filter_exists_le hpCell Mbig bad2L
        _ ≤ ∑ _m ∈ Mbig, Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad2L_le
        _ = (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumE2U :
        ∑ Qbig ∈ activeBigCells.powerset with E2U Qbig, bernWeight activeBigCells pCell Qbig ≤
          (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ m ∈ Mbig, ∑ Qbig ∈ activeBigCells.powerset with bad2U m Qbig,
              bernWeight activeBigCells pCell Qbig :=
            sum_bernWeight_filter_exists_le hpCell Mbig bad2U
        _ ≤ ∑ _m ∈ Mbig, Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad2U_le
        _ = (Mbig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumE3 :
        ∑ Qbig ∈ activeBigCells.powerset with E3 Qbig, bernWeight activeBigCells pCell Qbig ≤
          (VheavyBig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ v ∈ VheavyBig, ∑ Qbig ∈ activeBigCells.powerset with bad3 v Qbig,
              bernWeight activeBigCells pCell Qbig :=
            sum_bernWeight_filter_exists_le hpCell VheavyBig bad3
        _ ≤ ∑ _v ∈ VheavyBig, Real.exp (-3 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad3_le
        _ = (VheavyBig.card : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcount_nat : 3 * Mbig.card + VheavyBig.card < 2 ^ (B + w) := by
      have hM : Mbig.card ≤ w + 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans hMact_card
      have hV : VheavyBig.card ≤ 2 ^ B :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans hVheavy_card
      have hlt := three_mul_succ_add_two_pow_lt (B := B) hw24
      omega
    have hcountR :
        (Mbig.card : ℝ) + (Mbig.card : ℝ) + (Mbig.card : ℝ) + (VheavyBig.card : ℝ) ≤
          ((2 ^ (B + w) : ℕ) : ℝ) := by
      have : ((3 * Mbig.card + VheavyBig.card : ℕ) : ℝ) ≤ ((2 ^ (B + w) : ℕ) : ℝ) := by
        exact_mod_cast hcount_nat.le
      push_cast at this ⊢
      linarith
    calc
      ∑ Qbig ∈ activeBigCells.powerset with ¬ good1 Qbig, bernWeight activeBigCells pCell Qbig
          ≤ ∑ Qbig ∈ activeBigCells.powerset with (E1 Qbig ∨ E2L Qbig) ∨ (E2U Qbig ∨ E3 Qbig),
              bernWeight activeBigCells pCell Qbig := sum_bernWeight_filter_mono hpCell hnot
      _ ≤ (∑ Qbig ∈ activeBigCells.powerset with E1 Qbig ∨ E2L Qbig,
              bernWeight activeBigCells pCell Qbig) +
          (∑ Qbig ∈ activeBigCells.powerset with E2U Qbig ∨ E3 Qbig,
              bernWeight activeBigCells pCell Qbig) :=
          sum_bernWeight_filter_union_le hpCell (fun Q => E1 Q ∨ E2L Q) (fun Q => E2U Q ∨ E3 Q)
      _ ≤ ((∑ Qbig ∈ activeBigCells.powerset with E1 Qbig, bernWeight activeBigCells pCell Qbig) +
            (∑ Qbig ∈ activeBigCells.powerset with E2L Qbig, bernWeight activeBigCells pCell Qbig)) +
          ((∑ Qbig ∈ activeBigCells.powerset with E2U Qbig, bernWeight activeBigCells pCell Qbig) +
            (∑ Qbig ∈ activeBigCells.powerset with E3 Qbig, bernWeight activeBigCells pCell Qbig)) :=
          add_le_add (sum_bernWeight_filter_union_le hpCell E1 E2L)
            (sum_bernWeight_filter_union_le hpCell E2U E3)
      _ ≤ ((Mbig.card : ℝ) + (Mbig.card : ℝ) + (Mbig.card : ℝ) + (VheavyBig.card : ℝ)) *
            Real.exp (-3 * ((B + w : ℕ) : ℝ)) := by linarith
      _ ≤ ((2 ^ (B + w) : ℕ) : ℝ) * Real.exp (-3 * ((B + w : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcountR (Real.exp_pos _).le
      _ < 1 := two_pow_mul_exp_neg_three_lt_one hBw_pos_nat

  obtain ⟨Qbig, _, hg1, hg2L, hg2U, hg3⟩ := exists_of_sum_bernWeight_lt_one hStep1_lt
  refine ⟨fun m => if (Bclass m).card ≤ s then Bclass m else Qbig ∩ Bclass m, ?_, ?_, ?_, ?_⟩
  · intro m
    dsimp only
    split_ifs
    · exact subset_rfl
    · exact Finset.inter_subset_right
  · intro m hm
    dsimp only
    split_ifs with hle
    · exact hle
    · have hmb : m ∈ Mbig := Finset.mem_filter.mpr ⟨hm, by omega⟩
      have hnb := hg1 m hmb
      dsimp [bad1] at hnb
      omega
  · intro m hm
    have hWm_4w : ε / (4 * (w : ℝ)) * uCard ≤ (((Bclass m).biUnion F).card : ℝ) :=
      hthr_ge_4w.trans (hW_ge_thr m hm)
    dsimp only
    split_ifs with hle
    · have h2u_le : 2 * uTarget ≤ ε / (4 * (w : ℝ)) * uCard := by
        rw [huTarget_eq]
        have hsS : (s : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr hs_leR
        have : 2 * (ε * (s : ℝ) / (64 * (S : ℝ) * (w : ℝ)) * uCard) =
            ((s : ℝ) / (S : ℝ)) * (ε / (32 * (w : ℝ)) * uCard) := by ring
        rw [this]
        have h1 : ((s : ℝ) / (S : ℝ)) * (ε / (32 * (w : ℝ)) * uCard) ≤
            1 * (ε / (32 * (w : ℝ)) * uCard) :=
          mul_le_mul_of_nonneg_right hsS (by positivity)
        have h2 : ε / (32 * (w : ℝ)) * uCard ≤ ε / (4 * (w : ℝ)) * uCard :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith)) hU_pos.le
        linarith
      exact h2u_le.trans hWm_4w
    · have hmb : m ∈ Mbig := Finset.mem_filter.mpr ⟨hm, by omega⟩
      have hnb := hg2L m hmb
      dsimp [bad2L] at hnb
      push Not at hnb
      have hBm_pos : (0 : ℝ) < ((Bclass m).card : ℝ) := by
        have : 0 < (Bclass m).card := by omega
        positivity
      have hBm_le_S : ((Bclass m).card : ℝ) ≤ (S : ℝ) := by
        have : (Bclass m).card ≤ S := by
          calc
            (Bclass m).card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_le_univ _
            _ = S := by simp
        exact_mod_cast this
      have hpm_ge : (s : ℝ) / (2 * (S : ℝ)) ≤ pm m := by
        dsimp [pm]
        exact div_le_div_of_nonneg_left hs_posR.le (mul_pos two_pos hBm_pos) (by linarith)
      have hpm_nn : 0 ≤ pm m := div_nonneg hs_posR.le (mul_nonneg zero_le_two hBm_pos.le)
      have h4w_nn : 0 ≤ ε / (4 * (w : ℝ)) * uCard :=
        mul_nonneg (div_nonneg hε_pos.le (mul_nonneg (by norm_num) hw_pos.le)) hU_pos.le
      have h4u : 4 * uTarget ≤ pm m * (((Bclass m).biUnion F).card : ℝ) / 2 := by
        calc
          4 * uTarget = ((s : ℝ) / (2 * (S : ℝ))) * (ε / (4 * (w : ℝ)) * uCard) / 2 := by
            rw [huTarget_eq]; ring
          _ ≤ pm m * (((Bclass m).biUnion F).card : ℝ) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hpm_ge hWm_4w h4w_nn hpm_nn) zero_le_two
      have hu_nn : 0 ≤ uTarget := by
        rw [huTarget_eq]
        exact mul_nonneg
          (div_nonneg (mul_nonneg hε_pos.le hs_posR.le)
            (mul_nonneg (mul_nonneg (by norm_num) hS_pos.le) hw_pos.le))
          hU_pos.le
      linarith
  · intro v hv
    let m := mv v
    have hm : m ∈ Mact := hmv_mem v hv
    have hAv_ge : thr ≤ ((Av v ∩ (Bclass m).biUnion F).card : ℝ) := hmv_ge v hv
    dsimp only
    split_ifs with hle
    · calc
        ε / (16 * (w : ℝ)) * (((Bclass m).biUnion F).card : ℝ)
            ≤ ε / (4 * (w : ℝ)) * uCard :=
              mul_le_mul
                (div_le_div_of_nonneg_left hε_pos.le (mul_pos (by norm_num) hw_pos) (by linarith))
                (hW_le_U m) (Nat.cast_nonneg _)
                (div_nonneg hε_pos.le (mul_nonneg (by norm_num) hw_pos.le))
        _ ≤ thr := hthr_ge_4w
        _ ≤ ((Av v ∩ (Bclass m).biUnion F).card : ℝ) := hAv_ge
    · have hmb : m ∈ Mbig := Finset.mem_filter.mpr ⟨hm, by dsimp only [m] at hle ⊢; omega⟩
      have hvB : v ∈ VheavyBig := Finset.mem_filter.mpr ⟨hv, hmb⟩
      have hnbU := hg2U m hmb
      dsimp [bad2U] at hnbU
      push Not at hnbU
      have hnb3 := hg3 v hvB
      dsimp [bad3] at hnb3
      push Not at hnb3
      have hpm_nn : 0 ≤ pm m :=
        div_nonneg hs_posR.le (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      have hw1_pos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos w)
      have hV_le : (((Qbig ∩ Bclass m).biUnion F).card : ℝ) ≤ 2 * (pm m * uCard) := by
        have := mul_le_mul_of_nonneg_left (hW_le_U m) hpm_nn
        linarith
      calc
        ε / (16 * (w : ℝ)) * (((Qbig ∩ Bclass m).biUnion F).card : ℝ)
            ≤ ε / (8 * ((w + 1 : ℕ) : ℝ)) * (((Qbig ∩ Bclass m).biUnion F).card : ℝ) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hε_pos.le (mul_pos (by norm_num) hw1_pos) (by linarith))
                (Nat.cast_nonneg _)
        _ ≤ ε / (8 * ((w + 1 : ℕ) : ℝ)) * (2 * (pm m * uCard)) :=
            mul_le_mul_of_nonneg_left hV_le
              (div_nonneg hε_pos.le (mul_nonneg (by norm_num) hw1_pos.le))
        _ = pm m * thr / 2 := by dsimp [thr]; ring
        _ ≤ pm m * ((Av v ∩ (Bclass m).biUnion F).card : ℝ) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAv_ge hpm_nn) zero_le_two
        _ ≤ ((Av v ∩ (Qbig ∩ Bclass m).biUnion F).card : ℝ) := hnb3.le

/-! ## 3. Step 2: Size Equalization Across Active Classes -/

private lemma step2_equalize_sizes
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {w B : ℕ} {ε uTarget : ℝ}
    (hw24 : 24 ≤ w)
    (hε_pos : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (huTarget_pos : 0 < uTarget)
    (hu_hyp : 2 * ((B + w : ℕ) : ℝ) ≤ ε * uTarget / (256 * (w : ℝ)))
    (V : ℕ → Finset α)
    (keyClass : α → ℕ)
    (hV_class : ∀ {m : ℕ} {x : α}, x ∈ V m → keyClass x = m)
    (Mact : Finset ℕ) (hMact_card : Mact.card ≤ w + 1)
    (hV_ge_2u : ∀ m ∈ Mact, 2 * uTarget ≤ ((V m).card : ℝ))
    (Vheavy : Finset ι) (hVheavy_card : Vheavy.card ≤ 2 ^ B)
    (Av : ι → Finset α) (mv : ι → ℕ)
    (hmv_mem : ∀ v ∈ Vheavy, mv v ∈ Mact)
    (hAv_V_ge : ∀ v ∈ Vheavy,
      ε / (16 * (w : ℝ)) * ((V (mv v)).card : ℝ) ≤ ((Av v ∩ V (mv v)).card : ℝ)) :
    ∃ U' : Finset α,
      U' ⊆ Mact.biUnion V ∧
      (∀ m ∈ Mact, uTarget / 2 < ((U' ∩ V m).card : ℝ)) ∧
      (∀ m ∈ Mact, ((U' ∩ V m).card : ℝ) < 2 * uTarget) ∧
      (∀ v ∈ Vheavy, ε / (64 * (w : ℝ)) * uTarget ≤ ((U' ∩ (Av v ∩ V (mv v))).card : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hBw_pos_nat : 0 < B + w := by omega
  let Vall : Finset α := Mact.biUnion V
  let qm : ℕ → ℝ := fun m => uTarget / ((V m).card : ℝ)
  let qKey : α → ℝ := fun x => qm (keyClass x)

  have hV_sub_all : ∀ m ∈ Mact, V m ⊆ Vall :=
    fun m hm => Finset.subset_biUnion_of_mem V hm
  have hqKey_on_V : ∀ m ∈ Mact, ∀ x ∈ V m, qKey x = qm m := by
    intro m _ x hx
    dsimp [qKey]
    rw [hV_class hx]
  have hqKey : ∀ x ∈ Vall, 0 ≤ qKey x ∧ qKey x ≤ 1 := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    rw [hqKey_on_V m hm x hxm]
    have hV2u := hV_ge_2u m hm
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith

  have hexp2_heavy : 4 * ((B + w : ℕ) : ℝ) ≤ ε * uTarget / (128 * (w : ℝ)) := by
    have : ε * uTarget / (128 * (w : ℝ)) = 2 * (ε * uTarget / (256 * (w : ℝ))) := by ring
    linarith
  have hexp2_u8 : 4 * ((B + w : ℕ) : ℝ) ≤ uTarget / 8 := by
    have hcmp : ε * uTarget / (128 * (w : ℝ)) ≤ uTarget / 8 := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
      have hratio : ε / (128 * (w : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc
        ε * uTarget / (128 * (w : ℝ)) = (ε / (128 * (w : ℝ))) * uTarget := by ring
        _ ≤ (1 / 8) * uTarget := mul_le_mul_of_nonneg_right hratio huTarget_pos.le
        _ = uTarget / 8 := by ring
    exact hexp2_heavy.trans hcmp

  let bad2a : ℕ → Finset α → Prop := fun m U' => ((U' ∩ V m).card : ℝ) ≤ uTarget / 2
  let bad2b : ℕ → Finset α → Prop := fun m U' => 2 * uTarget ≤ ((U' ∩ V m).card : ℝ)
  let bad2c : ι → Finset α → Prop :=
    fun v U' =>
      ((U' ∩ (Av v ∩ V (mv v))).card : ℝ) ≤ qm (mv v) * ((Av v ∩ V (mv v)).card : ℝ) / 2

  have hbad2a_le : ∀ m ∈ Mact,
      ∑ U' ∈ Vall.powerset with bad2a m U', bernWeight Vall qKey U' ≤
        Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
    intro m hm
    have hV_pos : (0 : ℝ) < ((V m).card : ℝ) := by linarith [hV_ge_2u m hm]
    have hmean : qm m * ∑ _x ∈ V m, (1 : ℝ) = uTarget := by
      dsimp [qm]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_mul_cancel₀ uTarget hV_pos.ne'
    have hch := bern_chernoff_lower_sub (hV_sub_all m hm) hqKey (hqKey_on_V m hm)
      (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [hmean] at hch
    calc
      ∑ U' ∈ Vall.powerset with bad2a m U', bernWeight Vall qKey U'
          ≤ ∑ U' ∈ Vall.powerset with ∑ _x ∈ U' ∩ V m, (1 : ℝ) ≤ uTarget / 2,
              bernWeight Vall qKey U' := by
            refine sum_bernWeight_filter_mono hqKey fun U' _ hU' => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact hU'
      _ ≤ Real.exp (-uTarget / 8) := hch
      _ ≤ Real.exp (-4 * ((B + w : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)

  have hbad2b_le : ∀ m ∈ Mact,
      ∑ U' ∈ Vall.powerset with bad2b m U', bernWeight Vall qKey U' ≤
        Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
    intro m hm
    have hV_pos : (0 : ℝ) < ((V m).card : ℝ) := by linarith [hV_ge_2u m hm]
    have hmean : qm m * ∑ _x ∈ V m, (1 : ℝ) = uTarget := by
      dsimp [qm]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_mul_cancel₀ uTarget hV_pos.ne'
    have hch := bern_chernoff_upper_sub (hV_sub_all m hm) hqKey (hqKey_on_V m hm)
      (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [hmean] at hch
    calc
      ∑ U' ∈ Vall.powerset with bad2b m U', bernWeight Vall qKey U'
          ≤ ∑ U' ∈ Vall.powerset with 2 * uTarget ≤ ∑ _x ∈ U' ∩ V m, (1 : ℝ),
              bernWeight Vall qKey U' := by
            refine sum_bernWeight_filter_mono hqKey fun U' _ hU' => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact hU'
      _ ≤ Real.exp (-uTarget / 3) := hch
      _ ≤ Real.exp (-4 * ((B + w : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)

  have hμ'_ge : ∀ v ∈ Vheavy,
      ε / (16 * (w : ℝ)) * uTarget ≤ qm (mv v) * ((Av v ∩ V (mv v)).card : ℝ) := by
    intro v hv
    let m := mv v
    have hm : m ∈ Mact := hmv_mem v hv
    have hV_pos : (0 : ℝ) < ((V m).card : ℝ) := by linarith [hV_ge_2u m hm]
    calc
      ε / (16 * (w : ℝ)) * uTarget
          = qm m * (ε / (16 * (w : ℝ)) * ((V m).card : ℝ)) := by
            dsimp [qm]
            rw [mul_left_comm, div_mul_cancel₀ _ hV_pos.ne', mul_comm]
      _ ≤ qm m * ((Av v ∩ V m).card : ℝ) :=
          mul_le_mul_of_nonneg_left (hAv_V_ge v hv) (div_nonneg huTarget_pos.le hV_pos.le)

  have hbad2c_le : ∀ v ∈ Vheavy,
      ∑ U' ∈ Vall.powerset with bad2c v U', bernWeight Vall qKey U' ≤
        Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
    intro v hv
    let m := mv v
    have hm : m ∈ Mact := hmv_mem v hv
    have hsub : Av v ∩ V m ⊆ Vall := Finset.inter_subset_right.trans (hV_sub_all m hm)
    have hq_on : ∀ x ∈ Av v ∩ V m, qKey x = qm m :=
      fun x hx => hqKey_on_V m hm x (Finset.mem_inter.mp hx).2
    have hmean : qm m * ∑ _x ∈ Av v ∩ V m, (1 : ℝ) = qm m * ((Av v ∩ V m).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hch := bern_chernoff_lower_sub hsub hqKey hq_on
      (f := fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    rw [hmean] at hch
    calc
      ∑ U' ∈ Vall.powerset with bad2c v U', bernWeight Vall qKey U'
          ≤ ∑ U' ∈ Vall.powerset with
              ∑ _x ∈ U' ∩ (Av v ∩ V m), (1 : ℝ) ≤ qm m * ((Av v ∩ V m).card : ℝ) / 2,
              bernWeight Vall qKey U' := by
            refine sum_bernWeight_filter_mono hqKey fun U' _ hU' => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact hU'
      _ ≤ Real.exp (-(qm m * ((Av v ∩ V m).card : ℝ)) / 8) := hch
      _ ≤ Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := hμ'_ge v hv
            have h2 : ε * uTarget / (128 * (w : ℝ)) = (ε / (16 * (w : ℝ)) * uTarget) / 8 := by ring
            linarith

  let good2 : Finset α → Prop := fun U' =>
    (∀ m ∈ Mact, ¬ bad2a m U') ∧
    (∀ m ∈ Mact, ¬ bad2b m U') ∧
    (∀ v ∈ Vheavy, ¬ bad2c v U')

  have hStep2_lt :
      ∑ U' ∈ Vall.powerset with ¬ good2 U', bernWeight Vall qKey U' < 1 := by
    let G1 : Finset α → Prop := fun U' => ∃ m ∈ Mact, bad2a m U'
    let G2 : Finset α → Prop := fun U' => ∃ m ∈ Mact, bad2b m U'
    let G3 : Finset α → Prop := fun U' => ∃ v ∈ Vheavy, bad2c v U'
    have hnot : ∀ U' ∈ Vall.powerset, ¬ good2 U' → (G1 U' ∨ G2 U') ∨ G3 U' := by
      intro U' _ hng
      by_contra h
      exact hng ⟨fun m hm hb => h (Or.inl (Or.inl ⟨m, hm, hb⟩)),
        fun m hm hb => h (Or.inl (Or.inr ⟨m, hm, hb⟩)),
        fun v hv hb => h (Or.inr ⟨v, hv, hb⟩)⟩
    have hsumG1 :
        ∑ U' ∈ Vall.powerset with G1 U', bernWeight Vall qKey U' ≤
          (Mact.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ m ∈ Mact, ∑ U' ∈ Vall.powerset with bad2a m U', bernWeight Vall qKey U' :=
            sum_bernWeight_filter_exists_le hqKey Mact bad2a
        _ ≤ ∑ _m ∈ Mact, Real.exp (-4 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad2a_le
        _ = (Mact.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumG2 :
        ∑ U' ∈ Vall.powerset with G2 U', bernWeight Vall qKey U' ≤
          (Mact.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ m ∈ Mact, ∑ U' ∈ Vall.powerset with bad2b m U', bernWeight Vall qKey U' :=
            sum_bernWeight_filter_exists_le hqKey Mact bad2b
        _ ≤ ∑ _m ∈ Mact, Real.exp (-4 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad2b_le
        _ = (Mact.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsumG3 :
        ∑ U' ∈ Vall.powerset with G3 U', bernWeight Vall qKey U' ≤
          (Vheavy.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
      calc
        _ ≤ ∑ v ∈ Vheavy, ∑ U' ∈ Vall.powerset with bad2c v U', bernWeight Vall qKey U' :=
            sum_bernWeight_filter_exists_le hqKey Vheavy bad2c
        _ ≤ ∑ _v ∈ Vheavy, Real.exp (-4 * ((B + w : ℕ) : ℝ)) := Finset.sum_le_sum hbad2c_le
        _ = (Vheavy.card : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcount_nat : 2 * Mact.card + Vheavy.card < 2 ^ (B + w) := by
      have hlt := three_mul_succ_add_two_pow_lt (B := B) hw24
      omega
    have hcountR :
        (Mact.card : ℝ) + (Mact.card : ℝ) + (Vheavy.card : ℝ) ≤ ((2 ^ (B + w) : ℕ) : ℝ) := by
      have : ((2 * Mact.card + Vheavy.card : ℕ) : ℝ) ≤ ((2 ^ (B + w) : ℕ) : ℝ) := by
        exact_mod_cast hcount_nat.le
      push_cast at this ⊢
      linarith
    calc
      ∑ U' ∈ Vall.powerset with ¬ good2 U', bernWeight Vall qKey U'
          ≤ ∑ U' ∈ Vall.powerset with (G1 U' ∨ G2 U') ∨ G3 U', bernWeight Vall qKey U' :=
            sum_bernWeight_filter_mono hqKey hnot
      _ ≤ (∑ U' ∈ Vall.powerset with G1 U' ∨ G2 U', bernWeight Vall qKey U') +
          (∑ U' ∈ Vall.powerset with G3 U', bernWeight Vall qKey U') :=
          sum_bernWeight_filter_union_le hqKey (fun U' => G1 U' ∨ G2 U') G3
      _ ≤ ((∑ U' ∈ Vall.powerset with G1 U', bernWeight Vall qKey U') +
            (∑ U' ∈ Vall.powerset with G2 U', bernWeight Vall qKey U')) +
          (∑ U' ∈ Vall.powerset with G3 U', bernWeight Vall qKey U') :=
          add_le_add (sum_bernWeight_filter_union_le hqKey G1 G2) le_rfl
      _ ≤ ((Mact.card : ℝ) + (Mact.card : ℝ) + (Vheavy.card : ℝ)) *
            Real.exp (-4 * ((B + w : ℕ) : ℝ)) := by linarith
      _ ≤ ((2 ^ (B + w) : ℕ) : ℝ) * Real.exp (-4 * ((B + w : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcountR (Real.exp_pos _).le
      _ < 1 := two_pow_mul_exp_neg_four_lt_one hBw_pos_nat

  obtain ⟨U', hU'pow, hg2a, hg2b, hg2c⟩ := exists_of_sum_bernWeight_lt_one hStep2_lt
  refine ⟨U', Finset.mem_powerset.mp hU'pow, ?_, ?_, ?_⟩
  · intro m hm
    have hnb := hg2a m hm
    dsimp [bad2a] at hnb
    linarith
  · intro m hm
    have hnb := hg2b m hm
    dsimp [bad2b] at hnb
    linarith
  · intro v hv
    have hnb := hg2c v hv
    dsimp [bad2c] at hnb
    push Not at hnb
    have hμ' := hμ'_ge v hv
    have h32 : ε / (64 * (w : ℝ)) * uTarget ≤ (ε / (16 * (w : ℝ)) * uTarget) / 2 := by
      have : (ε / (16 * (w : ℝ)) * uTarget) / 2 = 2 * (ε / (64 * (w : ℝ)) * uTarget) := by ring
      have hnn : 0 ≤ ε / (64 * (w : ℝ)) * uTarget := by positivity
      linarith
    linarith

/-! ## 4. Main Theorem: Lemma 3.2 -/

theorem dyadic_first_probe_hitting
    {w S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ w))}
    (hw24 : 24 ≤ w)
    (hS : 0 < S)
    (st : CacheStruct w S L B ρ U)
    (v₀ : Fin st.numCache)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / 2) (hρ_le : ρ ≤ 1)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ S)
    (hs_hyp : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) / ε ≤ (s : ℝ))
    (hu_hyp : 2 * ((B + w : ℕ) : ℝ) ≤
      ε * (ε * (s : ℝ) / (64 * (S : ℝ) * (w : ℝ)) * (U.card : ℝ)) / (256 * (w : ℝ))) :
    let uTarget : ℝ := ε * (s : ℝ) / (64 * (S : ℝ) * (w : ℝ)) * (U.card : ℝ)
    ∃ (Q : Finset (Fin S)) (U' : Finset (Fin (2 ^ w))),
      Q.card ≤ (w + 1) * s ∧
      U' ⊆ st.active v₀ ∧
      (1 / 2 : ℝ) * uTarget ≤ (U'.card : ℝ) ∧
      (U'.card : ℝ) ≤ 2 * ((w + 1 : ℕ) : ℝ) * uTarget ∧
      (∀ x ∈ U', st.a1 hS v₀ x ∈ Q) ∧
      (∀ v : Fin st.numCache,
        ε * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
        ε / (64 * (w : ℝ)) * uTarget ≤
          (((U' ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q)).card : ℝ)) := by
  dsimp only
  set uTarget : ℝ := ε * (s : ℝ) / (64 * (S : ℝ) * (w : ℝ)) * (U.card : ℝ)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hBw_pos : (0 : ℝ) < ((B + w : ℕ) : ℝ) := by
    have : 0 < B + w := by omega
    positivity
  have hε_half : ε ≤ 1 / 2 := by linarith
  have huTarget_pos : 0 < uTarget := by
    by_contra h
    push Not at h
    have hnum : ε * uTarget / (256 * (w : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε_pos.le h) (by positivity)
    linarith
  have hU_posR : (0 : ℝ) < (U.card : ℝ) := by
    by_contra h
    push Not at h
    have hU0 : (U.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have : uTarget = 0 := by simp [uTarget, hU0]
    linarith
  have hε_s : 200 * (w : ℝ) * ((B + w : ℕ) : ℝ) ≤ ε * (s : ℝ) := by
    have := (div_le_iff₀ hε_pos).mp hs_hyp
    linarith

  -- Dyadic partition of cells by load under `v₀`
  let F : Fin S → Finset (Fin (2 ^ w)) :=
    fun c => (st.active v₀).filter (fun x => st.a1 hS v₀ x = c)
  have hF_sub_active : ∀ c, F c ⊆ st.active v₀ := fun c => Finset.filter_subset _ _
  have hF_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂) := by
    intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hF_card_le : ∀ c, (F c).card ≤ 2 ^ w := by
    intro c
    calc
      (F c).card ≤ (Finset.univ : Finset (Fin (2 ^ w))).card := Finset.card_le_univ _
      _ = 2 ^ w := by simp

  let Bclass : ℕ → Finset (Fin S) :=
    fun m => Finset.univ.filter (fun c : Fin S => 2 ^ m ≤ (F c).card ∧ (F c).card < 2 ^ (m + 1))
  have hBclass_bounds : ∀ m, ∀ c ∈ Bclass m, 2 ^ m ≤ (F c).card ∧ (F c).card < 2 ^ (m + 1) :=
    fun _ _ hc => (Finset.mem_filter.mp hc).2
  have hBclass_log : ∀ {m : ℕ} {c : Fin S}, c ∈ Bclass m → Nat.log 2 (F c).card = m := by
    intro m c hc
    have hb := hBclass_bounds m c hc
    have hpos : (F c).card ≠ 0 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos⟩)).mpr hb
  have hBclass_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (Bclass m₁) (Bclass m₂) := by
    intro m₁ m₂ hne
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ => ?_
    exact hne ((hBclass_log hc₁).symm.trans (hBclass_log hc₂))

  let W : ℕ → Finset (Fin (2 ^ w)) := fun m => (Bclass m).biUnion F
  have hW_sub_active : ∀ m, W m ⊆ st.active v₀ := by
    intro m x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨c, _, hxc⟩ := hx
    exact hF_sub_active c hxc
  have hW_le_U : ∀ m, ((W m).card : ℝ) ≤ (U.card : ℝ) := fun m => by
    exact_mod_cast Finset.card_le_card ((hW_sub_active m).trans (st.hActiveSub v₀))
  have hW_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (W m₁) (W m₂) := by
    intro m₁ m₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [Finset.mem_biUnion] at hx₁ hx₂
    obtain ⟨c₁, hc₁, hxc₁⟩ := hx₁
    obtain ⟨c₂, hc₂, hxc₂⟩ := hx₂
    have heq : c₁ = c₂ := by
      rw [Finset.mem_filter] at hxc₁ hxc₂
      exact hxc₁.2.symm.trans hxc₂.2
    subst heq
    exact Finset.disjoint_left.mp (hBclass_disj m₁ m₂ hne) hc₁ hc₂
  have hW_union : (Finset.range (w + 1)).biUnion W = st.active v₀ := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨m, _, hxm⟩ := hx
      exact hW_sub_active m hxm
    · intro hx
      let c := st.a1 hS v₀ x
      have hxc : x ∈ F c := Finset.mem_filter.mpr ⟨hx, rfl⟩
      have hFc_pos : 0 < (F c).card := Finset.card_pos.mpr ⟨x, hxc⟩
      let m := Nat.log 2 (F c).card
      have hm_lt : m < w + 1 := by
        have hlt_pow : (F c).card < 2 ^ (w + 1) := by
          have := hF_card_le c
          rw [Nat.pow_succ]
          omega
        exact Nat.log_lt_of_lt_pow hFc_pos.ne' hlt_pow
      have hcBm : c ∈ Bclass m := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ c, Nat.pow_log_le_self 2 hFc_pos.ne',
          Nat.lt_pow_succ_log_self (by norm_num) _⟩
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
        Finset.mem_biUnion.mpr ⟨c, hcBm, hxc⟩⟩

  -- Active classes and heavy cache states
  set thr : ℝ := ε / (2 * ((w + 1 : ℕ) : ℝ)) * (U.card : ℝ)
  have hthr_pos : 0 < thr := mul_pos (div_pos hε_pos (by positivity)) hU_posR
  let Mact : Finset ℕ := (Finset.range (w + 1)).filter (fun m => thr ≤ ((W m).card : ℝ))
  let Minact : Finset ℕ := Finset.range (w + 1) \ Mact
  have hMact_card_le : Mact.card ≤ w + 1 := by
    calc
      Mact.card ≤ (Finset.range (w + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = w + 1 := Finset.card_range _
  have hMinact_sum : ∑ m ∈ Minact, ((W m).card : ℝ) ≤ (ε / 2) * (U.card : ℝ) := by
    have hcard : (Minact.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by
      have : Minact.card ≤ (Finset.range (w + 1)).card := Finset.card_le_card Finset.sdiff_subset
      rw [Finset.card_range] at this
      exact_mod_cast this
    calc
      ∑ m ∈ Minact, ((W m).card : ℝ) ≤ ∑ _m ∈ Minact, thr := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_sdiff] at hm
        have hnot : ¬ (thr ≤ ((W m).card : ℝ)) := fun hle =>
          hm.2 (Finset.mem_filter.mpr ⟨hm.1, hle⟩)
        linarith
      _ = (Minact.card : ℝ) * thr := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((w + 1 : ℕ) : ℝ) * thr := mul_le_mul_of_nonneg_right hcard hthr_pos.le
      _ = (ε / 2) * (U.card : ℝ) := mul_thr_eq w ε (U.card : ℝ)

  have hMact_nonempty : Mact.Nonempty := by
    have hsplit :
        ((st.active v₀).card : ℝ) =
          (∑ m ∈ Mact, ((W m).card : ℝ)) + (∑ m ∈ Minact, ((W m).card : ℝ)) := by
      have htot : (st.active v₀).card = ∑ m ∈ Finset.range (w + 1), (W m).card := by
        rw [← hW_union]
        exact Finset.card_biUnion fun m₁ _ m₂ _ hne => hW_disj m₁ m₂ hne
      have htotR : ((st.active v₀).card : ℝ) = ∑ m ∈ Finset.range (w + 1), ((W m).card : ℝ) := by
        exact_mod_cast htot
      rw [htotR, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hact_ge : 2 * ε * (U.card : ℝ) ≤ ((st.active v₀).card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hU_posR.le).trans (st.hActiveCard v₀)
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [hemp, Finset.sum_empty, zero_add] at hsplit
    have : 0 < ε * (U.card : ℝ) := mul_pos hε_pos hU_posR
    linarith

  let Av : Fin st.numCache → Finset (Fin (2 ^ w)) := fun v => st.probeAgree hS v v₀
  let Vheavy : Finset (Fin st.numCache) :=
    Finset.univ.filter (fun v => ε * (U.card : ℝ) ≤ ((Av v).card : ℝ))
  have hVheavy_card_le : Vheavy.card ≤ 2 ^ B := by
    calc
      Vheavy.card ≤ (Finset.univ : Finset (Fin st.numCache)).card := Finset.card_le_univ _
      _ = st.numCache := by simp
      _ ≤ 2 ^ B := st.hNumLe

  have hexists_mv : ∀ v ∈ Vheavy, ∃ m ∈ Mact, thr ≤ ((Av v ∩ W m).card : ℝ) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hAv_sub : Av v ⊆ st.active v₀ := by
      intro x hx
      dsimp [Av, CacheStruct.probeAgree] at hx
      rw [Finset.mem_filter, Finset.mem_inter] at hx
      exact hx.1.2
    have hAv_eq : Av v = (Finset.range (w + 1)).biUnion (fun m => Av v ∩ W m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hx
        have hx' : x ∈ (Finset.range (w + 1)).biUnion W := hW_union.symm ▸ hAv_sub hx
        rw [Finset.mem_biUnion] at hx'
        obtain ⟨m, hm, hxm⟩ := hx'
        exact ⟨m, hm, hx, hxm⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    have hAv_card : (Av v).card = ∑ m ∈ Finset.range (w + 1), (Av v ∩ W m).card := by
      conv_lhs => rw [hAv_eq]
      exact Finset.card_biUnion fun m₁ _ m₂ _ hne =>
        (hW_disj m₁ m₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hAv_split :
        ((Av v).card : ℝ) =
          (∑ m ∈ Mact, ((Av v ∩ W m).card : ℝ)) + (∑ m ∈ Minact, ((Av v ∩ W m).card : ℝ)) := by
      have hR : ((Av v).card : ℝ) = ∑ m ∈ Finset.range (w + 1), ((Av v ∩ W m).card : ℝ) := by
        exact_mod_cast hAv_card
      rw [hR, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hinact_le : ∑ m ∈ Minact, ((Av v ∩ W m).card : ℝ) ≤ (ε / 2) * (U.card : ℝ) := by
      refine le_trans (Finset.sum_le_sum fun m _ => ?_) hMinact_sum
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hact_sum : (ε / 2) * (U.card : ℝ) ≤ ∑ m ∈ Mact, ((Av v ∩ W m).card : ℝ) := by
      linarith [hv.2]
    by_contra hall
    push Not at hall
    have hlt : ∑ m ∈ Mact, ((Av v ∩ W m).card : ℝ) < ∑ _m ∈ Mact, thr :=
      Finset.sum_lt_sum_of_nonempty hMact_nonempty hall
    have hcardR : (Mact.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast hMact_card_le
    have hle : ∑ _m ∈ Mact, thr ≤ (ε / 2) * (U.card : ℝ) := by
      calc
        ∑ _m ∈ Mact, thr = (Mact.card : ℝ) * thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((w + 1 : ℕ) : ℝ) * thr := mul_le_mul_of_nonneg_right hcardR hthr_pos.le
        _ = (ε / 2) * (U.card : ℝ) := mul_thr_eq w ε (U.card : ℝ)
    linarith

  let mv : Fin st.numCache → ℕ :=
    fun v => if h : v ∈ Vheavy then Classical.choose (hexists_mv v h) else 0
  have hmv_mem : ∀ v ∈ Vheavy, mv v ∈ Mact := by
    intro v hv; dsimp [mv]; rw [dite_eq_left hv]
    exact (Classical.choose_spec (hexists_mv v hv)).1
  have hmv_ge : ∀ v ∈ Vheavy, thr ≤ ((Av v ∩ W (mv v)).card : ℝ) := by
    intro v hv; dsimp [mv]; rw [dite_eq_left hv]
    exact (Classical.choose_spec (hexists_mv v hv)).2

  -- Apply Step 1 and Step 2
  obtain ⟨Qclass, hQclass_sub, hQclass_card, hV_ge_2u, hAv_V_ge⟩ :=
    step1_select_cells hw24 hS hε_pos hε_half hs_pos hs_le hU_posR rfl hε_s
      F hF_disj Bclass hBclass_bounds hBclass_log
      Mact hMact_card_le hW_le_U (fun m hm => (Finset.mem_filter.mp hm).2)
      Vheavy hVheavy_card_le Av mv hmv_mem hmv_ge

  let V : ℕ → Finset (Fin (2 ^ w)) := fun m => (Qclass m).biUnion F
  let keyClass : Fin (2 ^ w) → ℕ := fun x => Nat.log 2 (F (st.a1 hS v₀ x)).card
  have hV_a1 : ∀ {m : ℕ} {x : Fin (2 ^ w)}, x ∈ V m → st.a1 hS v₀ x ∈ Qclass m := by
    intro m x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    rw [Finset.mem_filter] at hxc
    rwa [hxc.2]
  have hV_class : ∀ {m : ℕ} {x : Fin (2 ^ w)}, x ∈ V m → keyClass x = m :=
    fun hx => hBclass_log (hQclass_sub _ (hV_a1 hx))

  obtain ⟨U', hU'_sub_all, hU'_low, hU'_high, hU'_heavy⟩ :=
    step2_equalize_sizes hw24 hε_pos hε_half huTarget_pos hu_hyp
      V keyClass hV_class Mact hMact_card_le hV_ge_2u
      Vheavy hVheavy_card_le Av mv hmv_mem hAv_V_ge

  let Q : Finset (Fin S) := Mact.biUnion Qclass
  refine ⟨Q, U', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      Q.card ≤ ∑ m ∈ Mact, (Qclass m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Mact, s := Finset.sum_le_sum hQclass_card
      _ = Mact.card * s := by simp
      _ ≤ (w + 1) * s := Nat.mul_le_mul_right s hMact_card_le
  · intro x hx
    have hxa := hU'_sub_all hx
    rw [Finset.mem_biUnion] at hxa
    obtain ⟨m, _, hxm⟩ := hxa
    exact hW_sub_active m (Finset.biUnion_subset_biUnion_of_subset_left F (hQclass_sub m) hxm)
  · obtain ⟨m₀, hm₀⟩ := hMact_nonempty
    have hle : ((U' ∩ V m₀).card : ℝ) ≤ (U'.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith [hU'_low m₀ hm₀]
  · have hU'_eq : U' = Mact.biUnion (fun m => U' ∩ V m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hx
        have hxa := hU'_sub_all hx
        rw [Finset.mem_biUnion] at hxa
        obtain ⟨m, hm, hxm⟩ := hxa
        exact ⟨m, hm, hx, hxm⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    have hcard_le : (U'.card : ℝ) ≤ ∑ m ∈ Mact, ((U' ∩ V m).card : ℝ) := by
      have : U'.card ≤ ∑ m ∈ Mact, (U' ∩ V m).card := by
        conv_lhs => rw [hU'_eq]
        exact Finset.card_biUnion_le
      exact_mod_cast this
    have hMactR : (Mact.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast hMact_card_le
    calc
      (U'.card : ℝ) ≤ ∑ m ∈ Mact, ((U' ∩ V m).card : ℝ) := hcard_le
      _ ≤ ∑ _m ∈ Mact, (2 * uTarget) := Finset.sum_le_sum fun m hm => (hU'_high m hm).le
      _ = (Mact.card : ℝ) * (2 * uTarget) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((w + 1 : ℕ) : ℝ) * (2 * uTarget) :=
          mul_le_mul_of_nonneg_right hMactR (mul_nonneg zero_le_two huTarget_pos.le)
      _ = 2 * ((w + 1 : ℕ) : ℝ) * uTarget := by ring
  · intro x hx
    have hxa := hU'_sub_all hx
    rw [Finset.mem_biUnion] at hxa
    obtain ⟨m, hm, hxm⟩ := hxa
    exact Finset.mem_biUnion.mpr ⟨m, hm, hV_a1 hxm⟩
  · intro v hv
    have hvH : v ∈ Vheavy := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    let m := mv v
    have hm : m ∈ Mact := hmv_mem v hvH
    have hsub :
        U' ∩ (Av v ∩ V m) ⊆ (U' ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q) := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_inter] at hx
      obtain ⟨hxU', hxAv, hxVm⟩ := hx
      dsimp [Av, CacheStruct.probeAgree] at hxAv
      rw [Finset.mem_filter, Finset.mem_inter] at hxAv
      rw [Finset.mem_filter, Finset.mem_inter]
      refine ⟨⟨hxU', hxAv.1.1⟩, ?_⟩
      rw [hxAv.2]
      exact Finset.mem_biUnion.mpr ⟨m, hm, hV_a1 hxVm⟩
    have hcard_mono :
        ((U' ∩ (Av v ∩ V m)).card : ℝ) ≤
          (((U' ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (hU'_heavy v hvH).trans hcard_mono

end CellProbeMembership.Internal
