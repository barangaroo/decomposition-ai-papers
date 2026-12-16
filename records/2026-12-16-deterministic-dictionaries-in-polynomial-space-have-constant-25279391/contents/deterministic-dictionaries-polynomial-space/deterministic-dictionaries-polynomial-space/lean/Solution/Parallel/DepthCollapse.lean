import Solution.Prelims
import Solution.Parallel.Defs

/-!
# Direct-Round-Collapse Parallel Delta-Replay Lemma (`Solution.Parallel.DepthCollapse`)

Formalizes Lemma 10.2 of `PROOF.md`:
Given a root-nonempty `ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U`, a fixed base memory
`M_base`, and effective cell/address width `wEff ≥ max(24, bCell)` with
`S, B, r + 1, W_base, dMax + 1 ≤ 2 ^ wEff`, sets
`p₁ := (20 / (ρ * (r + 1))) ^ (1 / (w₁ + 1))` and collapses the **entire** first parallel round
of width `w₁ + 1` in one step to produce a `ParCacheStruct u bCell S rest bOut (ρ / 3) U`
via the disjoint-subsets Bernoulli product identity and `ParROTree.bypassRound1`.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled

/-- Sampling probability `p₁ := (20 / (ρ * (r + 1))) ^ (1 / (w₁ + 1))` for Lemma 10.2. -/
noncomputable def parCollapseP1 (w₁ r : ℕ) (ρ : ℝ) : ℝ :=
  (20 / (ρ * ((r + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((w₁ + 1 : ℕ) : ℝ))

lemma parCollapseP1_pos (w₁ r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < parCollapseP1 w₁ r ρ := by
  unfold parCollapseP1
  exact Real.rpow_pos_of_pos (by positivity) _

lemma parCollapseP1_pow_succ (w₁ r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (parCollapseP1 w₁ r ρ) ^ (w₁ + 1) = 20 / (ρ * ((r + 1 : ℕ) : ℝ)) := by
  unfold parCollapseP1
  have hbase : (0 : ℝ) ≤ 20 / (ρ * ((r + 1 : ℕ) : ℝ)) := by positivity
  have hW_ne : (((w₁ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, one_div_mul_cancel hW_ne, Real.rpow_one]

section Helpers

private abbrev ParPartialMap (α β : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :=
  {f : α → Option β // (Finset.univ.filter (fun a => (f a).isSome)).card ≤ K}

private lemma sigma_fun_apply_eq {α β : Type*} {p : Finset α → Prop}
    {s₁ s₂ : {s : Finset α // p s}} {g₁ : s₁.1 → β} {g₂ : s₂.1 → β}
    (h : (⟨s₁, g₁⟩ : Σ s : {s : Finset α // p s}, s.1 → β) = ⟨s₂, g₂⟩)
    (a : α) (ha₁ : a ∈ s₁.1) (ha₂ : a ∈ s₂.1) :
    g₁ ⟨a, ha₁⟩ = g₂ ⟨a, ha₂⟩ := by
  cases h; rfl

private lemma card_partialMap_le (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] (K : ℕ) :
    Fintype.card (ParPartialMap α β K) ≤
      ∑ k ∈ Finset.range (K + 1), Nat.choose (Fintype.card α) k * (Fintype.card β) ^ k := by
  let encode : ParPartialMap α β K → Σ s : {s : Finset α // s.card ≤ K}, (s.1 → β) :=
    fun ⟨f, hf⟩ =>
      ⟨⟨Finset.univ.filter (fun a => (f a).isSome), hf⟩,
       fun ⟨a, ha⟩ => (f a).get (Finset.mem_filter.mp ha).2⟩
  have hinj : Function.Injective encode := by
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
    have hs : Finset.univ.filter (fun a => (f₁ a).isSome) =
        Finset.univ.filter (fun a => (f₂ a).isSome) := by
      simpa [encode] using congrArg (fun x => x.1.1) h
    apply Subtype.ext; funext a; dsimp only
    by_cases h1 : (f₁ a).isSome
    · have ha1 : a ∈ Finset.univ.filter (fun x => (f₁ x).isSome) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩
      have ha2 : a ∈ Finset.univ.filter (fun x => (f₂ x).isSome) := hs ▸ ha1
      have h2 : (f₂ a).isSome := (Finset.mem_filter.mp ha2).2
      have hval : (f₁ a).get h1 = (f₂ a).get h2 := sigma_fun_apply_eq h a ha1 ha2
      rw [← Option.some_get h1, ← Option.some_get h2, hval]
    · have hna1 : a ∉ Finset.univ.filter (fun x => (f₁ x).isSome) := by simp [h1]
      have hna2 : a ∉ Finset.univ.filter (fun x => (f₂ x).isSome) := hs ▸ hna1
      have h2 : ¬ (f₂ a).isSome := by simpa using hna2
      rw [Option.not_isSome_iff_eq_none.mp h1, Option.not_isSome_iff_eq_none.mp h2]
  calc Fintype.card (ParPartialMap α β K)
      ≤ Fintype.card (Σ s : {s : Finset α // s.card ≤ K}, (s.1 → β)) :=
        Fintype.card_le_of_injective encode hinj
    _ = ∑ s : {s : Finset α // s.card ≤ K}, Fintype.card (s.1 → β) := Fintype.card_sigma
    _ = ∑ s : {s : Finset α // s.card ≤ K}, (Fintype.card β) ^ s.1.card :=
        Finset.sum_congr rfl fun s _ => by rw [Fintype.card_fun, Fintype.card_coe]
    _ = ∑ s ∈ Finset.univ.filter (fun s : Finset α => s.card ≤ K), (Fintype.card β) ^ s.card := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun s : Finset α => s.card ≤ K))
          (by intro s; simp) (fun s : Finset α => (Fintype.card β) ^ s.card)]
    _ = ∑ k ∈ Finset.range (K + 1),
          ∑ s ∈ (Finset.univ.filter (fun s : Finset α => s.card ≤ K)).filter
            (fun s => s.card = k), (Fintype.card β) ^ s.card := by
        symm; refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro s hs; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
    _ = ∑ k ∈ Finset.range (K + 1), Nat.choose (Fintype.card α) k * (Fintype.card β) ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfilt :
            (Finset.univ.filter (fun s : Finset α => s.card ≤ K)).filter (fun s => s.card = k) =
              (Finset.univ : Finset α).powersetCard k := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hkK, h⟩⟩
        rw [hfilt]
        calc ∑ s ∈ (Finset.univ : Finset α).powersetCard k, (Fintype.card β) ^ s.card
            = ∑ _s ∈ (Finset.univ : Finset α).powersetCard k, (Fintype.card β) ^ k :=
                Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
          _ = ((Finset.univ : Finset α).powersetCard k).card * (Fintype.card β) ^ k := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = Nat.choose (Fintype.card α) k * (Fintype.card β) ^ k := by
                rw [Finset.card_powersetCard, Finset.card_univ]

private lemma sum_choose_mul_pow_le_mul_pow (A B D : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∑ k ∈ Finset.range (D + 1), Nat.choose A k * B ^ k ≤ (D + 1) * (A * B) ^ D := by
  have hAB : 1 ≤ A * B := Nat.mul_pos hA hB
  have hterm : ∀ k ∈ Finset.range (D + 1), Nat.choose A k * B ^ k ≤ (A * B) ^ D := fun k hk => by
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : Nat.choose A k ≤ A ^ k := by
      calc Nat.choose A k ≤ Nat.choose A k * k.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
        _ = Nat.descFactorial A k := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ A ^ k := Nat.descFactorial_le_pow A k
    calc Nat.choose A k * B ^ k ≤ A ^ k * B ^ k := Nat.mul_le_mul_right _ hch
      _ = (A * B) ^ k := (Nat.mul_pow A B k).symm
      _ ≤ (A * B) ^ D := Nat.pow_le_pow_right hAB hkD
  calc ∑ k ∈ Finset.range (D + 1), Nat.choose A k * B ^ k
      ≤ (Finset.range (D + 1)).card • ((A * B) ^ D) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (D + 1) * (A * B) ^ D := by rw [Finset.card_range, smul_eq_mul]

private lemma card_subsets_card_le (S W : ℕ) (hS : 1 ≤ S) :
    (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card ≤
      (W + 1) * S ^ W := by
  let encode : {W₀ : Finset (Fin S) // W₀.card ≤ W} → ParPartialMap (Fin S) Unit W :=
    fun ⟨W₀, hW₀⟩ =>
      ⟨fun c => if c ∈ W₀ then some () else none, by
        have hfilt : Finset.univ.filter (fun c => (if c ∈ W₀ then some () else none).isSome) = W₀ := by
          ext c; by_cases hc : c ∈ W₀ <;> simp [hc]
        rw [hfilt]; exact hW₀⟩
  have hinj : Function.Injective encode := by
    intro ⟨W₁, _⟩ ⟨W₂, _⟩ h
    apply Subtype.ext; ext c
    have hc := congrArg (fun x => (x.1 c).isSome) h
    by_cases h1 : c ∈ W₁ <;> by_cases h2 : c ∈ W₂ <;> simp [encode, h1, h2] at hc ⊢
  calc (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card
      = Fintype.card {W₀ : Finset (Fin S) // W₀.card ≤ W} := by rw [Fintype.card_subtype]
    _ ≤ Fintype.card (ParPartialMap (Fin S) Unit W) := Fintype.card_le_of_injective encode hinj
    _ ≤ ∑ k ∈ Finset.range (W + 1), Nat.choose (Fintype.card (Fin S)) k * (Fintype.card Unit) ^ k :=
        card_partialMap_le (Fin S) Unit W
    _ = ∑ k ∈ Finset.range (W + 1), Nat.choose S k * 1 ^ k := by simp
    _ ≤ (W + 1) * (S * 1) ^ W := sum_choose_mul_pow_le_mul_pow S 1 W hS le_rfl
    _ = (W + 1) * S ^ W := by simp

/-- Factorization of `bernWeight` across disjoint subsets `B ⊔ C`. -/
private lemma bernWeight_union_of_disjoint {α : Type*} [DecidableEq α]
    {B C Z₁ Z₂ : Finset α} (hBC : Disjoint B C) (hZ₁ : Z₁ ⊆ B) (hZ₂ : Z₂ ⊆ C) (p₀ : ℝ) :
    bernWeight (B ∪ C) (fun _ => p₀) (Z₁ ∪ Z₂) =
      bernWeight B (fun _ => p₀) Z₁ * bernWeight C (fun _ => p₀) Z₂ := by
  unfold bernWeight
  have hZ : Disjoint Z₁ Z₂ := hBC.mono hZ₁ hZ₂
  have hsdiff : (B ∪ C) \ (Z₁ ∪ Z₂) = (B \ Z₁) ∪ (C \ Z₂) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hB | hC, h1, h2⟩
      · exact Or.inl ⟨hB, h1⟩
      · exact Or.inr ⟨hC, h2⟩
    · rintro (⟨hB, h1⟩ | ⟨hC, h2⟩)
      · exact ⟨Or.inl hB, h1, fun h => Finset.disjoint_left.mp hBC hB (hZ₂ h)⟩
      · exact ⟨Or.inr hC, fun h => Finset.disjoint_right.mp hBC hC (hZ₁ h), h2⟩
  have hds : Disjoint (B \ Z₁) (C \ Z₂) := hBC.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [hsdiff, Finset.prod_union hZ, Finset.prod_union hds]
  ring

/-- **Disjoint-Subsets Bernoulli Product Identity:** for pairwise-disjoint subsets `{F j}_{j ∈ I}`
of `A`, the Bernoulli weight of subsets `Z ⊆ A` containing none of the `F j` equals
`∏ j ∈ I, (1 - p₀ ^ |F j|)`. -/
private lemma sum_bernWeight_none_subset_eq_prod {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (p₀ : ℝ) (I : Finset ι) (F : ι → Finset α) :
    ∀ (A : Finset α),
      (∀ j ∈ I, F j ⊆ A) →
      (∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ → Disjoint (F j₁) (F j₂)) →
      ∑ Z ∈ A.powerset with ∀ j ∈ I, ¬ F j ⊆ Z, bernWeight A (fun _ => p₀) Z =
        ∏ j ∈ I, (1 - p₀ ^ (F j).card) := by
  induction I using Finset.induction_on with
  | empty =>
      intro A _ _
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.prod_empty]
      exact sum_bernWeight_eq_one A (fun _ => p₀)
  | @insert j₀ s hj₀ ih =>
      intro A hsub hdisj
      let B : Finset α := F j₀
      let C : Finset α := A \ B
      have hBA : B ⊆ A := hsub j₀ (Finset.mem_insert_self j₀ s)
      have hBC : Disjoint B C := Finset.disjoint_sdiff
      have hA_eq : B ∪ C = A := Finset.union_sdiff_of_subset hBA
      have hsub_C : ∀ j ∈ s, F j ⊆ C := fun j hj => by
        have hjA : F j ⊆ A := hsub j (Finset.mem_insert_of_mem hj)
        have hdj : Disjoint (F j) B :=
          hdisj j (Finset.mem_insert_of_mem hj) j₀ (Finset.mem_insert_self j₀ s)
            (fun h => hj₀ (h ▸ hj))
        exact Finset.subset_sdiff.mpr ⟨hjA, hdj⟩
      have hdisj_s : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (F j₁) (F j₂) :=
        fun j₁ hj₁ j₂ hj₂ hne =>
          hdisj j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne
      let S1 : Finset (Finset α) := B.powerset.filter (fun Z₁ => Z₁ ≠ B)
      let S2 : Finset (Finset α) := C.powerset.filter (fun Z₂ => ∀ j ∈ s, ¬ F j ⊆ Z₂)
      have hbij :
          ∑ Z ∈ A.powerset with ∀ j ∈ insert j₀ s, ¬ F j ⊆ Z, bernWeight A (fun _ => p₀) Z =
            ∑ p ∈ S1 ×ˢ S2,
              bernWeight B (fun _ => p₀) p.1 * bernWeight C (fun _ => p₀) p.2 := by
        symm
        refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_filter.mp hp1 with ⟨hZ1, hneB⟩
          rcases Finset.mem_filter.mp hp2 with ⟨hZ2, hno⟩
          rw [Finset.mem_powerset] at hZ1 hZ2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · rw [← hA_eq]; exact Finset.union_subset_union hZ1 hZ2
          · intro j hj hFj
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · apply hneB
              refine Finset.Subset.antisymm hZ1 fun a ha => ?_
              rcases Finset.mem_union.mp (hFj ha) with h1 | h2
              · exact h1
              · exact False.elim (Finset.disjoint_left.mp hBC ha (hZ2 h2))
            · apply hno j hjs
              intro a ha
              rcases Finset.mem_union.mp (hFj ha) with h1 | h2
              · exact False.elim (Finset.disjoint_left.mp hBC (hZ1 h1) (hsub_C j hjs ha))
              · exact h2
        · intro p hp q hq heq
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          have hpZ1 : p.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
          have hpZ2 : p.2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
          have hqZ1 : q.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hq1).1
          have hqZ2 : q.2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1
          apply Prod.ext
          · ext a; constructor <;> intro ha
            · rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left p.2 ha) with h1 | h2
              · exact h1
              · exact False.elim (Finset.disjoint_left.mp hBC (hpZ1 ha) (hqZ2 h2))
            · rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_left q.2 ha) with h1 | h2
              · exact h1
              · exact False.elim (Finset.disjoint_left.mp hBC (hqZ1 ha) (hpZ2 h2))
          · ext a; constructor <;> intro ha
            · rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_right p.1 ha) with h1 | h2
              · exact False.elim (Finset.disjoint_left.mp hBC (hqZ1 h1) (hpZ2 ha))
              · exact h2
            · rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right q.1 ha) with h1 | h2
              · exact False.elim (Finset.disjoint_left.mp hBC (hpZ1 h1) (hqZ2 ha))
              · exact h2
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZA, hno⟩
          rw [Finset.mem_powerset] at hZA
          refine ⟨(Z ∩ B, Z \ B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            intro heq
            dsimp only at heq
            apply hno j₀ (Finset.mem_insert_self j₀ s)
            intro a ha
            have haB : a ∈ Z ∩ B := by rw [heq]; exact ha
            exact (Finset.mem_inter.mp haB).1
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hZA Finset.Subset.rfl), ?_⟩
            intro j hjs hFj
            exact hno j (Finset.mem_insert_of_mem hjs) (hFj.trans Finset.sdiff_subset)
          · ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases haB : a ∈ B <;> simp [haB]
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have hZ1 : p.1 ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
          have hZ2 : p.2 ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
          rw [← hA_eq]
          exact (bernWeight_union_of_disjoint hBC hZ1 hZ2 p₀).symm
      rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]
      have hS1 : ∑ Z₁ ∈ S1, bernWeight B (fun _ => p₀) Z₁ = 1 - p₀ ^ B.card := by
        have hBmem : B ∈ B.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
        have hS1_eq : S1 = B.powerset.erase B := by
          ext Z₁; simp [S1, Finset.mem_erase, and_comm]
        have hadd := Finset.add_sum_erase B.powerset (fun Z₁ => bernWeight B (fun _ => p₀) Z₁) hBmem
        rw [sum_bernWeight_eq_one] at hadd
        have hBB : bernWeight B (fun _ => p₀) B = p₀ ^ B.card := by
          simp [bernWeight]
        rw [hS1_eq]; linarith
      have hS2 : ∑ Z₂ ∈ S2, bernWeight C (fun _ => p₀) Z₂ = ∏ j ∈ s, (1 - p₀ ^ (F j).card) :=
        ih C hsub_C hdisj_s
      rw [hS1, hS2, Finset.prod_insert hj₀]

private def parEvalDeltaLog {bCell S r : ℕ}
    (M_base : Mem bCell S) (Z : Finset (Fin S))
    (f : Fin S → Option (Fin (2 ^ bCell)))
    (g : Fin S × Fin r → Option (Fin (2 ^ bCell)))
    (c : Fin S) : (k : ℕ) → k ≤ r → Option (Fin (2 ^ bCell))
  | 0, _ =>
      if c ∈ Z then
        match f c with
        | some v => some v
        | none => some (M_base c)
      else none
  | k + 1, hk =>
      match g (c, ⟨k, by omega⟩) with
      | some v => some v
      | none => parEvalDeltaLog M_base Z f g c k (by omega)

private lemma parEvalDeltaLog_isSome_of_mem {bCell S r : ℕ}
    (M_base : Mem bCell S) (Z : Finset (Fin S))
    (f : Fin S → Option (Fin (2 ^ bCell)))
    (g : Fin S × Fin r → Option (Fin (2 ^ bCell)))
    (c : Fin S) (hc : c ∈ Z) :
    ∀ (k : ℕ) (hk : k ≤ r), (parEvalDeltaLog M_base Z f g c k hk).isSome
  | 0, _ => by dsimp [parEvalDeltaLog]; simp only [hc, ↓reduceIte]; cases f c <;> simp
  | k + 1, hk => by
      dsimp [parEvalDeltaLog]
      cases g (c, ⟨k, by omega⟩) with
      | some _ => simp
      | none => exact parEvalDeltaLog_isSome_of_mem M_base Z f g c hc k (by omega)

private def parExactDeltaInit {bCell S r : ℕ} (M_base : Mem bCell S)
    (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) :
    Fin S → Option (Fin (2 ^ bCell)) :=
  fun a => if a ∈ Z ∧ M ⟨0, by omega⟩ a ≠ M_base a then some (M ⟨0, by omega⟩ a) else none

private def parExactDiffLog {bCell S r : ℕ} (M : Fin (r + 1) → Mem bCell S) :
    Fin S × Fin r → Option (Fin (2 ^ bCell)) :=
  fun p => if M p.2.succ p.1 ≠ M p.2.castSucc p.1 then some (M p.2.succ p.1) else none

private lemma parEvalDeltaLog_exact_some {bCell S r : ℕ}
    (M_base : Mem bCell S) (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) (c : Fin S) :
    ∀ (k : ℕ) (hk : k ≤ r) (v : Fin (2 ^ bCell)),
      parEvalDeltaLog M_base Z (parExactDeltaInit M_base M Z) (parExactDiffLog M) c k hk = some v →
      M ⟨k, by omega⟩ c = v
  | 0, _, v, h => by
      dsimp only [parEvalDeltaLog] at h
      by_cases hc : c ∈ Z
      · simp only [hc, ↓reduceIte] at h
        by_cases hne : M ⟨0, by omega⟩ c ≠ M_base c
        · have hinit : parExactDeltaInit M_base M Z c = some (M ⟨0, by omega⟩ c) := by
            dsimp only [parExactDeltaInit]; exact ite_eq_left ⟨hc, hne⟩
          rw [hinit] at h; exact Option.some.inj h
        · have hinit : parExactDeltaInit M_base M Z c = none := by
            dsimp only [parExactDeltaInit]; exact ite_eq_right (fun hp => hne hp.2)
          rw [hinit] at h; rw [not_ne_iff.mp hne]; exact Option.some.inj h
      · simp only [hc, ↓reduceIte] at h; cases h
  | k + 1, hk, v, h => by
      rw [parEvalDeltaLog] at h
      let i : Fin r := ⟨k, by omega⟩
      by_cases hdiff : M i.succ c ≠ M i.castSucc c
      · have hg : parExactDiffLog M (c, i) = some (M i.succ c) := by
          dsimp [parExactDiffLog]; exact ite_eq_left hdiff
        rw [hg] at h; exact Option.some.inj h
      · have hg : parExactDiffLog M (c, i) = none := by
          dsimp [parExactDiffLog]; exact ite_eq_right hdiff
        rw [hg] at h
        have heq : M ⟨k + 1, by omega⟩ c = M ⟨k, by omega⟩ c := not_ne_iff.mp hdiff
        rw [heq]; exact parEvalDeltaLog_exact_some M_base M Z c k (by omega) v h

private lemma parEvalDeltaLog_exact_none {bCell S r : ℕ}
    (M_base : Mem bCell S) (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) (c : Fin S) :
    ∀ (k : ℕ) (hk : k ≤ r),
      parEvalDeltaLog M_base Z (parExactDeltaInit M_base M Z) (parExactDiffLog M) c k hk = none →
      M ⟨k, by omega⟩ c = M ⟨0, by omega⟩ c
  | 0, _, _ => rfl
  | k + 1, hk, h => by
      rw [parEvalDeltaLog] at h
      let i : Fin r := ⟨k, by omega⟩
      by_cases hdiff : M i.succ c ≠ M i.castSucc c
      · have hg : parExactDiffLog M (c, i) = some (M i.succ c) := by
          dsimp [parExactDiffLog]; exact ite_eq_left hdiff
        rw [hg] at h; cases h
      · have hg : parExactDiffLog M (c, i) = none := by
          dsimp [parExactDiffLog]; exact ite_eq_right hdiff
        rw [hg] at h
        have heq : M ⟨k + 1, by omega⟩ c = M ⟨k, by omega⟩ c := not_ne_iff.mp hdiff
        rw [heq]; exact parEvalDeltaLog_exact_none M_base M Z c k (by omega) h

private lemma card_parExactDiffLog {bCell S r : ℕ} (M : Fin (r + 1) → Mem bCell S) :
    (Finset.univ.filter (fun p : Fin S × Fin r => (parExactDiffLog M p).isSome)).card =
      ∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ) := by
  calc (Finset.univ.filter (fun p : Fin S × Fin r => (parExactDiffLog M p).isSome)).card
      = ∑ p : Fin S × Fin r, if (parExactDiffLog M p).isSome then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ c : Fin S, ∑ i : Fin r, if (parExactDiffLog M (c, i)).isSome then 1 else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ i : Fin r, ∑ c : Fin S, if (parExactDiffLog M (c, i)).isSome then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin r, Internal.hammingDist (M i.castSucc) (M i.succ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        unfold Internal.hammingDist; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, parExactDiffLog]
        by_cases hdiff : M i.succ c ≠ M i.castSucc c
        · rw [ite_eq_left hdiff]; exact ⟨fun _ => hdiff.symm, fun _ => rfl⟩
        · rw [ite_eq_right hdiff]
          have heq : M i.castSucc c = M i.succ c := (not_ne_iff.mp hdiff).symm
          simp [heq]

private abbrev ParRawOmega (bCell S r numCache K M₁ dMax : ℕ) :=
  Fin K ×
  ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁ ×
  (Fin (r + 1) → Fin numCache) ×
  ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax

private def parActiveRaw {u bCell S B r K M₁ dMax : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell S ws B ρ U)
    (Z : Fin K → Finset (Fin S))
    (ω : ParRawOmega bCell S r st.numCache K M₁ dMax) : Finset (Fin (2 ^ u)) :=
  U.filter (fun x =>
    ∃ j : Fin (r + 1), x ∈ st.active (ω.2.2.1 j) ∧ st.addrSet (ω.2.2.1 j) x ⊆ Z ω.1)

private def parTauRaw {u bCell S B r K M₁ dMax : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell S ws B ρ U)
    (Z : Fin K → Finset (Fin S))
    (ω : ParRawOmega bCell S r st.numCache K M₁ dMax) (x : Fin (2 ^ u))
    (hx : x ∈ parActiveRaw st Z ω) : Fin (r + 1) :=
  let s : Finset (Fin (r + 1)) :=
    Finset.univ.filter (fun j =>
      x ∈ st.active (ω.2.2.1 j) ∧ st.addrSet (ω.2.2.1 j) x ⊆ Z ω.1)
  have hne : s.Nonempty := by
    rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  s.min' hne

private lemma parTauRaw_spec {u bCell S B r K M₁ dMax : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell S ws B ρ U)
    (Z : Fin K → Finset (Fin S))
    (ω : ParRawOmega bCell S r st.numCache K M₁ dMax) (x : Fin (2 ^ u))
    (hx : x ∈ parActiveRaw st Z ω) :
    let j := parTauRaw st Z ω x hx
    x ∈ st.active (ω.2.2.1 j) ∧ st.addrSet (ω.2.2.1 j) x ⊆ Z ω.1 := by
  dsimp [parTauRaw]
  set s : Finset (Fin (r + 1)) :=
    Finset.univ.filter (fun j =>
      x ∈ st.active (ω.2.2.1 j) ∧ st.addrSet (ω.2.2.1 j) x ⊆ Z ω.1)
  have hne : s.Nonempty := by
    rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2

private lemma card_option_parRawOmega_le
    {bCell wEff S B numCache w₁ r W dMax : ℕ} {ρ : ℝ}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hρ_pos : 0 < ρ)
    (hNumLe : numCache ≤ 2 ^ B) (hB_le : B ≤ 2 ^ wEff)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW_le : W ≤ 2 ^ wEff)
    (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : parCollapseP1 w₁ r ρ ≤ 1 / 8) :
    let p₁ : ℝ := parCollapseP1 w₁ r ρ
    let K : ℕ := (r + 1) * B + (W + 1) * wEff + 2
    let M₁ : ℕ := Nat.floor (4 * p₁ * (W : ℝ))
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    Fintype.card (Option (ParRawOmega bCell S r numCache K M₁ dMax)) ≤ 2 ^ bOut := by
  dsimp only
  set p₁ : ℝ := parCollapseP1 w₁ r ρ
  set K : ℕ := (r + 1) * B + (W + 1) * wEff + 2
  set M₁ : ℕ := Nat.floor (4 * p₁ * (W : ℝ))
  set bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
    ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
  have hp1_pos : 0 < p₁ := parCollapseP1_pos w₁ r hρ_pos
  have h2w_pos : 1 ≤ 2 ^ wEff := Nat.one_le_two_pow
  have h2b_le : 2 ^ bCell ≤ 2 ^ wEff := Nat.pow_le_pow_right (by norm_num) hbCell_le
  have hw_le_2w : wEff ≤ 2 ^ wEff := Nat.lt_two_pow_self.le
  have hK_le : K ≤ 2 ^ (2 * wEff + 2) := by
    have h1 : (r + 1) * B ≤ 2 ^ wEff * 2 ^ wEff := Nat.mul_le_mul hr_le hB_le
    have h2 : (W + 1) * wEff ≤ 2 * (2 ^ wEff * 2 ^ wEff) := by
      have hW1 : W + 1 ≤ 2 * 2 ^ wEff := by omega
      calc (W + 1) * wEff ≤ (2 * 2 ^ wEff) * 2 ^ wEff := Nat.mul_le_mul hW1 hw_le_2w
        _ = 2 * (2 ^ wEff * 2 ^ wEff) := by ring
    have h3 : 2 ≤ 2 ^ wEff * 2 ^ wEff := by
      have : 2 ≤ 2 ^ wEff := le_trans (by norm_num : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      nlinarith
    have hpow : 4 * (2 ^ wEff * 2 ^ wEff) = 2 ^ (2 * wEff + 2) := by
      rw [← pow_add, show wEff + wEff = 2 * wEff by omega, pow_add]; norm_num; ring
    dsimp [K]; omega
  have hcard_K : (Fintype.card (Fin K) : ℝ) ≤ (2 : ℝ) ^ (2 * (wEff : ℝ) + 2) := by
    rw [Fintype.card_fin]
    have hcast : (K : ℝ) ≤ ((2 ^ (2 * wEff + 2) : ℕ) : ℝ) := by exact_mod_cast hK_le
    refine le_trans hcast (le_of_eq ?_); push_cast; rw [← Real.rpow_natCast]; push_cast; rfl
  have hM1_le_real : (M₁ : ℝ) ≤ 4 * p₁ * (W : ℝ) := Nat.floor_le (by positivity)
  have hM1_le_W : M₁ ≤ W := by
    have hreal : (M₁ : ℝ) ≤ (W : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hcard_init :
      (Fintype.card (ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) ≤
        (2 : ℝ) ^ (8 * p₁ * (W : ℝ) * (wEff : ℝ) + (wEff : ℝ) + 1) := by
    have hnat1 := card_partialMap_le (Fin S) (Fin (2 ^ bCell)) M₁
    simp only [Fintype.card_fin] at hnat1
    have hnat2 := sum_choose_mul_pow_le_mul_pow S (2 ^ bCell) M₁ hS Nat.one_le_two_pow
    have hM1_succ : M₁ + 1 ≤ 2 ^ (wEff + 1) := by rw [pow_succ']; omega
    have hbase : S * 2 ^ bCell ≤ 2 ^ (2 * wEff) := by
      calc S * 2 ^ bCell ≤ 2 ^ wEff * 2 ^ wEff := Nat.mul_le_mul hS_le h2b_le
        _ = 2 ^ (2 * wEff) := by rw [← pow_add, show wEff + wEff = 2 * wEff by omega]
    have hnat : Fintype.card (ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) ≤
        2 ^ (2 * M₁ * wEff + wEff + 1) := by
      calc Fintype.card (ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁)
          ≤ (M₁ + 1) * (S * 2 ^ bCell) ^ M₁ := le_trans hnat1 hnat2
        _ ≤ 2 ^ (wEff + 1) * (2 ^ (2 * wEff)) ^ M₁ :=
            Nat.mul_le_mul hM1_succ (Nat.pow_le_pow_left hbase M₁)
        _ = 2 ^ (2 * M₁ * wEff + wEff + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : (Fintype.card (ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) ≤
        (2 : ℝ) ^ ((2 * M₁ * wEff + wEff + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    refine le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast; have hw_nn : (0 : ℝ) ≤ (wEff : ℝ) := Nat.cast_nonneg wEff; nlinarith
  have hcard_v :
      (Fintype.card (Fin (r + 1) → Fin numCache) : ℝ) ≤
        (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (B : ℝ)) := by
    have hnat : Fintype.card (Fin (r + 1) → Fin numCache) ≤ 2 ^ ((r + 1) * B) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      calc numCache ^ (r + 1) ≤ (2 ^ B) ^ (r + 1) := Nat.pow_le_pow_left hNumLe (r + 1)
        _ = 2 ^ ((r + 1) * B) := by rw [← pow_mul, mul_comm]
    have hcast : (Fintype.card (Fin (r + 1) → Fin numCache) : ℝ) ≤
        ((2 ^ ((r + 1) * B) : ℕ) : ℝ) := by exact_mod_cast hnat
    refine le_trans hcast (le_of_eq ?_); rw [← Nat.cast_mul, Real.rpow_natCast]; norm_cast
  have hcard_log :
      (Fintype.card (ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ) ≤
        (2 : ℝ) ^ (3 * (dMax : ℝ) * (wEff : ℝ) + (wEff : ℝ)) := by
    have hnat1 := card_partialMap_le (Fin S × Fin r) (Fin (2 ^ bCell)) dMax
    simp only [Fintype.card_prod, Fintype.card_fin] at hnat1
    have hnat2 := sum_choose_mul_pow_le_mul_pow (S * r) (2 ^ bCell) dMax
      (Nat.mul_pos hS hr) Nat.one_le_two_pow
    have hr_le2w : r ≤ 2 ^ wEff := by omega
    have hbase : S * r * 2 ^ bCell ≤ 2 ^ (3 * wEff) := by
      calc S * r * 2 ^ bCell ≤ 2 ^ wEff * 2 ^ wEff * 2 ^ wEff :=
            Nat.mul_le_mul (Nat.mul_le_mul hS_le hr_le2w) h2b_le
        _ = 2 ^ (3 * wEff) := by
            rw [← pow_add, ← pow_add, show wEff + wEff + wEff = 3 * wEff by omega]
    have hnat : Fintype.card (ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) ≤
        2 ^ (3 * dMax * wEff + wEff) := by
      calc Fintype.card (ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax)
          ≤ (dMax + 1) * (S * r * 2 ^ bCell) ^ dMax := le_trans hnat1 hnat2
        _ ≤ 2 ^ wEff * (2 ^ (3 * wEff)) ^ dMax :=
            Nat.mul_le_mul hdMax_le (Nat.pow_le_pow_left hbase dMax)
        _ = 2 ^ (3 * dMax * wEff + wEff) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : (Fintype.card (ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ) ≤
        (2 : ℝ) ^ ((3 * dMax * wEff + wEff : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    refine le_trans hcast (le_of_eq ?_); push_cast; rfl
  let E : ℝ := 8 * p₁ * (W : ℝ) * (wEff : ℝ) + ((r + 1 : ℕ) : ℝ) * (B : ℝ) +
    3 * (dMax : ℝ) * (wEff : ℝ) + 4 * (wEff : ℝ) + 3
  have hE_nonneg : 0 ≤ E := by positivity
  have hraw_le : (Fintype.card (ParRawOmega bCell S r numCache K M₁ dMax) : ℝ) ≤ (2 : ℝ) ^ E := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast
    calc (Fintype.card (Fin K) : ℝ) *
          ((Fintype.card (ParPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) *
           ((Fintype.card (Fin (r + 1) → Fin numCache) : ℝ) *
            (Fintype.card (ParPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ)))
        ≤ (2 : ℝ) ^ (2 * (wEff : ℝ) + 2) *
          ((2 : ℝ) ^ (8 * p₁ * (W : ℝ) * (wEff : ℝ) + (wEff : ℝ) + 1) *
           ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * (B : ℝ)) *
            (2 : ℝ) ^ (3 * (dMax : ℝ) * (wEff : ℝ) + (wEff : ℝ)))) := by
          refine mul_le_mul hcard_K ?_ (by positivity) (by positivity)
          refine mul_le_mul hcard_init ?_ (by positivity) (by positivity)
          exact mul_le_mul hcard_v hcard_log (by positivity) (by positivity)
      _ = (2 : ℝ) ^ E := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; dsimp [E]; ring
  have hopt_real :
      (Fintype.card (Option (ParRawOmega bCell S r numCache K M₁ dMax)) : ℝ) ≤ ((2 ^ bOut : ℕ) : ℝ) := by
    rw [Fintype.card_option]; push_cast
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE_nonneg
    have hE1_le : E + 1 ≤ (bOut : ℝ) := by
      have hceil := Nat.le_ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
        ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
      have hw_real : (24 : ℝ) ≤ (wEff : ℝ) := by exact_mod_cast hw24
      dsimp [E]; linarith
    calc (Fintype.card (ParRawOmega bCell S r numCache K M₁ dMax) : ℝ) + 1
        ≤ (2 : ℝ) ^ E + (2 : ℝ) ^ E := by linarith
      _ = (2 : ℝ) ^ E * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (E + 1) := (Real.rpow_add (by norm_num) E 1).symm
      _ ≤ (2 : ℝ) ^ (bOut : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1_le
      _ = (2 : ℝ) ^ bOut := Real.rpow_natCast 2 bOut
  exact_mod_cast hopt_real

private lemma par_single_draw_bad_lt_half {u bCell S w₁ B r W : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (hρ_pos : 0 < ρ)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp1_le : parCollapseP1 w₁ r ρ ≤ 1 / 8)
    (v : Fin (r + 1) → Fin st.numCache)
    (hOverlap : ∀ a b : Fin (r + 1), a < b →
      ((st.probeOverlap (v a) (v b)).card : ℝ) <
        ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ))
    (W₀ : Finset (Fin S)) (hW₀ : W₀.card ≤ W) :
    let p₁ : ℝ := parCollapseP1 w₁ r ρ
    let Good : Finset (Fin S) → Prop := fun Z =>
      ((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
      (ρ / 3) * (U.card : ℝ) ≤
        ((U.filter (fun x =>
          ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z)).card : ℝ)
    ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with ¬ Good Z,
      bernWeight Finset.univ (fun _ => p₁) Z < 1 / 2 := by
  classical
  dsimp only
  set p₁ : ℝ := parCollapseP1 w₁ r ρ
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hp1_pos : 0 < p₁ := parCollapseP1_pos w₁ r hρ_pos
  have hp1_le1 : p₁ ≤ 1 := by linarith
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hp1_unit : ∀ c ∈ (Finset.univ : Finset (Fin S)), 0 ≤ p₁ ∧ p₁ ≤ 1 := fun _ _ =>
    ⟨hp1_pos.le, hp1_le1⟩
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have h01 := hOverlap ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hcoeff_pos : 0 < ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hnonneg : (0 : ℝ) ≤ ((st.probeOverlap (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)).card : ℝ) :=
      Nat.cast_nonneg _
    exact pos_of_mul_pos_right (lt_of_le_of_lt hnonneg h01) hcoeff_pos.le
  let I : Fin (2 ^ u) → Finset (Fin (r + 1)) := fun x =>
    Finset.univ.filter (fun j => x ∈ st.active (v j))
  let Ufreq : Finset (Fin (2 ^ u)) :=
    U.filter (fun x => (ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ))
  have hUfreq_card : (ρ / 2) * (U.card : ℝ) ≤ (Ufreq.card : ℝ) := by
    have hdouble :
        ∑ j : Fin (r + 1), ((st.active (v j)).card : ℝ) = ∑ x ∈ U, ((I x).card : ℝ) := by
      have hnat : ∑ j : Fin (r + 1), (st.active (v j)).card = ∑ x ∈ U, (I x).card := by
        have hl : ∀ j : Fin (r + 1),
            (st.active (v j)).card = ∑ x ∈ U, if x ∈ st.active (v j) then 1 else 0 := fun j => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext x; simp only [Finset.mem_filter, iff_and_self]
          exact fun hx => st.hActiveSub (v j) hx
        have hr' : ∀ x : Fin (2 ^ u),
            (I x).card = ∑ j : Fin (r + 1), if x ∈ st.active (v j) then 1 else 0 := fun x => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        simp_rw [hl, hr']; exact Finset.sum_comm
      exact_mod_cast hnat
    have hlow : ((r + 1 : ℕ) : ℝ) * (ρ * (U.card : ℝ)) ≤
        ∑ j : Fin (r + 1), ((st.active (v j)).card : ℝ) := by
      calc ((r + 1 : ℕ) : ℝ) * (ρ * (U.card : ℝ))
          = ∑ _j : Fin (r + 1), ρ * (U.card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin (r + 1), ((st.active (v j)).card : ℝ) :=
              Finset.sum_le_sum fun j _ => st.hActiveCard (v j)
    have hsplit := Finset.sum_filter_add_sum_filter_not U
      (fun x => (ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ))
      (fun x => ((I x).card : ℝ))
    have hpart1 : ∑ x ∈ Ufreq, ((I x).card : ℝ) ≤ (Ufreq.card : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      calc ∑ x ∈ Ufreq, ((I x).card : ℝ)
          ≤ ∑ _x ∈ Ufreq, ((r + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun x _ => by
              exact_mod_cast (show (I x).card ≤ r + 1 by simpa [Fintype.card_fin] using Finset.card_le_univ (I x))
        _ = (Ufreq.card : ℝ) * ((r + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpart2 :
        ∑ x ∈ U.filter (fun x => ¬ ((ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ))),
            ((I x).card : ℝ) ≤
          (U.card : ℝ) * ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) := by
      calc ∑ x ∈ U.filter (fun x => ¬ ((ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ))),
              ((I x).card : ℝ)
          ≤ ∑ _x ∈ U.filter (fun x => ¬ ((ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ))),
              ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun x hx => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2)
        _ = ((U.filter (fun x => ¬ ((ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ)))).card : ℝ) *
              ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U.card : ℝ) * ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le U _) (by positivity)
    nlinarith
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.univ.filter (fun p => p.1 < p.2)
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩⟩
  have h2pairs : 2 * pairs.card ≤ (r + 1) ^ 2 := by
    have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨q, hq, hqp⟩
      have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
      have h2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      rw [← hqp] at h1; exact lt_asymm h1 h2
    have hswap : (pairs.image Prod.swap).card = pairs.card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hunion : (pairs ∪ pairs.image Prod.swap).card ≤ (r + 1) * (r + 1) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ (pairs ∪ pairs.image Prod.swap)
    rw [Finset.card_union_of_disjoint hdisj, hswap] at hunion; linarith [sq (r + 1)]
  let Ucoll : Finset (Fin (2 ^ u)) := pairs.biUnion (fun p => st.probeOverlap (v p.1) (v p.2))
  have hUcoll_lt : (Ucoll.card : ℝ) < (ρ / 8) * (U.card : ℝ) := by
    have hbi : (Ucoll.card : ℝ) ≤ ∑ p ∈ pairs, ((st.probeOverlap (v p.1) (v p.2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_lt :
        ∑ p ∈ pairs, ((st.probeOverlap (v p.1) (v p.2)).card : ℝ) <
          ∑ _p ∈ pairs, (ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hpairs_ne fun p hp => hOverlap p.1 p.2 (Finset.mem_filter.mp hp).2
    have hpairs_real : (pairs.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / 2 := by
      have h2r : (2 : ℝ) * (pairs.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2pairs
      linarith
    have hbound :
        ∑ _p ∈ pairs, (ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) ≤ (ρ / 8) * (U.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (pairs.card : ℝ) * (ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ))
          ≤ (((r + 1 : ℕ) : ℝ) ^ 2 / 2) * (ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hpairs_real (by positivity)
        _ = (ρ / 8) * (U.card : ℝ) := by field_simp; ring
    exact lt_of_le_of_lt hbi (lt_of_lt_of_le hsum_lt hbound)
  let Ugood : Finset (Fin (2 ^ u)) := Ufreq \ Ucoll
  have hUgood_gt : (3 * ρ / 8) * (U.card : ℝ) < (Ugood.card : ℝ) := by
    have hsub_union : Ufreq ⊆ Ugood ∪ Ucoll := fun x hx => by
      by_cases hc : x ∈ Ucoll
      · exact Finset.mem_union_right _ hc
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hc⟩)
    have hcard_real : (Ufreq.card : ℝ) ≤ (Ugood.card : ℝ) + (Ucoll.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
    linarith
  have hUgood_pos : (0 : ℝ) < (Ugood.card : ℝ) := lt_trans (by positivity) hUgood_gt
  have hUgood_ne : Ugood.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.card_empty, Nat.cast_zero] at hUgood_pos; exact lt_irrefl 0 hUgood_pos
  have hbad1 :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with 4 * p₁ * (W : ℝ) < ((Z ∩ W₀).card : ℝ),
        bernWeight Finset.univ (fun _ => p₁) Z ≤ 1 / 4 := by
    have ht : 0 < 4 * p₁ * (W : ℝ) := by positivity
    have hm := bern_markov_lt (A := (Finset.univ : Finset (Fin S))) (p := fun _ => p₁) hp1_unit
      (f := fun Z => ((Z ∩ W₀).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) ht
    have hmean :
        ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
          bernWeight Finset.univ (fun _ => p₁) Z * ((Z ∩ W₀).card : ℝ) = (W₀.card : ℝ) * p₁ := by
      have hcard_sum : ∀ Z : Finset (Fin S),
          ((Z ∩ W₀).card : ℝ) = ∑ a ∈ Z, if a ∈ W₀ then (1 : ℝ) else 0 := fun Z => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hcard_sum]; rw [sum_bernWeight_mul_sum]
      have h2 : ∑ a ∈ (Finset.univ : Finset (Fin S)), p₁ * (if a ∈ W₀ then (1 : ℝ) else 0) =
          ∑ a ∈ W₀, p₁ := by
        have hrew : ∀ a : Fin S,
            p₁ * (if a ∈ W₀ then (1 : ℝ) else 0) = if a ∈ W₀ then p₁ else 0 := fun a => by
          split_ifs <;> ring
        simp_rw [hrew]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [hmean] at hm
    have hW₀R : (W₀.card : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW₀
    calc ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with 4 * p₁ * (W : ℝ) < ((Z ∩ W₀).card : ℝ),
            bernWeight Finset.univ (fun _ => p₁) Z
        ≤ (W₀.card : ℝ) * p₁ / (4 * p₁ * (W : ℝ)) := hm
      _ ≤ (W : ℝ) * p₁ / (4 * p₁ * (W : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW₀R hp1_pos.le) ht.le
      _ = 1 / 4 := by field_simp
  let Zmiss : Finset (Fin S) → ℝ := fun Z =>
    ((Ugood.filter (fun x => ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z)).card : ℝ)
  have hEZ :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
        bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z < (Ugood.card : ℝ) / 100 := by
    have hswap :
        ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
          bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z =
        ∑ x ∈ Ugood,
          ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
              ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z,
            bernWeight Finset.univ (fun _ => p₁) Z := by
      calc ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
              bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z
          = ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
              ∑ x ∈ Ugood,
                if (∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z) then
                  bernWeight Finset.univ (fun _ => p₁) Z
                else 0 :=
            Finset.sum_congr rfl fun Z _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ x ∈ Ugood,
              ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
                if (∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z) then
                  bernWeight Finset.univ (fun _ => p₁) Z
                else 0 := Finset.sum_comm
        _ = ∑ x ∈ Ugood,
              ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
                  ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z,
                bernWeight Finset.univ (fun _ => p₁) Z :=
            Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    have hterm : ∀ x ∈ Ugood,
        ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
            ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z,
          bernWeight Finset.univ (fun _ => p₁) Z < 1 / 100 := fun x hx => by
      have hxf : x ∈ Ufreq := (Finset.mem_sdiff.mp hx).1
      have hxc : x ∉ Ucoll := (Finset.mem_sdiff.mp hx).2
      have hIx_card : (ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((I x).card : ℝ) :=
        (Finset.mem_filter.mp hxf).2
      have hdisj : ∀ j₁ ∈ I x, ∀ j₂ ∈ I x, j₁ ≠ j₂ →
          Disjoint (st.addrSet (v j₁) x) (st.addrSet (v j₂) x) := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne_int
        have hnonempty : (st.addrSet (v j₁) x ∩ st.addrSet (v j₂) x).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hne_int
        have hx1 : x ∈ st.active (v j₁) := (Finset.mem_filter.mp hj₁).2
        have hx2 : x ∈ st.active (v j₂) := (Finset.mem_filter.mp hj₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hxc (Finset.mem_biUnion.mpr ⟨(j₁, j₂),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, hnonempty⟩⟩)
        · exact hxc (Finset.mem_biUnion.mpr ⟨(j₂, j₁),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx2, hx1⟩,
              by rwa [Finset.inter_comm]⟩⟩)
      have hsum_eq_prod :
          ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
              ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z,
            bernWeight Finset.univ (fun _ => p₁) Z =
          ∏ j ∈ I x, (1 - p₁ ^ (st.addrSet (v j) x).card) := by
        convert sum_bernWeight_none_subset_eq_prod p₁ (I x) (fun j => st.addrSet (v j) x)
          Finset.univ (fun _ _ => Finset.subset_univ _) hdisj
      rw [hsum_eq_prod]
      have hprod_le :
          ∏ j ∈ I x, (1 - p₁ ^ (st.addrSet (v j) x).card) ≤
            ∏ _j ∈ I x, Real.exp (-(p₁ ^ (w₁ + 1))) := by
        have hstep_le : ∀ j ∈ I x,
            0 ≤ 1 - p₁ ^ (st.addrSet (v j) x).card ∧
            1 - p₁ ^ (st.addrSet (v j) x).card ≤ Real.exp (-(p₁ ^ (w₁ + 1))) := by
          intro j hj
          have h0 : 0 ≤ 1 - p₁ ^ (st.addrSet (v j) x).card := by
            have : p₁ ^ (st.addrSet (v j) x).card ≤ 1 := pow_le_one₀ hp1_pos.le hp1_le1
            linarith
          have hxj : x ∈ st.active (v j) := (Finset.mem_filter.mp hj).2
          have hcard_le : (st.addrSet (v j) x).card ≤ w₁ + 1 :=
            ParROTree.rootAddrSet_card_le (st.hWidths (v j) x hxj)
          have hpow_ge : p₁ ^ (w₁ + 1) ≤ p₁ ^ (st.addrSet (v j) x).card :=
            pow_le_pow_of_le_one hp1_pos.le hp1_le1 hcard_le
          have hexp_le : 1 - p₁ ^ (w₁ + 1) ≤ Real.exp (-(p₁ ^ (w₁ + 1))) := by
            linarith [Real.add_one_le_exp (-(p₁ ^ (w₁ + 1)))]
          exact ⟨h0, by linarith⟩
        have hprod_gen : ∀ s : Finset (Fin (r + 1)),
            (∀ j ∈ s, 0 ≤ 1 - p₁ ^ (st.addrSet (v j) x).card ∧
              1 - p₁ ^ (st.addrSet (v j) x).card ≤ Real.exp (-(p₁ ^ (w₁ + 1)))) →
            ∏ j ∈ s, (1 - p₁ ^ (st.addrSet (v j) x).card) ≤
              ∏ _j ∈ s, Real.exp (-(p₁ ^ (w₁ + 1))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert j s hj ih =>
              intro hs
              rw [Finset.prod_insert hj, Finset.prod_insert hj]
              have hjs := hs j (Finset.mem_insert_self j s)
              have ih' := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
              have hnn : 0 ≤ ∏ k ∈ s, (1 - p₁ ^ (st.addrSet (v k) x).card) :=
                Finset.prod_nonneg fun k hk => (hs k (Finset.mem_insert_of_mem hk)).1
              exact mul_le_mul hjs.2 ih' hnn (Real.exp_pos _).le
        exact hprod_gen (I x) hstep_le
      have hprod_eq :
          ∏ _j ∈ I x, Real.exp (-(p₁ ^ (w₁ + 1))) =
            Real.exp (-(((I x).card : ℝ) * p₁ ^ (w₁ + 1))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
      have hpowW : p₁ ^ (w₁ + 1) = 20 / (ρ * ((r + 1 : ℕ) : ℝ)) :=
        parCollapseP1_pow_succ w₁ r hρ_pos
      have h10 : (10 : ℝ) ≤ ((I x).card : ℝ) * p₁ ^ (w₁ + 1) := by
        rw [hpowW]
        calc (10 : ℝ) = ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) * (20 / (ρ * ((r + 1 : ℕ) : ℝ))) := by
              field_simp; ring
          _ ≤ ((I x).card : ℝ) * (20 / (ρ * ((r + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hIx_card (by positivity)
      have hexp5 : Real.exp (-5) < 1 / 100 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)]
        exact hundred_lt_exp_five
      exact lt_of_le_of_lt (hprod_le.trans hprod_eq.le)
        (lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hexp5)
    calc ∑ x ∈ Ugood,
            ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
                ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z,
              bernWeight Finset.univ (fun _ => p₁) Z
        < ∑ _x ∈ Ugood, (1 / 100 : ℝ) := Finset.sum_lt_sum_of_nonempty hUgood_ne hterm
      _ = (Ugood.card : ℝ) / 100 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad2 :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with (1 / 25 : ℝ) * (Ugood.card : ℝ) ≤ Zmiss Z,
        bernWeight Finset.univ (fun _ => p₁) Z < 1 / 4 := by
    have ht : 0 < (1 / 25 : ℝ) * (Ugood.card : ℝ) := by positivity
    have hm := bern_markov (A := (Finset.univ : Finset (Fin S))) (p := fun _ => p₁) hp1_unit
      (f := Zmiss) (fun _ _ => Nat.cast_nonneg _) ht
    have hdiv : ((Ugood.card : ℝ) / 100) / ((1 / 25 : ℝ) * (Ugood.card : ℝ)) = 1 / 4 := by
      field_simp; ring
    exact lt_of_le_of_lt hm (by rw [← hdiv]; exact div_lt_div_of_pos_right hEZ ht)
  let F1 := (Finset.univ : Finset (Fin S)).powerset.filter
    (fun Z => 4 * p₁ * (W : ℝ) < ((Z ∩ W₀).card : ℝ))
  let F2 := (Finset.univ : Finset (Fin S)).powerset.filter
    (fun Z => (1 / 25 : ℝ) * (Ugood.card : ℝ) ≤ Zmiss Z)
  have hsub :
      (Finset.univ : Finset (Fin S)).powerset.filter (fun Z =>
        ¬ (((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
           (ρ / 3) * (U.card : ℝ) ≤
             ((U.filter (fun x =>
               ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z)).card : ℝ))) ⊆
        F1 ∪ F2 := by
    intro Z hZ; rw [Finset.mem_filter] at hZ; rw [Finset.mem_union]
    by_cases h1 : ((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hZ.1, ?_⟩)
      by_contra h2
      have hZmiss_lt : Zmiss Z < (1 / 25 : ℝ) * (Ugood.card : ℝ) := lt_of_not_ge h2
      have hhit_sub :
          Ugood.filter (fun x => ¬ ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z) ⊆
            U.filter (fun x =>
              ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z) := by
        intro x hx
        have hx_good : x ∈ Ugood := (Finset.mem_filter.mp hx).1
        have hx_hit : ¬ ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z := (Finset.mem_filter.mp hx).2
        have hx_U : x ∈ U := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_good).1).1
        push Not at hx_hit
        rcases hx_hit with ⟨j, hjI, hsubZ⟩
        exact Finset.mem_filter.mpr ⟨hx_U, ⟨j, (Finset.mem_filter.mp hjI).2, hsubZ⟩⟩
      have hpart_card := Finset.card_filter_add_card_filter_not (s := Ugood)
        (p := fun x => ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z)
      have hhit_real : (24 / 25 : ℝ) * (Ugood.card : ℝ) <
          ((Ugood.filter (fun x => ¬ ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z)).card : ℝ) := by
        have hsum_real :
            Zmiss Z + ((Ugood.filter (fun x => ¬ ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z)).card : ℝ) =
              (Ugood.card : ℝ) := by
          dsimp [Zmiss]; exact_mod_cast hpart_card
        linarith
      have hsub_real :
          ((Ugood.filter (fun x => ¬ ∀ j ∈ I x, ¬ st.addrSet (v j) x ⊆ Z)).card : ℝ) ≤
          ((U.filter (fun x =>
            ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hhit_sub
      exact hZ.2 ⟨h1, by nlinarith⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ.1, lt_of_not_ge h1⟩)
  have hle1 :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
          ¬ (((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
             (ρ / 3) * (U.card : ℝ) ≤
               ((U.filter (fun x =>
                 ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z)).card : ℝ)),
          bernWeight Finset.univ (fun _ => p₁) Z ≤
        ∑ Z ∈ F1 ∪ F2, bernWeight Finset.univ (fun _ => p₁) Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun Z _ _ =>
      bernWeight_nonneg hp1_unit (Finset.subset_univ Z)
  have hle2 :
      ∑ Z ∈ F1 ∪ F2, bernWeight Finset.univ (fun _ => p₁) Z ≤
        (∑ Z ∈ F1, bernWeight Finset.univ (fun _ => p₁) Z) +
        (∑ Z ∈ F2, bernWeight Finset.univ (fun _ => p₁) Z) := by
    have hui := Finset.sum_union_inter (s₁ := F1) (s₂ := F2)
      (f := fun Z => bernWeight Finset.univ (fun _ => p₁) Z)
    have hinter_nonneg : 0 ≤ ∑ Z ∈ F1 ∩ F2, bernWeight Finset.univ (fun _ => p₁) Z :=
      Finset.sum_nonneg fun Z _ => bernWeight_nonneg hp1_unit (Finset.subset_univ Z)
    linarith
  linarith

private lemma par_exists_good_family {u bCell S w₁ B r W K : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (hρ_pos : 0 < ρ)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp1_le : parCollapseP1 w₁ r ρ ≤ 1 / 8)
    (hK : ((Fintype.card (Fin (r + 1) → Fin st.numCache) *
      (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card : ℕ) : ℝ) <
      (2 : ℝ) ^ K) :
    let p₁ : ℝ := parCollapseP1 w₁ r ρ
    ∃ Z : Fin K → Finset (Fin S),
      ∀ (v : Fin (r + 1) → Fin st.numCache),
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeOverlap (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        ∀ W₀ : Finset (Fin S), W₀.card ≤ W →
          ∃ α : Fin K,
            ((Z α ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
            (ρ / 3) * (U.card : ℝ) ≤
              ((U.filter (fun x =>
                ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z α)).card : ℝ) := by
  classical
  dsimp only
  set p₁ : ℝ := parCollapseP1 w₁ r ρ
  have hp1_pos : 0 < p₁ := parCollapseP1_pos w₁ r hρ_pos
  have hp1_unit : ∀ c ∈ (Finset.univ : Finset (Fin S)), 0 ≤ p₁ ∧ p₁ ≤ 1 := fun _ _ =>
    ⟨hp1_pos.le, by linarith⟩
  let wt : Finset (Fin S) → ℝ := fun Z => bernWeight Finset.univ (fun _ => p₁) Z
  have hwt_nn : ∀ Z : Finset (Fin S), 0 ≤ wt Z := fun Z =>
    bernWeight_nonneg hp1_unit (Finset.subset_univ Z)
  have hwt_sum : ∑ Z : Finset (Fin S), wt Z = 1 := by
    simpa [wt, Finset.powerset_univ] using sum_bernWeight_eq_one (Finset.univ : Finset (Fin S)) (fun _ => p₁)
  let prodWt : (Fin K → Finset (Fin S)) → ℝ := fun f => ∏ α : Fin K, wt (f α)
  have hprodWt_nn : ∀ f, 0 ≤ prodWt f := fun f => Finset.prod_nonneg fun α _ => hwt_nn (f α)
  have hprodWt_sum : ∑ f : Fin K → Finset (Fin S), prodWt f = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin K) (Z : Finset (Fin S)) => wt Z)]; simp [hwt_sum]
  let Good : (Fin (r + 1) → Fin st.numCache) → Finset (Fin S) → Finset (Fin S) → Prop :=
    fun v W₀ Z =>
      ((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
      (ρ / 3) * (U.card : ℝ) ≤
        ((U.filter (fun x =>
          ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.addrSet (v j) x ⊆ Z)).card : ℝ)
  let I : Finset ((Fin (r + 1) → Fin st.numCache) × Finset (Fin S)) :=
    Finset.univ.filter (fun p =>
      (∀ a b : Fin (r + 1), a < b →
        ((st.probeOverlap (p.1 a) (p.1 b)).card : ℝ) <
          ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) ∧
      p.2.card ≤ W)
  have hI_card : (I.card : ℝ) < (2 : ℝ) ^ K := by
    have hsub : I ⊆ Finset.univ ×ˢ
        (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)) := fun p hp => by
      rw [Finset.mem_filter] at hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩
    have hle : I.card ≤ Fintype.card (Fin (r + 1) → Fin st.numCache) *
        (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card := by
      calc I.card ≤ (Finset.univ ×ˢ (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W))).card :=
            Finset.card_le_card hsub
        _ = Fintype.card (Fin (r + 1) → Fin st.numCache) *
              (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card := by
            rw [Finset.card_product, Finset.card_univ]
    exact lt_of_le_of_lt (by exact_mod_cast hle) hK
  have hfail_p : ∀ p ∈ I,
      ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with ∀ α : Fin K, ¬ Good p.1 p.2 (f α),
        prodWt f ≤ (1 / 2 : ℝ) ^ K := by
    intro p hp
    have hp_spec := (Finset.mem_filter.mp hp).2
    have h1 :
        ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with ∀ α : Fin K, ¬ Good p.1 p.2 (f α),
          prodWt f =
        ∑ f : Fin K → Finset (Fin S),
          ∏ α : Fin K, if ¬ Good p.1 p.2 (f α) then wt (f α) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hall : ∀ α : Fin K, ¬ Good p.1 p.2 (f α)
      · rw [ite_eq_left hall]; dsimp [prodWt]
        exact Finset.prod_congr rfl fun α _ => by rw [ite_eq_left (hall α)]
      · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨α₀, hα₀⟩
        symm; exact Finset.prod_eq_zero (Finset.mem_univ α₀) (by simp [hα₀])
    rw [h1, ← Fintype.prod_sum
      (fun (_ : Fin K) (Z : Finset (Fin S)) => if ¬ Good p.1 p.2 Z then wt Z else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsingle : (∑ Z : Finset (Fin S), if ¬ Good p.1 p.2 Z then wt Z else 0) ≤ 1 / 2 := by
      have hlt := par_single_draw_bad_lt_half hρ_pos st hr hW hp1_le p.1 hp_spec.1 p.2 hp_spec.2
      have heq : (∑ Z : Finset (Fin S), if ¬ Good p.1 p.2 Z then wt Z else 0) =
          ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with ¬ Good p.1 p.2 Z,
            bernWeight Finset.univ (fun _ => p₁) Z := by
        rw [Finset.sum_filter, Finset.powerset_univ]
      rw [heq]; exact le_of_lt hlt
    have hsingle_nn : 0 ≤ ∑ Z : Finset (Fin S), if ¬ Good p.1 p.2 Z then wt Z else 0 :=
      Finset.sum_nonneg fun Z _ => by
        by_cases h : ¬ Good p.1 p.2 Z
        · rw [ite_eq_left h]; exact hwt_nn Z
        · rw [ite_eq_right h]
    exact pow_le_pow_left₀ hsingle_nn hsingle K
  let BadFam : (Fin K → Finset (Fin S)) → Prop := fun f =>
    ∃ p ∈ I, ∀ α : Fin K, ¬ Good p.1 p.2 (f α)
  have hbad_lt :
      ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with BadFam f, prodWt f < 1 := by
    have hunion :
        ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with BadFam f, prodWt f ≤
          ∑ p ∈ I,
            ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with ∀ α : Fin K, ¬ Good p.1 p.2 (f α),
              prodWt f := by
      rw [Finset.sum_filter]
      have hrhs :
          ∑ p ∈ I,
            ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with ∀ α : Fin K, ¬ Good p.1 p.2 (f α),
              prodWt f =
          ∑ f : Fin K → Finset (Fin S),
            ∑ p ∈ I, if ∀ α : Fin K, ¬ Good p.1 p.2 (f α) then prodWt f else 0 := by
        trans ∑ p ∈ I, ∑ f : Fin K → Finset (Fin S),
            if ∀ α : Fin K, ¬ Good p.1 p.2 (f α) then prodWt f else 0
        · exact Finset.sum_congr rfl fun p _ => Finset.sum_filter _ _
        · exact Finset.sum_comm
      rw [hrhs]
      refine Finset.sum_le_sum fun f _ => ?_
      have hterm_nn : ∀ p ∈ I, 0 ≤ (if ∀ α : Fin K, ¬ Good p.1 p.2 (f α) then prodWt f else 0) :=
        fun p _ => by split_ifs <;> [exact hprodWt_nn f; exact le_rfl]
      by_cases hbf : BadFam f
      · rw [ite_eq_left hbf]; rcases hbf with ⟨p₀, hp₀, hp₀f⟩
        calc prodWt f = (if ∀ α : Fin K, ¬ Good p₀.1 p₀.2 (f α) then prodWt f else 0) := by
              rw [ite_eq_left hp₀f]
          _ ≤ ∑ p ∈ I, if ∀ α : Fin K, ¬ Good p.1 p.2 (f α) then prodWt f else 0 :=
              Finset.single_le_sum hterm_nn hp₀
      · rw [ite_eq_right hbf]; exact Finset.sum_nonneg hterm_nn
    have hsum_le :
        ∑ p ∈ I,
          ∑ f ∈ (Finset.univ : Finset (Fin K → Finset (Fin S))) with ∀ α : Fin K, ¬ Good p.1 p.2 (f α),
            prodWt f ≤ (I.card : ℝ) * (1 / 2 : ℝ) ^ K := by
      calc _ ≤ ∑ _p ∈ I, (1 / 2 : ℝ) ^ K := Finset.sum_le_sum hfail_p
        _ = (I.card : ℝ) * (1 / 2 : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt1 : (I.card : ℝ) * (1 / 2 : ℝ) ^ K < 1 := by
      calc (I.card : ℝ) * (1 / 2 : ℝ) ^ K < (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K :=
            mul_lt_mul_of_pos_right hI_card (by positivity)
        _ = (2 * (1 / 2 : ℝ)) ^ K := (mul_pow 2 (1 / 2) K).symm
        _ = 1 := by norm_num
    exact lt_of_le_of_lt (le_trans hunion hsum_le) hlt1
  have hex : ∃ Z : Fin K → Finset (Fin S), ¬ BadFam Z := by
    by_contra hall; push Not at hall
    have hfilt : (Finset.univ : Finset (Fin K → Finset (Fin S))).filter BadFam = Finset.univ := by
      ext f; simp [hall f]
    rw [hfilt, hprodWt_sum] at hbad_lt; exact lt_irrefl 1 hbad_lt
  obtain ⟨Z, hZ⟩ := hex
  refine ⟨Z, fun v hOverlap W₀ hW₀ => ?_⟩
  have hpI : (v, W₀) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOverlap, hW₀⟩
  by_contra hno; push Not at hno
  exact hZ ⟨(v, W₀), hpI, fun α hg => not_lt_of_ge hg.2 (hno α hg.1)⟩

end Helpers

/-- **Lemma 10.2 (Direct-Round-Collapse Parallel Delta-Replay):**
Collapses the entire first parallel round of width `w₁ + 1` in one step (`((w₁ + 1) :: rest) → rest`). -/
theorem par_direct_round_delta_collapse
    {N u bCell wEff S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hB_le : B ≤ 2 ^ wEff)
    (M_base : Mem bCell S)
    (r W dMax : ℕ)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ wEff)
    (hdMax : 1 ≤ dMax) (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : parCollapseP1 w₁ r ρ ≤ 1 / 8) :
    let p₁ : ℝ := parCollapseP1 w₁ r ρ
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    ∃ stOut : ParCacheStruct u bCell S rest bOut (ρ / 3) U,
      ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ) (_hΛ : 1 ≤ Λ)
        (M : Fin (r + 1) → Mem bCell S) (v : Fin (r + 1) → Fin st.numCache)
        (Xj : Fin (r + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_base (M ⟨0, by omega⟩) ≤ W →
        (∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ)) ≤ dMax →
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeOverlap (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        (∀ j : Fin (r + 1), X ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((r + 1 : ℕ) : ℝ) * Λ) X (M ⟨0, by omega⟩) vOut := by
  classical
  have _ := hdMax
  dsimp only
  set p₁ : ℝ := parCollapseP1 w₁ r ρ
  set K : ℕ := (r + 1) * B + (W + 1) * wEff + 2
  set M₁ : ℕ := Nat.floor (4 * p₁ * (W : ℝ))
  set bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
    ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
  have hK_lt :
      ((Fintype.card (Fin (r + 1) → Fin st.numCache) *
        (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card : ℕ) : ℝ) <
      (2 : ℝ) ^ K := by
    have hv_card : Fintype.card (Fin (r + 1) → Fin st.numCache) ≤ 2 ^ ((r + 1) * B) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      calc st.numCache ^ (r + 1) ≤ (2 ^ B) ^ (r + 1) := Nat.pow_le_pow_left st.hNumLe (r + 1)
        _ = 2 ^ ((r + 1) * B) := by rw [← pow_mul, mul_comm]
    have hW_card :
        (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card ≤
          2 ^ ((W + 1) * wEff + 1) := by
      have h1 := card_subsets_card_le S W hS
      have hW1 : W + 1 ≤ 2 ^ (wEff + 1) := by rw [pow_succ']; omega
      calc (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card
          ≤ (W + 1) * S ^ W := h1
        _ ≤ 2 ^ (wEff + 1) * (2 ^ wEff) ^ W := Nat.mul_le_mul hW1 (Nat.pow_le_pow_left hS_le W)
        _ = 2 ^ ((W + 1) * wEff + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hprod_lt :
        Fintype.card (Fin (r + 1) → Fin st.numCache) *
          (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card < 2 ^ K := by
      have hle :
          Fintype.card (Fin (r + 1) → Fin st.numCache) *
            (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card ≤
          2 ^ ((r + 1) * B + (W + 1) * wEff + 1) := by
        calc _ ≤ 2 ^ ((r + 1) * B) * 2 ^ ((W + 1) * wEff + 1) := Nat.mul_le_mul hv_card hW_card
          _ = 2 ^ ((r + 1) * B + (W + 1) * wEff + 1) := by rw [← pow_add, ← Nat.add_assoc]
      exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by dsimp [K]; omega))
    have hcast :
        ((Fintype.card (Fin (r + 1) → Fin st.numCache) *
          (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card : ℕ) : ℝ) <
        ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hprod_lt
    have h2K : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
    rwa [h2K] at hcast
  obtain ⟨Z, hZ⟩ := par_exists_good_family hρ_pos st hr hW hp1_le hK_lt
  let validSet : Finset (Option (ParRawOmega bCell S r st.numCache K M₁ dMax)) :=
    Finset.univ.filter (fun o =>
      match o with
      | none => True
      | some ω => (ρ / 3) * (U.card : ℝ) ≤ ((parActiveRaw st Z ω).card : ℝ))
  have hnone_mem : (none : Option (ParRawOmega bCell S r st.numCache K M₁ dMax)) ∈ validSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
  have hNumPos : 0 < validSet.card := Finset.card_pos.mpr ⟨none, hnone_mem⟩
  have hNumLe : validSet.card ≤ 2 ^ bOut :=
    le_trans (Finset.card_le_univ validSet)
      (card_option_parRawOmega_le hw24 hbCell_le hS hS_le hρ_pos st.hNumLe hB_le
        hr hr_le hW_le hdMax_le hp1_le)
  let equiv := validSet.equivFin
  let stOut : ParCacheStruct u bCell S rest bOut (ρ / 3) U := {
    numCache := validSet.card
    hNumPos := hNumPos
    hNumLe := hNumLe
    active := fun idx =>
      match (equiv.symm idx).1 with
      | none => U
      | some ω => parActiveRaw st Z ω
    hActiveSub := fun idx => by
      cases ho : (equiv.symm idx).1 with
      | none => exact Finset.Subset.refl U
      | some ω => exact Finset.filter_subset _ U
    hActiveCard := fun idx => by
      have hmem := (equiv.symm idx).2
      cases ho : (equiv.symm idx).1 with
      | none =>
          have hU_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
          nlinarith
      | some ω =>
          have hf := (Finset.mem_filter.mp hmem).2
          simpa [ho] using hf
    rtree := fun idx x =>
      match (equiv.symm idx).1 with
      | none => .halt false
      | some ω =>
          if hx : x ∈ parActiveRaw st Z ω then
            let j := parTauRaw st Z ω x hx
            (st.rtree (ω.2.2.1 j) x).bypassRound1
              (fun c => parEvalDeltaLog M_base (Z ω.1) ω.2.1.1 ω.2.2.2.1 c j.val
                (Nat.lt_succ_iff.mp j.isLt))
          else .halt false
    hWidths := fun idx x hx => by
      cases ho : (equiv.symm idx).1 with
      | none => cases rest <;> trivial
      | some ω =>
          have hx' : x ∈ parActiveRaw st Z ω := by simpa [ho] using hx
          simp only [hx', ↓reduceDIte]
          set j := parTauRaw st Z ω x hx'
          have hj := parTauRaw_spec st Z ω x hx'
          exact ParROTree.bypassRound1_roundWidths _ _ (st.hWidths (ω.2.2.1 j) x hj.1)
  }
  refine ⟨stOut, fun X Λ _hΛ M v Xj hBaseDist hDist hOverlap hValid => ?_⟩
  let W₀ : Finset (Fin S) := Finset.univ.filter (fun c => M_base c ≠ M ⟨0, by omega⟩ c)
  have hW₀_card : W₀.card ≤ W := hBaseDist
  obtain ⟨α, hα_inter, hα_hit⟩ := hZ v hOverlap W₀ hW₀_card
  have hinit_card :
      (Finset.univ.filter (fun c => (parExactDeltaInit M_base M (Z α) c).isSome)).card ≤ M₁ := by
    have hfilt :
        Finset.univ.filter (fun c => (parExactDeltaInit M_base M (Z α) c).isSome) = Z α ∩ W₀ := by
      ext c; dsimp only [W₀]
      rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, parExactDeltaInit]
      split_ifs with hc
      · exact ⟨fun _ => ⟨hc.1, hc.2.symm⟩, fun _ => rfl⟩
      · exact ⟨fun h => (by cases h), fun h => False.elim (hc ⟨h.1, h.2.symm⟩)⟩
    rw [hfilt]; exact Nat.le_floor hα_inter
  have hlog_card : (Finset.univ.filter (fun p => (parExactDiffLog M p).isSome)).card ≤ dMax := by
    rw [card_parExactDiffLog]; exact hDist
  let ω : ParRawOmega bCell S r st.numCache K M₁ dMax :=
    (α, ⟨parExactDeltaInit M_base M (Z α), hinit_card⟩, v, ⟨parExactDiffLog M, hlog_card⟩)
  have hω_mem : some ω ∈ validSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_hit⟩
  let vOut : Fin stOut.numCache := equiv ⟨some ω, hω_mem⟩
  have hvOut_symm : (equiv.symm vOut).1 = some ω := by dsimp [vOut]; rw [Equiv.symm_apply_apply]
  have hvOut_active : stOut.active vOut = parActiveRaw st Z ω := by
    dsimp only [stOut]; rw [hvOut_symm]
  have hvOut_eval : ∀ (x : Fin (2 ^ u)) (hx : x ∈ parActiveRaw st Z ω),
      (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) =
        (st.rtree (v (parTauRaw st Z ω x hx)) x).eval (M (parTauRaw st Z ω x hx)) := by
    intro x hx
    set j := parTauRaw st Z ω x hx
    have hj := parTauRaw_spec st Z ω x hx
    have htree : stOut.rtree vOut x =
        (st.rtree (v j) x).bypassRound1
          (fun c => parEvalDeltaLog M_base (Z α) (parExactDeltaInit M_base M (Z α)) (parExactDiffLog M) c
            j.val (Nat.lt_succ_iff.mp j.isLt)) := by
      dsimp only [stOut]; rw [hvOut_symm]; dsimp only [ω]; rw [dite_eq_left hx]
    rw [htree]
    refine ParROTree.bypassRound1_eval _ (M ⟨0, by omega⟩) (M j) ?_ ?_ (st.rtree (v j) x) ?_
    · intro c val hcv
      simpa using parEvalDeltaLog_exact_some M_base M (Z α) c j.val (Nat.lt_succ_iff.mp j.isLt) val hcv
    · intro c hc
      exact (parEvalDeltaLog_exact_none M_base M (Z α) c j.val (Nat.lt_succ_iff.mp j.isLt) hc).symm
    · intro c hc
      have hcZ : c ∈ Z α := hj.2 (List.mem_toFinset.mpr hc)
      exact parEvalDeltaLog_isSome_of_mem M_base (Z α) _ _ c hcZ j.val _
  refine ⟨vOut, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxAct⟩
    rw [hvOut_active] at hxAct; rw [hvOut_eval x hxAct]
    set j := parTauRaw st Z ω x hxAct
    exact (hValid j).2.1 x (Finset.mem_inter.mpr ⟨(hValid j).1 hxX, (parTauRaw_spec st Z ω x hxAct).1⟩)
  · have hsub_pos :
        (stOut.active vOut).filter (fun x => (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) = true) ⊆
          Finset.univ.biUnion (fun j : Fin (r + 1) =>
            (st.active (v j)).filter (fun x => (st.rtree (v j) x).eval (M j) = true)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxAct, heval⟩
      rw [hvOut_active] at hxAct; rw [hvOut_eval x hxAct] at heval
      set j := parTauRaw st Z ω x hxAct
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨(parTauRaw_spec st Z ω x hxAct).1, heval⟩⟩
    have hcard_real :
        (((stOut.active vOut).filter
            (fun x => (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) = true)).card : ℝ) ≤
          ∑ j : Fin (r + 1),
            (((st.active (v j)).filter (fun x => (st.rtree (v j) x).eval (M j) = true)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_pos) Finset.card_biUnion_le
    calc (((stOut.active vOut).filter
            (fun x => (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) = true)).card : ℝ)
        ≤ ∑ j : Fin (r + 1),
            (((st.active (v j)).filter (fun x => (st.rtree (v j) x).eval (M j) = true)).card : ℝ) :=
          hcard_real
      _ ≤ ∑ _j : Fin (r + 1), Λ * (N : ℝ) := Finset.sum_le_sum fun j _ => (hValid j).2.2
      _ = (((r + 1 : ℕ) : ℝ) * Λ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end CellProbeMembership.Parallel
