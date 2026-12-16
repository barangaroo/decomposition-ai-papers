import Solution.Prelims
import Solution.Decoupled.Defs

/-!
# Decoupled Delta-Replay Lemma (Lemma 8.2 — Zero `u`-Dependence)

Decoupled analogue of `Solution/DepthCollapse.lean`:
Given a root-reading decoupled `(L, B, ρ)`-structure `st` on `U ⊆ Fin (2 ^ u)` over `Mem bCell S`,
a fixed base memory `M_base`, and an effective cell/address width `wEff ≥ max(24, bCell)` with
`S, B, r + 1, W, dMax + 1 ≤ 2 ^ wEff`, constructs a decoupled `(L - 1, bOut, ρ / 3)`-structure
`stOut` on `U` over `Mem bCell S` whose advice budget `bOut` depends ONLY on `wEff` (never on `u`
and never linearly on `S`).
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal

section Helpers

private abbrev DecPartialMap (α β : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :=
  {f : α → Option β // (Finset.univ.filter (fun a => (f a).isSome)).card ≤ K}

private lemma sigma_fun_apply_eq {α β : Type*} {p : Finset α → Prop}
    {s₁ s₂ : {s : Finset α // p s}} {g₁ : s₁.1 → β} {g₂ : s₂.1 → β}
    (h : (⟨s₁, g₁⟩ : Σ s : {s : Finset α // p s}, s.1 → β) = ⟨s₂, g₂⟩)
    (a : α) (ha₁ : a ∈ s₁.1) (ha₂ : a ∈ s₂.1) :
    g₁ ⟨a, ha₁⟩ = g₂ ⟨a, ha₂⟩ := by
  cases h; rfl

private lemma card_partialMap_le (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] (K : ℕ) :
    Fintype.card (DecPartialMap α β K) ≤
      ∑ k ∈ Finset.range (K + 1), Nat.choose (Fintype.card α) k * (Fintype.card β) ^ k := by
  let encode : DecPartialMap α β K → Σ s : {s : Finset α // s.card ≤ K}, (s.1 → β) :=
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
  calc Fintype.card (DecPartialMap α β K)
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
  let encode : {W₀ : Finset (Fin S) // W₀.card ≤ W} → DecPartialMap (Fin S) Unit W :=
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
    _ ≤ Fintype.card (DecPartialMap (Fin S) Unit W) := Fintype.card_le_of_injective encode hinj
    _ ≤ ∑ k ∈ Finset.range (W + 1), Nat.choose (Fintype.card (Fin S)) k * (Fintype.card Unit) ^ k :=
        card_partialMap_le (Fin S) Unit W
    _ = ∑ k ∈ Finset.range (W + 1), Nat.choose S k * 1 ^ k := by simp
    _ ≤ (W + 1) * (S * 1) ^ W := sum_choose_mul_pow_le_mul_pow S 1 W hS le_rfl
    _ = (W + 1) * S ^ W := by simp

private def decEvalDeltaLog {bCell S r : ℕ}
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
      | none => decEvalDeltaLog M_base Z f g c k (by omega)

private lemma decEvalDeltaLog_isSome_of_mem {bCell S r : ℕ}
    (M_base : Mem bCell S) (Z : Finset (Fin S))
    (f : Fin S → Option (Fin (2 ^ bCell)))
    (g : Fin S × Fin r → Option (Fin (2 ^ bCell)))
    (c : Fin S) (hc : c ∈ Z) :
    ∀ (k : ℕ) (hk : k ≤ r), (decEvalDeltaLog M_base Z f g c k hk).isSome
  | 0, _ => by dsimp [decEvalDeltaLog]; simp only [hc, ↓reduceIte]; cases f c <;> simp
  | k + 1, hk => by
      dsimp [decEvalDeltaLog]
      cases g (c, ⟨k, by omega⟩) with
      | some _ => simp
      | none => exact decEvalDeltaLog_isSome_of_mem M_base Z f g c hc k (by omega)

private def decExactDeltaInit {bCell S r : ℕ} (M_base : Mem bCell S)
    (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) :
    Fin S → Option (Fin (2 ^ bCell)) :=
  fun a => if a ∈ Z ∧ M ⟨0, by omega⟩ a ≠ M_base a then some (M ⟨0, by omega⟩ a) else none

private def decExactDiffLog {bCell S r : ℕ} (M : Fin (r + 1) → Mem bCell S) :
    Fin S × Fin r → Option (Fin (2 ^ bCell)) :=
  fun p => if M p.2.succ p.1 ≠ M p.2.castSucc p.1 then some (M p.2.succ p.1) else none

private lemma decEvalDeltaLog_exact_some {bCell S r : ℕ}
    (M_base : Mem bCell S) (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) (c : Fin S) :
    ∀ (k : ℕ) (hk : k ≤ r) (v : Fin (2 ^ bCell)),
      decEvalDeltaLog M_base Z (decExactDeltaInit M_base M Z) (decExactDiffLog M) c k hk = some v →
      M ⟨k, by omega⟩ c = v
  | 0, _, v, h => by
      dsimp only [decEvalDeltaLog] at h
      by_cases hc : c ∈ Z
      · simp only [hc, ↓reduceIte] at h
        by_cases hne : M ⟨0, by omega⟩ c ≠ M_base c
        · have hinit : decExactDeltaInit M_base M Z c = some (M ⟨0, by omega⟩ c) := by
            dsimp only [decExactDeltaInit]; exact ite_eq_left ⟨hc, hne⟩
          rw [hinit] at h; exact Option.some.inj h
        · have hinit : decExactDeltaInit M_base M Z c = none := by
            dsimp only [decExactDeltaInit]; exact ite_eq_right (fun hp => hne hp.2)
          rw [hinit] at h; rw [not_ne_iff.mp hne]; exact Option.some.inj h
      · simp only [hc, ↓reduceIte] at h; cases h
  | k + 1, hk, v, h => by
      rw [decEvalDeltaLog] at h
      let i : Fin r := ⟨k, by omega⟩
      by_cases hdiff : M i.succ c ≠ M i.castSucc c
      · have hg : decExactDiffLog M (c, i) = some (M i.succ c) := by
          dsimp [decExactDiffLog]; exact ite_eq_left hdiff
        rw [hg] at h; exact Option.some.inj h
      · have hg : decExactDiffLog M (c, i) = none := by
          dsimp [decExactDiffLog]; exact ite_eq_right hdiff
        rw [hg] at h
        have heq : M ⟨k + 1, by omega⟩ c = M ⟨k, by omega⟩ c := not_ne_iff.mp hdiff
        rw [heq]; exact decEvalDeltaLog_exact_some M_base M Z c k (by omega) v h

private lemma decEvalDeltaLog_exact_none {bCell S r : ℕ}
    (M_base : Mem bCell S) (M : Fin (r + 1) → Mem bCell S) (Z : Finset (Fin S)) (c : Fin S) :
    ∀ (k : ℕ) (hk : k ≤ r),
      decEvalDeltaLog M_base Z (decExactDeltaInit M_base M Z) (decExactDiffLog M) c k hk = none →
      M ⟨k, by omega⟩ c = M ⟨0, by omega⟩ c
  | 0, _, _ => rfl
  | k + 1, hk, h => by
      rw [decEvalDeltaLog] at h
      let i : Fin r := ⟨k, by omega⟩
      by_cases hdiff : M i.succ c ≠ M i.castSucc c
      · have hg : decExactDiffLog M (c, i) = some (M i.succ c) := by
          dsimp [decExactDiffLog]; exact ite_eq_left hdiff
        rw [hg] at h; cases h
      · have hg : decExactDiffLog M (c, i) = none := by
          dsimp [decExactDiffLog]; exact ite_eq_right hdiff
        rw [hg] at h
        have heq : M ⟨k + 1, by omega⟩ c = M ⟨k, by omega⟩ c := not_ne_iff.mp hdiff
        rw [heq]; exact decEvalDeltaLog_exact_none M_base M Z c k (by omega) h

private lemma card_decExactDiffLog {bCell S r : ℕ} (M : Fin (r + 1) → Mem bCell S) :
    (Finset.univ.filter (fun p : Fin S × Fin r => (decExactDiffLog M p).isSome)).card =
      ∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ) := by
  calc (Finset.univ.filter (fun p : Fin S × Fin r => (decExactDiffLog M p).isSome)).card
      = ∑ p : Fin S × Fin r, if (decExactDiffLog M p).isSome then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ c : Fin S, ∑ i : Fin r, if (decExactDiffLog M (c, i)).isSome then 1 else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ i : Fin r, ∑ c : Fin S, if (decExactDiffLog M (c, i)).isSome then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin r, Internal.hammingDist (M i.castSucc) (M i.succ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        unfold Internal.hammingDist; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decExactDiffLog]
        by_cases hdiff : M i.succ c ≠ M i.castSucc c
        · rw [ite_eq_left hdiff]; exact ⟨fun _ => hdiff.symm, fun _ => rfl⟩
        · rw [ite_eq_right hdiff]
          have heq : M i.castSucc c = M i.succ c := (not_ne_iff.mp hdiff).symm
          simp [heq]

private lemma bypass_eval_eq_eval_of_agree {bCell S : ℕ}
    (val : Fin S → Option (Fin (2 ^ bCell))) (M0 Mj : Mem bCell S) (t : ROTree bCell S)
    (hsome : ∀ a v, val a = some v → Mj a = v)
    (hnone : ∀ a, val a = none → Mj a = M0 a) :
    (t.bypass val).eval M0 = t.eval Mj := by
  induction t with
  | halt y => rfl
  | read a next ih =>
      simp only [ROTree.bypass]
      cases hval : val a with
      | some v => simpa [ROTree.eval_read, hsome a v hval] using ih v
      | none => simpa [ROTree.eval_read, hnone a hval] using ih (M0 a)

private abbrev DecRawOmega (bCell S r numCache K M₁ dMax : ℕ) :=
  Fin K ×
  DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁ ×
  (Fin (r + 1) → Fin numCache) ×
  DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax

private def decActiveRaw {u bCell S L B r K M₁ dMax : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (Z : Fin K → Finset (Fin S))
    (ω : DecRawOmega bCell S r st.numCache K M₁ dMax) : Finset (Fin (2 ^ u)) :=
  U.filter (fun x =>
    ∃ j : Fin (r + 1), x ∈ st.active (ω.2.2.1 j) ∧ st.a1 hS (ω.2.2.1 j) x ∈ Z ω.1)

private def decTauRaw {u bCell S L B r K M₁ dMax : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (Z : Fin K → Finset (Fin S))
    (ω : DecRawOmega bCell S r st.numCache K M₁ dMax) (x : Fin (2 ^ u))
    (hx : x ∈ decActiveRaw st hS Z ω) : Fin (r + 1) :=
  let s : Finset (Fin (r + 1)) :=
    Finset.univ.filter (fun j =>
      x ∈ st.active (ω.2.2.1 j) ∧ st.a1 hS (ω.2.2.1 j) x ∈ Z ω.1)
  have hne : s.Nonempty := by
    rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  s.min' hne

private lemma decTauRaw_spec {u bCell S L B r K M₁ dMax : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (Z : Fin K → Finset (Fin S))
    (ω : DecRawOmega bCell S r st.numCache K M₁ dMax) (x : Fin (2 ^ u))
    (hx : x ∈ decActiveRaw st hS Z ω) :
    let j := decTauRaw st hS Z ω x hx
    x ∈ st.active (ω.2.2.1 j) ∧ st.a1 hS (ω.2.2.1 j) x ∈ Z ω.1 := by
  dsimp [decTauRaw]
  set s : Finset (Fin (r + 1)) :=
    Finset.univ.filter (fun j =>
      x ∈ st.active (ω.2.2.1 j) ∧ st.a1 hS (ω.2.2.1 j) x ∈ Z ω.1)
  have hne : s.Nonempty := by
    rcases (Finset.mem_filter.mp hx).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2

/-- Upper bound on `|Option DecRawOmega| ≤ 2 ^ bOut` using `bCell ≤ wEff` (zero `u`-dependence). -/
private lemma card_option_decRawOmega_le
    {bCell wEff S B numCache r W dMax : ℕ} {ρ : ℝ}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hρ_pos : 0 < ρ)
    (hNumLe : numCache ≤ 2 ^ B) (hB_le : B ≤ 2 ^ wEff)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW_le : W ≤ 2 ^ wEff)
    (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    let K : ℕ := (r + 1) * B + (W + 1) * wEff + 2
    let M₁ : ℕ := Nat.floor (4 * p₁ * (W : ℝ))
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    Fintype.card (Option (DecRawOmega bCell S r numCache K M₁ dMax)) ≤ 2 ^ bOut := by
  dsimp only
  set p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
  set K : ℕ := (r + 1) * B + (W + 1) * wEff + 2
  set M₁ : ℕ := Nat.floor (4 * p₁ * (W : ℝ))
  set bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
    ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
  have hp1_pos : 0 < p₁ := by positivity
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
      (Fintype.card (DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) ≤
        (2 : ℝ) ^ (8 * p₁ * (W : ℝ) * (wEff : ℝ) + (wEff : ℝ) + 1) := by
    have hnat1 := card_partialMap_le (Fin S) (Fin (2 ^ bCell)) M₁
    simp only [Fintype.card_fin] at hnat1
    have hnat2 := sum_choose_mul_pow_le_mul_pow S (2 ^ bCell) M₁ hS Nat.one_le_two_pow
    have hM1_succ : M₁ + 1 ≤ 2 ^ (wEff + 1) := by rw [pow_succ']; omega
    have hbase : S * 2 ^ bCell ≤ 2 ^ (2 * wEff) := by
      calc S * 2 ^ bCell ≤ 2 ^ wEff * 2 ^ wEff := Nat.mul_le_mul hS_le h2b_le
        _ = 2 ^ (2 * wEff) := by rw [← pow_add, show wEff + wEff = 2 * wEff by omega]
    have hnat : Fintype.card (DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) ≤
        2 ^ (2 * M₁ * wEff + wEff + 1) := by
      calc Fintype.card (DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁)
          ≤ (M₁ + 1) * (S * 2 ^ bCell) ^ M₁ := le_trans hnat1 hnat2
        _ ≤ 2 ^ (wEff + 1) * (2 ^ (2 * wEff)) ^ M₁ :=
            Nat.mul_le_mul hM1_succ (Nat.pow_le_pow_left hbase M₁)
        _ = 2 ^ (2 * M₁ * wEff + wEff + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : (Fintype.card (DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) ≤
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
      (Fintype.card (DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ) ≤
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
    have hnat : Fintype.card (DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) ≤
        2 ^ (3 * dMax * wEff + wEff) := by
      calc Fintype.card (DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax)
          ≤ (dMax + 1) * (S * r * 2 ^ bCell) ^ dMax := le_trans hnat1 hnat2
        _ ≤ 2 ^ wEff * (2 ^ (3 * wEff)) ^ dMax :=
            Nat.mul_le_mul hdMax_le (Nat.pow_le_pow_left hbase dMax)
        _ = 2 ^ (3 * dMax * wEff + wEff) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : (Fintype.card (DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ) ≤
        (2 : ℝ) ^ ((3 * dMax * wEff + wEff : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    refine le_trans hcast (le_of_eq ?_); push_cast; rfl
  let E : ℝ := 8 * p₁ * (W : ℝ) * (wEff : ℝ) + ((r + 1 : ℕ) : ℝ) * (B : ℝ) +
    3 * (dMax : ℝ) * (wEff : ℝ) + 4 * (wEff : ℝ) + 3
  have hE_nonneg : 0 ≤ E := by positivity
  have hraw_le : (Fintype.card (DecRawOmega bCell S r numCache K M₁ dMax) : ℝ) ≤ (2 : ℝ) ^ E := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast
    calc (Fintype.card (Fin K) : ℝ) *
          ((Fintype.card (DecPartialMap (Fin S) (Fin (2 ^ bCell)) M₁) : ℝ) *
           ((Fintype.card (Fin (r + 1) → Fin numCache) : ℝ) *
            (Fintype.card (DecPartialMap (Fin S × Fin r) (Fin (2 ^ bCell)) dMax) : ℝ)))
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
      (Fintype.card (Option (DecRawOmega bCell S r numCache K M₁ dMax)) : ℝ) ≤ ((2 ^ bOut : ℕ) : ℝ) := by
    rw [Fintype.card_option]; push_cast
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE_nonneg
    have hE1_le : E + 1 ≤ (bOut : ℝ) := by
      have hceil := Nat.le_ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
        ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
      have hw_real : (24 : ℝ) ≤ (wEff : ℝ) := by exact_mod_cast hw24
      dsimp [E]; linarith
    calc (Fintype.card (DecRawOmega bCell S r numCache K M₁ dMax) : ℝ) + 1
        ≤ (2 : ℝ) ^ E + (2 : ℝ) ^ E := by linarith
      _ = (2 : ℝ) ^ E * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (E + 1) := (Real.rpow_add (by norm_num) E 1).symm
      _ ≤ (2 : ℝ) ^ (bOut : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1_le
      _ = (2 : ℝ) ^ bOut := Real.rpow_natCast 2 bOut
  exact_mod_cast hopt_real

private lemma dec_single_draw_bad_lt_half {u bCell S L B r W : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hS : 0 < S) (hρ_pos : 0 < ρ)
    (st : DecCacheStruct u bCell S L B ρ U)
    (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8)
    (v : Fin (r + 1) → Fin st.numCache)
    (hAgree : ∀ a b : Fin (r + 1), a < b →
      ((st.probeAgree hS (v a) (v b)).card : ℝ) <
        ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ))
    (W₀ : Finset (Fin S)) (hW₀ : W₀.card ≤ W) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    let Good : Finset (Fin S) → Prop := fun Z =>
      ((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
      (ρ / 3) * (U.card : ℝ) ≤
        ((U.filter (fun x =>
          ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z)).card : ℝ)
    ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with ¬ Good Z,
      bernWeight Finset.univ (fun _ => p₁) Z < 1 / 2 := by
  classical
  dsimp only
  set p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hp1_pos : 0 < p₁ := by positivity
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hp1_unit : ∀ c ∈ (Finset.univ : Finset (Fin S)), 0 ≤ p₁ ∧ p₁ ≤ 1 := fun _ _ =>
    ⟨hp1_pos.le, by linarith⟩
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have h01 := hAgree ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hcoeff_pos : 0 < ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hnonneg : (0 : ℝ) ≤ ((st.probeAgree hS (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)).card : ℝ) :=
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
  let Ucoll : Finset (Fin (2 ^ u)) := pairs.biUnion (fun p => st.probeAgree hS (v p.1) (v p.2))
  have hUcoll_lt : (Ucoll.card : ℝ) < (ρ / 8) * (U.card : ℝ) := by
    have hbi : (Ucoll.card : ℝ) ≤ ∑ p ∈ pairs, ((st.probeAgree hS (v p.1) (v p.2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_lt :
        ∑ p ∈ pairs, ((st.probeAgree hS (v p.1) (v p.2)).card : ℝ) <
          ∑ _p ∈ pairs, (ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hpairs_ne fun p hp => hAgree p.1 p.2 (Finset.mem_filter.mp hp).2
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
  let A : Fin (2 ^ u) → Finset (Fin S) := fun x => (I x).image (fun j => st.a1 hS (v j) x)
  have hA_card : ∀ x ∈ Ugood, (ρ / 2) * ((r + 1 : ℕ) : ℝ) ≤ ((A x).card : ℝ) := by
    intro x hx
    have hxf : x ∈ Ufreq := (Finset.mem_sdiff.mp hx).1
    have hxc : x ∉ Ucoll := (Finset.mem_sdiff.mp hx).2
    have hinj : Set.InjOn (fun j : Fin (r + 1) => st.a1 hS (v j) x) (I x : Set (Fin (r + 1))) := by
      intro j₁ hj₁ j₂ hj₂ heq; by_contra hne
      have hx1 : x ∈ st.active (v j₁) := (Finset.mem_filter.mp hj₁).2
      have hx2 : x ∈ st.active (v j₂) := (Finset.mem_filter.mp hj₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxc (Finset.mem_biUnion.mpr ⟨(j₁, j₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hx2⟩, heq⟩⟩)
      · exact hxc (Finset.mem_biUnion.mpr ⟨(j₂, j₁),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx2, hx1⟩, heq.symm⟩⟩)
    rw [Finset.card_image_of_injOn hinj]; exact (Finset.mem_filter.mp hxf).2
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
  let Zmiss : Finset (Fin S) → ℝ := fun Z => ((Ugood.filter (fun x => Disjoint (A x) Z)).card : ℝ)
  have hEZ :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
        bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z < (Ugood.card : ℝ) / 100 := by
    have hswap :
        ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
          bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z =
        ∑ x ∈ Ugood,
          ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with Disjoint (A x) Z,
            bernWeight Finset.univ (fun _ => p₁) Z := by
      calc ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
              bernWeight Finset.univ (fun _ => p₁) Z * Zmiss Z
          = ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
              ∑ x ∈ Ugood, if Disjoint (A x) Z then bernWeight Finset.univ (fun _ => p₁) Z else 0 :=
            Finset.sum_congr rfl fun Z _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ x ∈ Ugood,
              ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset,
                if Disjoint (A x) Z then bernWeight Finset.univ (fun _ => p₁) Z else 0 := Finset.sum_comm
        _ = ∑ x ∈ Ugood,
              ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with Disjoint (A x) Z,
                bernWeight Finset.univ (fun _ => p₁) Z :=
            Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    have hterm : ∀ x ∈ Ugood,
        ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with Disjoint (A x) Z,
          bernWeight Finset.univ (fun _ => p₁) Z < 1 / 100 := fun x hx => by
      have hexp := sum_bernWeight_disjoint_le_exp (A := (Finset.univ : Finset (Fin S)))
        (B := A x) (Finset.subset_univ _) (p₀ := p₁) (by linarith)
      have h5 : (5 : ℝ) ≤ p₁ * ((A x).card : ℝ) := by
        calc (5 : ℝ) = p₁ * ((ρ / 2) * ((r + 1 : ℕ) : ℝ)) := by dsimp [p₁]; field_simp; ring
          _ ≤ p₁ * ((A x).card : ℝ) := mul_le_mul_of_nonneg_left (hA_card x hx) hp1_pos.le
      have hexp5 : Real.exp (-5) < 1 / 100 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)]
        exact hundred_lt_exp_five
      exact lt_of_le_of_lt hexp (lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hexp5)
    calc ∑ x ∈ Ugood,
            ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with Disjoint (A x) Z,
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
               ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z)).card : ℝ))) ⊆
        F1 ∪ F2 := by
    intro Z hZ; rw [Finset.mem_filter] at hZ; rw [Finset.mem_union]
    by_cases h1 : ((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hZ.1, ?_⟩)
      by_contra h2
      have hZmiss_lt : Zmiss Z < (1 / 25 : ℝ) * (Ugood.card : ℝ) := lt_of_not_ge h2
      have hhit_sub :
          Ugood.filter (fun x => ¬ Disjoint (A x) Z) ⊆
            U.filter (fun x => ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z) := by
        intro x hx
        have hx_good : x ∈ Ugood := (Finset.mem_filter.mp hx).1
        have hx_hit : ¬ Disjoint (A x) Z := (Finset.mem_filter.mp hx).2
        have hx_U : x ∈ U := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_good).1).1
        rw [Finset.not_disjoint_iff] at hx_hit; rcases hx_hit with ⟨c, hcA, hcZ⟩
        rcases Finset.mem_image.mp hcA with ⟨j, hjI, hjc⟩
        exact Finset.mem_filter.mpr ⟨hx_U, ⟨j, (Finset.mem_filter.mp hjI).2, hjc ▸ hcZ⟩⟩
      have hpart_card := Finset.card_filter_add_card_filter_not (s := Ugood) (p := fun x => Disjoint (A x) Z)
      have hhit_real : (24 / 25 : ℝ) * (Ugood.card : ℝ) <
          ((Ugood.filter (fun x => ¬ Disjoint (A x) Z)).card : ℝ) := by
        have hsum_real : Zmiss Z + ((Ugood.filter (fun x => ¬ Disjoint (A x) Z)).card : ℝ) = (Ugood.card : ℝ) := by
          dsimp [Zmiss]; exact_mod_cast hpart_card
        linarith
      have hsub_real : ((Ugood.filter (fun x => ¬ Disjoint (A x) Z)).card : ℝ) ≤
          ((U.filter (fun x => ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hhit_sub
      exact hZ.2 ⟨h1, by nlinarith⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ.1, lt_of_not_ge h1⟩)
  have hle1 :
      ∑ Z ∈ (Finset.univ : Finset (Fin S)).powerset with
          ¬ (((Z ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
             (ρ / 3) * (U.card : ℝ) ≤
               ((U.filter (fun x =>
                 ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z)).card : ℝ)),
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

private lemma dec_exists_good_family {u bCell S L B r W K : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hS : 0 < S) (hρ_pos : 0 < ρ)
    (st : DecCacheStruct u bCell S L B ρ U)
    (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8)
    (hK : ((Fintype.card (Fin (r + 1) → Fin st.numCache) *
      (Finset.univ.filter (fun W₀ : Finset (Fin S) => W₀.card ≤ W)).card : ℕ) : ℝ) <
      (2 : ℝ) ^ K) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    ∃ Z : Fin K → Finset (Fin S),
      ∀ (v : Fin (r + 1) → Fin st.numCache),
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeAgree hS (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        ∀ W₀ : Finset (Fin S), W₀.card ≤ W →
          ∃ α : Fin K,
            ((Z α ∩ W₀).card : ℝ) ≤ 4 * p₁ * (W : ℝ) ∧
            (ρ / 3) * (U.card : ℝ) ≤
              ((U.filter (fun x =>
                ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z α)).card : ℝ) := by
  classical
  dsimp only
  set p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
  have hp1_pos : 0 < p₁ := by positivity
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
          ∃ j : Fin (r + 1), x ∈ st.active (v j) ∧ st.a1 hS (v j) x ∈ Z)).card : ℝ)
  let I : Finset ((Fin (r + 1) → Fin st.numCache) × Finset (Fin S)) :=
    Finset.univ.filter (fun p =>
      (∀ a b : Fin (r + 1), a < b →
        ((st.probeAgree hS (p.1 a) (p.1 b)).card : ℝ) <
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
      have hlt := dec_single_draw_bad_lt_half hS hρ_pos st hr hW hp1_le p.1 hp_spec.1 p.2 hp_spec.2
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
  refine ⟨Z, fun v hAgree W₀ hW₀ => ?_⟩
  have hpI : (v, W₀) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAgree, hW₀⟩
  by_contra hno; push Not at hno
  exact hZ ⟨(v, W₀), hpI, fun α hg => not_lt_of_ge hg.2 (hno α hg.1)⟩

end Helpers

/-- **Decoupled Delta-Replay Lemma (Lemma 8.2 — zero `u`-dependence).** -/
theorem dec_probe1_resolution_delta_collapse
    {N u bCell wEff S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hL : 1 ≤ L)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (st : DecCacheStruct u bCell S L B ρ U)
    (hrr : st.IsRootReading)
    (hB_le : B ≤ 2 ^ wEff)
    (M_base : Mem bCell S)
    (r W dMax : ℕ)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ wEff)
    (hdMax : 1 ≤ dMax) (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    ∃ stOut : DecCacheStruct u bCell S (L - 1) bOut (ρ / 3) U,
      ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ) (_hΛ : 1 ≤ Λ)
        (M : Fin (r + 1) → Mem bCell S) (v : Fin (r + 1) → Fin st.numCache)
        (Xj : Fin (r + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_base (M ⟨0, by omega⟩) ≤ W →
        (∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ)) ≤ dMax →
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeAgree hS (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        (∀ j : Fin (r + 1), X ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((r + 1 : ℕ) : ℝ) * Λ) X (M ⟨0, by omega⟩) vOut := by
  classical
  have _ := hL
  have _ := hdMax
  dsimp only
  set p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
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
  obtain ⟨Z, hZ⟩ := dec_exists_good_family hS hρ_pos st hr hW hp1_le hK_lt
  let validSet : Finset (Option (DecRawOmega bCell S r st.numCache K M₁ dMax)) :=
    Finset.univ.filter (fun o =>
      match o with
      | none => True
      | some ω => (ρ / 3) * (U.card : ℝ) ≤ ((decActiveRaw st hS Z ω).card : ℝ))
  have hnone_mem : (none : Option (DecRawOmega bCell S r st.numCache K M₁ dMax)) ∈ validSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
  have hNumPos : 0 < validSet.card := Finset.card_pos.mpr ⟨none, hnone_mem⟩
  have hNumLe : validSet.card ≤ 2 ^ bOut :=
    le_trans (Finset.card_le_univ validSet)
      (card_option_decRawOmega_le hw24 hbCell_le hS hS_le hρ_pos st.hNumLe hB_le
        hr hr_le hW_le hdMax_le hp1_le)
  let equiv := validSet.equivFin
  let stOut : DecCacheStruct u bCell S (L - 1) bOut (ρ / 3) U := {
    numCache := validSet.card
    hNumPos := hNumPos
    hNumLe := hNumLe
    active := fun idx =>
      match (equiv.symm idx).1 with
      | none => U
      | some ω => decActiveRaw st hS Z ω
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
          if hx : x ∈ decActiveRaw st hS Z ω then
            let j := decTauRaw st hS Z ω x hx
            (st.rtree (ω.2.2.1 j) x).bypass
              (fun c => decEvalDeltaLog M_base (Z ω.1) ω.2.1.1 ω.2.2.2.1 c j.val
                (Nat.lt_succ_iff.mp j.isLt))
          else .halt false
    hDepth := fun idx x hx => by
      cases ho : (equiv.symm idx).1 with
      | none => simp
      | some ω =>
          have hx' : x ∈ decActiveRaw st hS Z ω := by simpa [ho] using hx
          simp only [hx', ↓reduceDIte]
          set j := decTauRaw st hS Z ω x hx'
          have hj := decTauRaw_spec st hS Z ω x hx'
          refine ROTree.bypass_depth_le_sub_one_of_rootAddrOrZero hS _ (st.rtree (ω.2.2.1 j) x)
            (hrr (ω.2.2.1 j) x hj.1) ?_ (st.hDepth (ω.2.2.1 j) x hj.1)
          exact decEvalDeltaLog_isSome_of_mem M_base (Z ω.1) ω.2.1.1 ω.2.2.2.1 _ hj.2 j.val _
  }
  refine ⟨stOut, fun X Λ _hΛ M v Xj hBaseDist hDist hAgree hValid => ?_⟩
  let W₀ : Finset (Fin S) := Finset.univ.filter (fun c => M_base c ≠ M ⟨0, by omega⟩ c)
  have hW₀_card : W₀.card ≤ W := hBaseDist
  obtain ⟨α, hα_inter, hα_hit⟩ := hZ v hAgree W₀ hW₀_card
  have hinit_card :
      (Finset.univ.filter (fun c => (decExactDeltaInit M_base M (Z α) c).isSome)).card ≤ M₁ := by
    have hfilt :
        Finset.univ.filter (fun c => (decExactDeltaInit M_base M (Z α) c).isSome) = Z α ∩ W₀ := by
      ext c; dsimp only [W₀]
      rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, decExactDeltaInit]
      split_ifs with hc
      · exact ⟨fun _ => ⟨hc.1, hc.2.symm⟩, fun _ => rfl⟩
      · exact ⟨fun h => (by cases h), fun h => False.elim (hc ⟨h.1, h.2.symm⟩)⟩
    rw [hfilt]; exact Nat.le_floor hα_inter
  have hlog_card : (Finset.univ.filter (fun p => (decExactDiffLog M p).isSome)).card ≤ dMax := by
    rw [card_decExactDiffLog]; exact hDist
  let ω : DecRawOmega bCell S r st.numCache K M₁ dMax :=
    (α, ⟨decExactDeltaInit M_base M (Z α), hinit_card⟩, v, ⟨decExactDiffLog M, hlog_card⟩)
  have hω_mem : some ω ∈ validSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_hit⟩
  let vOut : Fin stOut.numCache := equiv ⟨some ω, hω_mem⟩
  have hvOut_symm : (equiv.symm vOut).1 = some ω := by dsimp [vOut]; rw [Equiv.symm_apply_apply]
  have hvOut_active : stOut.active vOut = decActiveRaw st hS Z ω := by
    dsimp only [stOut]; rw [hvOut_symm]
  have hvOut_eval : ∀ (x : Fin (2 ^ u)) (hx : x ∈ decActiveRaw st hS Z ω),
      (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) =
        (st.rtree (v (decTauRaw st hS Z ω x hx)) x).eval (M (decTauRaw st hS Z ω x hx)) := by
    intro x hx
    set j := decTauRaw st hS Z ω x hx
    have htree : stOut.rtree vOut x =
        (st.rtree (v j) x).bypass
          (fun c => decEvalDeltaLog M_base (Z α) (decExactDeltaInit M_base M (Z α)) (decExactDiffLog M) c
            j.val (Nat.lt_succ_iff.mp j.isLt)) := by
      dsimp only [stOut]; rw [hvOut_symm]; dsimp only [ω]; rw [dite_eq_left hx]
    rw [htree]
    refine bypass_eval_eq_eval_of_agree _ (M ⟨0, by omega⟩) (M j) (st.rtree (v j) x) ?_ ?_
    · intro c val hcv
      simpa using decEvalDeltaLog_exact_some M_base M (Z α) c j.val (Nat.lt_succ_iff.mp j.isLt) val hcv
    · intro c hc
      simpa using decEvalDeltaLog_exact_none M_base M (Z α) c j.val (Nat.lt_succ_iff.mp j.isLt) hc
  refine ⟨vOut, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxAct⟩
    rw [hvOut_active] at hxAct; rw [hvOut_eval x hxAct]
    set j := decTauRaw st hS Z ω x hxAct
    exact (hValid j).2.1 x (Finset.mem_inter.mpr ⟨(hValid j).1 hxX, (decTauRaw_spec st hS Z ω x hxAct).1⟩)
  · have hsub_pos :
        (stOut.active vOut).filter (fun x => (stOut.rtree vOut x).eval (M ⟨0, by omega⟩) = true) ⊆
          Finset.univ.biUnion (fun j : Fin (r + 1) =>
            (st.active (v j)).filter (fun x => (st.rtree (v j) x).eval (M j) = true)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxAct, heval⟩
      rw [hvOut_active] at hxAct; rw [hvOut_eval x hxAct] at heval
      set j := decTauRaw st hS Z ω x hxAct
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨(decTauRaw_spec st hS Z ω x hxAct).1, heval⟩⟩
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

end CellProbeMembership.Decoupled
