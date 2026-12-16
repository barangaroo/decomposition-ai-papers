import Solution.RandomnessBounds

/-!
# Realistic Randomized Lower Bounds: Shannon Entropy, Per-Query W.H.P. Lookups,
Expected Cost, and On-the-Fly Coin Flipping (Theorem 6)

Formalizes Section 7 (Lemmas 7.1–7.2 and Theorem 6(a)–(d)) of `PROOF.md` on top of
`Solution.RandomnessBounds`:

1. **Lemma 7.1 (`exists_heavy_subset_of_entropy`):** extracts a heavy subset `S_τ` of size
   `1 ≤ |S_τ| ≤ 2 ^ (H(μ) / (1 - γ))` with total mass `μ(S_τ) > γ` for any finite probability
   distribution `μ` and `γ ∈ [0, 1)`.
2. **Lemma 7.2 (`truncTreeTrue`, `truncLookupStruct`):** timeout-to-`true` lookup truncation at
   depth `d`, preserving insert memories and cell changes, guaranteeing `≤ d` lookup probes on
   all keys, introducing zero false negatives, and confining false positives to bad/slow non-members.
3. **Theorem 6(a) (`thm6a_shannon_entropy_worst_case_lookup`,
   `thm6a_shannon_entropy_amortized_linear_space`):** arbitrary-distribution Shannon-entropy
   lower bounds in both worst-case `≤ d`-probe (`S ≤ N^c`) and amortized (`S ≤ C * N`) regimes.
4. **Theorem 6(b) (`thm6b_per_query_whp_shannon_entropy`, `thm6b_per_query_whp_uniform_bits`,
   `thm6b_per_query_sublog_tradeoff`):** per-query high-probability lookups and expected insert
   cell changes without any uniform `2^w` worst-case lookup assumption.
5. **Theorem 6(c) (`thm6c_expected_amortized_shannon_entropy`,
   `thm6c_expected_amortized_uniform_bits`):** expected amortized probe cost (Las Vegas and
   Monte Carlo) in linear space without any worst-case lookup assumption.
6. **Theorem 6(d) (`thm6d_on_the_fly_worst_case_lookup`,
   `thm6d_on_the_fly_amortized_linear_space`):** prefix-causal variable-length adaptive
   coin-flipping algorithms with thresholds `N₀` independent of the coin-tape horizon `R_max`.
-/

namespace CellProbeMembership.Internal

open scoped Classical

/-! ## 1. Shannon Entropy & Lemma 7.1 (Heavy-Subset Extraction) -/

/-- A nonnegative function `μ : Ω → ℝ` summing to `1` on a finite type `Ω`. -/
def IsProbDist {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  (∀ ω : Ω, 0 ≤ μ ω) ∧ (∑ ω : Ω, μ ω = 1)

/-- Binary Shannon entropy `H(μ) = ∑_{μ(ω) > 0} μ(ω) log₂(1 / μ(ω))`. -/
noncomputable def shannonEntropy {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if μ ω ≤ 0 then 0 else μ ω * Real.logb 2 (1 / μ ω)

lemma prob_le_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) (ω : Ω) :
    μ ω ≤ 1 := by
  have hle : μ ω ≤ ∑ ω' : Ω, μ ω' :=
    Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ ω)
  linarith [hμ.2]

lemma shannonEntropy_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) :
    0 ≤ shannonEntropy μ := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs with h0
  · exact le_rfl
  · push Not at h0
    have hle1 : μ ω ≤ 1 := prob_le_one hμ ω
    have hge1 : (1 : ℝ) ≤ 1 / μ ω := (le_div_iff₀ h0).mpr (by linarith)
    exact mul_nonneg h0.le (Real.logb_nonneg (by norm_num) hge1)

/-- **Lemma 7.1 (`exists_heavy_subset_of_entropy`):**
For any finite probability distribution `μ` and `γ ∈ [0, 1)`, the heavy subset
`S_τ := {ω | 2 ^ (-(H(μ) / (1 - γ))) ≤ μ ω}` satisfies `μ(S_τ) > γ`, `1 ≤ |S_τ|`, and
`|S_τ| ≤ 2 ^ (H(μ) / (1 - γ))`. Consequently, any event with failure probability `≤ γ` has a
succeeding witness in `S_τ`. -/
theorem exists_heavy_subset_of_entropy {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let τ : ℝ := shannonEntropy μ / (1 - γ)
    let S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
    γ < ∑ ω ∈ S_τ, μ ω ∧
    1 ≤ S_τ.card ∧
    (S_τ.card : ℝ) ≤ (2 : ℝ) ^ τ := by
  intro τ S_τ
  have h1γ : 0 < 1 - γ := by linarith
  have hH_nn : 0 ≤ shannonEntropy μ := shannonEntropy_nonneg hμ
  have hτ_nn : 0 ≤ τ := div_nonneg hH_nn h1γ.le
  have hcard_le : (S_τ.card : ℝ) ≤ (2 : ℝ) ^ τ := by
    have hsum_ge : (S_τ.card : ℝ) * (2 : ℝ) ^ (-τ) ≤ ∑ ω ∈ S_τ, μ ω := by
      calc (S_τ.card : ℝ) * (2 : ℝ) ^ (-τ)
          = ∑ _ω ∈ S_τ, (2 : ℝ) ^ (-τ) := by simp
        _ ≤ ∑ ω ∈ S_τ, μ ω :=
            Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    have hsum_le1 : ∑ ω ∈ S_τ, μ ω ≤ 1 := by
      rw [← hμ.2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => hμ.1 ω)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
    have hinv : (2 : ℝ) ^ (-τ) = ((2 : ℝ) ^ τ)⁻¹ := Real.rpow_neg (by norm_num) τ
    rw [hinv] at hsum_ge
    have hmul : (S_τ.card : ℝ) * ((2 : ℝ) ^ τ)⁻¹ ≤ 1 := by linarith
    have hm := mul_le_mul_of_nonneg_right hmul hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hm
    exact hm
  have hmass_gt : γ < ∑ ω ∈ S_τ, μ ω := by
    let T_rest : Finset Ω := Finset.univ.filter fun ω => ¬ ((2 : ℝ) ^ (-τ) ≤ μ ω)
    have hpart : (∑ ω ∈ S_τ, μ ω) + (∑ ω ∈ T_rest, μ ω) = 1 := by
      rw [← hμ.2]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω) μ
    set q : ℝ := ∑ ω ∈ T_rest, μ ω
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun ω _ => hμ.1 ω
    by_cases hq0 : q = 0
    · linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hex_pos : ∃ ω₀ ∈ T_rest, 0 < μ ω₀ := by
        by_contra hnone
        push Not at hnone
        have hzero : q = 0 := Finset.sum_eq_zero fun ω hω => le_antisymm (hnone ω hω) (hμ.1 ω)
        exact hq0 hzero
      have hterm_ge : ∀ ω ∈ T_rest,
          τ * μ ω ≤ (if μ ω ≤ 0 then 0 else μ ω * Real.logb 2 (1 / μ ω)) := by
        intro ω hω
        have hlt : μ ω < (2 : ℝ) ^ (-τ) := not_le.mp (Finset.mem_filter.mp hω).2
        split_ifs with h0
        · have h0' : μ ω = 0 := le_antisymm h0 (hμ.1 ω)
          rw [h0', mul_zero]
        · push Not at h0
          have hlog : τ < Real.logb 2 (1 / μ ω) := by
            have h1 : (2 : ℝ) ^ τ < 1 / μ ω := by
              rw [lt_div_iff₀ h0]
              have hinv : (2 : ℝ) ^ (-τ) = ((2 : ℝ) ^ τ)⁻¹ := Real.rpow_neg (by norm_num) τ
              have hpos : (0 : ℝ) < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
              have hm := mul_lt_mul_of_pos_left hlt hpos
              rw [hinv, mul_inv_cancel₀ hpos.ne'] at hm
              linarith
            have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
              (Real.rpow_pos_of_pos (by norm_num) τ) h1
            rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
          have hm := mul_lt_mul_of_pos_left hlog h0
          linarith
      have hterm_gt : ∃ ω₀ ∈ T_rest,
          τ * μ ω₀ < (if μ ω₀ ≤ 0 then 0 else μ ω₀ * Real.logb 2 (1 / μ ω₀)) := by
        obtain ⟨ω₀, hω₀, hpos0⟩ := hex_pos
        refine ⟨ω₀, hω₀, ?_⟩
        simp only [not_le.mpr hpos0, ↓reduceIte]
        have hlt : μ ω₀ < (2 : ℝ) ^ (-τ) := not_le.mp (Finset.mem_filter.mp hω₀).2
        have h1 : (2 : ℝ) ^ τ < 1 / μ ω₀ := by
          rw [lt_div_iff₀ hpos0]
          have hinv : (2 : ℝ) ^ (-τ) = ((2 : ℝ) ^ τ)⁻¹ := Real.rpow_neg (by norm_num) τ
          have hpos : (0 : ℝ) < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
          have hm := mul_lt_mul_of_pos_left hlt hpos
          rw [hinv, mul_inv_cancel₀ hpos.ne'] at hm
          linarith
        have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) τ) h1
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
        have hm := mul_lt_mul_of_pos_left hlog2 hpos0
        linarith
      have hsum_strict : ∑ ω ∈ T_rest, τ * μ ω <
          ∑ ω ∈ T_rest, (if μ ω ≤ 0 then 0 else μ ω * Real.logb 2 (1 / μ ω)) :=
        Finset.sum_lt_sum hterm_ge hterm_gt
      have hH_ge : ∑ ω ∈ T_rest, (if μ ω ≤ 0 then 0 else μ ω * Real.logb 2 (1 / μ ω)) ≤
          shannonEntropy μ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro ω _ _
        split_ifs with h0
        · exact le_rfl
        · push Not at h0
          have hle1 : μ ω ≤ 1 := prob_le_one hμ ω
          have hge1 : (1 : ℝ) ≤ 1 / μ ω := (le_div_iff₀ h0).mpr (by linarith)
          exact mul_nonneg h0.le (Real.logb_nonneg (by norm_num) hge1)
      have hτq_lt : τ * q < shannonEntropy μ := by
        rw [← Finset.mul_sum] at hsum_strict
        exact lt_of_lt_of_le hsum_strict hH_ge
      have hH_pos : 0 < shannonEntropy μ := lt_of_le_of_lt (mul_nonneg hτ_nn hq_nn) hτq_lt
      have hq_lt : q < 1 - γ := by
        dsimp only [τ] at hτq_lt
        rw [div_mul_eq_mul_div, div_lt_iff₀ h1γ] at hτq_lt
        nlinarith
      linarith
  have hcard_pos : 1 ≤ S_τ.card := by
    by_contra h0
    have hcard0 : S_τ.card = 0 := by omega
    have hemp : S_τ = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hemp, Finset.sum_empty] at hmass_gt
    linarith
  exact ⟨hmass_gt, hcard_pos, hcard_le⟩

private lemma exists_good_in_heavy {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    {S : Finset Ω} {γ : ℝ} (hmass : γ < ∑ ω ∈ S, μ ω) (hμ_nn : ∀ ω, 0 ≤ μ ω)
    {P : Ω → Prop}
    (hfail : (∑ ω ∈ Finset.univ.filter fun ω => ¬ P ω, μ ω) ≤ γ) :
    ∃ ω ∈ S, P ω := by
  by_contra hnone
  push Not at hnone
  have hsub : S ⊆ Finset.univ.filter fun ω => ¬ P ω := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone ω hω⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ_nn ω)
  linarith

/-! ## 2. Timeout-to-`true` Lookup Truncation (Lemma 7.2) -/

/-- Truncate a decision tree at depth `d`, halting with output `true` if a `(d + 1)`-st probe
would be performed. -/
def truncTreeTrue {w S : ℕ} : ℕ → DecisionTree w S → DecisionTree w S
  | _, .halt y => .halt y
  | 0, .read _ _ => .halt true
  | 0, .write _ _ _ => .halt true
  | d + 1, .read a next => .read a (fun v => truncTreeTrue d (next v))
  | d + 1, .write a v next => .write a v (truncTreeTrue d next)

/-- Replace every `lookup` tree of `D` by its depth-`d` timeout-to-`true` truncation, leaving
`insert` and `delete` trees unchanged. -/
def truncLookupStruct {w S : ℕ} (d : ℕ) (D : MembershipStructure w S) : MembershipStructure w S where
  tree
    | .lookup x => truncTreeTrue d (D.tree (.lookup x))
    | .insert x => D.tree (.insert x)
    | .delete x => D.tree (.delete x)

lemma execTree_truncTreeTrue_probes_le {w S : ℕ} (d : ℕ) (T : DecisionTree w S) (M : Mem w S) :
    (execTree M (truncTreeTrue d T)).2.2 ≤ d := by
  induction d generalizing T M with
  | zero =>
      cases T <;> simp [truncTreeTrue, execTree]
  | succ d ih =>
      cases T with
      | halt y => simp [truncTreeTrue, execTree]
      | read a next =>
          simp only [truncTreeTrue, execTree]
          have := ih (next (M a)) M
          omega
      | write a v next =>
          simp only [truncTreeTrue, execTree]
          have := ih next (updateMem M a v)
          omega

lemma execTree_truncTreeTrue_of_true {w S : ℕ} (d : ℕ) (T : DecisionTree w S) (M : Mem w S)
    (ht : (execTree M T).2.1 = true) :
    (execTree M (truncTreeTrue d T)).2.1 = true := by
  induction d generalizing T M with
  | zero =>
      cases T with
      | halt y => simpa [truncTreeTrue, execTree] using ht
      | read _ _ => rfl
      | write _ _ _ => rfl
  | succ d ih =>
      cases T with
      | halt y => simpa [truncTreeTrue, execTree] using ht
      | read a next => exact ih (next (M a)) M ht
      | write a v next => exact ih next (updateMem M a v) ht

lemma execTree_truncTreeTrue_true_imp {w S : ℕ} (d : ℕ) (T : DecisionTree w S) (M : Mem w S)
    (ht : (execTree M (truncTreeTrue d T)).2.1 = true) :
    (execTree M T).2.1 = true ∨ d < (execTree M T).2.2 := by
  induction d generalizing T M with
  | zero =>
      cases T with
      | halt y => left; simpa [truncTreeTrue, execTree] using ht
      | read _ _ => right; simp only [execTree]; omega
      | write _ _ _ => right; simp only [execTree]; omega
  | succ d ih =>
      cases T with
      | halt y => left; simpa [truncTreeTrue, execTree] using ht
      | read a next =>
          rcases ih (next (M a)) M ht with h1 | h2
          · exact Or.inl h1
          · right; simp only [execTree]; omega
      | write a v next =>
          rcases ih next (updateMem M a v) ht with h1 | h2
          · exact Or.inl h1
          · right; simp only [execTree]; omega

lemma execSeqFrom_truncLookupStruct_inserts {w S : ℕ} (d : ℕ) (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (ks : List (Fin (2 ^ w))) :
    execSeqFrom (truncLookupStruct d D) M X (ks.map Op.insert) =
      execSeqFrom D M X (ks.map Op.insert) := by
  induction ks generalizing M X with
  | nil => rfl
  | cons x rest ih =>
      rw [List.map_cons]
      simp only [execSeqFrom]
      change (let r1 := execTree M (D.tree (.insert x));
        let r2 := execSeqFrom (truncLookupStruct d D) r1.1 (applyOp X (.insert x)) (rest.map Op.insert);
        (r2.1, r2.2.1, true && r2.2.2.1, r1.2.2 + r2.2.2.2)) = _
      dsimp only
      rw [ih]

lemma cellChangesFrom_truncLookupStruct_inserts {w S : ℕ} (d : ℕ) (D : MembershipStructure w S)
    (M : Mem w S) (ks : List (Fin (2 ^ w))) :
    cellChangesFrom (truncLookupStruct d D) M (ks.map Op.insert) =
      cellChangesFrom D M (ks.map Op.insert) := by
  induction ks generalizing M with
  | nil => rfl
  | cons x rest ih =>
      rw [List.map_cons]
      simp only [cellChangesFrom]
      change hammingDist M (execTree M (D.tree (.insert x))).1 +
          cellChangesFrom (truncLookupStruct d D) (execTree M (D.tree (.insert x))).1 (rest.map Op.insert) = _
      rw [ih]

/-! ## 3. Shared Ensemble Cores & Theorem 6(a) -/

private def padMem6 {w S S' : ℕ} (_hS : S ≤ S') (M : Mem w S) : Mem w S' :=
  fun a' => if h : a'.1 < S then M ⟨a'.1, h⟩ else 0

private lemma restrictMem_padMem6 {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S) :
    restrictMem hS (padMem6 hS M) = M := by
  funext a; simp [restrictMem, padMem6, a.2]

private lemma isGoodOnInserts_embed6 {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M_init : Mem w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ w))) :
    IsGoodOnInserts (embedStructure hS D) (padMem6 hS M_init) d δ B_cc ks ↔
      IsGoodOnInserts D M_init d δ B_cc ks := by
  unfold IsGoodOnInserts
  have hmem : ∀ s : List (Op w),
      restrictMem hS (execSeqFrom (embedStructure hS D) (padMem6 hS M_init) ∅ s).1 =
        (execSeqFrom D M_init ∅ s).1 := by
    intro s
    have h := (execSeqFrom_embedStructure hS D (padMem6 hS M_init) ∅ s).1
    rwa [restrictMem_padMem6] at h
  have hcc : cellChangesFrom (embedStructure hS D) (padMem6 hS M_init) (ks.map Op.insert) =
      cellChangesFrom D M_init (ks.map Op.insert) := by
    rw [cellChangesFrom_embedStructure, restrictMem_padMem6]
  rw [hcc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h2⟩
    obtain ⟨hdv, hpr⟩ := h1 t ht
    dsimp only
    rw [isDeltaValid_embedStructure, hmem] at hdv
    refine ⟨hdv, fun x => ?_⟩
    have hx := hpr x
    have htr := (execTree_embedTree hS ((execSeqFrom (embedStructure hS D)
      (padMem6 hS M_init) ∅ ((ks.take t).map Op.insert)).1) (D.tree (.lookup x))).2
    rw [hmem] at htr
    change (execTree _ (embedTree hS (D.tree (.lookup x)))).2.2 ≤ d at hx
    rwa [htr] at hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h2⟩
    obtain ⟨hdv, hpr⟩ := h1 t ht
    dsimp only
    rw [isDeltaValid_embedStructure, hmem]
    refine ⟨hdv, fun x => ?_⟩
    have htr := (execTree_embedTree hS ((execSeqFrom (embedStructure hS D)
      (padMem6 hS M_init) ∅ ((ks.take t).map Op.insert)).1) (D.tree (.lookup x))).2
    rw [hmem] at htr
    change (execTree _ (embedTree hS (D.tree (.lookup x)))).2.2 ≤ d
    rw [htr]
    exact hpr x

private lemma correctlyExecutesFromWithinAmortized_embed6 {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M_init : Mem w S) (seq : List (Op w)) (t : ℝ) :
    CorrectlyExecutesFromWithinAmortized (embedStructure hS D) (padMem6 hS M_init) seq t ↔
      CorrectlyExecutesFromWithinAmortized D M_init seq t := by
  unfold CorrectlyExecutesFromWithinAmortized
  dsimp only
  have h := execSeqFrom_embedStructure hS D (padMem6 hS M_init) ∅ seq
  rw [restrictMem_padMem6] at h
  rw [h.2]

private lemma add_le_eMax6 (L a b c lam : ℕ) : a + L ≤ eMax L a b c lam := by
  induction L generalizing a b c lam with
  | zero => rw [eMax_zero]; omega
  | succ L ih =>
      have h1 := ih (a + 1) (b + 1) c (lamOut L a b lam)
      have h2 := eMax_out_le_eMax L a b c lam
      omega

private lemma d_le_depthExp6 (d : ℕ) : d ≤ depthExp d := by
  simpa [depthExp] using add_le_eMax6 d 0 1 0 0

private lemma depthExp_le_two_pow_eight6 (d : ℕ) : (depthExp d : ℝ) ≤ (2 : ℝ) ^ (8 * 2 ^ d) := by
  have h1 : depthExp d ≤ 128 ^ (2 ^ d) := depthExp_le_thm d
  have h2 : 128 ^ (2 ^ d) ≤ 2 ^ (8 * 2 ^ d) := by
    have h128 : 128 = 2 ^ 7 := by norm_num
    rw [h128, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast le_trans h1 h2

private lemma logb_le_self_pos6 {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hln2 := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hx.ne' (by norm_num)] at hln2
  have hm := mul_le_mul_of_nonneg_left hlog2.le hx.le
  linarith

private lemma logb_logb_le_four_rpow_quarter6 {Q : ℝ} (hQ : ((2 ^ 64 : ℕ) : ℝ) ≤ Q) :
    Real.logb 2 (Real.logb 2 Q) ≤ 4 * Q ^ (1 / 4 : ℝ) := by
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hlogQ_pos : 0 < Real.logb 2 Q := by
    have h2 : (2 : ℝ) ≤ Q := le_trans (by norm_num) hQ
    have : (1 : ℝ) ≤ Real.logb 2 Q := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    linarith
  have h1 : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 Q := logb_le_self_pos6 hlogQ_pos
  have h2 : Real.logb 2 Q ≤ 4 * Q ^ (1 / 4 : ℝ) := by
    have hqpos : 0 < Q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hQpos _
    have hpow : (Q ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]; norm_num
    have hlog := logb_le_self_pos6 hqpos
    have hlog4 : Real.logb 2 Q = 4 * Real.logb 2 (Q ^ (1 / 4 : ℝ)) := by
      conv_lhs => rw [← hpow]
      rw [Real.logb_pow]; push_cast; rfl
    linarith
  linarith

private lemma tendsto_logN_div_logW6 :
    Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (N : ℝ) / Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hlogN_atTop : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ N : ℕ in Filter.atTop,
        0 ≤ Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ∧
        Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤
          4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 16, hlogN_atTop.eventually_ge_atTop 16] with N hN h16
      have hlogw_nn : 0 ≤ Real.logb 2 (w N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by
          have : (16 : ℝ) ≤ (w N : ℝ) := by dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
          linarith)
      refine ⟨div_nonneg hlogw_nn (by linarith), ?_⟩
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hw_le : (w N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (4 : ℕ) := by
        have hcl : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by linarith)).le
        have h1 : (w N : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by dsimp [w]; push_cast; linarith
        have hx2 : 16 * Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) := by nlinarith
        have hx4 : (Real.logb 2 (N : ℝ)) ^ (4 : ℕ) =
            (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) * (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) := by ring
        nlinarith
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by
        have : (16 : ℝ) ≤ (w N : ℝ) := by dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
        linarith) hw_le
      rw [Real.logb_pow] at hlog_le
      push_cast at hlog_le
      exact hlog_le
    have hll_div : Filter.Tendsto (fun N : ℕ => 4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have h1 : Filter.Tendsto (fun x : ℝ => (4 / Real.log 2) * (Real.log x / x)) Filter.atTop (nhds 0) := by
        simpa using h0.const_mul (4 / Real.log 2)
      have h2 := h1.comp hlogN_atTop
      refine h2.congr fun N => ?_
      dsimp [Real.logb]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hll_div
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  refine Filter.tendsto_atTop.mpr fun B => ?_
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev := (tendsto_order.mp hsub).2 (1 / B') (by positivity)
  filter_upwards [hev, hlogN_atTop.eventually_ge_atTop 16] with N hlt h16
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by
    dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
  have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have h1 : Real.logb 2 (w N : ℝ) ≤ (1 / B') * Real.logb 2 (N : ℝ) :=
    (div_le_iff₀ (by linarith)).mp hlt.le
  have h2 : B' * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h1 hB'.le
    have hcancel : B' * (1 / B' * Real.logb 2 (N : ℝ)) = Real.logb 2 (N : ℝ) := by
      rw [← mul_assoc, mul_one_div_cancel hB'.ne', one_mul]
    linarith
  have h3 : B' ≤ Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ) := (le_div_iff₀ hlogw_pos).mpr h2
  exact le_trans (le_max_left B 1) h3

/-- Direct `K`-ensemble lower bound in space `S ≤ N^c`: `K * T > N ^ (min 2 η / (8 * depthExp d))`. -/
private theorem ensemble_worst_case_lookup_core
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ K : ℕ, 1 ≤ K →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ (D : Fin K → MembershipStructure (w N) S)
                (M_init : Fin K → Mem (w N) S),
                (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                  ∃ i : Fin K, IsGoodOnInserts (D i) (M_init i) d δ (Nat.floor (T * (N : ℝ))) ks) →
                (N : ℝ) ^ (min 2 η / (8 * (depthExp d : ℝ))) < (K : ℝ) * T := by
  let E : ℕ := depthExp d
  have hE_ge10 : 10 ≤ E := eMax_ge_ten d 0 1 0 0
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  let α : ℝ := min 2 η
  have hα_pos : 0 < α := lt_min (by norm_num) hη
  have hα_le2 : α ≤ 2 := min_le_left _ _
  have hα_leη : α ≤ η := min_le_right _ _
  let expB : ℝ := α / (4 * (E : ℝ))
  let expD : ℝ := α / (8 * (E : ℝ))
  have hexpB_pos : 0 < expB := by positivity
  have hexpD_pos : 0 < expD := by positivity
  have hw_lt_expB : ∀ᶠ N : ℕ in Filter.atTop, (w N : ℝ) ≤ (N : ℝ) ^ (expB / 2) := by
    have hlim := (tendsto_order.mp hw_subpoly).2 (expB / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlim] with N hN hsub
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
    by_cases hw0 : w N = 0
    · rw [hw0]; simp; positivity
    · have hwpos : (0 : ℝ) < (w N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
      have hlogw : Real.logb 2 (w N : ℝ) ≤ (expB / 2) * Real.logb 2 (N : ℝ) :=
        (div_le_iff₀ hlogN).mp hsub.le
      have h1 : (w N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (w N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hwpos).symm
      have h2 : (N : ℝ) ^ (expB / 2) = (2 : ℝ) ^ ((expB / 2) * Real.logb 2 (N : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogw
  have hN_pow_atTop : ∀ e : ℝ, 0 < e →
      Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ e) Filter.atTop Filter.atTop := fun e he =>
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (2000000 : ℝ) ≤ (N : ℝ) ^ expB :=
    (hN_pow_atTop expB hexpB_pos).eventually_ge_atTop 2000000
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, (4000000 : ℝ) * (21 : ℝ) ^ d ≤ (N : ℝ) ^ expD :=
    (hN_pow_atTop expD hexpD_pos).eventually_ge_atTop _
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (3 * η / 8) :=
    (hN_pow_atTop (3 * η / 8) (by positivity)).eventually_ge_atTop _
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, (3 : ℝ) ≤ η * Real.logb 2 (N : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ => η * Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hη (by
        have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
        rw [this]
        exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact ht.eventually_ge_atTop 3
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ (expB / 2) :=
    (hN_pow_atTop (expB / 2) (by positivity)).eventually_ge_atTop 2
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) ∧
      (w N : ℝ) ≤ (N : ℝ) ^ (expB / 2) ∧
      (2000000 : ℝ) ≤ (N : ℝ) ^ expB ∧
      (4000000 : ℝ) * (21 : ℝ) ^ d ≤ (N : ℝ) ^ expD ∧
      (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (3 * η / 8) ∧
      (3 : ℝ) ≤ η * Real.logb 2 (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ (expB / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_lo, hw_lt_expB, h1, h2, h3, h4, h5]
      with N a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS K hK T hT δ hδ0 hδ_le D M_init hAll => ?_⟩
  obtain ⟨hN, hw_ge, hw_le, hN_expB, hN_expD, hN_38, hη_log, hN_half⟩ :=
    hN₁ N (le_trans (le_max_right _ _) hNge)
  by_contra hLe
  push Not at hLe
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  let C : ℕ := max 1 ((S + N - 1) / N)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hS_le_CN : S ≤ C * N := by
    have hq : S ≤ ((S + N - 1) / N) * N := by
      have hdiv := Nat.div_add_mod (S + N - 1) N
      have hmod := Nat.mod_lt (S + N - 1) (show 0 < N by omega)
      have hcomm : N * ((S + N - 1) / N) = ((S + N - 1) / N) * N := Nat.mul_comm _ _
      omega
    exact le_trans hq (Nat.mul_le_mul_right N (le_max_right _ _))
  have hC_ub : (C : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := by
    have hNc1 : (1 : ℝ) ≤ (N : ℝ) ^ (c - 1) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
    dsimp only [C]
    rcases le_total 1 ((S + N - 1) / N) with hq | hq
    · rw [max_eq_right hq]
      have h1' : (((S + N - 1) / N : ℕ) : ℝ) ≤ ((S + N - 1 : ℕ) : ℝ) / (N : ℝ) := Nat.cast_div_le
      have h2' : ((S + N - 1 : ℕ) : ℝ) ≤ (S : ℝ) + (N : ℝ) := by
        have : S + N - 1 ≤ S + N := by omega
        exact_mod_cast this
      have h3' : (S : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (c - 1) := by
        rw [div_le_iff₀ hNpos]
        have hpow : (N : ℝ) ^ (c - 1) * (N : ℝ) = (N : ℝ) ^ c := by
          rw [← Real.rpow_add_one hNpos.ne']; ring_nf
        linarith
      have h4' : ((S + N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ (S : ℝ) / (N : ℝ) + 1 := by
        rw [div_le_iff₀ hNpos]
        have : ((S : ℝ) / (N : ℝ) + 1) * (N : ℝ) = (S : ℝ) + (N : ℝ) := by field_simp [hNpos.ne']
        linarith
      linarith
    · rw [max_eq_left hq]; push_cast; linarith
  let β : ℕ := Nat.floor ((N : ℝ) ^ expB)
  have hβ_le_r : (β : ℝ) ≤ (N : ℝ) ^ expB := Nat.floor_le (by positivity)
  have hβ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ expB ≤ (β : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ expB); linarith
  have hβ1 : 1000000 ≤ β := by
    have : (1000000 : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hβw : w N ≤ β := by
    have hsq : (N : ℝ) ^ (expB / 2) * (N : ℝ) ^ (expB / 2) = (N : ℝ) ^ expB := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have h2le : 2 * (N : ℝ) ^ (expB / 2) ≤ (N : ℝ) ^ expB := by
      have := mul_le_mul_of_nonneg_right hN_half (by positivity : 0 ≤ (N : ℝ) ^ (expB / 2))
      linarith
    have : (w N : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hceilT_le : (Nat.ceil T : ℝ) ≤ 2 * T := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ T); linarith
  have hsqD : (N : ℝ) ^ expD * (N : ℝ) ^ expD = (N : ℝ) ^ expB := by
    rw [← Real.rpow_add hNpos]; congr 1; dsimp [expD, expB]; ring
  have hβ_Tceil : 1000000 * 21 ^ d * K * Nat.ceil T ≤ β := by
    have hprod : (1000000 : ℝ) * (21 : ℝ) ^ d * (K : ℝ) * (Nat.ceil T : ℝ) ≤ (β : ℝ) := by
      have hA : (K : ℝ) * (Nat.ceil T : ℝ) ≤ 2 * ((K : ℝ) * T) := by
        have := mul_le_mul_of_nonneg_left hceilT_le (by positivity : 0 ≤ (K : ℝ)); linarith
      have hB : (K : ℝ) * (Nat.ceil T : ℝ) ≤ 2 * (N : ℝ) ^ expD := by linarith
      have hC' := mul_le_mul hN_expD hB (by positivity) (by positivity)
      have h2' : (N : ℝ) ^ expD * (2 * (N : ℝ) ^ expD) = 2 * (N : ℝ) ^ expB := by
        rw [← hsqD]; ring
      linarith
    exact_mod_cast hprod
  have hβK : 1000000 * 21 ^ d * K ≤ β := by
    have hc1 : 1 ≤ Nat.ceil T := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil T; rw [h0] at this; norm_num at this; linarith)
    exact le_trans (Nat.le_mul_of_pos_right _ hc1) hβ_Tceil
  have hTceil_le_Tseed : Nat.ceil T ≤ β / (1000000 * 21 ^ d * K) := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]; exact hβ_Tceil
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    have h1' : Real.logb 2 (N : ℝ) + 3 ≤ (w N : ℝ) := by
      have hc0 : 0 ≤ (c - 1) * (d : ℝ) := by
        have : 0 ≤ c - 1 := by linarith
        positivity
      have hcd : 0 ≤ (c - 1) * (d : ℝ) * Real.logb 2 (N : ℝ) := by positivity
      linarith
    have hcl := Nat.ceil_lt_add_one hlogN_pos.le
    have : ((Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (w N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hβN : β ^ E ≤ N := by
    have hr : ((β ^ E : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (β : ℝ) ^ E
          ≤ ((N : ℝ) ^ expB) ^ E := pow_le_pow_left₀ (by positivity) hβ_le_r E
        _ = (N : ℝ) ^ (expB * (E : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        _ = (N : ℝ) ^ (α / 4) := by congr 1; dsimp [expB]; field_simp [hE_pos.ne']
        _ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hr
  have hβ_powE_le_η2 : (β : ℝ) ^ E ≤ (N : ℝ) ^ (η / 2) := by
    calc (β : ℝ) ^ E
        ≤ ((N : ℝ) ^ expB) ^ E := pow_le_pow_left₀ (by positivity) hβ_le_r E
      _ = (N : ℝ) ^ (α / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          congr 1; dsimp [expB]; field_simp [hE_pos.ne']
      _ ≤ (N : ℝ) ^ (η / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have hK_le_expD : (K : ℝ) ≤ (N : ℝ) ^ expD := by
    have : (K : ℝ) ≤ (K : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  have hK_pow_d : (K : ℝ) ^ d ≤ (N : ℝ) ^ (η / 8) := by
    have hd_le_E : (d : ℝ) ≤ (E : ℝ) := by exact_mod_cast d_le_depthExp6 d
    have hexp_le : expD * (d : ℝ) ≤ η / 8 := by
      dsimp [expD]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul hα_leη hd_le_E (by positivity) hη.le
      linarith
    calc (K : ℝ) ^ d
        ≤ ((N : ℝ) ^ expD) ^ d := pow_le_pow_left₀ (by positivity) hK_le_expD d
      _ = (N : ℝ) ^ (expD * (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ ≤ (N : ℝ) ^ (η / 8) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hexp_le
  have hC_pow_d : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
    calc (C : ℝ) ^ d
        ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d := pow_le_pow_left₀ (by positivity) hC_ub d
      _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
      _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
  have h2w_ge : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ w N := by
    have h1' : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) =
        (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (((c - 1) * (d : ℝ) + 1 + η)), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [h1', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge
  have hΛN_le : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) ≤
      2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N := by
    have heq : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) = (N : ℝ) + δ * (2 : ℝ) ^ w N := by
      field_simp [hNpos.ne']
    rw [heq]
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N := by
      have hmul : (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        have : -((c - 1) * (d : ℝ) + η) + ((c - 1) * (d : ℝ) + 1 + η) = 1 := by ring
        rw [this, Real.rpow_one]
      calc (N : ℝ) = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
            (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := hmul.symm
        _ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N :=
            mul_le_mul_of_nonneg_left h2w_ge (by positivity)
    have hδ_term : δ * (2 : ℝ) ^ w N ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    linarith
  have hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) *
      (β : ℝ) ^ E ≤ (2 : ℝ) ^ w N := by
    have hKC : ((K * C : ℕ) : ℝ) ^ d = (K : ℝ) ^ d * (C : ℝ) ^ d := by push_cast; exact mul_pow _ _ _
    rw [hKC]
    have hr : (N : ℝ) * ((K : ℝ) ^ d * (C : ℝ) ^ d) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) * (β : ℝ) ^ E =
        ((K : ℝ) ^ d * (C : ℝ) ^ d * (β : ℝ) ^ E) * ((N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ))) := by ring
    rw [hr]
    have hA : (K : ℝ) ^ d * (C : ℝ) ^ d * (β : ℝ) ^ E ≤
        (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
      have h1' := mul_le_mul hK_pow_d hC_pow_d (by positivity) (by positivity)
      have h2' := mul_le_mul h1' hβ_powE_le_η2 (by positivity) (by positivity)
      have heq : (N : ℝ) ^ (η / 8) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) =
          (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
        have : (N : ℝ) ^ (η / 8) * (N : ℝ) ^ ((c - 1) * (d : ℝ)) * (N : ℝ) ^ (η / 2) =
            (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        rw [← this]; ring
      linarith
    have hB := mul_le_mul hA hΛN_le (by positivity) (by positivity)
    have hcomb :
        (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
          (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N) =
        ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N := by
      have h2p : (2 : ℝ) ^ d * 2 = (2 : ℝ) ^ (d + 1) := by rw [pow_succ]
      have hNp : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
          (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) = (N : ℝ) ^ (-(3 * η / 8)) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
            (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N)
          = ((2 : ℝ) ^ d * 2) *
            ((N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
              (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η)))) * (2 : ℝ) ^ w N := by ring
        _ = ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N := by rw [h2p, hNp]
    have hfac_le1 : (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8)) ≤ 1 := by
      rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity), one_mul]
      exact hN_38
    have hfin : ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N ≤ (2 : ℝ) ^ w N := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hfac_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w N)
    linarith
  let D' : Fin K → MembershipStructure (w N) (C * N) := fun i => embedStructure hS_le_CN (D i)
  let M' : Fin K → Mem (w N) (C * N) := fun i => padMem6 hS_le_CN (M_init i)
  obtain ⟨ks, hnd, hlen, hBad⟩ :=
    thm5a_ensemble_cell_changes N (w N) C K d β δ hN hw_ceil hC1 hK hd hδ0
      hβ1 hβw hβK hβN hβU D' M'
  obtain ⟨i, hiGood⟩ := hAll ks hnd hlen
  have hfl_le : Nat.floor (T * (N : ℝ)) ≤ (β / (1000000 * 21 ^ d * K)) * N := by
    have h1' : T * (N : ℝ) ≤ ((Nat.ceil T * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil T) hNpos.le
    exact le_trans (Nat.floor_le_of_le h1') (Nat.mul_le_mul_right N hTceil_le_Tseed)
  have hiGood' : IsGoodOnInserts (D' i) (M' i) d δ ((β / (1000000 * 21 ^ d * K)) * N) ks := by
    rw [isGoodOnInserts_embed6]
    exact ⟨hiGood.1, le_trans hiGood.2 hfl_le⟩
  exact hBad i hiGood'

/-- Direct `K`-ensemble lower bound in linear space `S ≤ C * N` for amortized exact membership:
`K * max t 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1`. -/
private theorem ensemble_amortized_linear_space_core
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ K : ℕ, 1 ≤ K →
          ∀ t : ℝ, 0 ≤ t →
            ∀ (D : Fin K → MembershipStructure w S)
              (M_init : Fin K → Mem w S),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                ∃ i : Fin K, CorrectlyExecutesFromWithinAmortized (D i) (M_init i) seq t) →
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 < (K : ℝ) * max t 1 := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  let Q_fn : ℕ → ℝ := fun N => Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ)
  have hlogN_atTop : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_fn N :=
    tendsto_logN_div_logW6.eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_ge_atTop 16 |>.and (hlogN_atTop.eventually_ge_atTop 300000000 |>.and h2))
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS K hK t ht D M_init hAll => ?_⟩
  obtain ⟨hN, hlogN_big, hQ_ge⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  by_contra hLe
  push Not at hLe
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Q : ℝ := Q_fn N
  have hQ64 : ((2 ^ 64 : ℕ) : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ_ge
  have hQC : (32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ) ≤ Q := le_trans (le_max_right _ _) hQ_ge
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ64
  have hw_ge_2log : 2 * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) := by
    dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
  have hw_ge3e8 : 300000000 ≤ w N := by
    have : (300000000 : ℝ) ≤ (w N : ℝ) := by linarith
    exact_mod_cast this
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    have h4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
      have : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    dsimp [w]; omega
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (w N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ w N by omega))
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by rwa [← h264])
  have hQ_le_logN : Q ≤ Real.logb 2 (N : ℝ) := div_le_self (by linarith) hlogw_ge1
  let d : ℕ := Nat.floor (4 * (K : ℝ) * t) + 1
  have hd_le : (d : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3 := by
    have hfl : (Nat.floor (4 * (K : ℝ) * t) : ℝ) ≤ 4 * (K : ℝ) * t := Nat.floor_le (by positivity)
    have hmt : (K : ℝ) * t ≤ (K : ℝ) * max t 1 := mul_le_mul_of_nonneg_left (le_max_left t 1) (by positivity)
    dsimp [d]; push_cast; linarith
  have hK_ub : (K : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) := by
    have h1' : (K : ℝ) ≤ (K : ℝ) * max t 1 := le_mul_of_one_le_right (by positivity) (le_max_right t 1)
    linarith
  have h2K : 2 * K ≤ N - 1 := by
    have hll : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 (N : ℝ) :=
      le_trans (logb_le_self_pos6 (by linarith)) (le_trans (logb_le_self_pos6 hQpos) hQ_le_logN)
    have hlog_le_N : Real.logb 2 (N : ℝ) ≤ (N : ℝ) := logb_le_self_pos6 hNpos
    have hr2 : 2 * K + 1 ≤ N := by
      have : ((2 * K + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hEd_le : (depthExp d : ℝ) ≤ Q ^ (1 / 8 : ℝ) := by
    have h2d : (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q) := by
      have h1' : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
      rw [Real.rpow_natCast] at h1'
      have h2' : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3) =
          (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, div_eq_mul_inv, mul_comm, ← one_div]
        congr 1
        rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.sqrt_eq_rpow]
      linarith
    have hsqrt_le : Real.sqrt (Real.logb 2 Q) ≤ (1 / 8 : ℝ) * Real.logb 2 Q := by
      have hsq : Real.sqrt (Real.logb 2 Q) * Real.sqrt (Real.logb 2 Q) = Real.logb 2 Q :=
        Real.mul_self_sqrt (by linarith)
      have hge8 : (8 : ℝ) ≤ Real.sqrt (Real.logb 2 Q) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hm := mul_le_mul_of_nonneg_right hge8 (Real.sqrt_nonneg (Real.logb 2 Q))
      linarith
    have h8_2d : (8 : ℝ) * (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.logb 2 Q := by linarith
    calc (depthExp d : ℝ)
        ≤ (2 : ℝ) ^ (8 * 2 ^ d) := depthExp_le_two_pow_eight6 d
      _ = (2 : ℝ) ^ ((8 : ℝ) * (2 : ℝ) ^ d) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * Real.logb 2 Q) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h8_2d
      _ = Q ^ (1 / 8 : ℝ) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hQpos]
  let β : ℕ := w N ^ 2
  have hβ1 : 1000000 ≤ β := by dsimp [β]; nlinarith
  have hβw : w N ≤ β := by dsimp [β]; nlinarith
  have hT'_le_d1 : max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ d + 1 := by
    apply max_le (by omega)
    have h1' : (Nat.ceil (2 * (K : ℝ) * t) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
      have hcl := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (K : ℝ) * t)).le
      have hfl := Nat.lt_floor_add_one (4 * (K : ℝ) * t)
      dsimp [d]; push_cast; linarith
    exact_mod_cast h1'
  have hβT : 1000000 * 21 ^ d * max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ β := by
    have hwpos : 0 < (w N : ℝ) := by exact_mod_cast (show 0 < w N by omega)
    have hlogQ_le_logw : Real.logb 2 Q ≤ Real.logb 2 (w N : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hQpos (by linarith)
    have h21_lt : (21 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h5d : (5 : ℝ) * (d : ℝ) ≤ (5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) := by linarith
    have h21d_le : (21 : ℝ) ^ d ≤ (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) := by
      have hp : (21 : ℝ) ^ d ≤ (Real.logb 2 Q) ^ (5 / 2 : ℝ) := by
        calc (21 : ℝ) ^ d
            ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ d := pow_le_pow_left₀ (by norm_num) h21_lt d
          _ = (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ)) := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h5d
          _ = (Real.logb 2 Q) ^ (5 / 2 : ℝ) := by
              rw [mul_comm, Real.rpow_mul (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      calc (21 : ℝ) ^ d
          ≤ (Real.logb 2 Q) ^ (5 / 2 : ℝ) := hp
        _ ≤ (Real.logb 2 (w N : ℝ)) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hlogQ_le_logw (by norm_num)
        _ ≤ (Real.logb 2 (w N : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogw_ge1 (by norm_num)
        _ = (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) := Real.rpow_natCast _ 3
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
      have h1' : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 Q := logb_le_self_pos6 (by linarith)
      push_cast; linarith
    have hlogw_4 : (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) ≤ 256 * (w N : ℝ) := by
      have hqpos : 0 < (w N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hwpos _
      have hpow : ((w N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (w N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hwpos.le]; norm_num
      have hlog4 : Real.logb 2 (w N : ℝ) = 4 * Real.logb 2 ((w N : ℝ) ^ (1 / 4 : ℝ)) := by
        conv_lhs => rw [← hpow]
        rw [Real.logb_pow]; push_cast; rfl
      have hle : Real.logb 2 (w N : ℝ) ≤ 4 * (w N : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [logb_le_self_pos6 hqpos]
      have hp := pow_le_pow_left₀ (by linarith) hle 4
      have h256 : (4 * (w N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 256 * (w N : ℝ) := by
        rw [mul_pow, hpow]; norm_num
      linarith
    have hprod_r : ((1000000 * 21 ^ d * (d + 1) : ℕ) : ℝ) ≤ (β : ℝ) := by
      dsimp [β]; push_cast
      have h1' : (21 : ℝ) ^ d * ((d : ℝ) + 1) ≤ (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) := by
        have hm := mul_le_mul h21d_le (by push_cast at hd1_le; exact hd1_le) (by positivity) (by positivity)
        have heq : (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) * Real.logb 2 (w N : ℝ) =
            (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) := by ring
        linarith
      have h2' : (1000000 : ℝ) * ((21 : ℝ) ^ d * ((d : ℝ) + 1)) ≤ 256000000 * (w N : ℝ) := by linarith
      have hw3 : (256000000 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 256000000 ≤ w N by omega)
      have h3' := mul_le_mul_of_nonneg_right hw3 hwpos.le
      have hsq : (w N : ℝ) * (w N : ℝ) = (w N : ℝ) ^ (2 : ℕ) := by ring
      linarith
    exact le_trans (Nat.mul_le_mul_left _ hT'_le_d1) (by exact_mod_cast hprod_r)
  have hQ78 : (8 : ℝ) ≤ Q ^ (7 / 8 : ℝ) := by
    have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℝ) := by norm_num
    have h1' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ Q ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hQ64 (by norm_num)
    have h2' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) = (2 : ℝ) ^ (56 : ℕ) := by
      rw [h264, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
    have h3' : (8 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
    linarith
  have hEd_logβ : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
    have hlogβ : Real.logb 2 (β : ℝ) = 2 * Real.logb 2 (w N : ℝ) := by
      dsimp [β]; push_cast; rw [Real.logb_pow]; push_cast; rfl
    rw [hlogβ]
    have hQ_eq : Q * Real.logb 2 (w N : ℝ) = Real.logb 2 (N : ℝ) := div_mul_cancel₀ _ (by linarith)
    have hsplit : Q ^ (1 / 8 : ℝ) * Q ^ (7 / 8 : ℝ) = Q := by rw [← Real.rpow_add hQpos]; norm_num
    have h1' : 2 * Q ^ (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Q := by
      have hm := mul_le_mul_of_nonneg_left hQ78 (by positivity : 0 ≤ Q ^ (1 / 8 : ℝ)); linarith
    have h2' : (depthExp d : ℝ) * (2 * Real.logb 2 (w N : ℝ)) ≤
        2 * Q ^ (1 / 8 : ℝ) * Real.logb 2 (w N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hEd_le (by linarith : 0 ≤ 2 * Real.logb 2 (w N : ℝ)); linarith
    have h3' := mul_le_mul_of_nonneg_right h1' (by linarith : 0 ≤ Real.logb 2 (w N : ℝ))
    linarith
  have hβN : β ^ depthExp d ≤ N := by
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    have hr : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hl : (β : ℝ) ^ depthExp d = (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
      have hr' : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      rw [hl, hr']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact_mod_cast hr
  have hd_logK : (d : ℝ) * Real.logb 2 (K : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
    have hK_le_β : (K : ℝ) ≤ (β : ℝ) := by
      have : K ≤ w N := by
        have hll : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 (N : ℝ) :=
          le_trans (logb_le_self_pos6 (by linarith)) (le_trans (logb_le_self_pos6 hQpos) hQ_le_logN)
        have : (K : ℝ) ≤ (w N : ℝ) := by linarith
        exact_mod_cast this
      exact_mod_cast le_trans this hβw
    have hlogK : Real.logb 2 (K : ℝ) ≤ Real.logb 2 (β : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK) hK_le_β
    have hd_le_E : (d : ℝ) ≤ (depthExp d : ℝ) := by exact_mod_cast d_le_depthExp6 d
    have h1' := mul_le_mul hd_le_E hlogK
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hK)) (by positivity)
    exact le_trans h1' hEd_logβ
  have hd_logC : (d : ℝ) * Real.logb 2 (C : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (N : ℝ) := by
    have hlogC_nn : 0 ≤ Real.logb 2 (C : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hC)
    have hC_sqrt : 32 * Real.logb 2 (C : ℝ) ≤ Real.sqrt Q := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * Real.logb 2 (C : ℝ))]
      exact Real.sqrt_le_sqrt hQC
    have hd_q : (d : ℝ) ≤ 2 * Q ^ (1 / 4 : ℝ) := by
      have hll := logb_logb_le_four_rpow_quarter6 hQ64; linarith
    have hQ34_le : Q ^ (1 / 4 : ℝ) * Real.sqrt Q ≤ Q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQpos]
      have hQ1 : (1 : ℝ) ≤ Q := le_trans (by norm_num) hQ64
      calc Q ^ ((1 / 4 : ℝ) + 1 / 2)
          ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q := Real.rpow_one _
    have h1' : (d : ℝ) * (32 * Real.logb 2 (C : ℝ)) ≤ 2 * Q := by
      have hm := mul_le_mul hd_q hC_sqrt (by positivity) (by positivity); linarith
    linarith
  have hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w N := by
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hl : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d =
        (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + (d : ℝ) * Real.logb 2 (K : ℝ) +
          (d : ℝ) * Real.logb 2 (C : ℝ) + (depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      have h0' : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hNpos
      have h1' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (K : ℝ)) = (K : ℝ) ^ d := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hK_r, Real.rpow_natCast]
      have h2' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (C : ℝ)) = (C : ℝ) ^ d := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hC_r, Real.rpow_natCast]
      have h3' : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) = (β : ℝ) ^ depthExp d := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
      rw [h0', h1', h2', h3']; push_cast; ring
    rw [hl, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let D' : Fin K → MembershipStructure (w N) (C * N) := fun i => embedStructure hS (D i)
  let M' : Fin K → Mem (w N) (C * N) := fun i => padMem6 hS (M_init i)
  obtain ⟨seq, hval, hdf, hlo, hhi, hBad⟩ :=
    thm5d_ensemble_amortized_exact N (w N) C K β t hN hw_ceil hC hK h2K ht hβ1 hβw hβT hβN hβU D' M'
  obtain ⟨i, hiGood⟩ := hAll seq hval hdf hlo hhi
  have hiGood' : CorrectlyExecutesFromWithinAmortized (D' i) (M' i) seq t := by
    rwa [correctlyExecutesFromWithinAmortized_embed6]
  exact hBad i hiGood'

/-- **Theorem 6(a)(1) (Arbitrary-Distribution Shannon-Entropy Lower Bound — Worst-Case Lookups):**
For any finite probability distribution `(Ω, μ)` with failure probability `≤ γ < 1` in space
`S ≤ N^c`, proves `2 ^ (H(μ) / (1 - γ)) * T > N ^ (min 2 η / (8 * depthExp d))` and
`H(μ) > (1 - γ) * ((min 2 η / (8 * depthExp d)) * log₂ N - log₂ T)`. -/
theorem thm6a_shannon_entropy_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
                ∀ (D : Ω → MembershipStructure (w N) S)
                  (M_init : Ω → Mem (w N) S),
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                        ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks, μ ω) ≤ γ) →
                  let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                  (N : ℝ) ^ expD < (2 : ℝ) ^ (shannonEntropy μ / (1 - γ)) * T ∧
                  (1 - γ) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 T) < shannonEntropy μ := by
  obtain ⟨N₀, hN₀16, hCore⟩ := ensemble_worst_case_lookup_core c η d w hc hη hd hw_lo hw_subpoly
  refine ⟨N₀, hN₀16, fun N hNge S hS γ hγ0 hγ1 T hT δ hδ0 hδ_le Ω _ μ hμ D M_init hFail => ?_⟩
  obtain ⟨hmass, hcard_pos, hcard_le⟩ := exists_heavy_subset_of_entropy hμ hγ0 hγ1
  set τ : ℝ := shannonEntropy μ / (1 - γ)
  set S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
  set K : ℕ := S_τ.card
  let e : Fin K ≃ S_τ := S_τ.equivFin.symm
  have hAll : ∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
      ∃ i : Fin K, IsGoodOnInserts (D (e i).1) (M_init (e i).1) d δ (Nat.floor (T * (N : ℝ))) ks := by
    intro ks hnd hlen
    obtain ⟨ω, hωS, hωGood⟩ := exists_good_in_heavy hmass hμ.1 (hFail ks hnd hlen)
    refine ⟨e.symm ⟨ω, hωS⟩, ?_⟩
    simpa [Equiv.apply_symm_apply] using hωGood
  have hKT := hCore N hNge S hS K hcard_pos T hT δ hδ0 hδ_le
    (fun i => D (e i).1) (fun i => M_init (e i).1) hAll
  have hMain : (N : ℝ) ^ (min 2 η / (8 * (depthExp d : ℝ))) < (2 : ℝ) ^ τ * T :=
    lt_of_lt_of_le hKT (mul_le_mul_of_nonneg_right hcard_le (by linarith))
  refine ⟨hMain, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hMain
  rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos,
    Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) τ).ne' (by linarith),
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have h1γ : 0 < 1 - γ := by linarith
  have hmul := mul_lt_mul_of_pos_left (show min 2 η / (8 * (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) -
      Real.logb 2 T < τ by linarith) h1γ
  have heq : (1 - γ) * τ = shannonEntropy μ := mul_div_cancel₀ _ h1γ.ne'
  linarith

/-- **Theorem 6(a)(2) (Arbitrary-Distribution Shannon-Entropy Lower Bound — Amortized Linear Space):**
For any finite probability distribution `(Ω, μ)` with failure probability `≤ γ < 1` in linear space
`S ≤ C * N` and `w = 2 ⌈log₂ N⌉`, proves
`2 ^ (H(μ) / (1 - γ)) * max t 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1`. -/
theorem thm6a_shannon_entropy_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
              ∀ (D : Ω → MembershipStructure w S)
                (M_init : Ω → Mem w S),
                (∀ seq : List (Op w),
                  IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                  N ≤ seq.length → seq.length ≤ 2 * N →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t, μ ω) ≤ γ) →
                let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
                (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                  (2 : ℝ) ^ (shannonEntropy μ / (1 - γ)) * max t 1 := by
  obtain ⟨N₀, hN₀16, hCore⟩ := ensemble_amortized_linear_space_core C hC
  refine ⟨N₀, hN₀16, fun N hNge S hS γ hγ0 hγ1 t ht Ω _ μ hμ D M_init hFail => ?_⟩
  obtain ⟨hmass, hcard_pos, hcard_le⟩ := exists_heavy_subset_of_entropy hμ hγ0 hγ1
  set τ : ℝ := shannonEntropy μ / (1 - γ)
  set S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
  set K : ℕ := S_τ.card
  let e : Fin K ≃ S_τ := S_τ.equivFin.symm
  have hAll : ∀ seq : List (Op (2 * Nat.ceil (Real.logb 2 (N : ℝ)))),
      IsValidSeq N (2 * Nat.ceil (Real.logb 2 (N : ℝ))) seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      ∃ i : Fin K, CorrectlyExecutesFromWithinAmortized (D (e i).1) (M_init (e i).1) seq t := by
    intro seq hval hdf hlo hhi
    obtain ⟨ω, hωS, hωGood⟩ := exists_good_in_heavy hmass hμ.1 (hFail seq hval hdf hlo hhi)
    refine ⟨e.symm ⟨ω, hωS⟩, ?_⟩
    simpa [Equiv.apply_symm_apply] using hωGood
  have hKt := hCore N hNge S hS K hcard_pos t ht
    (fun i => D (e i).1) (fun i => M_init (e i).1) hAll
  have hmax_nn : (0 : ℝ) ≤ max t 1 := le_trans zero_le_one (le_max_right t 1)
  exact lt_of_lt_of_le hKt (mul_le_mul_of_nonneg_right hcard_le hmax_nn)

/-! ## 4. Theorem 6(b): Per-Query High-Probability Lookups & Expected Insert Cost -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s₁ ∪ s₂, f a) ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf) (add_le_add le_rfl ih)

private lemma unif_sum_eq_div {R : ℕ} (f : Fin (2 ^ R) → ℝ) :
    (∑ σ : Fin (2 ^ R), (1 / (2 : ℝ) ^ R) * f σ) = (∑ σ : Fin (2 ^ R), f σ) / (2 : ℝ) ^ R := by
  rw [← Finset.mul_sum, one_div_mul_eq_div]

private lemma unif_filter_eq_div {R : ℕ} (s : Finset (Fin (2 ^ R))) :
    (∑ _σ ∈ s, (1 / (2 : ℝ) ^ R)) = (s.card : ℝ) / (2 : ℝ) ^ R := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Core Markov + union-bound reduction from per-query high-probability lookups and expected
insert cell changes to `IsGoodOnInserts` on `truncLookupStruct d (D ω)` with failure probability
`≤ 5 / 6`. -/
private lemma per_query_to_trunc_good_fail_prob
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {N w S d : ℕ} (hN : 1 ≤ N) {T₀ δ_q : ℝ} (hδ_q : 0 ≤ δ_q)
    (D : Ω → MembershipStructure w S) (M_init : Ω → Mem w S)
    (ks : List (Fin (2 ^ w))) (_hnd : ks.Nodup) (hlen : ks.length ≤ N)
    (hExpCC : (∑ ω : Ω, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ)) ≤ T₀ * (N : ℝ))
    (hNonMem : ∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ w), x ∉ (ks.take t).toFinset →
      (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
          let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
          (execTree M_t ((D ω).tree (.lookup x))).2.1 = true ∨
            d < (execTree M_t ((D ω).tree (.lookup x))).2.2, μ ω) ≤ δ_q)
    (hMem : ∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
      (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
          let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
          (execTree M_t ((D ω).tree (.lookup x))).2.1 = false, μ ω) ≤ 1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) :
    let T' : ℝ := 3 * max T₀ 1
    let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
    (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
        ¬ IsGoodOnInserts (truncLookupStruct d (D ω)) (M_init ω) d δ' (Nat.floor (T' * (N : ℝ))) ks,
      μ ω) ≤ 5 / 6 := by
  intro T' δ'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hT'_pos : 0 < T' * (N : ℝ) := by
    have : (1 : ℝ) ≤ max T₀ 1 := le_max_right T₀ 1
    dsimp [T']; positivity
  -- Event 1: Cell changes > ⌊T' * N⌋
  let E_cc : Finset Ω := Finset.univ.filter fun ω =>
    Nat.floor (T' * (N : ℝ)) < cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert)
  have hEcc : (∑ ω ∈ E_cc, μ ω) ≤ 1 / 3 := by
    have hmul : (T' * (N : ℝ)) * (∑ ω ∈ E_cc, μ ω) ≤
        ∑ ω : Ω, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ E_cc, (T' * (N : ℝ)) * μ ω
          ≤ ∑ ω ∈ E_cc, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ) := by
            apply Finset.sum_le_sum
            intro ω hω
            have hlt_n : Nat.floor (T' * (N : ℝ)) < cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) :=
              (Finset.mem_filter.mp hω).2
            have hlt_r : T' * (N : ℝ) < (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ) := by
              have h1 := Nat.lt_floor_add_one (T' * (N : ℝ))
              have h2 : ((Nat.floor (T' * (N : ℝ)) + 1 : ℕ) : ℝ) ≤
                  (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ) := by
                exact_mod_cast (show Nat.floor (T' * (N : ℝ)) + 1 ≤ _ by omega)
              push_cast at h2; linarith
            have hm := mul_le_mul_of_nonneg_left hlt_r.le (hμ.1 ω)
            linarith
        _ ≤ ∑ ω : Ω, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => by
              exact mul_nonneg (hμ.1 ω) (Nat.cast_nonneg _))
    have hT0_le : T₀ * (N : ℝ) ≤ max T₀ 1 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left T₀ 1) hNpos.le
    have h1 : 3 * (max T₀ 1 * (N : ℝ)) * (∑ ω ∈ E_cc, μ ω) ≤ max T₀ 1 * (N : ℝ) := by
      dsimp [T'] at hmul; linarith
    have hpos : 0 < max T₀ 1 * (N : ℝ) := by
      have : (1 : ℝ) ≤ max T₀ 1 := le_max_right T₀ 1
      positivity
    nlinarith
  -- Event 2: Total false-positive fraction across all steps t ≤ ks.length > δ'
  let fpFrac (ω : Ω) (t : ℕ) : ℝ :=
    ((Finset.univ.filter fun x : Fin (2 ^ w) =>
        x ∉ (ks.take t).toFinset ∧
        (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
          (truncTreeTrue d ((D ω).tree (.lookup x)))).2.1 = true).card : ℝ) / (2 : ℝ) ^ w
  let Z (ω : Ω) : ℝ := ∑ t ∈ Finset.range (ks.length + 1), fpFrac ω t
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω =>
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hExpZ : (∑ ω : Ω, μ ω * Z ω) ≤ ((N + 1 : ℕ) : ℝ) * δ_q := by
    have hswap : (∑ ω : Ω, μ ω * Z ω) =
        ∑ t ∈ Finset.range (ks.length + 1), ∑ ω : Ω, μ ω * fpFrac ω t := by
      simp_rw [Z, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hper_t : ∀ t ∈ Finset.range (ks.length + 1), (∑ ω : Ω, μ ω * fpFrac ω t) ≤ δ_q := by
      intro t ht
      have htle : t ≤ ks.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      let X_t := (ks.take t).toFinset
      let bad (ω : Ω) (x : Fin (2 ^ w)) : Prop :=
        x ∉ X_t ∧
          (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
            (truncTreeTrue d ((D ω).tree (.lookup x)))).2.1 = true
      have hfp_sum : ∀ ω : Ω,
          fpFrac ω t = (∑ x : Fin (2 ^ w), if bad ω x then (1 : ℝ) else 0) / (2 : ℝ) ^ w := by
        intro ω
        dsimp [fpFrac, bad, X_t]
        rw [Finset.sum_boole]
      simp_rw [hfp_sum, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      rw [div_le_iff₀ h2w_pos]
      have hper_x : ∀ x : Fin (2 ^ w),
          (∑ ω : Ω, μ ω * (if bad ω x then (1 : ℝ) else 0)) ≤ δ_q := by
        intro x
        by_cases hx : x ∈ X_t
        · have hzero : ∀ ω : Ω, μ ω * (if bad ω x then (1 : ℝ) else 0) = 0 := by
            intro ω
            have hnb : ¬ bad ω x := fun h => h.1 hx
            simp only [hnb, ↓reduceIte, mul_zero]
          simp [hzero, hδ_q]
        · have hsub : (Finset.univ.filter fun ω : Ω => bad ω x) ⊆
              (Finset.univ.filter fun ω : Ω =>
                let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
                (execTree M_t ((D ω).tree (.lookup x))).2.1 = true ∨
                  d < (execTree M_t ((D ω).tree (.lookup x))).2.2) := by
            intro ω hω
            have hb := (Finset.mem_filter.mp hω).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              execTree_truncTreeTrue_true_imp d ((D ω).tree (.lookup x)) _ hb.2⟩
          have heq : (∑ ω : Ω, μ ω * (if bad ω x then (1 : ℝ) else 0)) =
              ∑ ω ∈ Finset.univ.filter (fun ω : Ω => bad ω x), μ ω := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
          rw [heq]
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω))
            (hNonMem t htle x hx)
      calc (∑ x : Fin (2 ^ w), ∑ ω : Ω, μ ω * (if bad ω x then (1 : ℝ) else 0))
          ≤ ∑ _x : Fin (2 ^ w), δ_q := Finset.sum_le_sum fun x _ => hper_x x
        _ = δ_q * (2 : ℝ) ^ w := by simp [mul_comm]
    calc (∑ t ∈ Finset.range (ks.length + 1), ∑ ω : Ω, μ ω * fpFrac ω t)
        ≤ ∑ _t ∈ Finset.range (ks.length + 1), δ_q := Finset.sum_le_sum hper_t
      _ = ((ks.length + 1 : ℕ) : ℝ) * δ_q := by simp
      _ ≤ ((N + 1 : ℕ) : ℝ) * δ_q :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show ks.length + 1 ≤ N + 1 by omega)) hδ_q
  let E_fp : Finset Ω := Finset.univ.filter fun ω => δ' < Z ω
  have hEfp : (∑ ω ∈ E_fp, μ ω) ≤ 1 / 3 := by
    by_cases hδ0 : δ_q = 0
    · have hδ'0 : δ' = 0 := by simp [δ', hδ0]
      have hExp0 : (∑ ω : Ω, μ ω * Z ω) = 0 := by
        have hle0 : (∑ ω : Ω, μ ω * Z ω) ≤ 0 := by simpa [hδ0] using hExpZ
        have hge0 : 0 ≤ ∑ ω : Ω, μ ω * Z ω := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hZ_nn ω)
        linarith
      have hzero : ∀ ω ∈ E_fp, μ ω = 0 := by
        intro ω hω
        have hZpos : 0 < Z ω := by
          have := (Finset.mem_filter.mp hω).2; rwa [hδ'0] at this
        have hterm0 : μ ω * Z ω = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => mul_nonneg (hμ.1 ω') (hZ_nn ω'))).mp
            hExp0 ω (Finset.mem_univ ω)
        rcases mul_eq_zero.mp hterm0 with h | h
        · exact h
        · linarith
      rw [Finset.sum_eq_zero hzero]; norm_num
    · have hδ_pos : 0 < δ_q := lt_of_le_of_ne hδ_q (Ne.symm hδ0)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hmul : δ' * (∑ ω ∈ E_fp, μ ω) ≤ ∑ ω : Ω, μ ω * Z ω := by
        rw [Finset.mul_sum]
        calc ∑ ω ∈ E_fp, δ' * μ ω
            ≤ ∑ ω ∈ E_fp, μ ω * Z ω := by
              apply Finset.sum_le_sum
              intro ω hω
              have hlt := (Finset.mem_filter.mp hω).2
              have hm := mul_le_mul_of_nonneg_left hlt.le (hμ.1 ω)
              linarith
          _ ≤ ∑ ω : Ω, μ ω * Z ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun ω _ _ => mul_nonneg (hμ.1 ω) (hZ_nn ω))
      have h1 : 3 * (((N + 1 : ℕ) : ℝ) * δ_q) * (∑ ω ∈ E_fp, μ ω) ≤ ((N + 1 : ℕ) : ℝ) * δ_q := by
        dsimp [δ'] at hmul; linarith
      have hpos : 0 < ((N + 1 : ℕ) : ℝ) * δ_q := mul_pos hN1_pos hδ_pos
      nlinarith
  -- Event 3: False negatives on any (t, x) with t ≤ ks.length and x ∈ (ks.take t).toFinset
  let E_fn : Finset Ω := Finset.univ.filter fun ω =>
    ∃ t ≤ ks.length, ∃ x ∈ (ks.take t).toFinset,
      (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
        ((D ω).tree (.lookup x))).2.1 = false
  have hEfn : (∑ ω ∈ E_fn, μ ω) ≤ 1 / 6 := by
    let E_tx (t : ℕ) (x : Fin (2 ^ w)) : Finset Ω := Finset.univ.filter fun ω =>
      (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
        ((D ω).tree (.lookup x))).2.1 = false
    have hsub : E_fn ⊆ (Finset.range (ks.length + 1)).biUnion fun t =>
        ((ks.take t).toFinset).biUnion fun x => E_tx t x := by
      intro ω hω
      obtain ⟨t, htle, x, hx, hfalse⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le htle), ?_⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩⟩
    have h1 : (∑ ω ∈ E_fn, μ ω) ≤
        ∑ t ∈ Finset.range (ks.length + 1), ∑ x ∈ (ks.take t).toFinset, ∑ ω ∈ E_tx t x, μ ω := by
      calc (∑ ω ∈ E_fn, μ ω)
          ≤ ∑ ω ∈ (Finset.range (ks.length + 1)).biUnion (fun t =>
              ((ks.take t).toFinset).biUnion fun x => E_tx t x), μ ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
        _ ≤ ∑ t ∈ Finset.range (ks.length + 1),
              ∑ ω ∈ ((ks.take t).toFinset).biUnion (fun x => E_tx t x), μ ω :=
            sum_biUnion_le_of_nonneg _ _ μ hμ.1
        _ ≤ ∑ t ∈ Finset.range (ks.length + 1),
              ∑ x ∈ (ks.take t).toFinset, ∑ ω ∈ E_tx t x, μ ω :=
            Finset.sum_le_sum fun t _ => sum_biUnion_le_of_nonneg _ _ μ hμ.1
    have h2 : (∑ t ∈ Finset.range (ks.length + 1), ∑ x ∈ (ks.take t).toFinset, ∑ ω ∈ E_tx t x, μ ω) ≤
        (∑ t ∈ Finset.range (ks.length + 1), ((ks.take t).toFinset.card : ℝ)) *
          (1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro t ht
      have htle : t ≤ ks.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      calc (∑ x ∈ (ks.take t).toFinset, ∑ ω ∈ E_tx t x, μ ω)
          ≤ ∑ _x ∈ (ks.take t).toFinset, (1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) :=
            Finset.sum_le_sum fun x hx => hMem t htle x hx
        _ = ((ks.take t).toFinset.card : ℝ) * (1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) := by simp
    have hcard_sum : (∑ t ∈ Finset.range (ks.length + 1), ((ks.take t).toFinset.card : ℝ)) ≤
        (N : ℝ) ^ (2 : ℕ) := by
      have hnat : (∑ t ∈ Finset.range (ks.length + 1), (ks.take t).toFinset.card) ≤ N ^ 2 := by
        have hle_t : ∀ t ∈ Finset.range (ks.length + 1), (ks.take t).toFinset.card ≤ t := by
          intro t _
          exact le_trans (List.toFinset_card_le _) (List.length_take_le t ks)
        have hsum_t : (∑ t ∈ Finset.range (ks.length + 1), t) ≤ N * N := by
          have h2sum : 2 * ∑ t ∈ Finset.range (ks.length + 1), t = ks.length * (ks.length + 1) := by
            have := Finset.sum_range_id_mul_two (ks.length + 1)
            simpa [Nat.mul_comm] using this
          have hle_nn : ks.length * (ks.length + 1) ≤ N * (N + 1) :=
            Nat.mul_le_mul hlen (by omega)
          have hN1 : N * (N + 1) ≤ 2 * (N * N) := by nlinarith
          omega
        calc (∑ t ∈ Finset.range (ks.length + 1), (ks.take t).toFinset.card)
            ≤ ∑ t ∈ Finset.range (ks.length + 1), t := Finset.sum_le_sum hle_t
          _ ≤ N * N := hsum_t
          _ = N ^ 2 := (sq N).symm
      exact_mod_cast hnat
    have h3 : (∑ t ∈ Finset.range (ks.length + 1), ((ks.take t).toFinset.card : ℝ)) *
        (1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) ≤ 1 / 6 := by
      have hm := mul_le_mul_of_nonneg_right hcard_sum (by positivity : 0 ≤ 1 / (6 * ((N : ℝ) ^ (2 : ℕ))))
      have heq : (N : ℝ) ^ (2 : ℕ) * (1 / (6 * ((N : ℝ) ^ (2 : ℕ)))) = 1 / 6 := by
        field_simp [hNpos.ne']
      linarith
    linarith
  -- Combine events: failing `IsGoodOnInserts` implies membership in `E_cc ∪ E_fp ∪ E_fn`
  have hfail_sub :
      (Finset.univ.filter fun ω : Ω =>
          ¬ IsGoodOnInserts (truncLookupStruct d (D ω)) (M_init ω) d δ' (Nat.floor (T' * (N : ℝ))) ks) ⊆
        (E_cc ∪ E_fp) ∪ E_fn := by
    intro ω hω
    have hng := (Finset.mem_filter.mp hω).2
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨hncc, hnfp⟩, hnfn⟩ := hnot
    apply hng
    have hcc_le : cellChangesFrom (truncLookupStruct d (D ω)) (M_init ω) (ks.map Op.insert) ≤
        Nat.floor (T' * (N : ℝ)) := by
      rw [cellChangesFrom_truncLookupStruct_inserts]
      have : ¬ Nat.floor (T' * (N : ℝ)) < cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) :=
        fun h => hncc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hZ_le : Z ω ≤ δ' := by
      have : ¬ δ' < Z ω := fun h => hnfp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    have hno_fn : ∀ t ≤ ks.length, ∀ x ∈ (ks.take t).toFinset,
        (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
          ((D ω).tree (.lookup x))).2.1 = true := by
      intro t htle x hx
      cases hval : (execTree (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
          ((D ω).tree (.lookup x))).2.1
      · exfalso
        exact hnfn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htle, x, hx, hval⟩)
      · rfl
    refine ⟨fun t ht => ?_, hcc_le⟩
    rw [execSeqFrom_truncLookupStruct_inserts]
    refine ⟨⟨fun x hx => ?_, ?_⟩, fun x => ?_⟩
    · exact execTree_truncTreeTrue_of_true d ((D ω).tree (.lookup x)) _ (hno_fn t ht x hx)
    · have hfp_le_Z : fpFrac ω t ≤ Z ω :=
        Finset.single_le_sum (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have hfp_le : fpFrac ω t ≤ δ' := le_trans hfp_le_Z hZ_le
      have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      exact (div_le_iff₀ h2w_pos).mp hfp_le
    · exact execTree_truncTreeTrue_probes_le d ((D ω).tree (.lookup x)) _
  have hsum_union : (∑ ω ∈ (E_cc ∪ E_fp) ∪ E_fn, μ ω) ≤
      (∑ ω ∈ E_cc, μ ω) + (∑ ω ∈ E_fp, μ ω) + (∑ ω ∈ E_fn, μ ω) := by
    have h1 := sum_union_le_of_nonneg (E_cc ∪ E_fp) E_fn μ hμ.1
    have h2 := sum_union_le_of_nonneg E_cc E_fp μ hμ.1
    linarith
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hfail_sub (fun ω _ _ => hμ.1 ω)
  linarith

/-- **Theorem 6(b)(1) (Per-Query High-Probability Lookups & Expected Insert Cost — Shannon Entropy):**
Eliminates the uniform `2^w` worst-case lookup assumption: for any finite probability distribution
`(Ω, μ)` in linear or polynomial space `S ≤ N^c`, expected insert cell changes `≤ T₀ * N`,
per-query non-member bad probability `≤ (1/6) N ^ (-((c-1)d + 1 + η))`, and per-query member
false-negative probability `≤ 1 / (6 N^2)` force
`H(μ) > (1/6) * ((min 2 η / (8 * depthExp d)) * log₂ N - log₂ (3 * max T₀ 1))`. -/
theorem thm6b_per_query_whp_shannon_entropy
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
            ∀ (D : Ω → MembershipStructure (w N) S)
              (M_init : Ω → Mem (w N) S),
              (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                (∑ ω : Ω, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ)) ≤ T₀ * (N : ℝ) ∧
                (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ (w N)), x ∉ (ks.take t).toFinset →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
                      (execTree M_t ((D ω).tree (.lookup x))).2.1 = true ∨
                        d < (execTree M_t ((D ω).tree (.lookup x))).2.2, μ ω) ≤
                    (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))) ∧
                (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
                      (execTree M_t ((D ω).tree (.lookup x))).2.1 = false, μ ω) ≤
                    1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
              let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
              (1 / 6 : ℝ) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 (3 * max T₀ 1)) <
                shannonEntropy μ := by
  obtain ⟨N₀, hN₀16, h6a⟩ := thm6a_shannon_entropy_worst_case_lookup c η d w hc hη hd hw_lo hw_subpoly
  refine ⟨N₀, hN₀16, fun N hNge S hS T₀ _hT₀ Ω _ μ hμ D M_init hHyp => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let T' : ℝ := 3 * max T₀ 1
  have hT'1 : 1 ≤ T' := by
    have : (1 : ℝ) ≤ max T₀ 1 := le_max_right T₀ 1
    dsimp [T']; linarith
  let δ_q : ℝ := (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))
  let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
  have hδ_q_nn : 0 ≤ δ_q := by positivity
  have hδ'_nn : 0 ≤ δ' := by positivity
  have hδ'_le : δ' ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
    have h3N1 : 3 * ((N + 1 : ℕ) : ℝ) ≤ 6 * (N : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))) =
        (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
      rw [mul_comm, ← Real.rpow_add_one hNpos.ne']
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h3N1 hδ_q_nn
    have hrhs : 6 * (N : ℝ) * δ_q = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
      dsimp [δ_q]
      calc 6 * (N : ℝ) * ((1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))))
          = (N : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))) := by ring
        _ = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := hpow
    linarith
  have hFail : ∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
      (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
          ¬ IsGoodOnInserts (truncLookupStruct d (D ω)) (M_init ω) d δ' (Nat.floor (T' * (N : ℝ))) ks,
        μ ω) ≤ 5 / 6 := by
    intro ks hnd hlen
    obtain ⟨h1, h2, h3⟩ := hHyp ks hnd hlen
    exact per_query_to_trunc_good_fail_prob hμ hN1 hδ_q_nn D M_init ks hnd hlen h1 h2 h3
  have hres := (h6a N hNge S hS (5 / 6 : ℝ) (by norm_num) (by norm_num) T' hT'1 δ' hδ'_nn hδ'_le
    μ hμ (fun ω => truncLookupStruct d (D ω)) M_init hFail).2
  have h16 : (1 : ℝ) - 5 / 6 = 1 / 6 := by norm_num
  simpa [h16, T'] using hres

/-- **Theorem 6(b)(1) (Uniform `R`-Bit Specialization — Per-Query W.H.P. Lookups & Expected Insert Cost):**
Directly proves `R + log₂ (3 * max T₀ 1) > (min 2 η / (8 * depthExp d)) * log₂ N` without the `1/6`
factor from Shannon-entropy heavy-subset extraction. -/
theorem thm6b_per_query_whp_uniform_bits
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R : ℕ, ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ (D : Fin (2 ^ R) → MembershipStructure (w N) S)
            (M_init : Fin (2 ^ R) → Mem (w N) S),
            (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
              ((∑ σ : Fin (2 ^ R), (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) / (2 : ℝ) ^ R) ≤
                T₀ * (N : ℝ) ∧
              (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ (w N)), x ∉ (ks.take t).toFinset →
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                    (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
                      d < (execTree M_t ((D σ).tree (.lookup x))).2.2).card : ℝ) / (2 : ℝ) ^ R) ≤
                  (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))) ∧
              (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                    (execTree M_t ((D σ).tree (.lookup x))).2.1 = false).card : ℝ) / (2 : ℝ) ^ R) ≤
                  1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
            (min 2 η / (8 * (depthExp d : ℝ))) * Real.logb 2 (N : ℝ) <
              (R : ℝ) + Real.logb 2 (3 * max T₀ 1) := by
  obtain ⟨N₀, hN₀16, h5b⟩ := thm5b_random_bits_worst_case_lookup c η d w hc hη hd hw_lo hw_subpoly
  refine ⟨N₀, hN₀16, fun N hNge S hS R T₀ _hT₀ D M_init hHyp => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  let μ : Fin (2 ^ R) → ℝ := fun _ => 1 / (2 : ℝ) ^ R
  have hμ : IsProbDist μ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2R_pos.ne']
  let T' : ℝ := 3 * max T₀ 1
  have hT'1 : 1 ≤ T' := by
    have : (1 : ℝ) ≤ max T₀ 1 := le_max_right T₀ 1
    dsimp [T']; linarith
  let δ_q : ℝ := (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))
  let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
  have hδ_q_nn : 0 ≤ δ_q := by positivity
  have hδ'_nn : 0 ≤ δ' := by positivity
  have hδ'_le : δ' ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
    have h3N1 : 3 * ((N + 1 : ℕ) : ℝ) ≤ 6 * (N : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))) =
        (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
      rw [mul_comm, ← Real.rpow_add_one hNpos.ne']
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h3N1 hδ_q_nn
    have hrhs : 6 * (N : ℝ) * δ_q = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := by
      dsimp [δ_q]
      calc 6 * (N : ℝ) * ((1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))))
          = (N : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η))) := by ring
        _ = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) := hpow
    linarith
  have hFail : ∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
      ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
          ¬ IsGoodOnInserts (truncLookupStruct d (D σ)) (M_init σ) d δ' (Nat.floor (T' * (N : ℝ))) ks).card : ℝ) ≤
        (5 / 6 : ℝ) * (2 : ℝ) ^ R := by
    intro ks hnd hlen
    obtain ⟨h1, h2, h3⟩ := hHyp ks hnd hlen
    have h1' : (∑ σ : Fin (2 ^ R), μ σ * (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) ≤ T₀ * (N : ℝ) := by
      dsimp only [μ]; rw [unif_sum_eq_div]; exact h1
    have h2' : ∀ t ≤ ks.length, ∀ x : Fin (2 ^ (w N)), x ∉ (ks.take t).toFinset →
        (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
            let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
            (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
              d < (execTree M_t ((D σ).tree (.lookup x))).2.2, μ σ) ≤ δ_q := by
      intro t ht x hx
      dsimp only [μ]; rw [unif_filter_eq_div]; exact h2 t ht x hx
    have h3' : ∀ t ≤ ks.length, ∀ x ∈ (ks.take t).toFinset,
        (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
            let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
            (execTree M_t ((D σ).tree (.lookup x))).2.1 = false, μ σ) ≤ 1 / (6 * ((N : ℝ) ^ (2 : ℕ))) := by
      intro t ht x hx
      dsimp only [μ]; rw [unif_filter_eq_div]; exact h3 t ht x hx
    have hprob := per_query_to_trunc_good_fail_prob hμ hN1 hδ_q_nn D M_init ks hnd hlen h1' h2' h3'
    have hprob' : ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
        ¬ IsGoodOnInserts (truncLookupStruct d (D σ)) (M_init σ) d δ' (Nat.floor (T' * (N : ℝ))) ks).card : ℝ) /
        (2 : ℝ) ^ R ≤ 5 / 6 := by
      dsimp only [μ] at hprob; rwa [unif_filter_eq_div] at hprob
    exact (div_le_iff₀ h2R_pos).mp hprob'
  exact (h5b N hNge S hS R (5 / 6 : ℝ) (by norm_num) (by norm_num) T' hT'1 δ' hδ'_nn hδ'_le
    (fun σ => truncLookupStruct d (D σ)) M_init hFail).2.1

/-- **Theorem 6(b)(2) (Linear-Space Sublogarithmic-Randomness Per-Query Trade-Off):**
Matches `PROOF.md` Theorem 6(b)(2): in linear space `S ≤ C * N` and `w = 2 ⌈log₂ N⌉`, under
per-query non-member threshold `δ_q ≥ 0`, member false-negative threshold `1 / (6 N^2)`, and
expected insert cell changes `≤ T₀ * N`, whenever `Q_pq ≥ max(2^64, (32 log₂ C)^2)` we have
`d > (1/2) log₂ (log₂ Q_pq) - 3`. -/
theorem thm6b_per_query_sublog_tradeoff
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ d : ℕ, 1 ≤ d →
            ∀ δ_q : ℝ, 0 ≤ δ_q →
              let M₀' : ℕ := Nat.floor ((5 / 6 : ℝ) * (2 : ℝ) ^ R) + 1
              let T' : ℝ := 3 * max T₀ 1
              let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
              let Q_pq : ℝ :=
                min (Real.logb 2 (N : ℝ)) (amqLogM N w δ') /
                  (Real.logb 2 ((M₀' : ℝ) * T') + Real.logb 2 (w : ℝ))
              max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_pq →
              ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
                (M_init : Fin (2 ^ R) → Mem w S),
                (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
                  ((∑ σ : Fin (2 ^ R), (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) / (2 : ℝ) ^ R) ≤
                    T₀ * (N : ℝ) ∧
                  (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ w), x ∉ (ks.take t).toFinset →
                    (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                        (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
                          d < (execTree M_t ((D σ).tree (.lookup x))).2.2).card : ℝ) / (2 : ℝ) ^ R) ≤ δ_q) ∧
                  (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                    (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                        (execTree M_t ((D σ).tree (.lookup x))).2.1 = false).card : ℝ) / (2 : ℝ) ^ R) ≤
                      1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
                (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_pq) - 3 < (d : ℝ) := by
  obtain ⟨N₀, hN₀16, h5c⟩ := thm5c_sublog_randomness_lookup_tradeoff C hC
  refine ⟨N₀, hN₀16, fun N hNge S hS R T₀ _hT₀ d hd δ_q hδ_q hQ D M_init hHyp => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  let μ : Fin (2 ^ R) → ℝ := fun _ => 1 / (2 : ℝ) ^ R
  have hμ : IsProbDist μ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2R_pos.ne']
  let T' : ℝ := 3 * max T₀ 1
  have hT'1 : 1 ≤ T' := by
    have : (1 : ℝ) ≤ max T₀ 1 := le_max_right T₀ 1
    dsimp [T']; linarith
  let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
  have hδ'_nn : 0 ≤ δ' := by positivity
  have hFail : ∀ ks : List (Fin (2 ^ (2 * Nat.ceil (Real.logb 2 (N : ℝ))))),
      ks.Nodup → ks.length ≤ N →
      ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
          ¬ IsGoodOnInserts (truncLookupStruct d (D σ)) (M_init σ) d δ' (Nat.floor (T' * (N : ℝ))) ks).card : ℝ) ≤
        (5 / 6 : ℝ) * (2 : ℝ) ^ R := by
    intro ks hnd hlen
    obtain ⟨h1, h2, h3⟩ := hHyp ks hnd hlen
    have h1' : (∑ σ : Fin (2 ^ R), μ σ * (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) ≤ T₀ * (N : ℝ) := by
      dsimp only [μ]; rw [unif_sum_eq_div]; exact h1
    have h2' : ∀ t ≤ ks.length, ∀ x, x ∉ (ks.take t).toFinset →
        (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
            let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
            (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
              d < (execTree M_t ((D σ).tree (.lookup x))).2.2, μ σ) ≤ δ_q := by
      intro t ht x hx
      dsimp only [μ]; rw [unif_filter_eq_div]; exact h2 t ht x hx
    have h3' : ∀ t ≤ ks.length, ∀ x ∈ (ks.take t).toFinset,
        (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
            let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
            (execTree M_t ((D σ).tree (.lookup x))).2.1 = false, μ σ) ≤ 1 / (6 * ((N : ℝ) ^ (2 : ℕ))) := by
      intro t ht x hx
      dsimp only [μ]; rw [unif_filter_eq_div]; exact h3 t ht x hx
    have hprob := per_query_to_trunc_good_fail_prob hμ hN1 hδ_q D M_init ks hnd hlen h1' h2' h3'
    have hprob' : ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
        ¬ IsGoodOnInserts (truncLookupStruct d (D σ)) (M_init σ) d δ' (Nat.floor (T' * (N : ℝ))) ks).card : ℝ) /
        (2 : ℝ) ^ R ≤ 5 / 6 := by
      dsimp only [μ] at hprob; rwa [unif_filter_eq_div] at hprob
    exact (div_le_iff₀ h2R_pos).mp hprob'
  exact h5c N hNge S hS R (5 / 6 : ℝ) (by norm_num) (by norm_num) T' hT'1 d hd δ' hδ'_nn hQ
    (fun σ => truncLookupStruct d (D σ)) M_init hFail

/-! ## 5. Theorem 6(c): Expected Amortized Probe Cost (Las Vegas & Monte Carlo) -/

/-- Markov helper for nonnegative real-valued random variables on a finite probability space:
if `∑ ω, μ ω * f ω ≤ B` and `0 < α`, then `Pr[f ω > B / α] ≤ α` (handling `B = 0` cleanly). -/
private lemma markov_prob_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hExp : (∑ ω : Ω, μ ω * f ω) ≤ B) :
    (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω) ≤ α := by
  by_cases hB0 : B = 0
  · have hExp0 : (∑ ω : Ω, μ ω * f ω) = 0 := by
      have hge0 : 0 ≤ ∑ ω : Ω, μ ω * f ω := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hf_nn ω)
      linarith
    have hzero : ∀ ω ∈ Finset.univ.filter (fun ω : Ω => B / α < f ω), μ ω = 0 := by
      intro ω hω
      have hfpos : 0 < f ω := by
        have := (Finset.mem_filter.mp hω).2
        simpa [hB0] using this
      have hterm0 : μ ω * f ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => mul_nonneg (hμ.1 ω') (hf_nn ω'))).mp
          hExp0 ω (Finset.mem_univ ω)
      rcases mul_eq_zero.mp hterm0 with h | h
      · exact h
      · linarith
    rw [Finset.sum_eq_zero hzero]
    exact hα.le
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hmul : (B / α) * (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω) ≤ B := by
      rw [Finset.mul_sum]
      calc (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, (B / α) * μ ω)
          ≤ ∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω * f ω := by
            apply Finset.sum_le_sum
            intro ω hω
            have hlt := (Finset.mem_filter.mp hω).2
            have hm := mul_le_mul_of_nonneg_left hlt.le (hμ.1 ω)
            linarith
        _ ≤ ∑ ω : Ω, μ ω * f ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ω _ _ => mul_nonneg (hμ.1 ω) (hf_nn ω))
        _ ≤ B := hExp
    have h1 : B * (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω) ≤ α * B := by
      have hm := mul_le_mul_of_nonneg_right hmul hα.le
      have heq : (B / α) * (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω) * α =
          B * (∑ ω ∈ Finset.univ.filter fun ω : Ω => B / α < f ω, μ ω) := by
        field_simp [hα.ne']
      linarith
    nlinarith

/-- **Theorem 6(c) (Expected Amortized Probe Cost — Shannon Entropy):**
For linear space `S ≤ C * N`, `w = 2 ⌈log₂ N⌉`, lookup error probability `≤ γ₀ < 1` (`γ₀ = 0` for
Las Vegas), and expected total probe cost `≤ t * seq.length`:
`2 ^ (2 * H(μ) / (1 - γ₀)) * max (2 * t / (1 - γ₀)) 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1`. -/
theorem thm6c_expected_amortized_shannon_entropy
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
              ∀ (D : Ω → MembershipStructure w S)
                (M_init : Ω → Mem w S),
                (∀ seq : List (Op w),
                  IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                  N ≤ seq.length → seq.length ≤ 2 * N →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true, μ ω) ≤ γ₀ ∧
                  (∑ ω : Ω, μ ω * ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)) ≤
                    t * (seq.length : ℝ)) →
                let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
                (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                  (2 : ℝ) ^ (2 * shannonEntropy μ / (1 - γ₀)) * max (2 * t / (1 - γ₀)) 1 := by
  obtain ⟨N₀, hN₀16, h6a⟩ := thm6a_shannon_entropy_amortized_linear_space C hC
  refine ⟨N₀, hN₀16, fun N hNge S hS γ₀ hγ0 hγ1 t ht Ω _ μ hμ D M_init hHyp => ?_⟩
  let γ : ℝ := (1 + γ₀) / 2
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have h1γ0 : 0 < 1 - γ₀ := by linarith
  let t' : ℝ := 2 * t / (1 - γ₀)
  have ht'_nn : 0 ≤ t' := by positivity
  have hFail : ∀ seq : List (Op (2 * Nat.ceil (Real.logb 2 (N : ℝ)))),
      IsValidSeq N (2 * Nat.ceil (Real.logb 2 (N : ℝ))) seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
          ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t', μ ω) ≤ γ := by
    intro seq hval hdf hlo hhi
    obtain ⟨herr, hexp⟩ := hHyp seq hval hdf hlo hhi
    have hmark := markov_prob_le hμ (f := fun ω => ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (B := t * (seq.length : ℝ)) (α := (1 - γ₀) / 2)
      (mul_nonneg ht (Nat.cast_nonneg _)) (by linarith) hexp
    have hBdiv : t * (seq.length : ℝ) / ((1 - γ₀) / 2) = t' * (seq.length : ℝ) := by
      dsimp [t']; field_simp [h1γ0.ne']
    rw [hBdiv] at hmark
    let E1 := Finset.univ.filter fun ω : Ω => (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true
    let E2 := Finset.univ.filter fun ω : Ω =>
      t' * (seq.length : ℝ) < ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)
    have hsub : (Finset.univ.filter fun ω : Ω =>
        ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t') ⊆ E1 ∪ E2 := by
      intro ω hω
      have hng := (Finset.mem_filter.mp hω).2
      unfold CorrectlyExecutesFromWithinAmortized at hng
      dsimp only at hng
      rw [not_and_or, not_le] at hng
      rcases hng with h1 | h2
      · exact Finset.mem_union_left E2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right E1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
    have hunion := sum_union_le_of_nonneg E1 E2 μ hμ.1
    dsimp [γ]; linarith
  have hres := h6a N hNge S hS γ hγ_nn hγ_lt1 t' ht'_nn μ hμ D M_init hFail
  have hexp_eq : shannonEntropy μ / (1 - γ) = 2 * shannonEntropy μ / (1 - γ₀) := by
    have h1γ : 1 - γ = (1 - γ₀) / 2 := by dsimp [γ]; ring
    rw [h1γ, div_div_eq_mul_div, mul_comm]
  simpa [hexp_eq, t'] using hres

/-- **Theorem 6(c) (Expected Amortized Probe Cost — Uniform `R`-Bit Specialization):**
Directly proves `2 ^ R * max (2 * t / (1 - γ₀)) 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1`. -/
theorem thm6c_expected_amortized_uniform_bits
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
              (M_init : Fin (2 ^ R) → Mem w S),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    (execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.1 ≠ true).card : ℝ) / (2 : ℝ) ^ R) ≤ γ₀ ∧
                ((∑ σ : Fin (2 ^ R), ((execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.2 : ℝ)) / (2 : ℝ) ^ R) ≤
                  t * (seq.length : ℝ)) →
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                (2 : ℝ) ^ R * max (2 * t / (1 - γ₀)) 1 := by
  obtain ⟨N₀, hN₀16, h5d⟩ := thm5d_random_bits_amortized_linear_space C hC
  refine ⟨N₀, hN₀16, fun N hNge S hS R γ₀ hγ0 hγ1 t ht D M_init hHyp => ?_⟩
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  let μ : Fin (2 ^ R) → ℝ := fun _ => 1 / (2 : ℝ) ^ R
  have hμ : IsProbDist μ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2R_pos.ne']
  let γ : ℝ := (1 + γ₀) / 2
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have h1γ0 : 0 < 1 - γ₀ := by linarith
  let t' : ℝ := 2 * t / (1 - γ₀)
  have ht'_nn : 0 ≤ t' := by positivity
  have hFail : ∀ seq : List (Op (2 * Nat.ceil (Real.logb 2 (N : ℝ)))),
      IsValidSeq N (2 * Nat.ceil (Real.logb 2 (N : ℝ))) seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
          ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t').card : ℝ) ≤
        γ * (2 : ℝ) ^ R := by
    intro seq hval hdf hlo hhi
    obtain ⟨herr, hexp⟩ := hHyp seq hval hdf hlo hhi
    have herr' : (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
        (execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.1 ≠ true, μ σ) ≤ γ₀ := by
      dsimp only [μ]; rw [unif_filter_eq_div]; exact herr
    have hexp' : (∑ σ : Fin (2 ^ R), μ σ * ((execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.2 : ℝ)) ≤
        t * (seq.length : ℝ) := by
      dsimp only [μ]; rw [unif_sum_eq_div]; exact hexp
    have hmark := markov_prob_le hμ (f := fun σ => ((execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (B := t * (seq.length : ℝ)) (α := (1 - γ₀) / 2)
      (mul_nonneg ht (Nat.cast_nonneg _)) (by linarith) hexp'
    have hBdiv : t * (seq.length : ℝ) / ((1 - γ₀) / 2) = t' * (seq.length : ℝ) := by
      dsimp [t']; field_simp [h1γ0.ne']
    rw [hBdiv] at hmark
    let E1 := Finset.univ.filter fun σ : Fin (2 ^ R) => (execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.1 ≠ true
    let E2 := Finset.univ.filter fun σ : Fin (2 ^ R) =>
      t' * (seq.length : ℝ) < ((execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.2 : ℝ)
    have hsub : (Finset.univ.filter fun σ : Fin (2 ^ R) =>
        ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t') ⊆ E1 ∪ E2 := by
      intro σ hσ
      have hng := (Finset.mem_filter.mp hσ).2
      unfold CorrectlyExecutesFromWithinAmortized at hng
      dsimp only at hng
      rw [not_and_or, not_le] at hng
      rcases hng with h1 | h2
      · exact Finset.mem_union_left E2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right E1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hprob : (∑ σ ∈ Finset.univ.filter fun σ : Fin (2 ^ R) =>
        ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t', μ σ) ≤ γ := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => hμ.1 σ)
      have hunion := sum_union_le_of_nonneg E1 E2 μ hμ.1
      dsimp [γ]; linarith
    have hprob' : ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
        ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t').card : ℝ) / (2 : ℝ) ^ R ≤ γ := by
      dsimp only [μ] at hprob; rwa [unif_filter_eq_div] at hprob
    exact (div_le_iff₀ h2R_pos).mp hprob'
  have hres := (h5d N hNge S hS R γ hγ_nn hγ_lt1 t' ht'_nn D M_init hFail).1
  have hM₀_le : (Nat.floor (γ * (2 : ℝ) ^ R) + 1 : ℕ) ≤ 2 ^ R := by
    have hlt : γ * (2 : ℝ) ^ R < ((2 ^ R : ℕ) : ℝ) := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hγ_lt1 h2R_pos
    have hfl := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hM₀_r : ((Nat.floor (γ * (2 : ℝ) ^ R) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast hM₀_le
  have hmax_nn : (0 : ℝ) ≤ max t' 1 := le_trans zero_le_one (le_max_right t' 1)
  exact lt_of_lt_of_le hres (mul_le_mul_of_nonneg_right hM₀_r hmax_nn)

/-! ## 6. Theorem 6(d): On-the-Fly Adaptive Coin-Flipping Algorithms -/

/-- Zero-pad an `R*`-bit tape `σ : Fin (2 ^ R*)` into an `R_max`-bit tape (`R* ≤ R_max`). -/
private def padTape {R_star R_max : ℕ} (hR : R_star ≤ R_max) (σ : Fin (2 ^ R_star)) :
    Fin (2 ^ R_max) :=
  ⟨σ.1, lt_of_lt_of_le σ.2 (Nat.pow_le_pow_right (by norm_num) hR)⟩

private lemma padTape_prob_eq_of_eq {R_star R_max : ℕ} (hR : R_star ≤ R_max) (hEq : R_star = R_max)
    (P : Fin (2 ^ R_max) → Prop) :
    ((Finset.univ.filter fun σ : Fin (2 ^ R_star) => P (padTape hR σ)).card : ℝ) / (2 : ℝ) ^ R_star =
      ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => P ω).card : ℝ) / (2 : ℝ) ^ R_max := by
  have hcard : (Finset.univ.filter fun σ : Fin (2 ^ R_star) => P (padTape hR σ)).card =
      (Finset.univ.filter fun ω : Fin (2 ^ R_max) => P ω).card := by
    refine Finset.card_bij (fun σ _ => padTape hR σ) ?_ ?_ ?_
    · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
    · intro σ₁ _ σ₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 ^ R_max) → ℕ) h)
    · intro ω hω
      refine ⟨⟨ω.1, by rw [hEq]; exact ω.2⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
  rw [hcard, hEq]

/-- Core prefix-padding failure-probability transfer lemma:
if `Bad` is prefix-causal with respect to `L : Fin (2 ^ R_max) → ℕ` (i.e., whenever `ω` and `ω'`
agree modulo `2 ^ r` and `L ω ≤ r`, `Bad ω' → Bad ω`), then zero-padding to `R* ≤ R_max` satisfies
`Pr_{σ ∈ Fin (2^R*)}[Bad (padTape hR σ)] ≤ Pr_ω[L ω > R*] + Pr_ω[Bad ω]`. -/
private lemma prefix_pad_fail_prob_le {R_star R_max : ℕ} (hR : R_star ≤ R_max)
    (L : Fin (2 ^ R_max) → ℕ) (Bad : Fin (2 ^ R_max) → Prop)
    (hcausal : ∀ ω ω' : Fin (2 ^ R_max),
      ω.1 % 2 ^ R_star = ω'.1 % 2 ^ R_star → L ω ≤ R_star → Bad ω' → Bad ω) :
    ((Finset.univ.filter fun σ : Fin (2 ^ R_star) => Bad (padTape hR σ)).card : ℝ) / (2 : ℝ) ^ R_star ≤
      ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω).card : ℝ) / (2 : ℝ) ^ R_max +
      ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => Bad ω).card : ℝ) / (2 : ℝ) ^ R_max := by
  let S_bad : Finset (Fin (2 ^ R_star)) := Finset.univ.filter fun σ => Bad (padTape hR σ)
  let T_lift : Finset (Fin (2 ^ R_max)) :=
    Finset.univ.filter fun ω => ∃ σ ∈ S_bad, ω.1 % 2 ^ R_star = σ.1
  -- Exact cardinality: `T_lift.card = S_bad.card * 2 ^ (R_max - R_star)`
  have hcard_lift : T_lift.card = S_bad.card * 2 ^ (R_max - R_star) := by
    let f : Fin (2 ^ R_star) × Fin (2 ^ (R_max - R_star)) → Fin (2 ^ R_max) :=
      fun p => ⟨p.1.1 + 2 ^ R_star * p.2.1, by
        have hpow : 2 ^ R_star * 2 ^ (R_max - R_star) = 2 ^ R_max := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hR]
        have h1 : p.1.1 < 2 ^ R_star := p.1.2
        have h2 : p.2.1 + 1 ≤ 2 ^ (R_max - R_star) := p.2.2
        have h3 : 2 ^ R_star * (p.2.1 + 1) ≤ 2 ^ R_max := by
          calc 2 ^ R_star * (p.2.1 + 1) ≤ 2 ^ R_star * 2 ^ (R_max - R_star) :=
                Nat.mul_le_mul_left _ h2
            _ = 2 ^ R_max := hpow
        nlinarith⟩
    have hbij : T_lift.card = (S_bad ×ˢ (Finset.univ : Finset (Fin (2 ^ (R_max - R_star))))).card := by
      symm
      refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
      · intro p hp
        have hp1 : p.1 ∈ S_bad := (Finset.mem_product.mp hp).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hp1, ?_⟩
        dsimp [f]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.2]
      · intro p₁ _ p₂ _ heq
        have hval : p₁.1.1 + 2 ^ R_star * p₁.2.1 = p₂.1.1 + 2 ^ R_star * p₂.2.1 :=
          congrArg Fin.val heq
        have hmod : p₁.1.1 = p₂.1.1 := by
          have := congrArg (fun n => n % 2 ^ R_star) hval
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p₁.1.2, Nat.mod_eq_of_lt p₂.1.2] using this
        have hdiv : p₁.2.1 = p₂.2.1 := by
          have hpos : 0 < 2 ^ R_star := Nat.two_pow_pos R_star
          have : 2 ^ R_star * p₁.2.1 = 2 ^ R_star * p₂.2.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hpos this
        exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
      · intro ω hω
        obtain ⟨σ, hσ, hmod⟩ := (Finset.mem_filter.mp hω).2
        have hq_lt : ω.1 / 2 ^ R_star < 2 ^ (R_max - R_star) := by
          have hpow : 2 ^ R_star * 2 ^ (R_max - R_star) = 2 ^ R_max := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hR]
          exact Nat.div_lt_of_lt_mul (by rw [hpow]; exact ω.2)
        refine ⟨(σ, ⟨ω.1 / 2 ^ R_star, hq_lt⟩),
          Finset.mem_product.mpr ⟨hσ, Finset.mem_univ _⟩, ?_⟩
        apply Fin.ext
        dsimp [f]
        rw [← hmod]
        have := Nat.mod_add_div ω.1 (2 ^ R_star)
        exact this
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  -- Inclusion: `T_lift ⊆ {ω | R_star < L ω} ∪ {ω | Bad ω}`
  have hsub : T_lift ⊆
      (Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω) ∪
      (Finset.univ.filter fun ω : Fin (2 ^ R_max) => Bad ω) := by
    intro ω hω
    obtain ⟨σ, hσ, hmod⟩ := (Finset.mem_filter.mp hω).2
    by_cases hL : R_star < L ω
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hbadσ : Bad (padTape hR σ) := (Finset.mem_filter.mp hσ).2
      have hmod' : ω.1 % 2 ^ R_star = (padTape hR σ).1 % 2 ^ R_star := by
        dsimp [padTape]
        rw [Nat.mod_eq_of_lt σ.2, hmod]
      exact hcausal ω (padTape hR σ) hmod' (by omega) hbadσ
  have hcard_le : S_bad.card * 2 ^ (R_max - R_star) ≤
      (Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω).card +
      (Finset.univ.filter fun ω : Fin (2 ^ R_max) => Bad ω).card := by
    rw [← hcard_lift]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_r : (S_bad.card : ℝ) * (2 : ℝ) ^ (R_max - R_star) ≤
      ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω).card : ℝ) +
      ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => Bad ω).card : ℝ) := by
    exact_mod_cast hcard_le
  have hpow_r : (2 : ℝ) ^ R_star * (2 : ℝ) ^ (R_max - R_star) = (2 : ℝ) ^ R_max := by
    rw [← pow_add, Nat.add_sub_cancel' hR]
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R_max := by positivity
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ R_star := by positivity
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ (R_max - R_star) := by positivity
  rw [← add_div, div_le_div_iff₀ h2S_pos h2R_pos]
  calc (S_bad.card : ℝ) * (2 : ℝ) ^ R_max
      = (S_bad.card : ℝ) * ((2 : ℝ) ^ R_star * (2 : ℝ) ^ (R_max - R_star)) := by rw [hpow_r]
    _ = ((S_bad.card : ℝ) * (2 : ℝ) ^ (R_max - R_star)) * (2 : ℝ) ^ R_star := by ring
    _ ≤ (((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω).card : ℝ) +
          ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => Bad ω).card : ℝ)) * (2 : ℝ) ^ R_star :=
        mul_le_mul_of_nonneg_right hcard_r h2S_pos.le

/-- **Theorem 6(d)(1) (On-the-Fly Adaptive Coin-Flipping — Worst-Case Lookups in `S ≤ N^c`):**
For ANY finite coin-tape horizon `R_max : ℕ` (with `N₀` completely independent of `R_max`),
any goodness-prefix-causal coin-usage function `L` with expected sequential coin flips `≤ R_bar`
and failure probability `≤ γ₀ < 1` must satisfy
`2 * R_bar / (1 - γ₀) + log₂ T > (min 2 η / (8 * depthExp d)) * log₂ N` and
`R_bar > ((1 - γ₀) / 2) * ((min 2 η / (8 * depthExp d)) * log₂ N - log₂ T)`. -/
theorem thm6d_on_the_fly_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R_max : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ R_bar : ℝ, 0 ≤ R_bar →
                ∀ (D : Fin (2 ^ R_max) → MembershipStructure (w N) S)
                  (M_init : Fin (2 ^ R_max) → Mem (w N) S)
                  (L : Fin (2 ^ R_max) → List (Fin (2 ^ (w N))) → ℕ),
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    ∀ r : ℕ, ∀ ω ω' : Fin (2 ^ R_max),
                      ω.1 % 2 ^ r = ω'.1 % 2 ^ r → L ω ks ≤ r →
                      (IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks ↔
                        IsGoodOnInserts (D ω') (M_init ω') d δ (Nat.floor (T * (N : ℝ))) ks)) →
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    (((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                        ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) /
                      (2 : ℝ) ^ R_max) ≤ γ₀ ∧
                    ((∑ ω : Fin (2 ^ R_max), (L ω ks : ℝ)) / (2 : ℝ) ^ R_max) ≤ R_bar) →
                  let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                  expD * Real.logb 2 (N : ℝ) < 2 * R_bar / (1 - γ₀) + Real.logb 2 T ∧
                  ((1 - γ₀) / 2) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 T) < R_bar := by
  obtain ⟨N₀, hN₀16, h5b⟩ := thm5b_random_bits_worst_case_lookup c η d w hc hη hd hw_lo hw_subpoly
  refine ⟨N₀, hN₀16, fun N hNge S hS R_max γ₀ hγ0 hγ1 T hT δ hδ0 hδ_le R_bar hRbar D M_init L hCausal hHyp => ?_⟩
  have h1γ0 : 0 < 1 - γ₀ := by linarith
  let R_cap : ℕ := Nat.floor (2 * R_bar / (1 - γ₀))
  let R_star : ℕ := min R_max R_cap
  have hR_le_max : R_star ≤ R_max := min_le_left _ _
  have hR_le_cap : (R_star : ℝ) ≤ 2 * R_bar / (1 - γ₀) := by
    have h1 : (R_star : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast min_le_right R_max R_cap
    exact le_trans h1 (Nat.floor_le (by positivity))
  let γ : ℝ := (1 + γ₀) / 2
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have h2Rm_pos : (0 : ℝ) < (2 : ℝ) ^ R_max := by positivity
  have h2Rs_pos : (0 : ℝ) < (2 : ℝ) ^ R_star := by positivity
  let μ : Fin (2 ^ R_max) → ℝ := fun _ => 1 / (2 : ℝ) ^ R_max
  have hμ : IsProbDist μ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2Rm_pos.ne']
  have hFail : ∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
      ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
          ¬ IsGoodOnInserts (D (padTape hR_le_max σ)) (M_init (padTape hR_le_max σ)) d δ
            (Nat.floor (T * (N : ℝ))) ks).card : ℝ) ≤
        γ * (2 : ℝ) ^ R_star := by
    intro ks hnd hlen
    obtain ⟨hbad, hexpL⟩ := hHyp ks hnd hlen
    rw [← div_le_iff₀ h2Rs_pos]
    by_cases hEq : R_star = R_max
    · have heq : ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
          ¬ IsGoodOnInserts (D (padTape hR_le_max σ)) (M_init (padTape hR_le_max σ)) d δ
            (Nat.floor (T * (N : ℝ))) ks).card : ℝ) / (2 : ℝ) ^ R_star =
          ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
            ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) / (2 : ℝ) ^ R_max := by
        convert padTape_prob_eq_of_eq hR_le_max hEq
          (fun ω => ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks)
      rw [heq]
      have hle : γ₀ ≤ γ := by dsimp [γ]; linarith
      exact le_trans hbad hle
    · have hR_eq_cap : R_star = R_cap := by
        dsimp [R_star] at hEq ⊢
        rcases le_total R_max R_cap with h | h
        · exact absurd (min_eq_left h) hEq
        · exact min_eq_right h
      have hpad_le := prefix_pad_fail_prob_le hR_le_max (fun ω => L ω ks)
        (fun ω => ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks)
        (fun ω ω' hmod hL hbad' hgood => hbad' ((hCausal ks hnd hlen R_star ω ω' hmod hL).mp hgood))
      have hexpL' : (∑ ω : Fin (2 ^ R_max), μ ω * (L ω ks : ℝ)) ≤ R_bar := by
        dsimp only [μ]; rw [unif_sum_eq_div]; exact hexpL
      have hmark := markov_prob_le hμ (f := fun ω => (L ω ks : ℝ))
        (fun _ => Nat.cast_nonneg _) (B := R_bar) (α := (1 - γ₀) / 2) hRbar (by linarith) hexpL'
      have hBdiv : R_bar / ((1 - γ₀) / 2) = 2 * R_bar / (1 - γ₀) := by field_simp [h1γ0.ne']
      rw [hBdiv] at hmark
      have hsubL : (Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω ks) ⊆
          (Finset.univ.filter fun ω : Fin (2 ^ R_max) => 2 * R_bar / (1 - γ₀) < (L ω ks : ℝ)) := by
        intro ω hω
        have hlt_n : R_cap < L ω ks := by rw [← hR_eq_cap]; exact (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := Nat.lt_floor_add_one (2 * R_bar / (1 - γ₀))
        have h2 : ((R_cap + 1 : ℕ) : ℝ) ≤ (L ω ks : ℝ) := by exact_mod_cast (show R_cap + 1 ≤ L ω ks by omega)
        push_cast at h2; linarith
      have hL_le : ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω ks).card : ℝ) /
          (2 : ℝ) ^ R_max ≤ (1 - γ₀) / 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubL (fun ω _ _ => hμ.1 ω)
        have h2 : (∑ ω ∈ Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω ks, μ ω) =
            ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω ks).card : ℝ) / (2 : ℝ) ^ R_max := by
          dsimp only [μ]; rw [unif_filter_eq_div]
        linarith
      calc ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
              ¬ IsGoodOnInserts (D (padTape hR_le_max σ)) (M_init (padTape hR_le_max σ)) d δ
                (Nat.floor (T * (N : ℝ))) ks).card : ℝ) / (2 : ℝ) ^ R_star
          ≤ ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω ks).card : ℝ) / (2 : ℝ) ^ R_max +
            ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) / (2 : ℝ) ^ R_max := by
            convert hpad_le
        _ ≤ (1 - γ₀) / 2 + γ₀ := add_le_add hL_le hbad
        _ = γ := by dsimp [γ]; ring
  have hres := (h5b N hNge S hS R_star γ hγ_nn hγ_lt1 T hT δ hδ0 hδ_le
    (fun σ => D (padTape hR_le_max σ)) (fun σ => M_init (padTape hR_le_max σ)) hFail).2.1
  have h1 : (min 2 η / (8 * (depthExp d : ℝ))) * Real.logb 2 (N : ℝ) <
      2 * R_bar / (1 - γ₀) + Real.logb 2 T := by linarith
  refine ⟨h1, ?_⟩
  have h2 : (min 2 η / (8 * (depthExp d : ℝ))) * Real.logb 2 (N : ℝ) - Real.logb 2 T <
      2 * R_bar / (1 - γ₀) := by linarith
  have hm := mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < (1 - γ₀) / 2)
  have heq : ((1 - γ₀) / 2) * (2 * R_bar / (1 - γ₀)) = R_bar := by field_simp [h1γ0.ne']
  linarith

/-- **Theorem 6(d)(2) (On-the-Fly Adaptive Coin-Flipping — Amortized Expected-Cost Linear Space):**
For ANY finite coin-tape horizon `R_max : ℕ` (with `N₀` completely independent of `R_max`),
linear space `S ≤ C * N`, `w = 2 ⌈log₂ N⌉`, execution-prefix-causal coin-usage `L`, lookup error
probability `≤ γ₀ < 1`, expected probe cost `≤ t * m`, and expected coin flips `≤ R_bar`:
`2 ^ (3 * R_bar / (1 - γ₀)) * max (3 * t / (1 - γ₀)) 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1`. -/
theorem thm6d_on_the_fly_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R_max : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t R_bar : ℝ, 0 ≤ t → 0 ≤ R_bar →
            ∀ (D : Fin (2 ^ R_max) → MembershipStructure w S)
              (M_init : Fin (2 ^ R_max) → Mem w S)
              (L : Fin (2 ^ R_max) → List (Op w) → ℕ),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                ∀ r : ℕ, ∀ ω ω' : Fin (2 ^ R_max),
                  ω.1 % 2 ^ r = ω'.1 % 2 ^ r → L ω seq ≤ r →
                  (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2 =
                    (execSeqFrom (D ω') (M_init ω') ∅ seq).2.2) →
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                (((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                    (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true).card : ℝ) / (2 : ℝ) ^ R_max) ≤ γ₀ ∧
                ((∑ ω : Fin (2 ^ R_max), ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)) /
                  (2 : ℝ) ^ R_max) ≤ t * (seq.length : ℝ) ∧
                ((∑ ω : Fin (2 ^ R_max), (L ω seq : ℝ)) / (2 : ℝ) ^ R_max) ≤ R_bar) →
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                (2 : ℝ) ^ (3 * R_bar / (1 - γ₀)) * max (3 * t / (1 - γ₀)) 1 := by
  obtain ⟨N₀, hN₀16, h5d⟩ := thm5d_random_bits_amortized_linear_space C hC
  refine ⟨N₀, hN₀16, fun N hNge S hS R_max γ₀ hγ0 hγ1 t R_bar ht hRbar D M_init L hCausal hHyp => ?_⟩
  have h1γ0 : 0 < 1 - γ₀ := by linarith
  let R_cap : ℕ := Nat.floor (3 * R_bar / (1 - γ₀))
  let R_star : ℕ := min R_max R_cap
  have hR_le_max : R_star ≤ R_max := min_le_left _ _
  have hR_le_cap : (R_star : ℝ) ≤ 3 * R_bar / (1 - γ₀) := by
    have h1 : (R_star : ℝ) ≤ (R_cap : ℝ) := by exact_mod_cast min_le_right R_max R_cap
    exact le_trans h1 (Nat.floor_le (by positivity))
  let t' : ℝ := 3 * t / (1 - γ₀)
  have ht'_nn : 0 ≤ t' := by positivity
  let γ : ℝ := (2 + γ₀) / 3
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have h2Rm_pos : (0 : ℝ) < (2 : ℝ) ^ R_max := by positivity
  have h2Rs_pos : (0 : ℝ) < (2 : ℝ) ^ R_star := by positivity
  let μ : Fin (2 ^ R_max) → ℝ := fun _ => 1 / (2 : ℝ) ^ R_max
  have hμ : IsProbDist μ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [μ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2Rm_pos.ne']
  have hFail : ∀ seq : List (Op (2 * Nat.ceil (Real.logb 2 (N : ℝ)))),
      IsValidSeq N (2 * Nat.ceil (Real.logb 2 (N : ℝ))) seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
          ¬ CorrectlyExecutesFromWithinAmortized (D (padTape hR_le_max σ))
            (M_init (padTape hR_le_max σ)) seq t').card : ℝ) ≤
        γ * (2 : ℝ) ^ R_star := by
    intro seq hval hdf hlo hhi
    obtain ⟨herr, hexpP, hexpL⟩ := hHyp seq hval hdf hlo hhi
    -- First bound `Pr_ω[¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t'] ≤ (1 + 2 γ₀) / 3`
    have herr' : (∑ ω ∈ Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
        (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true, μ ω) ≤ γ₀ := by
      dsimp only [μ]; rw [unif_filter_eq_div]; exact herr
    have hexpP' : (∑ ω : Fin (2 ^ R_max), μ ω * ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)) ≤
        t * (seq.length : ℝ) := by
      dsimp only [μ]; rw [unif_sum_eq_div]; exact hexpP
    have hmarkP := markov_prob_le hμ (f := fun ω => ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (B := t * (seq.length : ℝ)) (α := (1 - γ₀) / 3)
      (mul_nonneg ht (Nat.cast_nonneg _)) (by linarith) hexpP'
    have hBdivP : t * (seq.length : ℝ) / ((1 - γ₀) / 3) = t' * (seq.length : ℝ) := by
      dsimp [t']; field_simp [h1γ0.ne']
    rw [hBdivP] at hmarkP
    have hbad_am : ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
        ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t').card : ℝ) / (2 : ℝ) ^ R_max ≤
        (1 + 2 * γ₀) / 3 := by
      let E1 := Finset.univ.filter fun ω : Fin (2 ^ R_max) => (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true
      let E2 := Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
        t' * (seq.length : ℝ) < ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)
      have hsub : (Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
          ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t') ⊆ E1 ∪ E2 := by
        intro ω hω
        have hng := (Finset.mem_filter.mp hω).2
        unfold CorrectlyExecutesFromWithinAmortized at hng
        dsimp only at hng
        rw [not_and_or, not_le] at hng
        rcases hng with h1 | h2
        · exact Finset.mem_union_left E2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right E1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
      have hunion := sum_union_le_of_nonneg E1 E2 μ hμ.1
      have heq : (∑ ω ∈ Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
          ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t', μ ω) =
          ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
            ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t').card : ℝ) / (2 : ℝ) ^ R_max := by
        dsimp only [μ]; rw [unif_filter_eq_div]
      linarith
    rw [← div_le_iff₀ h2Rs_pos]
    by_cases hEq : R_star = R_max
    · have heq : ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
          ¬ CorrectlyExecutesFromWithinAmortized (D (padTape hR_le_max σ))
            (M_init (padTape hR_le_max σ)) seq t').card : ℝ) / (2 : ℝ) ^ R_star =
          ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
            ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t').card : ℝ) / (2 : ℝ) ^ R_max := by
        convert padTape_prob_eq_of_eq hR_le_max hEq
          (fun ω => ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t')
      rw [heq]
      have hle : (1 + 2 * γ₀) / 3 ≤ γ := by dsimp [γ]; linarith
      exact le_trans hbad_am hle
    · have hR_eq_cap : R_star = R_cap := by
        dsimp [R_star] at hEq ⊢
        rcases le_total R_max R_cap with h | h
        · exact absurd (min_eq_left h) hEq
        · exact min_eq_right h
      have hpad_le := prefix_pad_fail_prob_le hR_le_max (fun ω => L ω seq)
        (fun ω => ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t')
        (fun ω ω' hmod hL hbad' hgood => by
          apply hbad'
          unfold CorrectlyExecutesFromWithinAmortized at hgood ⊢
          dsimp only at hgood ⊢
          have heq := hCausal seq hval hdf hlo hhi R_star ω ω' hmod hL
          rwa [← heq])
      have hexpL' : (∑ ω : Fin (2 ^ R_max), μ ω * (L ω seq : ℝ)) ≤ R_bar := by
        dsimp only [μ]; rw [unif_sum_eq_div]; exact hexpL
      have hmarkL := markov_prob_le hμ (f := fun ω => (L ω seq : ℝ))
        (fun _ => Nat.cast_nonneg _) (B := R_bar) (α := (1 - γ₀) / 3) hRbar (by linarith) hexpL'
      have hBdivL : R_bar / ((1 - γ₀) / 3) = 3 * R_bar / (1 - γ₀) := by field_simp [h1γ0.ne']
      rw [hBdivL] at hmarkL
      have hsubL : (Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω seq) ⊆
          (Finset.univ.filter fun ω : Fin (2 ^ R_max) => 3 * R_bar / (1 - γ₀) < (L ω seq : ℝ)) := by
        intro ω hω
        have hlt_n : R_cap < L ω seq := by rw [← hR_eq_cap]; exact (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := Nat.lt_floor_add_one (3 * R_bar / (1 - γ₀))
        have h2 : ((R_cap + 1 : ℕ) : ℝ) ≤ (L ω seq : ℝ) := by exact_mod_cast (show R_cap + 1 ≤ L ω seq by omega)
        push_cast at h2; linarith
      have hL_le : ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω seq).card : ℝ) /
          (2 : ℝ) ^ R_max ≤ (1 - γ₀) / 3 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubL (fun ω _ _ => hμ.1 ω)
        have h2 : (∑ ω ∈ Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω seq, μ ω) =
            ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω seq).card : ℝ) / (2 : ℝ) ^ R_max := by
          dsimp only [μ]; rw [unif_filter_eq_div]
        linarith
      calc ((Finset.univ.filter fun σ : Fin (2 ^ R_star) =>
              ¬ CorrectlyExecutesFromWithinAmortized (D (padTape hR_le_max σ))
                (M_init (padTape hR_le_max σ)) seq t').card : ℝ) / (2 : ℝ) ^ R_star
          ≤ ((Finset.univ.filter fun ω : Fin (2 ^ R_max) => R_star < L ω seq).card : ℝ) / (2 : ℝ) ^ R_max +
            ((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t').card : ℝ) / (2 : ℝ) ^ R_max := by
            convert hpad_le
        _ ≤ (1 - γ₀) / 3 + (1 + 2 * γ₀) / 3 := add_le_add hL_le hbad_am
        _ = γ := by dsimp [γ]; ring
  have hres := (h5d N hNge S hS R_star γ hγ_nn hγ_lt1 t' ht'_nn
    (fun σ => D (padTape hR_le_max σ)) (fun σ => M_init (padTape hR_le_max σ)) hFail).1
  have hM₀_le : (Nat.floor (γ * (2 : ℝ) ^ R_star) + 1 : ℕ) ≤ 2 ^ R_star := by
    have hlt : γ * (2 : ℝ) ^ R_star < ((2 ^ R_star : ℕ) : ℝ) := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hγ_lt1 h2Rs_pos
    have hfl := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hM₀_r : ((Nat.floor (γ * (2 : ℝ) ^ R_star) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * R_bar / (1 - γ₀)) := by
    calc ((Nat.floor (γ * (2 : ℝ) ^ R_star) + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ R_star := by exact_mod_cast hM₀_le
      _ = (2 : ℝ) ^ (R_star : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (3 * R_bar / (1 - γ₀)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR_le_cap
  have hmax_nn : (0 : ℝ) ≤ max t' 1 := le_trans zero_le_one (le_max_right t' 1)
  exact lt_of_lt_of_le hres (mul_le_mul_of_nonneg_right hM₀_r hmax_nn)

end CellProbeMembership.Internal
