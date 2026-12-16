import Solution.Prelims
import Solution.CleanState
import Solution.Decoupled.Defs
import Solution.Decoupled.Params
import Solution.Decoupled.FirstProbe
import Solution.Decoupled.DepthCollapse

/-!
# Theorem 4.1: Inductive Depth Lower Bound (`dec_inductive_depth_lower_bound`)

Proves the delete-free, base-`β` inductive lower bound on cache-determined `(L, B, ρ)`-structures
by induction on `L`:
- **Base case (`L = 0`):** Hypergeometric hitting-set union bound (`card_powersetCard_disjoint_le`)
  yielding a single batch `[Y.toList]` of size `N'`.
- **Inductive step (`L + 1`):** Pads root leaves (`CacheStruct.padRoot`), invokes Lemma 3.2
  (`dec_dyadic_first_probe_hitting`) and the Delta-Replay Lemma (`dec_probe1_resolution_delta_collapse`), runs the
  delete-free `COLLAPSE` procedure via structural fuel recursion (`runStages` / `runCollapse`) with
  the inner depth-`L` IH, and simulates filtered outer batches (`outerStep` / `List.foldl`) against
  the outer depth-`L` IH to derive a witness batch sequence `H`.
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal

open scoped Classical

/-! ## 1. Prefix, Validity, Cost, and Witness Helpers -/

section PrefixHelpers

variable {u bCell S L B N' : ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
  {st : DecCacheStruct u bCell S L B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}

/-- Every nonempty prefix `H.take i` (`1 ≤ i ≤ H.length`) yields a `Λ`-valid state. -/
private def AllPrefixesValid (N : ℕ) (Λ : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
    st.IsValidState N Λ (seqSetState X_init (H.take i))
      (P.memOf (H.take i)) (P.cacheOf (H.take i))

/-- Witness predicate matching the conclusion of `dec_inductive_depth_lower_bound`. -/
private def IsWitness (N T' maxLen : ℕ) (Λ : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Prop :=
  IsValidBatchSeq U X_init N' H ∧
  H.length ≤ maxLen ∧
  (¬ AllPrefixesValid N Λ P H ∨ T' * N' < P.totalCost H)

private lemma allPrefixesValid_nil (N : ℕ) (Λ : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init) :
    AllPrefixesValid N Λ P [] := by
  intro i hi1 hi2
  simp at hi2
  omega

private lemma isValidState_of_prefix {N : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    (hInit : st.IsValidState N Λ X_init M_init v_init)
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) (hval : AllPrefixesValid N Λ P H₂) :
    st.IsValidState N Λ (seqSetState X_init H₁) (P.memOf H₁) (P.cacheOf H₁) := by
  rcases hpre with ⟨t, rfl⟩
  cases hlen : H₁.length with
  | zero =>
      have hnil : H₁ = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simpa [DecOnlinePlayer.memOf, DecOnlinePlayer.cacheOf] using hInit
  | succ k =>
      have hi1 : 1 ≤ H₁.length := by omega
      have hi2 : H₁.length ≤ (H₁ ++ t).length := by simp
      have htake : (H₁ ++ t).take H₁.length = H₁ := List.take_left
      have hv := hval H₁.length hi1 hi2
      rwa [htake] at hv

private lemma isValidState_end {N : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    (hInit : st.IsValidState N Λ X_init M_init v_init)
    {H : List (Batch u)} (hval : AllPrefixesValid N Λ P H) :
    st.IsValidState N Λ (seqSetState X_init H) (P.memOf H) (P.cacheOf H) :=
  isValidState_of_prefix hInit List.prefix_rfl hval

private lemma allPrefixesValid_append {N : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    {H₁ H₂ : List (Batch u)}
    (h1 : AllPrefixesValid N Λ P H₁)
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ H₂.length →
      st.IsValidState N Λ (seqSetState X_init (H₁ ++ H₂.take j))
        (P.memOf (H₁ ++ H₂.take j)) (P.cacheOf (H₁ ++ H₂.take j))) :
    AllPrefixesValid N Λ P (H₁ ++ H₂) := by
  intro i hi1 hi2
  by_cases hle : i ≤ H₁.length
  · rw [List.take_append_of_le_length hle]
    exact h1 i hi1 hle
  · have hj1 : 1 ≤ i - H₁.length := by omega
    have hj2 : i - H₁.length ≤ H₂.length := by simp at hi2; omega
    have htake : (H₁ ++ H₂).take i = H₁ ++ H₂.take (i - H₁.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake]
    exact h2 (i - H₁.length) hj1 hj2

private lemma allPrefixesValid_snoc {N : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    {H : List (Batch u)} {b : Batch u}
    (h1 : AllPrefixesValid N Λ P H)
    (hb : st.IsValidState N Λ (seqSetState X_init (H ++ [b]))
      (P.memOf (H ++ [b])) (P.cacheOf (H ++ [b]))) :
    AllPrefixesValid N Λ P (H ++ [b]) := by
  refine allPrefixesValid_append h1 fun j hj1 hj2 => ?_
  have hj : j = 1 := by simp at hj2; omega
  subst hj
  simpa using hb

private lemma seqSetState_subset_of_prefix (X : Finset (Fin (2 ^ u)))
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) :
    seqSetState X H₁ ⊆ seqSetState X H₂ := by
  rcases hpre with ⟨t, rfl⟩
  rw [seqSetState_append]
  exact subset_seqSetState _ t

private lemma totalCost_le_of_prefix (P : DecOnlinePlayer st X_init N' M_init v_init)
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) :
    P.totalCost H₁ ≤ P.totalCost H₂ := by
  rcases hpre with ⟨t, rfl⟩
  have hle := P.totalCost_take_le (H₁ ++ t) (k := H₁.length) (by simp)
  rwa [List.take_left] at hle

private lemma hammingDist_memOf_of_prefix (P : DecOnlinePlayer st X_init N' M_init v_init)
    {H₁ H₂ H_top : List (Batch u)}
    (hTopVal : IsValidBatchSeqFrom U X_init H_top) (hTopOps : totalOps H_top ≤ N')
    (h12 : H₁ <+: H₂) (h2t : H₂ <+: H_top) :
    Internal.hammingDist (P.memOf H₁) (P.memOf H₂) ≤ P.totalCost H₂ - P.totalCost H₁ := by
  have h1t : H₁ <+: H_top := h12.trans h2t
  rcases h1t with ⟨t₁, ht₁⟩
  rcases h2t with ⟨t₂, ht₂⟩
  have hlen12 : H₁.length ≤ H₂.length := h12.length_le
  have hlen2t : H₂.length ≤ H_top.length := by rw [← ht₂]; simp
  have hd := P.hammingDist_memOf_le_cost_diff hTopVal hTopOps hlen12 hlen2t
  have htake1 : H_top.take H₁.length = H₁ := by rw [← ht₁]; exact List.take_left
  have htake2 : H_top.take H₂.length = H₂ := by rw [← ht₂]; exact List.take_left
  rwa [htake1, htake2] at hd

private lemma totalCost_append_eq (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H₁ H₂ : List (Batch u)) :
    P.totalCost (H₁ ++ H₂) =
      P.totalCost H₁ + ∑ j ∈ Finset.range H₂.length, (P.step (H₁ ++ H₂.take (j + 1))).2.2 := by
  induction H₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
      rw [← List.append_assoc, P.totalCost_snoc, ih, List.length_append, List.length_singleton,
        Finset.sum_range_succ, Nat.add_assoc]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j + 1 ≤ xs.length := Finset.mem_range.mp hj
        rw [List.take_append_of_le_length hj']
      · have hlen : (xs ++ [b]).length = xs.length + 1 := by simp
        rw [← hlen, List.take_length, List.append_assoc]

private lemma sum_nat_sub_telescope {r : ℕ} (f : ℕ → ℕ)
    (hmono : ∀ j < r, f j ≤ f (j + 1)) :
    ∑ j : Fin r, (f (j.val + 1) - f j.val) = f r - f 0 := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hk := ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
      have h0k : f 0 ≤ f k := by
        clear hk ih
        induction k with
        | zero => exact le_rfl
        | succ m ihm =>
            exact le_trans (ihm (fun j hj => hmono j (Nat.lt_succ_of_lt hj)))
              (hmono m (by omega))
      have hkk : f k ≤ f (k + 1) := hmono k (Nat.lt_succ_self k)
      simp only [Fin.val_castSucc, Fin.val_last] at hk ⊢
      rw [hk]
      omega

private lemma isWitness_of_not_clean {N T' maxLen : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    {H : List (Batch u)}
    (hval : IsValidBatchSeqFrom U X_init H) (hops : totalOps H ≤ N')
    (hlen : H.length ≤ maxLen)
    (hbad : ¬ AllPrefixesValid N Λ P H ∨ T' * N' < P.totalCost H) :
    IsWitness N T' maxLen Λ P H := by
  have hne : H ≠ [] := by
    intro hnil
    subst hnil
    rcases hbad with h1 | h2
    · exact h1 (allPrefixesValid_nil N Λ P)
    · simp at h2
  exact ⟨⟨hne, hops, hval⟩, hlen, hbad⟩

private lemma isWitness_to_goal {N T' maxLen : ℕ} {Λ : ℝ}
    {P : DecOnlinePlayer st X_init N' M_init v_init}
    {H : List (Batch u)} (hw : IsWitness N T' maxLen Λ P H) :
    IsValidBatchSeq U X_init N' H ∧
    H.length ≤ maxLen ∧
    ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
        ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
            (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
     T' * N' < P.totalCost H) := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  rcases hw.2.2 with h1 | h2
  · left
    unfold AllPrefixesValid at h1
    push Not at h1
    exact h1
  · exact Or.inr h2

end PrefixHelpers

/-! ## 2. Inductive Statement Abbreviation and Base Case (`L = 0`) -/

private def InductiveClaim (L : ℕ) : Prop :=
  ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
    (_hN : 16 ≤ N)
    (_hC : 1 ≤ C)
    (_hT' : 1 ≤ T')
    (_hβ1 : 1000000 ≤ β)
    (_hw24 : 24 ≤ wEff)
    (_hbCell_le : bCell ≤ wEff)
    (_hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (_hβwEff : wEff ≤ β)
    (_hβT : 1000000 * 21 ^ L * T' ≤ β)
    (_hΛ₀ : 1 ≤ Λ₀)
    (_hβN : β ^ eMax L a b c lam ≤ N)
    (_hβU : (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ * (β : ℝ) ^ eMax L a b c lam ≤ (2 : ℝ) ^ u)
    {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell (C * N) L B ρ U)
    (N' : ℕ) (Λ : ℝ)
    (_hN'pos : 1 ≤ N') (_hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (_hN'hi : N' ≤ N)
    (_hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (_hρhi : ρ ≤ 1)
    (_hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L a b)
    (_hΛlo : 1 ≤ Λ) (_hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (_hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (X_init : Finset (Fin (2 ^ u))) (_hXinit : X_init.card + N' ≤ N)
    (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
    (_hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init),
    ∃ H : List (Batch u),
      IsValidBatchSeq U X_init N' H ∧
      H.length ≤ β ^ eParam L a b ∧
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
          ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
              (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
       T' * N' < P.totalCost H)

private theorem base_case_zero : InductiveClaim 0 := by
  intro N u bCell wEff C kC T' a b c lam β Λ₀ hN hC _hT' hβ1 _hw24 _hbCell_le _hlogS_le _hβwEff
    _hβT hΛ₀ hβN hβU B ρ U st N' Λ hN'pos hN'lo hN'hi hρlo _hρhi hB _hΛlo hΛhi hU
    X_init hXinit M_init v_init _hInitValid P
  have hβpos_nat : 0 < β := by omega
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (show 1 ≤ β by omega)
  have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρlo
  rw [eMax_zero] at hβN hβU
  rw [dParam_zero] at hB
  rw [eParam_zero, pow_one]
  -- Depth-0 read-only trees evaluate independently of memory.
  have heval_indep : ∀ (v : Fin st.numCache) (x : Fin (2 ^ u)),
      x ∈ st.active v → ∀ M : Mem bCell (C * N),
        (st.rtree v x).eval M = (st.rtree v x).eval M_init := by
    intro v x hx M
    cases ht : st.rtree v x with
    | halt y => rfl
    | read addr next =>
        have hd := st.hDepth v x hx
        rw [ht, ROTree.depth_read] at hd
        omega
  let Ppos : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (st.active v).filter (fun x => (st.rtree v x).eval M_init = true)
  let Zall : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (st.active v).filter (fun x => (st.rtree v x).eval M_init = false)
  let Vadm : Finset (Fin st.numCache) :=
    Finset.univ.filter (fun v => ((Ppos v).card : ℝ) ≤ Λ * (N : ℝ))
  let U₀ : Finset (Fin (2 ^ u)) := U \ X_init
  let Z₀ : Fin st.numCache → Finset (Fin (2 ^ u)) := fun v => Zall v \ X_init
  -- Lower bound `|U| ≥ N * Λ₀ * β ^ (a + b + lam + 10)`.
  have hU_ge : (N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10) ≤ (U.card : ℝ) := by
    refine le_trans ?_ hU
    rw [le_div_iff₀ (by positivity)]
    have hexp : a + b + lam + 10 + c = a + b + c + lam + 10 := by omega
    calc (N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10) * ((C : ℝ) ^ kC * (β : ℝ) ^ c)
        = (N : ℝ) * (C : ℝ) ^ (kC + 0) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10 + c) := by
            rw [Nat.add_zero, pow_add]; ring
      _ = (N : ℝ) * (C : ℝ) ^ (kC + 0) * Λ₀ * (β : ℝ) ^ (a + b + c + lam + 10) := by rw [hexp]
      _ ≤ (2 : ℝ) ^ u := hβU
  have h2N_le_U : 2 * N ≤ U.card := by
    have hβ10 : (2 : ℝ) ≤ (β : ℝ) ^ (a + b + lam + 10) := by
      have : 2 ≤ β ^ (a + b + lam + 10) := by
        calc 2 ≤ β := by omega
          _ = β ^ 1 := (pow_one β).symm
          _ ≤ β ^ (a + b + lam + 10) := Nat.pow_le_pow_right hβpos_nat (by omega)
      exact_mod_cast this
    have hNΛ : (N : ℝ) ≤ (N : ℝ) * Λ₀ := le_mul_of_one_le_right hNpos.le hΛ₀
    have hR : ((2 * N : ℕ) : ℝ) ≤ (U.card : ℝ) := by
      push_cast
      calc 2 * (N : ℝ) ≤ 2 * ((N : ℝ) * Λ₀) := by linarith
        _ = (N : ℝ) * Λ₀ * 2 := by ring
        _ ≤ (N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10) :=
            mul_le_mul_of_nonneg_left hβ10 (by positivity)
        _ ≤ (U.card : ℝ) := hU_ge
    exact_mod_cast hR
  have hU₀_ge_N : N ≤ U₀.card := by
    have hcard : U.card ≤ U₀.card + X_init.card := by
      have hsub : U ⊆ U₀ ∪ X_init := fun x hx => by
        by_cases hx' : x ∈ X_init
        · exact Finset.mem_union_right _ hx'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hN'_le_U₀ : N' ≤ U₀.card := le_trans hN'hi hU₀_ge_N
  have hU₀_pos : 0 < U₀.card := lt_of_lt_of_le (by omega) hN'_le_U₀
  have hU₀_le_U : (U₀.card : ℝ) ≤ (U.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  -- Every admissible `v` satisfies `|Z₀ v| ≥ (ρ / 2) * |U₀|`.
  have hZ₀_ge : ∀ v ∈ Vadm, (ρ / 2) * (U₀.card : ℝ) ≤ ((Z₀ v).card : ℝ) := by
    intro v hv
    have hv_adm : ((Ppos v).card : ℝ) ≤ Λ * (N : ℝ) := (Finset.mem_filter.mp hv).2
    have hpart : (Ppos v).card + (Zall v).card = (st.active v).card := by
      have hff : Zall v = (st.active v).filter (fun x => ¬ ((st.rtree v x).eval M_init = true)) := by
        ext x
        simp [Zall]
      rw [hff]
      exact Finset.card_filter_add_card_filter_not _
    have hsdiff : (Zall v).card ≤ (Z₀ v).card + X_init.card := by
      have hsub : Zall v ⊆ Z₀ v ∪ X_init := fun x hx => by
        by_cases hx' : x ∈ X_init
        · exact Finset.mem_union_right _ hx'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hZ_real : ρ * (U.card : ℝ) - Λ * (N : ℝ) - (N : ℝ) ≤ ((Z₀ v).card : ℝ) := by
      have hact := st.hActiveCard v
      have hpR : ((Ppos v).card : ℝ) + ((Zall v).card : ℝ) = ((st.active v).card : ℝ) := by
        exact_mod_cast hpart
      have hsR : ((Zall v).card : ℝ) ≤ ((Z₀ v).card : ℝ) + (X_init.card : ℝ) := by
        exact_mod_cast hsdiff
      have hXR : (X_init.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show X_init.card ≤ N by omega)
      linarith
    have hsmall : Λ * (N : ℝ) + (N : ℝ) ≤ (ρ / 2) * (U.card : ℝ) := by
      have h1 : Λ * (N : ℝ) + (N : ℝ) ≤ 2 * (N : ℝ) * Λ₀ * (β : ℝ) ^ lam := by
        have h1pow : (1 : ℝ) ≤ (β : ℝ) ^ lam := one_le_pow₀ hβ1R
        have hΛ₀pow : (1 : ℝ) ≤ Λ₀ * (β : ℝ) ^ lam :=
          le_trans hΛ₀ (le_mul_of_one_le_right (by linarith) h1pow)
        have hm1 : Λ * (N : ℝ) ≤ (Λ₀ * (β : ℝ) ^ lam) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hΛhi hNpos.le
        have hm2 : 1 * (N : ℝ) ≤ (Λ₀ * (β : ℝ) ^ lam) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hΛ₀pow hNpos.le
        linarith
      have h2 : 2 * (N : ℝ) * Λ₀ * (β : ℝ) ^ lam ≤ (ρ / 2) * (U.card : ℝ) := by
        have h4 : (4 : ℝ) ≤ (β : ℝ) ^ (b + 10) := by
          have : 4 ≤ β ^ (b + 10) := by
            calc 4 ≤ β := by omega
              _ = β ^ 1 := (pow_one β).symm
              _ ≤ β ^ (b + 10) := Nat.pow_le_pow_right hβpos_nat (by omega)
          exact_mod_cast this
        have hprod : (β : ℝ)⁻¹ ^ a * ((N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10)) ≤
            ρ * (U.card : ℝ) :=
          mul_le_mul hρlo hU_ge (by positivity) hρpos.le
        have hcancel : (β : ℝ)⁻¹ ^ a * ((N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10)) =
            (N : ℝ) * Λ₀ * (β : ℝ) ^ lam * (β : ℝ) ^ (b + 10) := by
          rw [inv_pow, show a + b + lam + 10 = a + (lam + (b + 10)) by omega,
            pow_add, pow_add]
          field_simp
        rw [hcancel] at hprod
        have h4mul : 4 * ((N : ℝ) * Λ₀ * (β : ℝ) ^ lam) ≤
            (N : ℝ) * Λ₀ * (β : ℝ) ^ lam * (β : ℝ) ^ (b + 10) := by
          rw [mul_comm (4 : ℝ)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      exact le_trans h1 h2
    have hmono : (ρ / 2) * (U₀.card : ℝ) ≤ (ρ / 2) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left hU₀_le_U (by positivity)
    linarith
  -- Exponent bound for hypergeometric union bound over `Vadm`.
  have hexp_lt : ∀ v ∈ Vadm,
      Real.exp (-(N' : ℝ) * ((Z₀ v).card : ℝ) / (U₀.card : ℝ)) < ((2 ^ B : ℕ) : ℝ)⁻¹ := by
    intro v hv
    have hU₀_posR : (0 : ℝ) < (U₀.card : ℝ) := by positivity
    have hratio : (N : ℝ) / (2 * (β : ℝ) ^ (a + b)) ≤
        (N' : ℝ) * ((Z₀ v).card : ℝ) / (U₀.card : ℝ) := by
      have h1 : (N' : ℝ) * (ρ / 2) ≤ (N' : ℝ) * ((Z₀ v).card : ℝ) / (U₀.card : ℝ) := by
        rw [le_div_iff₀ hU₀_posR]
        calc (N' : ℝ) * (ρ / 2) * (U₀.card : ℝ)
            = (N' : ℝ) * ((ρ / 2) * (U₀.card : ℝ)) := by ring
          _ ≤ (N' : ℝ) * ((Z₀ v).card : ℝ) :=
              mul_le_mul_of_nonneg_left (hZ₀_ge v hv) (Nat.cast_nonneg N')
      have h2 : (N : ℝ) / (2 * (β : ℝ) ^ (a + b)) ≤ (N' : ℝ) * (ρ / 2) := by
        have hm := mul_le_mul hN'lo hρlo (by positivity) (Nat.cast_nonneg N')
        have heq : (N : ℝ) / (β : ℝ) ^ b * (β : ℝ)⁻¹ ^ a = (N : ℝ) / (β : ℝ) ^ (a + b) := by
          rw [inv_pow, pow_add]; field_simp
        rw [heq] at hm
        have : (N : ℝ) / (2 * (β : ℝ) ^ (a + b)) = ((N : ℝ) / (β : ℝ) ^ (a + b)) / 2 := by ring
        linarith
      exact le_trans h2 h1
    have hB1_le : (B : ℝ) + 1 ≤ (N : ℝ) / (2 * (β : ℝ) ^ (a + b)) := by
      have hone : (1 : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ (a + b + 2) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have : β ^ (a + b + 2) ≤ N :=
          le_trans (Nat.pow_le_pow_right hβpos_nat (by omega)) hβN
        exact_mod_cast this
      have h4 : (4 : ℝ) ≤ (β : ℝ) ^ 2 := by
        have : 4 ≤ β ^ 2 := by nlinarith
        exact_mod_cast this
      have hdiv : 2 * ((N : ℝ) / (β : ℝ) ^ (a + b + 2)) ≤ (N : ℝ) / (2 * (β : ℝ) ^ (a + b)) := by
        rw [show 2 * ((N : ℝ) / (β : ℝ) ^ (a + b + 2)) =
            (2 * (N : ℝ)) / (β : ℝ) ^ (a + b + 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        rw [show (β : ℝ) ^ (a + b + 2) = (β : ℝ) ^ (a + b) * (β : ℝ) ^ 2 by rw [pow_add]]
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) * (β : ℝ) ^ (a + b) by positivity]
      linarith
    have hBlog : (B : ℝ) * Real.log 2 < (N' : ℝ) * ((Z₀ v).card : ℝ) / (U₀.card : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by linarith [log_two_lt_three_fourths]
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have hBlog_le : (B : ℝ) * Real.log 2 ≤ (B : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2.le hBnn
      linarith
    have h2B_eq : ((2 ^ B : ℕ) : ℝ)⁻¹ = Real.exp (-(B : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_cast
    rw [h2B_eq]
    apply Real.exp_lt_exp.mpr
    rw [neg_mul, neg_mul, neg_div]
    linarith
  -- Find `Y ∈ U₀.powersetCard N'` hitting every `Z₀ v` for `v ∈ Vadm`.
  have hY_exists : ∃ Y ∈ U₀.powersetCard N', ∀ v ∈ Vadm, ¬ Disjoint Y (Z₀ v) := by
    have htot_pos : (0 : ℝ) < ((U₀.powersetCard N').card : ℝ) := by
      rw [Finset.card_powersetCard]
      exact_mod_cast Nat.choose_pos hN'_le_U₀
    by_cases hemp : Vadm.Nonempty
    · have hbad_sub :
          (U₀.powersetCard N').filter (fun Y => ∃ v ∈ Vadm, Disjoint Y (Z₀ v)) ⊆
            Vadm.biUnion (fun v => (U₀.powersetCard N').filter (fun Y => Disjoint Y (Z₀ v))) := by
        intro Y hY
        rcases (Finset.mem_filter.mp hY).2 with ⟨v, hv, hd⟩
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hY).1, hd⟩⟩
      have hbad_lt :
          (((U₀.powersetCard N').filter (fun Y => ∃ v ∈ Vadm, Disjoint Y (Z₀ v))).card : ℝ) <
            ((U₀.powersetCard N').card : ℝ) := by
        have h1 :
            (((U₀.powersetCard N').filter (fun Y => ∃ v ∈ Vadm, Disjoint Y (Z₀ v))).card : ℝ) ≤
              ∑ v ∈ Vadm,
                (((U₀.powersetCard N').filter (fun Y => Disjoint Y (Z₀ v))).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
        have h2 :
            ∑ v ∈ Vadm, (((U₀.powersetCard N').filter (fun Y => Disjoint Y (Z₀ v))).card : ℝ) <
              ∑ _v ∈ Vadm, (((2 ^ B : ℕ) : ℝ)⁻¹ * ((U₀.powersetCard N').card : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty hemp fun v hv => ?_
          have hZU : Z₀ v ⊆ U₀ :=
            Finset.sdiff_subset_sdiff ((Finset.filter_subset _ _).trans (st.hActiveSub v))
              Finset.Subset.rfl
          have hhyp := card_powersetCard_disjoint_le hZU hN'_le_U₀ hU₀_pos
          exact lt_of_le_of_lt hhyp (mul_lt_mul_of_pos_right (hexp_lt v hv) htot_pos)
        have hVcard : (Vadm.card : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
          have : Vadm.card ≤ 2 ^ B :=
            le_trans (Finset.card_le_univ Vadm) (by simpa using st.hNumLe)
          exact_mod_cast this
        have h3 :
            ∑ _v ∈ Vadm, (((2 ^ B : ℕ) : ℝ)⁻¹ * ((U₀.powersetCard N').card : ℝ)) ≤
              ((U₀.powersetCard N').card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (Vadm.card : ℝ) * ((2 ^ B : ℕ) : ℝ)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (by positivity), one_mul]
            exact hVcard
          nlinarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      by_contra hall
      push Not at hall
      have hfilt : (U₀.powersetCard N').filter (fun Y => ∃ v ∈ Vadm, Disjoint Y (Z₀ v)) =
          U₀.powersetCard N' := by
        ext Y
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact hall Y
      rw [hfilt] at hbad_lt
      exact lt_irrefl _ hbad_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp (by exact_mod_cast htot_pos : 0 < (U₀.powersetCard N').card)
      exact ⟨Y, hY, fun v hv => by simp [hemp] at hv⟩
  obtain ⟨Y, hYmem, hYhit⟩ := hY_exists
  obtain ⟨hYU₀, hYcard⟩ := Finset.mem_powersetCard.mp hYmem
  let H : List (Batch u) := [Y.toList]
  have hYne : Y.toList ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Finset.length_toList, hYcard] at this
    omega
  have hHval : IsValidBatchSeq U X_init N' H := by
    refine ⟨by simp [H], ?_, ?_⟩
    · simp [H, totalOps, Finset.length_toList, hYcard]
    · refine ⟨⟨hYne, Y.nodup_toList, fun x hx => ?_⟩, trivial⟩
      have hxY : x ∈ Y := (Finset.mem_toList).mp hx
      exact Finset.mem_sdiff.mp (hYU₀ hxY)
  refine ⟨H, hHval, by simp [H]; omega, Or.inl ⟨1, le_rfl, by simp [H], ?_⟩⟩
  intro hv
  have htake1 : H.take 1 = H := rfl
  rw [htake1] at hv
  set M₁ := P.memOf H
  set v₁ := P.cacheOf H
  have hv₁_adm : v₁ ∈ Vadm := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, ?_⟩
    have hfilt : Ppos v₁ = (st.active v₁).filter (fun x => (st.rtree v₁ x).eval M₁ = true) := by
      ext x
      simp only [Ppos, Finset.mem_filter, and_congr_right_iff]
      intro hx
      rw [heval_indep v₁ x hx M₁]
    rw [hfilt]
    exact hv.2
  have hnotdisj := hYhit v₁ hv₁_adm
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨x, hxY, hxZ₀⟩ := hnotdisj
  have hxZall : x ∈ Zall v₁ := (Finset.mem_sdiff.mp hxZ₀).1
  have hxAct : x ∈ st.active v₁ := (Finset.mem_filter.mp hxZall).1
  have hxFalse : (st.rtree v₁ x).eval M_init = false := (Finset.mem_filter.mp hxZall).2
  have hxSeq : x ∈ seqSetState X_init H := by
    simp [H, applyBatch, hxY]
  have hxTrue : (st.rtree v₁ x).eval M₁ = true :=
    hv.1 x (Finset.mem_inter.mpr ⟨hxSeq, hxAct⟩)
  rw [heval_indep v₁ x hxAct M₁] at hxTrue
  rw [hxFalse] at hxTrue
  cases hxTrue

/-! ## 3. Inductive Step (`L → L + 1`) -/

section InductiveStep

/-- Inner depth-`L` cache structure obtained by caching all cells of `Q_all`. -/
private theorem mkInnerStruct
    {N u bCell wEff C L kC T' a b c lam β B : ℕ} {ρ Λ₀ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    (hS : 0 < C * N)
    (st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U)
    (hrr : st.IsRootReading)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (vs : List (Fin st.numCache)) (hvs_pos : 1 ≤ vs.length) (hvs_le : vs.length ≤ rL L a b β) :
    let Q_all := vs.toFinset.biUnion hitQ
    let U_union := vs.toFinset.biUnion hitU
    let B_in := B + Q_all.card * wEff
    ∃ (stIn : DecCacheStruct u bCell (C * N) L B_in (decRhoIn L a b β ρ) U_union),
      U_union ⊆ U ∧
      (B_in : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dIn L a b ∧
      (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤ (U_union.card : ℝ) ∧
      (∀ (v : Fin st.numCache) (M : Mem bCell (C * N)),
        (∃ v_a ∈ vs, epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v_a).card : ℝ)) →
        ∃ idx : Fin stIn.numCache,
          ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ),
            st.IsValidState N Λ X M v → stIn.IsValidState N Λ X M idx) := by
  dsimp only
  set Q_all := vs.toFinset.biUnion hitQ
  set U_union := vs.toFinset.biUnion hitU
  set B_in := B + Q_all.card * wEff
  let F_in : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (U_union ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q_all)
  let V_in : Finset (Fin st.numCache × (Q_all → Fin (2 ^ bCell))) :=
    Finset.univ.filter (fun p => decRhoIn L a b β ρ * (U_union.card : ℝ) ≤ ((F_in p.1).card : ℝ))
  have hvs_fin_le : vs.toFinset.card ≤ rL L a b β :=
    le_trans (List.toFinset_card_le vs) hvs_le
  have hU_sub : U_union ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨v, _, hxv⟩
    exact st.hActiveSub v (hHitU_sub v hxv)
  have hQ_card : Q_all.card ≤ rL L a b β * ((wEff + 1) * sBurst N L a b β) := by
    calc Q_all.card ≤ ∑ v ∈ vs.toFinset, (hitQ v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ vs.toFinset, ((wEff + 1) * sBurst N L a b β) :=
            Finset.sum_le_sum fun v _ => hHitQ_card v
      _ = vs.toFinset.card * ((wEff + 1) * sBurst N L a b β) := by simp
      _ ≤ rL L a b β * ((wEff + 1) * sBurst N L a b β) :=
            Nat.mul_le_mul_right _ hvs_fin_le
  obtain ⟨_, hBin_s, hUin_s, hrho_mul⟩ := dec_sIn_params hStep hB hρlo hU
  have hBin_le : (B_in : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dIn L a b := by
    have hQR : (Q_all.card : ℝ) ≤
        (rL L a b β : ℝ) * (((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ)) := by
      exact_mod_cast hQ_card
    have hw_nn : (0 : ℝ) ≤ (wEff : ℝ) := Nat.cast_nonneg wEff
    have hmul : (Q_all.card : ℝ) * (wEff : ℝ) ≤
        (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (sBurst N L a b β : ℝ) * (wEff : ℝ) := by
      nlinarith
    dsimp [B_in]
    push_cast
    linarith
  have hU_lo_target :
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ (U_union.card : ℝ) := by
    let v₀ : Fin st.numCache := vs[0]'(by omega)
    have hv₀ : v₀ ∈ vs.toFinset := List.mem_toFinset.mpr (List.getElem_mem (by omega))
    have hsub : hitU v₀ ⊆ U_union := Finset.subset_biUnion_of_mem hitU hv₀
    have hle : ((hitU v₀).card : ℝ) ≤ (U_union.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans (hHitU_lo v₀) hle
  have hU_lo : (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) ≤ (U_union.card : ℝ) :=
    le_trans hUin_s hU_lo_target
  have huTarget_nn : 0 ≤ decUTarget N wEff C L a b β ρ (U.card : ℝ) := by
    have : 0 ≤ (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ cIn L a b c) := by positivity
    linarith
  have hU_hi :
      (U_union.card : ℝ) ≤
        2 * (rL L a b β : ℝ) * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) := by
    have h1 : (U_union.card : ℝ) ≤ ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ) ≤
        (vs.toFinset.card : ℝ) *
          (2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ)) := by
      calc ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ)
          ≤ ∑ _v ∈ vs.toFinset,
              (2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ)) :=
            Finset.sum_le_sum fun v _ => hHitU_hi v
        _ = (vs.toFinset.card : ℝ) *
              (2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hvsR : (vs.toFinset.card : ℝ) ≤ (rL L a b β : ℝ) := by exact_mod_cast hvs_fin_le
    have hfac_nn : 0 ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) := by
      positivity
    nlinarith
  have hrho_nn : 0 ≤ decRhoIn L a b β ρ := by
    have h1 : (0 : ℝ) ≤ (β : ℝ)⁻¹ ^ aIn L a b := by positivity
    exact le_trans h1 (dec_sIn_params hStep hB hρlo hU).1
  have hheavy_mem : ∀ (v : Fin st.numCache) (val : Q_all → Fin (2 ^ bCell)),
      (∃ v_a ∈ vs, epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v_a).card : ℝ)) →
      (v, val) ∈ V_in := by
    rintro v val ⟨v_a, hva, hagree⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hva_fin : v_a ∈ vs.toFinset := List.mem_toFinset.mpr hva
    have hsub :
        (hitU v_a ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v_a) ⊆ F_in v := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_inter] at hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.subset_biUnion_of_mem hitU hva_fin hx.1.1, hx.1.2⟩,
         Finset.subset_biUnion_of_mem hitQ hva_fin hx.2⟩
    have hcard_le :
        (((hitU v_a ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v_a)).card : ℝ) ≤
          ((F_in v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hstep1 := mul_le_mul_of_nonneg_left hU_hi hrho_nn
    exact le_trans hstep1 (le_trans hrho_mul (le_trans (hHit_heavy v_a v hagree) hcard_le))
  have hV_pos : 0 < V_in.card := by
    let v₀ : Fin st.numCache := vs[0]'(by omega)
    have hv₀ : v₀ ∈ vs := List.getElem_mem (by omega)
    have hself : epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v₀ v₀).card : ℝ) := by
      rw [st.probeAgree_self hS v₀]
      have heps_le : epsBurst L a b β ρ ≤ ρ := by
        have h1 := (dec_epsBurst_bounds hStep hρlo).2.1
        have hρp : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg _)) (st.hActiveCard v₀)
    exact Finset.card_pos.mpr ⟨(v₀, fun _ => 0), hheavy_mem v₀ (fun _ => 0) ⟨v₀, hv₀, hself⟩⟩
  have hV_le : V_in.card ≤ 2 ^ B_in := by
    calc V_in.card
        ≤ Fintype.card (Fin st.numCache × (Q_all → Fin (2 ^ bCell))) := Finset.card_le_univ V_in
      _ = st.numCache * (2 ^ bCell) ^ Q_all.card := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_coe]
      _ ≤ 2 ^ B * (2 ^ wEff) ^ Q_all.card :=
            Nat.mul_le_mul st.hNumLe
              (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hStep.hbCell_le) _)
      _ = 2 ^ B_in := by
            dsimp [B_in]
            rw [← pow_mul, ← pow_add, mul_comm wEff Q_all.card]
  let valOf : (Q_all → Fin (2 ^ bCell)) → Fin (C * N) → Option (Fin (2 ^ bCell)) :=
    fun val a => if h : a ∈ Q_all then some (val ⟨a, h⟩) else none
  let equiv := V_in.equivFin
  let stIn : DecCacheStruct u bCell (C * N) L B_in (decRhoIn L a b β ρ) U_union := {
    numCache := V_in.card
    hNumPos := hV_pos
    hNumLe := hV_le
    active := fun idx => F_in (equiv.symm idx).1.1
    hActiveSub := fun idx => (Finset.filter_subset _ _).trans Finset.inter_subset_left
    hActiveCard := fun idx => (Finset.mem_filter.mp (equiv.symm idx).2).2
    rtree := fun idx x => (st.rtree (equiv.symm idx).1.1 x).bypass (valOf (equiv.symm idx).1.2)
    hDepth := fun idx x hx => by
      have hx_act : x ∈ st.active (equiv.symm idx).1.1 :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
      have hx_Q : st.a1 hS (equiv.symm idx).1.1 x ∈ Q_all := (Finset.mem_filter.mp hx).2
      have hsome :
          (valOf (equiv.symm idx).1.2
            ((st.rtree (equiv.symm idx).1.1 x).rootAddrOrZero hS)).isSome := by
        dsimp [valOf]
        change Option.isSome
          (if h : st.a1 hS (equiv.symm idx).1.1 x ∈ Q_all
           then some ((equiv.symm idx).1.2 ⟨st.a1 hS (equiv.symm idx).1.1 x, h⟩)
           else none) = true
        rw [dite_eq_left hx_Q]
        rfl
      exact ROTree.bypass_depth_le_sub_one_of_rootAddrOrZero hS _ _
        (hrr _ x hx_act) hsome (st.hDepth _ x hx_act)
  }
  refine ⟨stIn, hU_sub, hBin_le, hU_lo, ?_⟩
  intro v M hheavy
  let uM : Q_all → Fin (2 ^ bCell) := fun q => M q.1
  have hmem : (v, uM) ∈ V_in := hheavy_mem v uM hheavy
  let idx : Fin stIn.numCache := equiv ⟨(v, uM), hmem⟩
  refine ⟨idx, fun X Λ hval => ?_⟩
  have hsymm : (equiv.symm idx).1 = (v, uM) := by
    dsimp [idx]
    rw [Equiv.symm_apply_apply]
  have hact_eq : stIn.active idx = F_in v := by
    dsimp [stIn]
    rw [hsymm]
  have heval_eq : ∀ x, (stIn.rtree idx x).eval M = (st.rtree v x).eval M := by
    intro x
    dsimp [stIn]
    rw [hsymm]
    refine ROTree.bypass_eval (valOf uM) M (st.rtree v x) ?_
    intro a u' ha
    dsimp [valOf] at ha
    split_ifs at ha with haQ
    exact Option.some.inj ha
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [heval_eq x]
    rw [Finset.mem_inter, hact_eq] at hx
    have hx_act : x ∈ st.active v := (Finset.mem_inter.mp (Finset.mem_filter.mp hx.2).1).2
    exact hval.1 x (Finset.mem_inter.mpr ⟨hx.1, hx_act⟩)
  · have hsub :
        (stIn.active idx).filter (fun x => (stIn.rtree idx x).eval M = true) ⊆
          (st.active v).filter (fun x => (st.rtree v x).eval M = true) := by
      intro x hx
      rw [Finset.mem_filter, hact_eq, heval_eq x] at hx
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hx.1).1).2, hx.2⟩
    have hcard :
        (((stIn.active idx).filter (fun x => (stIn.rtree idx x).eval M = true)).card : ℝ) ≤
          (((st.active v).filter (fun x => (st.rtree v x).eval M = true)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hcard hval.2

/-- Outcome of a single inner stage on `(H_cur, G)`. -/
private inductive OneStageOut {u bCell S L B N' : ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    {st : DecCacheStruct u bCell S (L + 1) B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (hS : 0 < S) (N T' nStage eInLen : ℕ) (Λ eps : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H_cur : List (Batch u)) (G : List (List (Batch u))) where
  | abortB1 (H_bad : List (Batch u))
      (hval : IsValidBatchSeqFrom U X_init H_bad)
      (hops : totalOps H_bad ≤ totalOps H_cur + nStage)
      (hlen : H_bad.length ≤ H_cur.length + eInLen)
      (hnot : ¬ AllPrefixesValid N Λ P H_bad)
  | newSnap (H_next : List (Batch u))
      (hpre : H_cur <+: H_next)
      (hval : IsValidBatchSeqFrom U X_init H_next)
      (hpref : AllPrefixesValid N Λ P H_next)
      (hops : totalOps H_next ≤ totalOps H_cur + nStage)
      (hlen : H_next.length ≤ H_cur.length + eInLen)
      (hlow : ∀ H_a ∈ G,
        ((st.probeAgree hS (P.cacheOf H_a) (P.cacheOf H_next)).card : ℝ) < eps * (U.card : ℝ))
  | costly (H_next : List (Batch u))
      (hpre : H_cur <+: H_next)
      (hval : IsValidBatchSeqFrom U X_init H_next)
      (hpref : AllPrefixesValid N Λ P H_next)
      (hops : totalOps H_next ≤ totalOps H_cur + nStage)
      (hlen : H_next.length ≤ H_cur.length + eInLen)
      (hcost : 21 * T' * nStage < P.totalCost H_next - P.totalCost H_cur)
      (hheavy : ∃ H_a ∈ G,
        eps * (U.card : ℝ) ≤ ((st.probeAgree hS (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ))

/-- Execute one inner depth-`L` stage using `ih` and `mkInnerStruct`. -/
private noncomputable def runOneStage
    {N u bCell wEff C L kC T' a b c lam β B N' : ℕ} {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ih : InductiveClaim L)
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    (hS : 0 < C * N)
    {st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U}
    (hrr : st.IsRootReading)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H_cur : List (Batch u)) (G : List (List (Batch u)))
    (hG_pos : 1 ≤ G.length) (hG_le : G.length ≤ rL L a b β)
    (hCurVal : IsValidBatchSeqFrom U X_init H_cur)
    (hCurPref : AllPrefixesValid N Λ P H_cur)
    (hCurOps : totalOps H_cur + nStage N L a b β ≤ N')
    (hCurHeavy : ∃ H_a ∈ G,
      epsBurst L a b β ρ * (U.card : ℝ) ≤
        ((st.probeAgree hS (P.cacheOf H_cur) (P.cacheOf H_a)).card : ℝ)) :
    OneStageOut hS N T' (nStage N L a b β) (β ^ eIn L a b) Λ (epsBurst L a b β ρ) P H_cur G := by
  let vs : List (Fin st.numCache) := G.map P.cacheOf
  have hvs_pos : 1 ≤ vs.length := by simpa [vs] using hG_pos
  have hvs_le : vs.length ≤ rL L a b β := by simpa [vs] using hG_le
  have hexIn := mkInnerStruct hStep hS st hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
    hHit_heavy hB hρlo hU vs hvs_pos hvs_le
  let stIn := Classical.choose hexIn
  have hstIn_spec := Classical.choose_spec hexIn
  let hU_sub := hstIn_spec.1
  let hBin_le := hstIn_spec.2.1
  let hUin_lo := hstIn_spec.2.2.1
  let hLift := hstIn_spec.2.2.2
  let U_union := vs.toFinset.biUnion hitU
  let X_st := seqSetState X_init H_cur
  let M_st := P.memOf H_cur
  let v_st := P.cacheOf H_cur
  have hst_heavy_vs : ∃ v_a ∈ vs,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v_st v_a).card : ℝ) := by
    rcases hCurHeavy with ⟨H_a, hHa, hag⟩
    exact ⟨P.cacheOf H_a, List.mem_map_of_mem hHa, hag⟩
  let v_st_in : Fin stIn.numCache := Classical.choose (hLift v_st M_st hst_heavy_vs)
  have hv_st_in_spec : ∀ X Λ', st.IsValidState N Λ' X M_st v_st →
      stIn.IsValidState N Λ' X M_st v_st_in :=
    Classical.choose_spec (hLift v_st M_st hst_heavy_vs)
  have hv_st_in_valid : stIn.IsValidState N Λ X_st M_st v_st_in :=
    hv_st_in_spec X_st Λ (isValidState_end hInitValid hCurPref)
  let isBadPrefix : List (Batch u) → Prop := fun H_pref =>
    ¬ st.IsValidState N Λ (seqSetState X_init (H_cur ++ H_pref))
        (P.memOf (H_cur ++ H_pref)) (P.cacheOf (H_cur ++ H_pref)) ∨
    ∀ v_a ∈ vs,
      ((st.probeAgree hS (P.cacheOf (H_cur ++ H_pref)) v_a).card : ℝ) <
        epsBurst L a b β ρ * (U.card : ℝ)
  let badIndices : List (Batch u) → Finset ℕ := fun H_sub =>
    (Finset.Icc 1 H_sub.length).filter (fun i => isBadPrefix (H_sub.take i))
  let stepIn : List (Batch u) → Mem bCell (C * N) × Fin stIn.numCache × ℕ := fun H_sub =>
    if h : (badIndices H_sub).Nonempty ∨ H_sub = [] then
      (M_st, v_st_in, C * N)
    else
      let hnotbad : ¬ isBadPrefix H_sub := by
        intro hb
        apply h
        left
        refine ⟨H_sub.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_⟩⟩
        · have hne : H_sub ≠ [] := fun h0 => h (Or.inr h0)
          exact List.length_pos_of_ne_nil hne
        · simpa using hb
      let hheavy : ∃ v_a ∈ vs,
          epsBurst L a b β ρ * (U.card : ℝ) ≤
            ((st.probeAgree hS (P.cacheOf (H_cur ++ H_sub)) v_a).card : ℝ) := by
        by_contra hno
        push Not at hno
        exact hnotbad (Or.inr hno)
      (P.memOf (H_cur ++ H_sub),
       Classical.choose (hLift (P.cacheOf (H_cur ++ H_sub)) (P.memOf (H_cur ++ H_sub)) hheavy),
       (P.step (H_cur ++ H_sub)).2.2)
  have hbad_mono : ∀ (H_sub : List (Batch u)) {j i : ℕ},
      j ≤ i → (badIndices (H_sub.take j)).Nonempty → (badIndices (H_sub.take i)).Nonempty := by
    intro H_sub j i hji ⟨m, hm⟩
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hm_bad⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hmj⟩
    have hmj' : m ≤ j := le_trans hmj (List.length_take_le j H_sub)
    have hmi : m ≤ (H_sub.take i).length := by
      rw [List.length_take]
      have : m ≤ H_sub.length := le_trans hmj (List.length_take_le' j H_sub)
      omega
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmi⟩, ?_⟩⟩
    rw [List.take_take, Nat.min_eq_left hmj'] at hm_bad
    rwa [List.take_take, Nat.min_eq_left (le_trans hmj' hji)]
  let P_in : DecOnlinePlayer stIn X_st (nStage N L a b β) M_st v_st_in := {
    step := stepIn
    hStepDist := fun H_sub hSubVal i hi1 hi2 => by
      by_cases hbi : (badIndices (H_sub.take i)).Nonempty ∨ H_sub.take i = []
      · simp only [stepIn, dite_eq_left hbi]
        exact Internal.hammingDist_le_card _ _
      · have hbi_eq : stepIn (H_sub.take i) =
            (P.memOf (H_cur ++ H_sub.take i),
             Classical.choose (hLift (P.cacheOf (H_cur ++ H_sub.take i))
               (P.memOf (H_cur ++ H_sub.take i)) (by
                 by_contra hno
                 push Not at hno
                 apply hbi
                 left
                 refine ⟨(H_sub.take i).length,
                   Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_⟩⟩
                 · rw [List.length_take_of_le hi2]; exact hi1
                 · rw [List.take_length]; exact Or.inr hno)),
             (P.step (H_cur ++ H_sub.take i)).2.2) := by
          dsimp [stepIn]
          rw [dite_eq_right hbi]
        rw [hbi_eq]
        dsimp only
        have hprev_eq : (if i = 1 then M_st else (stepIn (H_sub.take (i - 1))).1) =
            P.memOf (H_cur ++ H_sub.take (i - 1)) := by
          by_cases hi : i = 1
          · subst hi; simp [M_st]
          · rw [ite_eq_right hi]
            have hnb_prev : ¬ ((badIndices (H_sub.take (i - 1))).Nonempty ∨
                H_sub.take (i - 1) = []) := by
              rintro (h1 | h2)
              · exact hbi (Or.inl (hbad_mono H_sub (by omega) h1))
              · have := congrArg List.length h2
                rw [List.length_take_of_le (by omega), List.length_nil] at this
                omega
            dsimp [stepIn]
            rw [dite_eq_right hnb_prev]
        rw [hprev_eq]
        have hfull_val : IsValidBatchSeq U X_init N' (H_cur ++ H_sub) := by
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            exact hSubVal.1 (List.append_eq_nil_iff.mp h0).2
          · rw [totalOps_append]
            exact le_trans (Nat.add_le_add_left hSubVal.2.1 _) hCurOps
          · rw [IsValidBatchSeqFrom_append]
            exact ⟨hCurVal, IsValidBatchSeqFrom_mono_U hU_sub X_st H_sub hSubVal.2.2⟩
        have hstepP := P.hStepDist (H_cur ++ H_sub) hfull_val (H_cur.length + i)
          (by omega) (by rw [List.length_append]; omega)
        have htake_i : (H_cur ++ H_sub).take (H_cur.length + i) = H_cur ++ H_sub.take i := by
          rw [List.take_append]; simp
        have htake_prev :
            (H_cur ++ H_sub).take (H_cur.length + i - 1) = H_cur ++ H_sub.take (i - 1) := by
          have : H_cur.length + i - 1 = H_cur.length + (i - 1) := by omega
          rw [this, List.take_append]; simp
        have hne_i : H_cur ++ H_sub.take i ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_append, List.length_take_of_le hi2, List.length_nil] at this
          omega
        have hcurr_eq : P.memOf (H_cur ++ H_sub.take i) = (P.step (H_cur ++ H_sub.take i)).1 := by
          simp [DecOnlinePlayer.memOf, hne_i]
        have hprev_eq' :
            (if H_cur.length + i = 1 then M_init
             else (P.step ((H_cur ++ H_sub).take (H_cur.length + i - 1))).1) =
              P.memOf (H_cur ++ H_sub.take (i - 1)) := by
          rw [htake_prev]
          by_cases h1 : H_cur.length + i = 1
          · have hcur0 : H_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hi0 : i - 1 = 0 := by omega
            rw [ite_eq_left h1, hcur0, hi0]
            rfl
          · have hne_prev : H_cur ++ H_sub.take (i - 1) ≠ [] := by
              intro h0
              have := congrArg List.length h0
              rw [List.length_append, List.length_take_of_le (by omega), List.length_nil] at this
              omega
            simp [h1, DecOnlinePlayer.memOf, hne_prev]
        rw [htake_i] at hstepP
        rw [hprev_eq'] at hstepP
        rwa [hcurr_eq]
  }
  -- Apply the depth-`L` IH to `(stIn, P_in)`.
  have hrhoIn_hi : decRhoIn L a b β ρ ≤ 1 := by
    unfold decRhoIn
    have heps := (dec_epsBurst_bounds hStep hρlo).2.1
    have hr1 : (1 : ℝ) ≤ (rL L a b β : ℝ) := by exact_mod_cast dec_rL_pos hStep
    have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := hStep.hβ1; exact_mod_cast (show 1 ≤ β by omega)
    have hden : (1 : ℝ) ≤ 512 * (rL L a b β : ℝ) * (β : ℝ) ^ 2 := by nlinarith [sq_nonneg (β : ℝ)]
    rw [div_le_one (by linarith)]
    linarith
  have hXst : X_st.card + nStage N L a b β ≤ N := by
    dsimp [X_st]
    have := card_seqSetState_le X_init H_cur
    omega
  have hIH := ih (kC := kC + 1) (Λ₀ := Λ₀) hStep.hN hStep.hC (by have := hStep.hT'; omega)
    hStep.hβ1 hStep.hw24 hStep.hbCell_le hStep.hlogS_le hStep.hβwEff (dec_hβT_in hStep) hStep.hΛ₀
    (dec_hβN_in hStep) (dec_hβU_in hStep)
    stIn (nStage N L a b β) Λ
    (dec_nStage_bounds hStep).1 (dec_nStage_bounds hStep).2.1 (dec_nStage_bounds hStep).2.2.2.2
    (dec_sIn_params hStep hB hρlo hU).1 hrhoIn_hi hBin_le hΛlo hΛhi hUin_lo
    X_st hXst M_st v_st_in hv_st_in_valid P_in
  let H_in : List (Batch u) := Classical.choose hIH
  have hHin_spec := Classical.choose_spec hIH
  have hHin_val : IsValidBatchSeq U_union X_st (nStage N L a b β) H_in := hHin_spec.1
  have hHin_len : H_in.length ≤ β ^ eIn L a b := hHin_spec.2.1
  have hHin_win := hHin_spec.2.2
  by_cases hbad : (badIndices H_in).Nonempty
  · -- Subcase A: take earliest bad index `iStar`.
    let iStar := (badIndices H_in).min' hbad
    have hiStar_mem : iStar ∈ badIndices H_in := Finset.min'_mem _ hbad
    rcases Finset.mem_filter.mp hiStar_mem with ⟨hiStar_icc, hiStar_bad⟩
    rcases Finset.mem_Icc.mp hiStar_icc with ⟨hiStar_1, hiStar_le⟩
    let H_next := H_cur ++ H_in.take iStar
    have hnext_val : IsValidBatchSeqFrom U X_init H_next := by
      rw [IsValidBatchSeqFrom_append]
      exact ⟨hCurVal,
        IsValidBatchSeqFrom_prefix U X_st H_in iStar
          (IsValidBatchSeqFrom_mono_U hU_sub X_st H_in hHin_val.2.2)⟩
    have hnext_ops : totalOps H_next ≤ totalOps H_cur + nStage N L a b β := by
      rw [totalOps_append]
      exact Nat.add_le_add_left (le_trans (totalOps_take_le H_in iStar) hHin_val.2.1) _
    have hnext_len : H_next.length ≤ H_cur.length + β ^ eIn L a b := by
      rw [List.length_append, List.length_take_of_le hiStar_le]
      exact Nat.add_le_add_left (le_trans hiStar_le hHin_len) _
    by_cases hB1 :
        st.IsValidState N Λ (seqSetState X_init H_next) (P.memOf H_next) (P.cacheOf H_next)
    · have hB2 : ∀ v_a ∈ vs,
          ((st.probeAgree hS (P.cacheOf H_next) v_a).card : ℝ) <
            epsBurst L a b β ρ * (U.card : ℝ) := by
        rcases hiStar_bad with h1 | h2
        · exact False.elim (h1 hB1)
        · exact h2
      have hnext_pref : AllPrefixesValid N Λ P H_next := by
        refine allPrefixesValid_append hCurPref fun j hj1 hj2 => ?_
        rw [List.length_take_of_le hiStar_le] at hj2
        rw [List.take_take, Nat.min_eq_left hj2]
        by_cases hjeq : j = iStar
        · subst hjeq; exact hB1
        · have hjlt : j < iStar := by omega
          have hj_not : j ∉ badIndices H_in := fun hm =>
            not_le_of_gt hjlt (Finset.min'_le _ j hm)
          by_contra hnv
          apply hj_not
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj1, le_trans hj2 hiStar_le⟩, Or.inl hnv⟩
      refine OneStageOut.newSnap H_next ⟨H_in.take iStar, rfl⟩ hnext_val hnext_pref
        hnext_ops hnext_len ?_
      intro H_a hHa
      rw [st.probeAgree_comm hS]
      exact hB2 (P.cacheOf H_a) (List.mem_map_of_mem hHa)
    · refine OneStageOut.abortB1 H_next hnext_val hnext_ops hnext_len ?_
      intro hall
      exact hB1 (isValidState_end hInitValid hall)
  · -- Subcase B: no bad index along `H_in`.
    let H_next := H_cur ++ H_in
    have hno_bad : ∀ i, 1 ≤ i → i ≤ H_in.length → ¬ isBadPrefix (H_in.take i) := by
      intro i hi1 hi2 hb
      exact hbad ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hb⟩⟩
    have hno_bad_set : ∀ i, 1 ≤ i → i ≤ H_in.length →
        ¬ ((badIndices (H_in.take i)).Nonempty ∨ H_in.take i = []) := by
      intro i hi1 hi2
      rintro (h1 | h2)
      · have hfull := hbad_mono H_in hi2 h1
        rw [List.take_length] at hfull
        exact hbad hfull
      · have := congrArg List.length h2
        rw [List.length_take_of_le hi2, List.length_nil] at this
        omega
    have hnext_val : IsValidBatchSeqFrom U X_init H_next := by
      rw [IsValidBatchSeqFrom_append]
      exact ⟨hCurVal, IsValidBatchSeqFrom_mono_U hU_sub X_st H_in hHin_val.2.2⟩
    have hnext_pref : AllPrefixesValid N Λ P H_next := by
      refine allPrefixesValid_append hCurPref fun j hj1 hj2 => ?_
      by_contra hnv
      exact hno_bad j hj1 hj2 (Or.inl hnv)
    have hnext_ops : totalOps H_next ≤ totalOps H_cur + nStage N L a b β := by
      rw [totalOps_append]
      exact Nat.add_le_add_left hHin_val.2.1 _
    have hnext_len : H_next.length ≤ H_cur.length + β ^ eIn L a b := by
      rw [List.length_append]
      exact Nat.add_le_add_left hHin_len _
    have hall_in_valid : ∀ i, 1 ≤ i → i ≤ H_in.length →
        stIn.IsValidState N Λ (seqSetState X_st (H_in.take i))
          (P_in.memOf (H_in.take i)) (P_in.cacheOf (H_in.take i)) := by
      intro i hi1 hi2
      have hnb := hno_bad_set i hi1 hi2
      have hne : H_in.take i ≠ [] := fun h => hnb (Or.inr h)
      have hmem_eq : P_in.memOf (H_in.take i) = P.memOf (H_cur ++ H_in.take i) := by
        dsimp [DecOnlinePlayer.memOf, P_in, stepIn]
        rw [ite_eq_right hne, dite_eq_right hnb]
      have hcache_eq : ∃ hheavy,
          P_in.cacheOf (H_in.take i) =
            Classical.choose (hLift (P.cacheOf (H_cur ++ H_in.take i))
              (P.memOf (H_cur ++ H_in.take i)) hheavy) := by
        have hheavy : ∃ v_a ∈ vs,
            epsBurst L a b β ρ * (U.card : ℝ) ≤
              ((st.probeAgree hS (P.cacheOf (H_cur ++ H_in.take i)) v_a).card : ℝ) := by
          by_contra hno
          push Not at hno
          exact hno_bad i hi1 hi2 (Or.inr hno)
        refine ⟨hheavy, ?_⟩
        dsimp [DecOnlinePlayer.cacheOf, P_in, stepIn]
        rw [ite_eq_right hne, dite_eq_right hnb]
      rcases hcache_eq with ⟨hheavy, hceq⟩
      rw [hmem_eq, hceq, ← seqSetState_append]
      refine Classical.choose_spec (hLift _ _ hheavy) _ _ ?_
      by_contra hnv
      exact hno_bad i hi1 hi2 (Or.inl hnv)
    have hcost_in : 21 * T' * nStage N L a b β < P_in.totalCost H_in := by
      rcases hHin_win with ⟨i, hi1, hi2, hnv⟩ | hc
      · exact False.elim (hnv (hall_in_valid i hi1 hi2))
      · exact hc
    have hcost_eq : P_in.totalCost H_in = P.totalCost H_next - P.totalCost H_cur := by
      have happ := totalCost_append_eq P H_cur H_in
      have hsum : P_in.totalCost H_in =
          ∑ j ∈ Finset.range H_in.length, (P.step (H_cur ++ H_in.take (j + 1))).2.2 := by
        unfold DecOnlinePlayer.totalCost
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j + 1 ≤ H_in.length := Finset.mem_range.mp hj
        have hnb := hno_bad_set (j + 1) (Nat.succ_pos j) hj'
        dsimp [P_in, stepIn]
        rw [dite_eq_right hnb]
      dsimp [H_next]
      omega
    have hlast_heavy : ∃ H_a ∈ G,
        epsBurst L a b β ρ * (U.card : ℝ) ≤
          ((st.probeAgree hS (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ) := by
      have hlen_pos : 1 ≤ H_in.length := List.length_pos_of_ne_nil hHin_val.1
      by_contra hno
      push Not at hno
      apply hno_bad H_in.length hlen_pos le_rfl
      rw [List.take_length]
      right
      intro v_a hva
      rcases List.mem_map.mp hva with ⟨H_a, hHa, rfl⟩
      exact hno H_a hHa
    exact OneStageOut.costly H_next ⟨H_in, rfl⟩ hnext_val hnext_pref hnext_ops hnext_len
      (by rwa [← hcost_eq]) hlast_heavy

/-- Result of running a mini-window (`runStages`). -/
private inductive MiniWinRes {u bCell S L B N' : ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    {st : DecCacheStruct u bCell S (L + 1) B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (hS : 0 < S) (N T' r dMax nStage eInLen maxLen : ℕ) (Λ eps : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H_mw : List (Batch u)) where
  | abort (H_bad : List (Batch u)) (hw : IsWitness N T' maxLen Λ P H_bad)
  | failed (H_end : List (Batch u))
      (hpre : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : AllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hcost_gt : dMax < P.totalCost H_end - P.totalCost H_mw)
      (hops : totalOps H_end ≤ totalOps H_mw + 2 * r * nStage)
      (hlen : H_end.length ≤ H_mw.length + 2 * r * eInLen)
  | succeeded (H_end : List (Batch u)) (G : List (List (Batch u)))
      (hpre : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : AllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hcost_mw : P.totalCost H_end - P.totalCost H_mw ≤ dMax)
      (hops : totalOps H_end ≤ totalOps H_mw + 2 * r * nStage)
      (hlen : H_end.length ≤ H_mw.length + 2 * r * eInLen)
      (hG_len : G.length = r + 1)
      (hG_head : G[0]'(by omega) = H_mw)
      (hG_pre : ∀ (a : ℕ) (ha : a < G.length), H_mw <+: G[a] ∧ G[a] <+: H_end)
      (hG_mono : ∀ (a b : ℕ) (ha : a < G.length) (hb : b < G.length), a < b → G[a] <+: G[b])
      (hG_low : ∀ (a b : ℕ) (ha : a < G.length) (hb : b < G.length), a < b →
        ((st.probeAgree hS (P.cacheOf G[a]) (P.cacheOf G[b])).card : ℝ) < eps * (U.card : ℝ))

/-- Structural fuel recursion executing up to `2 * rL` inner stages in a single mini-window. -/
private noncomputable def runStages
    {N u bCell wEff C L kC T' a b c lam β B N' : ℕ} {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ih : InductiveClaim L)
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    (hS : 0 < C * N)
    {st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U}
    (hrr : st.IsRootReading)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H_mw : List (Batch u))
    (hMwOps : totalOps H_mw + 2 * rL L a b β * nStage N L a b β ≤ N')
    (hMwLen : H_mw.length + 2 * rL L a b β * β ^ eIn L a b ≤ β ^ eParam (L + 1) a b) :
    (fuel stepsDone subB : ℕ) →
    (H_cur : List (Batch u)) → (G : List (List (Batch u))) →
    fuel + stepsDone = 2 * rL L a b β →
    stepsDone = (G.length - 1) + subB →
    1 ≤ G.length → G.length ≤ rL L a b β →
    H_mw <+: H_cur →
    IsValidBatchSeqFrom U X_init H_cur →
    AllPrefixesValid N Λ P H_cur →
    P.totalCost H_cur ≤ T' * N' →
    P.totalCost H_cur - P.totalCost H_mw ≤ dMax N L T' a b β →
    subB * (21 * T' * nStage N L a b β + 1) ≤ P.totalCost H_cur - P.totalCost H_mw →
    totalOps H_cur ≤ totalOps H_mw + stepsDone * nStage N L a b β →
    H_cur.length ≤ H_mw.length + stepsDone * β ^ eIn L a b →
    (∀ h0 : 0 < G.length, G[0]'h0 = H_mw) →
    (∀ (i : ℕ) (hi : i < G.length), H_mw <+: G[i] ∧ G[i] <+: H_cur) →
    (∀ (i j : ℕ) (hi : i < G.length) (hj : j < G.length), i < j → G[i] <+: G[j]) →
    (∀ (i j : ℕ) (hi : i < G.length) (hj : j < G.length), i < j →
      ((st.probeAgree hS (P.cacheOf G[i]) (P.cacheOf G[j])).card : ℝ) <
        epsBurst L a b β ρ * (U.card : ℝ)) →
    (∃ H_a ∈ G,
      epsBurst L a b β ρ * (U.card : ℝ) ≤
        ((st.probeAgree hS (P.cacheOf H_cur) (P.cacheOf H_a)).card : ℝ)) →
    MiniWinRes hS N T' (rL L a b β) (dMax N L T' a b β) (nStage N L a b β)
      (β ^ eIn L a b) (β ^ eParam (L + 1) a b) Λ (epsBurst L a b β ρ) P H_mw
  | 0, stepsDone, subB, H_cur, G, hfuel, hsteps, hG_pos, hG_le,
      _, _, _, _, hcost_mw, hsubB_cost, _, _, _, _, _, _, _ => by
      exfalso
      have hr1 : 1 ≤ rL L a b β := dec_rL_pos hStep
      have hsubB_ge : rL L a b β ≤ subB := by omega
      have h1 : rL L a b β * (21 * T' * nStage N L a b β + 1) ≤
          subB * (21 * T' * nStage N L a b β + 1) :=
        Nat.mul_le_mul_right _ hsubB_ge
      have hd : dMax N L T' a b β = 20 * T' * rL L a b β * nStage N L a b β := rfl
      have h2 : 21 * T' * rL L a b β * nStage N L a b β + rL L a b β =
          rL L a b β * (21 * T' * nStage N L a b β + 1) := by ring
      have h20 : 20 * T' * rL L a b β * nStage N L a b β ≤
          21 * T' * rL L a b β * nStage N L a b β := by nlinarith
      omega
  | fuel + 1, stepsDone, subB, H_cur, G, hfuel, hsteps, hG_pos, hG_le,
      hpre, hval, hpref, hcost_le, hcost_mw, hsubB_cost, hops, hlen,
      hG_head, hG_pre, hG_mono, hG_low, hCurHeavy =>
      have hstep_le : stepsDone + 1 ≤ 2 * rL L a b β := by omega
      have hcur_ops_budget : totalOps H_cur + nStage N L a b β ≤ N' := by
        have h1 : (stepsDone + 1) * nStage N L a b β ≤ 2 * rL L a b β * nStage N L a b β :=
          Nat.mul_le_mul_right _ hstep_le
        have h2 : stepsDone * nStage N L a b β + nStage N L a b β =
            (stepsDone + 1) * nStage N L a b β := by ring
        omega
      match runOneStage ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
          hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_cur G
          hG_pos hG_le hval hpref hcur_ops_budget hCurHeavy with
      | .abortB1 H_bad hb_val hb_ops hb_len hb_not =>
          have hbad_len : H_bad.length ≤ β ^ eParam (L + 1) a b := by
            have h1 : (stepsDone + 1) * β ^ eIn L a b ≤ 2 * rL L a b β * β ^ eIn L a b :=
              Nat.mul_le_mul_right _ hstep_le
            have h2 : stepsDone * β ^ eIn L a b + β ^ eIn L a b =
                (stepsDone + 1) * β ^ eIn L a b := by ring
            omega
          .abort H_bad (isWitness_of_not_clean hb_val (le_trans hb_ops hcur_ops_budget)
            hbad_len (Or.inl hb_not))
      | .newSnap H_next hn_pre hn_val hn_pref hn_ops hn_len hn_low =>
          have hn_ops_steps :
              totalOps H_next ≤ totalOps H_mw + (stepsDone + 1) * nStage N L a b β := by
            have : (stepsDone + 1) * nStage N L a b β =
                stepsDone * nStage N L a b β + nStage N L a b β := by ring
            omega
          have hn_ops_2r :
              totalOps H_next ≤ totalOps H_mw + 2 * rL L a b β * nStage N L a b β :=
            le_trans hn_ops_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          have hn_len_steps :
              H_next.length ≤ H_mw.length + (stepsDone + 1) * β ^ eIn L a b := by
            have : (stepsDone + 1) * β ^ eIn L a b =
                stepsDone * β ^ eIn L a b + β ^ eIn L a b := by ring
            omega
          have hn_len_2r :
              H_next.length ≤ H_mw.length + 2 * rL L a b β * β ^ eIn L a b :=
            le_trans hn_len_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          if hc_tot : T' * N' < P.totalCost H_next then
            .abort H_next (isWitness_of_not_clean hn_val (le_trans hn_ops_2r hMwOps)
              (le_trans hn_len_2r hMwLen) (Or.inr hc_tot))
          else if hc_mw : dMax N L T' a b β < P.totalCost H_next - P.totalCost H_mw then
            .failed H_next (hpre.trans hn_pre) hn_val hn_pref (by omega) hc_mw
              hn_ops_2r hn_len_2r
          else
            let G' := G ++ [H_next]
            have hG'_len : G'.length = G.length + 1 := by simp [G']
            have hG'_head : ∀ h0 : 0 < G'.length, G'[0]'h0 = H_mw := by
              intro h0
              dsimp [G']
              rw [List.getElem_append_left (by omega)]
              exact hG_head (by omega)
            have hG'_pre : ∀ (i : ℕ) (hi : i < G'.length), H_mw <+: G'[i] ∧ G'[i] <+: H_next := by
              intro i hi
              dsimp [G']
              by_cases hilt : i < G.length
              · rw [List.getElem_append_left hilt]
                exact ⟨(hG_pre i hilt).1, (hG_pre i hilt).2.trans hn_pre⟩
              · have hieq : i = G.length := by omega
                subst hieq
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact ⟨hpre.trans hn_pre, List.prefix_rfl⟩
            have hG'_mono : ∀ (i j : ℕ) (hi : i < G'.length) (hj : j < G'.length),
                i < j → G'[i] <+: G'[j] := by
              intro i j hi hj hij
              dsimp [G']
              have hilt : i < G.length := by omega
              rw [List.getElem_append_left hilt]
              by_cases hjlt : j < G.length
              · rw [List.getElem_append_left hjlt]
                exact hG_mono i j hilt hjlt hij
              · have hjeq : j = G.length := by omega
                subst hjeq
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact (hG_pre i hilt).2.trans hn_pre
            have hG'_low : ∀ (i j : ℕ) (hi : i < G'.length) (hj : j < G'.length),
                i < j →
                ((st.probeAgree hS (P.cacheOf G'[i]) (P.cacheOf G'[j])).card : ℝ) <
                  epsBurst L a b β ρ * (U.card : ℝ) := by
              intro i j hi hj hij
              dsimp [G']
              have hilt : i < G.length := by omega
              rw [List.getElem_append_left hilt]
              by_cases hjlt : j < G.length
              · rw [List.getElem_append_left hjlt]
                exact hG_low i j hilt hjlt hij
              · have hjeq : j = G.length := by omega
                subst hjeq
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact hn_low G[i] (List.getElem_mem hilt)
            if hdone : G'.length = rL L a b β + 1 then
              .succeeded H_next G' (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
                hn_ops_2r hn_len_2r hdone (hG'_head (by omega)) hG'_pre hG'_mono hG'_low
            else
              have hcost_mono : P.totalCost H_cur ≤ P.totalCost H_next :=
                totalCost_le_of_prefix P hn_pre
              have hself_heavy : ∃ H_a ∈ G',
                  epsBurst L a b β ρ * (U.card : ℝ) ≤
                    ((st.probeAgree hS (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ) := by
                refine ⟨H_next, by simp [G'], ?_⟩
                rw [st.probeAgree_self hS]
                have heps_le : epsBurst L a b β ρ ≤ ρ := by
                  have h1 := (dec_epsBurst_bounds hStep hρlo).2.1
                  have hρp : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
                  linarith
                exact le_trans (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg _))
                  (st.hActiveCard _)
              runStages ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
                hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
                fuel (stepsDone + 1) subB H_next G'
                (by omega) (by omega) (by omega) (by omega)
                (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
                (by omega) hn_ops_steps hn_len_steps
                hG'_head hG'_pre hG'_mono hG'_low hself_heavy
      | .costly H_next hn_pre hn_val hn_pref hn_ops hn_len hn_cost hn_heavy =>
          have hn_ops_steps :
              totalOps H_next ≤ totalOps H_mw + (stepsDone + 1) * nStage N L a b β := by
            have : (stepsDone + 1) * nStage N L a b β =
                stepsDone * nStage N L a b β + nStage N L a b β := by ring
            omega
          have hn_ops_2r :
              totalOps H_next ≤ totalOps H_mw + 2 * rL L a b β * nStage N L a b β :=
            le_trans hn_ops_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          have hn_len_steps :
              H_next.length ≤ H_mw.length + (stepsDone + 1) * β ^ eIn L a b := by
            have : (stepsDone + 1) * β ^ eIn L a b =
                stepsDone * β ^ eIn L a b + β ^ eIn L a b := by ring
            omega
          have hn_len_2r :
              H_next.length ≤ H_mw.length + 2 * rL L a b β * β ^ eIn L a b :=
            le_trans hn_len_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          if hc_tot : T' * N' < P.totalCost H_next then
            .abort H_next (isWitness_of_not_clean hn_val (le_trans hn_ops_2r hMwOps)
              (le_trans hn_len_2r hMwLen) (Or.inr hc_tot))
          else if hc_mw : dMax N L T' a b β < P.totalCost H_next - P.totalCost H_mw then
            .failed H_next (hpre.trans hn_pre) hn_val hn_pref (by omega) hc_mw
              hn_ops_2r hn_len_2r
          else
            have hmw_le_cur : P.totalCost H_mw ≤ P.totalCost H_cur :=
              totalCost_le_of_prefix P hpre
            have hsubB' :
                (subB + 1) * (21 * T' * nStage N L a b β + 1) ≤
                  P.totalCost H_next - P.totalCost H_mw := by
              have : (subB + 1) * (21 * T' * nStage N L a b β + 1) =
                  subB * (21 * T' * nStage N L a b β + 1) + (21 * T' * nStage N L a b β + 1) := by
                ring
              omega
            runStages ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
              hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
              fuel (stepsDone + 1) (subB + 1) H_next G
              (by omega) (by omega) hG_pos hG_le
              (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
              hsubB' hn_ops_steps hn_len_steps
              hG_head
              (fun i hi => ⟨(hG_pre i hi).1, (hG_pre i hi).2.trans hn_pre⟩)
              hG_mono hG_low hn_heavy

/-- Result of running `COLLAPSE` (`runCollapse`). -/
private inductive CollapseRes {u bCell S L B B_out N' : ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : DecCacheStruct u bCell S (L + 1) B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : DecCacheStruct u bCell S L B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen maxLen s_cur ops_outer : ℕ) (Λ Λ_out : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H_start : List (Batch u)) (X_target : Finset (Fin (2 ^ u))) where
  | abort (H_bad : List (Batch u)) (hw : IsWitness N T' maxLen Λ P H_bad)
  | succeeded (H_mw H_end : List (Batch u)) (v_out : Fin stOut.numCache) (f_end : ℕ)
      (hpre1 : H_start <+: H_mw)
      (hpre2 : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : AllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hf_le : f_end ≤ fMax)
      (hf_cost : f_end * (dMax + 1) ≤ P.totalCost H_end)
      (hops : totalOps H_end ≤ ops_outer + ((s_cur + 1) + f_end) * (2 * r * nStage))
      (hlen : H_end.length ≤ s_cur + ((s_cur + 1) + f_end) * (2 * r * eInLen))
      (hvalid_out : stOut.IsValidState N Λ_out X_target (P.memOf H_mw) v_out)

/-- Structural fuel recursion implementing delete-free `COLLAPSE`. -/
private noncomputable def runCollapse
    {N u bCell wEff C L kC T' a b c lam β B N' : ℕ} {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ih : InductiveClaim L)
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    (hS : 0 < C * N)
    {st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U}
    (hrr : st.IsRootReading)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ))
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (stOut : DecCacheStruct u bCell (C * N) L (bOut N wEff L T' a b β ρ B) (ρ / 3) U)
    (hstOut : ∀ (X : Finset (Fin (2 ^ u))) (Λ' : ℝ), 1 ≤ Λ' →
      ∀ (M : Fin (rL L a b β + 1) → Mem bCell (C * N))
        (v : Fin (rL L a b β + 1) → Fin st.numCache)
        (Xj : Fin (rL L a b β + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N →
        (∑ j : Fin (rL L a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
          dMax N L T' a b β →
        (∀ i j : Fin (rL L a b β + 1), i < j →
          ((st.probeAgree hS (v i) (v j)).card : ℝ) <
            epsBurst L a b β ρ * (U.card : ℝ)) →
        (∀ j : Fin (rL L a b β + 1), X ⊆ Xj j ∧ st.IsValidState N Λ' (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((rL L a b β + 1 : ℕ) : ℝ) * Λ') X (M ⟨0, by omega⟩) vOut)
    (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (s_cur ops_outer : ℕ) (hs_le : s_cur ≤ kOut L a b β) (hops_le : ops_outer ≤ nOut N')
    (H_start : List (Batch u)) (X_target : Finset (Fin (2 ^ u)))
    (hXtarget : X_target ⊆ seqSetState X_init H_start) :
    (fuel f_cur : ℕ) → (H_mw : List (Batch u)) →
    fMax N L a b β N' + 1 ≤ f_cur + fuel →
    f_cur ≤ fMax N L a b β N' →
    H_start <+: H_mw →
    IsValidBatchSeqFrom U X_init H_mw →
    AllPrefixesValid N Λ P H_mw →
    P.totalCost H_mw ≤ T' * N' →
    f_cur * (dMax N L T' a b β + 1) ≤ P.totalCost H_mw →
    totalOps H_mw ≤ ops_outer + (s_cur + f_cur) * (2 * rL L a b β * nStage N L a b β) →
    H_mw.length ≤ s_cur + (s_cur + f_cur) * (2 * rL L a b β * β ^ eIn L a b) →
    CollapseRes stOut N T' (rL L a b β) (dMax N L T' a b β) (fMax N L a b β N')
      (nStage N L a b β) (β ^ eIn L a b) (β ^ eParam (L + 1) a b) s_cur ops_outer
      Λ (((rL L a b β + 1 : ℕ) : ℝ) * Λ) P H_start X_target
  | 0, f_cur, _, hfuel, hf_le, _, _, _, _, _, _, _ => by
      exfalso; omega
  | fuel + 1, f_cur, H_mw, hfuel, hf_le, hpre, hval, hpref, hcost_le, hf_cost, hops, hlen =>
      have hMwOps : totalOps H_mw + 2 * rL L a b β * nStage N L a b β ≤ N' := by
        have hb := dec_ops_budget_delete_free hStep hN'lo
        have hmul : (s_cur + f_cur + 1) * (2 * rL L a b β * nStage N L a b β) ≤
            (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) :=
          Nat.mul_le_mul_right _ (by omega)
        have hadd : (s_cur + f_cur) * (2 * rL L a b β * nStage N L a b β) +
            2 * rL L a b β * nStage N L a b β =
            (s_cur + f_cur + 1) * (2 * rL L a b β * nStage N L a b β) := by ring
        omega
      have hMwLen : H_mw.length + 2 * rL L a b β * β ^ eIn L a b ≤ β ^ eParam (L + 1) a b := by
        have hb := dec_batches_budget_delete_free hStep hN'hi
        have hmul : (s_cur + f_cur + 1) * (2 * rL L a b β * β ^ eIn L a b) ≤
            (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * β ^ eIn L a b) :=
          Nat.mul_le_mul_right _ (by omega)
        have hadd : (s_cur + f_cur) * (2 * rL L a b β * β ^ eIn L a b) +
            2 * rL L a b β * β ^ eIn L a b =
            (s_cur + f_cur + 1) * (2 * rL L a b β * β ^ eIn L a b) := by ring
        omega
      have hinit_heavy : ∃ H_a ∈ [H_mw],
          epsBurst L a b β ρ * (U.card : ℝ) ≤
            ((st.probeAgree hS (P.cacheOf H_mw) (P.cacheOf H_a)).card : ℝ) := by
        refine ⟨H_mw, by simp, ?_⟩
        rw [st.probeAgree_self hS]
        have heps_le : epsBurst L a b β ρ ≤ ρ := by
          have h1 := (dec_epsBurst_bounds hStep hρlo).2.1
          have hρp : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg _)) (st.hActiveCard _)
      match runStages ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
          hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
          (2 * rL L a b β) 0 0 H_mw [H_mw]
          (by omega) (by simp) (by simp) (by simpa using dec_rL_pos hStep)
          List.prefix_rfl hval hpref hcost_le (by omega) (by simp) (by simp) (by simp)
          (fun _ => rfl)
          (fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact ⟨List.prefix_rfl, List.prefix_rfl⟩)
          (fun i j hi hj hij => by simp at hi hj; omega)
          (fun i j hi hj hij => by simp at hi hj; omega)
          hinit_heavy with
      | .abort H_bad hw => .abort H_bad hw
      | .failed H_end he_pre he_val he_pref he_cost_le he_cost_gt he_ops he_len =>
          have hmw_le_end : P.totalCost H_mw ≤ P.totalCost H_end :=
            totalCost_le_of_prefix P he_pre
          have hf_cost' : (f_cur + 1) * (dMax N L T' a b β + 1) ≤ P.totalCost H_end := by
            have : (f_cur + 1) * (dMax N L T' a b β + 1) =
                f_cur * (dMax N L T' a b β + 1) + (dMax N L T' a b β + 1) := by ring
            omega
          have hf_le' : f_cur + 1 ≤ fMax N L a b β N' := by
            unfold fMax
            have hden_pos : 0 < 20 * rL L a b β * nStage N L a b β :=
              Nat.mul_pos (Nat.mul_pos (by omega) (dec_rL_pos hStep)) (dec_nStage_bounds hStep).1
            rw [Nat.le_div_iff_mul_le hden_pos]
            have hT'pos : 0 < T' := by have := hStep.hT'; omega
            have hmul_T : T' * ((f_cur + 1) * (20 * rL L a b β * nStage N L a b β)) ≤ T' * N' := by
              have hd_eq : T' * ((f_cur + 1) * (20 * rL L a b β * nStage N L a b β)) =
                  (f_cur + 1) * dMax N L T' a b β := by unfold dMax; ring
              have hlt : (f_cur + 1) * dMax N L T' a b β ≤
                  (f_cur + 1) * (dMax N L T' a b β + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ _)
              omega
            exact Nat.le_of_mul_le_mul_left hmul_T hT'pos
          have he_ops' :
              totalOps H_end ≤
                ops_outer + (s_cur + (f_cur + 1)) * (2 * rL L a b β * nStage N L a b β) := by
            have : (s_cur + (f_cur + 1)) * (2 * rL L a b β * nStage N L a b β) =
                (s_cur + f_cur) * (2 * rL L a b β * nStage N L a b β) +
                  2 * rL L a b β * nStage N L a b β := by ring
            omega
          have he_len' :
              H_end.length ≤ s_cur + (s_cur + (f_cur + 1)) * (2 * rL L a b β * β ^ eIn L a b) := by
            have : (s_cur + (f_cur + 1)) * (2 * rL L a b β * β ^ eIn L a b) =
                (s_cur + f_cur) * (2 * rL L a b β * β ^ eIn L a b) +
                  2 * rL L a b β * β ^ eIn L a b := by ring
            omega
          runCollapse ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
            hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
            s_cur ops_outer hs_le hops_le H_start X_target hXtarget
            fuel (f_cur + 1) H_end (by omega) hf_le' (hpre.trans he_pre) he_val he_pref
            he_cost_le hf_cost' he_ops' he_len'
      | .succeeded H_end G he_pre he_val he_pref he_cost_le he_cost_mw he_ops he_len
          hG_len hG_head hG_pre hG_mono hG_low =>
          let M : Fin (rL L a b β + 1) → Mem bCell (C * N) :=
            fun j => P.memOf (G[j.val]'(by omega))
          let v : Fin (rL L a b β + 1) → Fin st.numCache :=
            fun j => P.cacheOf (G[j.val]'(by omega))
          let Xj : Fin (rL L a b β + 1) → Finset (Fin (2 ^ u)) :=
            fun j => seqSetState X_init (G[j.val]'(by omega))
          have hDist :
              (∑ j : Fin (rL L a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
                dMax N L T' a b β := by
            let f : ℕ → ℕ := fun k =>
              if hk : k < G.length then P.totalCost (G[k]'hk) else P.totalCost H_end
            have hterm : ∀ j : Fin (rL L a b β),
                Internal.hammingDist (M j.castSucc) (M j.succ) ≤ f (j.val + 1) - f j.val := by
              intro j
              have h1 : j.val < G.length := by omega
              have h2 : j.val + 1 < G.length := by omega
              dsimp [M, f]
              rw [dite_eq_left h2, dite_eq_left h1]
              exact hammingDist_memOf_of_prefix P he_val (le_trans he_ops hMwOps)
                (hG_mono j.val (j.val + 1) h1 h2 (Nat.lt_succ_self _))
                (hG_pre (j.val + 1) h2).2
            have hmono : ∀ k < rL L a b β, f k ≤ f (k + 1) := by
              intro k hk
              have h1 : k < G.length := by omega
              have h2 : k + 1 < G.length := by omega
              dsimp [f]
              rw [dite_eq_left h1, dite_eq_left h2]
              exact totalCost_le_of_prefix P (hG_mono k (k + 1) h1 h2 (Nat.lt_succ_self _))
            have htel := sum_nat_sub_telescope f hmono
            have hf0 : f 0 = P.totalCost H_mw := by
              dsimp [f]
              rw [dite_eq_left (by omega), hG_head]
            have hfr : f (rL L a b β) ≤ P.totalCost H_end := by
              dsimp [f]
              rw [dite_eq_left (by omega)]
              exact totalCost_le_of_prefix P (hG_pre (rL L a b β) (by omega)).2
            have hsum_le :
                (∑ j : Fin (rL L a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
                  ∑ j : Fin (rL L a b β), (f (j.val + 1) - f j.val) :=
              Finset.sum_le_sum fun j _ => hterm j
            omega
          have hAgree : ∀ i j : Fin (rL L a b β + 1), i < j →
              ((st.probeAgree hS (v i) (v j)).card : ℝ) < epsBurst L a b β ρ * (U.card : ℝ) :=
            fun i j hij => hG_low i.val j.val (by omega) (by omega) hij
          have hValid : ∀ j : Fin (rL L a b β + 1),
              X_target ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j) := by
            intro j
            have hj : j.val < G.length := by omega
            refine ⟨hXtarget.trans (seqSetState_subset_of_prefix X_init
              (hpre.trans (hG_pre j.val hj).1)),
              isValidState_of_prefix hInitValid (hG_pre j.val hj).2 he_pref⟩
          have hM0 : M ⟨0, by omega⟩ = P.memOf H_mw := by
            dsimp [M]
            exact congrArg P.memOf hG_head
          have hBaseDist : Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N := by
            rw [hM0]
            have h1 := hammingDist_memOf_of_prefix P he_val (le_trans he_ops hMwOps)
              (List.nil_prefix (l := H_mw)) he_pre
            change Internal.hammingDist M_init (P.memOf H_mw) ≤ P.totalCost H_mw - 0 at h1
            have h2 : P.totalCost H_mw ≤ P.totalCost H_end := totalCost_le_of_prefix P he_pre
            have h3 : T' * N' ≤ T' * N := Nat.mul_le_mul_left T' hN'hi
            omega
          have hexOut := hstOut X_target Λ hΛlo M v Xj hBaseDist hDist hAgree hValid
          let v_out : Fin stOut.numCache := Classical.choose hexOut
          have hv_out_valid :
              stOut.IsValidState N (((rL L a b β + 1 : ℕ) : ℝ) * Λ) X_target (P.memOf H_mw) v_out := by
            have hspec := Classical.choose_spec hexOut
            exact hM0 ▸ hspec
          have hmw_le_end : P.totalCost H_mw ≤ P.totalCost H_end :=
            totalCost_le_of_prefix P he_pre
          have he_ops' :
              totalOps H_end ≤
                ops_outer + ((s_cur + 1) + f_cur) * (2 * rL L a b β * nStage N L a b β) := by
            have : ((s_cur + 1) + f_cur) * (2 * rL L a b β * nStage N L a b β) =
                (s_cur + f_cur) * (2 * rL L a b β * nStage N L a b β) +
                  2 * rL L a b β * nStage N L a b β := by ring
            omega
          have he_len' :
              H_end.length ≤ s_cur + ((s_cur + 1) + f_cur) * (2 * rL L a b β * β ^ eIn L a b) := by
            have : ((s_cur + 1) + f_cur) * (2 * rL L a b β * β ^ eIn L a b) =
                (s_cur + f_cur) * (2 * rL L a b β * β ^ eIn L a b) +
                  2 * rL L a b β * β ^ eIn L a b := by ring
            omega
          .succeeded H_mw H_end v_out f_cur hpre he_pre he_val he_pref he_cost_le hf_le
            (le_trans hf_cost hmw_le_end) he_ops' he_len' hv_out_valid

/-- State maintained across filtered outer steps in `P_out`. -/
private structure OuterState {u bCell S L B B_out N' : ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : DecCacheStruct u bCell S (L + 1) B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : DecCacheStruct u bCell S L B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen kOut nOut : ℕ) (Λ Λ_out : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init) where
  X_out : Finset (Fin (2 ^ u))
  s_cur : ℕ
  ops_out : ℕ
  prevMw : List (Batch u)
  H_mw : List (Batch u)
  H_end : List (Batch u)
  v_out : Fin stOut.numCache
  f_cur : ℕ
  stepCost : ℕ
  hs_le : s_cur ≤ kOut
  hops_le : ops_out ≤ nOut
  hf_le : f_cur ≤ fMax
  hXsub : X_out ⊆ seqSetState X_init H_end
  hprev_pre : prevMw <+: H_mw
  hmw_pre : H_mw <+: H_end
  hval : IsValidBatchSeqFrom U X_init H_end
  hpref : AllPrefixesValid N Λ P H_end
  hcost_le : P.totalCost H_end ≤ T' * N'
  hstepCost_eq : stepCost = P.totalCost H_mw - P.totalCost prevMw
  hf_cost : f_cur * (dMax + 1) ≤ P.totalCost H_end
  htot_ops : totalOps H_end ≤ ops_out + ((s_cur + 1) + f_cur) * (2 * r * nStage)
  hlen : H_end.length ≤ s_cur + ((s_cur + 1) + f_cur) * (2 * r * eInLen)
  hvalid_out : stOut.IsValidState N Λ_out X_out (P.memOf H_mw) v_out

/-- Result of causal outer simulation via `List.foldl`. -/
private inductive OuterRes {u bCell S L B B_out N' : ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : DecCacheStruct u bCell S (L + 1) B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : DecCacheStruct u bCell S L B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen kOut nOut maxLen : ℕ) (Λ Λ_out : ℝ)
    (P : DecOnlinePlayer st X_init N' M_init v_init) where
  | ok (ost : OuterState stOut N T' r dMax fMax nStage eInLen kOut nOut Λ Λ_out P)
  | abort (H_bad : List (Batch u)) (hw : IsWitness N T' maxLen Λ P H_bad)
  | invalid

/-- Single causal outer simulation step filtering batch `b` against `seqSetState X_init ost.H_end`
and running `runCollapse`. -/
private noncomputable def outerStep
    {N u bCell wEff C L kC T' a b c lam β B N' : ℕ} {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ih : InductiveClaim L)
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    (hS : 0 < C * N)
    {st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U}
    (hrr : st.IsRootReading)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ))
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (stOut : DecCacheStruct u bCell (C * N) L (bOut N wEff L T' a b β ρ B) (ρ / 3) U)
    (hstOut : ∀ (X : Finset (Fin (2 ^ u))) (Λ' : ℝ), 1 ≤ Λ' →
      ∀ (M : Fin (rL L a b β + 1) → Mem bCell (C * N))
        (v : Fin (rL L a b β + 1) → Fin st.numCache)
        (Xj : Fin (rL L a b β + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N →
        (∑ j : Fin (rL L a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
          dMax N L T' a b β →
        (∀ i j : Fin (rL L a b β + 1), i < j →
          ((st.probeAgree hS (v i) (v j)).card : ℝ) <
            epsBurst L a b β ρ * (U.card : ℝ)) →
        (∀ j : Fin (rL L a b β + 1), X ⊆ Xj j ∧ st.IsValidState N Λ' (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((rL L a b β + 1 : ℕ) : ℝ) * Λ') X (M ⟨0, by omega⟩) vOut)
    (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init)
    (res : OuterRes stOut N T' (rL L a b β) (dMax N L T' a b β) (fMax N L a b β N')
      (nStage N L a b β) (β ^ eIn L a b) (kOut L a b β) (nOut N') (β ^ eParam (L + 1) a b)
      Λ (((rL L a b β + 1 : ℕ) : ℝ) * Λ) P)
    (batch : Batch u) :
    OuterRes stOut N T' (rL L a b β) (dMax N L T' a b β) (fMax N L a b β N')
      (nStage N L a b β) (β ^ eIn L a b) (kOut L a b β) (nOut N') (β ^ eParam (L + 1) a b)
      Λ (((rL L a b β + 1 : ℕ) : ℝ) * Λ) P :=
  match res with
  | .abort H_bad hw => .abort H_bad hw
  | .invalid => .invalid
  | .ok ost =>
      if hcond : IsValidBatch U ost.X_out batch ∧
          ost.s_cur + 1 ≤ kOut L a b β ∧
          ost.ops_out + batch.length ≤ nOut N' then
        let X_next := applyBatch ost.X_out batch
        let s_next := ost.s_cur + 1
        let ops_next := ost.ops_out + batch.length
        let bFilt := filterBatch (seqSetState X_init ost.H_end) batch
        let H_start := if bFilt = [] then ost.H_end else ost.H_end ++ [bFilt]
        have hstart_pre : ost.H_end <+: H_start := by
          dsimp [H_start]
          split_ifs
          · exact List.prefix_rfl
          · exact ⟨[bFilt], rfl⟩
        have hstart_val : IsValidBatchSeqFrom U X_init H_start := by
          dsimp [H_start]
          split_ifs with hbf
          · exact ost.hval
          · rw [IsValidBatchSeqFrom_append]
            exact ⟨ost.hval, ⟨filterBatch_valid ost.hXsub hcond.1 hbf, trivial⟩⟩
        have hstart_ops :
            totalOps H_start ≤
              ops_next + (s_next + ost.f_cur) * (2 * rL L a b β * nStage N L a b β) := by
          dsimp [H_start, ops_next, s_next]
          split_ifs
          · have := ost.htot_ops; omega
          · rw [totalOps_append]
            simp only [totalOps_cons, totalOps_nil, add_zero]
            have hfl : bFilt.length ≤ batch.length :=
              filterBatch_length_le (seqSetState X_init ost.H_end) batch
            have := ost.htot_ops
            omega
        have hstart_len :
            H_start.length ≤ s_next + (s_next + ost.f_cur) * (2 * rL L a b β * β ^ eIn L a b) := by
          dsimp [H_start, s_next]
          split_ifs
          · have := ost.hlen; omega
          · rw [List.length_append, List.length_singleton]
            have := ost.hlen
            omega
        have hstart_ops_N' : totalOps H_start ≤ N' := by
          have hb := dec_ops_budget_delete_free hStep hN'lo
          have hmul : (s_next + ost.f_cur) * (2 * rL L a b β * nStage N L a b β) ≤
              (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * nStage N L a b β) :=
            Nat.mul_le_mul_right _ (by have := ost.hf_le; have := hcond.2.1; omega)
          have := hcond.2.2
          omega
        have hstart_len_max : H_start.length ≤ β ^ eParam (L + 1) a b := by
          have hb := dec_batches_budget_delete_free hStep hN'hi
          have hmul : (s_next + ost.f_cur) * (2 * rL L a b β * β ^ eIn L a b) ≤
              (kOut L a b β + fMax N L a b β N' + 1) * (2 * rL L a b β * β ^ eIn L a b) :=
            Nat.mul_le_mul_right _ (by have := ost.hf_le; have := hcond.2.1; omega)
          have := hcond.2.1
          omega
        have hXnext_sub : X_next ⊆ seqSetState X_init H_start := by
          have hsup := applyBatch_filterBatch_supset ost.hXsub batch
          dsimp [H_start, X_next]
          split_ifs with hbf
          · simpa [bFilt, hbf, applyBatch] using hsup
          · rw [seqSetState_append]
            simpa [bFilt] using hsup
        if hclean : AllPrefixesValid N Λ P H_start ∧ P.totalCost H_start ≤ T' * N' then
          have hf_cost_start : ost.f_cur * (dMax N L T' a b β + 1) ≤ P.totalCost H_start :=
            le_trans ost.hf_cost (totalCost_le_of_prefix P hstart_pre)
          match runCollapse ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
              hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
              s_next ops_next hcond.2.1 hcond.2.2 H_start X_next hXnext_sub
              (fMax N L a b β N' + 1 - ost.f_cur) ost.f_cur H_start
              (by omega) ost.hf_le List.prefix_rfl hstart_val hclean.1 hclean.2
              hf_cost_start hstart_ops hstart_len with
          | .abort H_bad hw => .abort H_bad hw
          | .succeeded H_mw' H_end' v_out' f_end' hpre1 hpre2 hval' hpref' hcost_le'
              hf_le' hf_cost' hops' hlen' hvalid_out' =>
              .ok {
                X_out := X_next
                s_cur := s_next
                ops_out := ops_next
                prevMw := ost.H_mw
                H_mw := H_mw'
                H_end := H_end'
                v_out := v_out'
                f_cur := f_end'
                stepCost := P.totalCost H_mw' - P.totalCost ost.H_mw
                hs_le := hcond.2.1
                hops_le := hcond.2.2
                hf_le := hf_le'
                hXsub := hXnext_sub.trans
                  (seqSetState_subset_of_prefix X_init (hpre1.trans hpre2))
                hprev_pre := ost.hmw_pre.trans (hstart_pre.trans hpre1)
                hmw_pre := hpre2
                hval := hval'
                hpref := hpref'
                hcost_le := hcost_le'
                hstepCost_eq := rfl
                hf_cost := hf_cost'
                htot_ops := hops'
                hlen := hlen'
                hvalid_out := hvalid_out'
              }
        else
          have hbad : ¬ AllPrefixesValid N Λ P H_start ∨ T' * N' < P.totalCost H_start := by
            by_cases hp : AllPrefixesValid N Λ P H_start
            · right; exact Nat.lt_of_not_ge (fun hle => hclean ⟨hp, hle⟩)
            · exact Or.inl hp
          .abort H_start (isWitness_of_not_clean hstart_val hstart_ops_N' hstart_len_max hbad)
      else
        .invalid

private lemma inductive_step_rootReading
    {L : ℕ} (ih : InductiveClaim L)
    {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
    (hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell (C * N) (L + 1) B ρ U)
    (hrr : st.IsRootReading)
    (N' : ℕ) (Λ : ℝ)
    (_hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (L + 1) a b)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
    (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : DecOnlinePlayer st X_init N' M_init v_init) :
    ∃ H : List (Batch u),
      IsValidBatchSeq U X_init N' H ∧
      H.length ≤ β ^ eParam (L + 1) a b ∧
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
          ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
              (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
       T' * N' < P.totalCost H) := by
  have hS : 0 < C * N := Nat.mul_pos (by have := hStep.hC; omega) (by have := hStep.hN; omega)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
  -- Step 1: Extract first-probe hitting pairs `(hitQ v, hitU v)` via Lemma 8.1.
  have hL32 : ∀ v₀ : Fin st.numCache,
      ∃ (Q : Finset (Fin (C * N))) (U' : Finset (Fin (2 ^ u))),
        Q.card ≤ (wEff + 1) * sBurst N L a b β ∧
        U' ⊆ st.active v₀ ∧
        (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ (U'.card : ℝ) ∧
        (U'.card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ∧
        (∀ x ∈ U', st.a1 hS v₀ x ∈ Q) ∧
        (∀ v : Fin st.numCache,
          epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
          epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
            (((U' ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q)).card : ℝ)) := by
    intro v₀
    obtain ⟨heps_pos, heps_le, _⟩ := dec_epsBurst_bounds hStep hρlo
    obtain ⟨hs_pos, _, hs_le, _⟩ := dec_sBurst_bounds hStep
    exact dec_dyadic_first_probe_hitting hStep.hw24 hS st v₀ (epsBurst L a b β ρ)
      heps_pos heps_le hρhi (dec_lemma81_4S_le hStep hρlo)
      (sBurst N L a b β) hs_pos hs_le
      (dec_lemma81_s_hyp hStep hB hρlo)
      (dec_lemma81_uTarget_hyp hStep hB hρlo hU)
  let hitQ : Fin st.numCache → Finset (Fin (C * N)) := fun v => Classical.choose (hL32 v)
  let hitU : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => Classical.choose (Classical.choose_spec (hL32 v))
  have hHit_spec := fun v => Classical.choose_spec (Classical.choose_spec (hL32 v))
  have hHitQ_card : ∀ v, (hitQ v).card ≤ (wEff + 1) * sBurst N L a b β := fun v => (hHit_spec v).1
  have hHitU_sub : ∀ v, hitU v ⊆ st.active v := fun v => (hHit_spec v).2.1
  have hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ) :=
    fun v => (hHit_spec v).2.2.1
  have hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤ 2 * ((wEff + 1 : ℕ) : ℝ) * decUTarget N wEff C L a b β ρ (U.card : ℝ) :=
    fun v => (hHit_spec v).2.2.2.1
  have hHit_heavy : ∀ v₀ v,
      epsBurst L a b β ρ * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
      epsBurst L a b β ρ / (128 * (wEff : ℝ)) * decUTarget N wEff C L a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => st.a1 hS v x ∈ hitQ v₀)).card : ℝ) :=
    fun v₀ => (hHit_spec v₀).2.2.2.2.2
  -- Step 2: Construct outer collapsed depth-`L` structure `stOut` via Lemma 8.2.
  obtain ⟨hCN_le, hB_le, hr_le, hTN_le, hdMax_le, hp1_hi, hr1, hTN1, hdMax1⟩ :=
    dec_lemma82_hyps hStep hB hρlo
  obtain ⟨stOutRaw, hstOut⟩ :=
    dec_probe1_resolution_delta_collapse (N := N) hStep.hw24 hStep.hbCell_le hS hCN_le
      (Nat.succ_pos L) hρpos hρhi st hrr
      hB_le M_init (rL L a b β) (T' * N) (dMax N L T' a b β) hr1 hr_le hTN1 hTN_le
      hdMax1 hdMax_le hp1_hi
  let stOut : DecCacheStruct u bCell (C * N) L (bOut N wEff L T' a b β ρ B) (ρ / 3) U := stOutRaw
  -- Step 3: Initial collapse `COLLAPSE_0` from `H_start = []`.
  match runCollapse ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
      hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
      0 0 (Nat.zero_le _) (Nat.zero_le _) [] X_init (Finset.Subset.refl X_init)
      (fMax N L a b β N' + 1) 0 []
      (by omega) (Nat.zero_le _) List.prefix_rfl trivial (allPrefixesValid_nil N Λ P)
      (by simp) (by simp) (by simp) (by simp) with
  | .abort H_bad hw => exact ⟨H_bad, isWitness_to_goal hw⟩
  | .succeeded H_mw0 H_end0 v_out0 f_0 _ hpre0 hval0 hpref0 hcost0 hf0_le hf0_cost
      hops0 hlen0 hvalid0 =>
      let initState : OuterState stOut N T' (rL L a b β) (dMax N L T' a b β) (fMax N L a b β N')
          (nStage N L a b β) (β ^ eIn L a b) (kOut L a b β) (nOut N')
          Λ (((rL L a b β + 1 : ℕ) : ℝ) * Λ) P := {
        X_out := X_init
        s_cur := 0
        ops_out := 0
        prevMw := H_mw0
        H_mw := H_mw0
        H_end := H_end0
        v_out := v_out0
        f_cur := f_0
        stepCost := 0
        hs_le := Nat.zero_le _
        hops_le := Nat.zero_le _
        hf_le := hf0_le
        hXsub := subset_seqSetState X_init H_end0
        hprev_pre := List.prefix_rfl
        hmw_pre := hpre0
        hval := hval0
        hpref := hpref0
        hcost_le := hcost0
        hstepCost_eq := by simp
        hf_cost := hf0_cost
        htot_ops := hops0
        hlen := hlen0
        hvalid_out := hvalid0
      }
      let fStep := outerStep ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
        hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
      let simOuter : List (Batch u) →
          OuterRes stOut N T' (rL L a b β) (dMax N L T' a b β) (fMax N L a b β N')
            (nStage N L a b β) (β ^ eIn L a b) (kOut L a b β) (nOut N') (β ^ eParam (L + 1) a b)
            Λ (((rL L a b β + 1 : ℕ) : ℝ) * Λ) P :=
        fun H_out => H_out.foldl fStep (.ok initState)
      have hsim_take_succ : ∀ (H_out : List (Batch u)) (j : ℕ) (hj : j < H_out.length),
          simOuter (H_out.take (j + 1)) = fStep (simOuter (H_out.take j)) (H_out[j]'hj) := by
        intro H_out j hj
        dsimp [simOuter]
        rw [List.take_succ_eq_append_getElem hj, List.foldl_concat]
      have hfStep_ok : ∀ r batch ost_next,
          fStep r batch = .ok ost_next →
          ∃ ost_prev, r = .ok ost_prev ∧ ost_next.prevMw = ost_prev.H_mw ∧
            ost_next.X_out = applyBatch ost_prev.X_out batch ∧
            ost_next.s_cur = ost_prev.s_cur + 1 ∧
            ost_next.ops_out = ost_prev.ops_out + batch.length := by
        intro r batch ost_next h
        cases r with
        | abort _ _ => simp [fStep, outerStep] at h
        | invalid => simp [fStep, outerStep] at h
        | ok ost_prev =>
            refine ⟨ost_prev, rfl, ?_⟩
            dsimp [fStep, outerStep] at h
            by_cases hcond : IsValidBatch U ost_prev.X_out batch ∧
                ost_prev.s_cur + 1 ≤ kOut L a b β ∧
                ost_prev.ops_out + batch.length ≤ nOut N'
            · rw [dite_eq_left hcond] at h
              by_cases hclean :
                  AllPrefixesValid N Λ P
                    (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                     then ost_prev.H_end
                     else ost_prev.H_end ++ [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ∧
                  P.totalCost
                    (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                     then ost_prev.H_end
                     else ost_prev.H_end ++ [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ≤
                    T' * N'
              · rw [dite_eq_left hclean] at h
                cases hrun : runCollapse ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo
                    hHitU_hi hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit
                    hInitValid P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                | abort _ _ => rw [hrun] at h; cases h
                | succeeded _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    rw [hrun] at h; cases h
                    exact ⟨rfl, rfl, rfl, rfl⟩
              · rw [dite_eq_right hclean] at h; cases h
            · rw [dite_eq_right hcond] at h; cases h
      have hsim_valid_not_invalid : ∀ H_out : List (Batch u),
          IsValidBatchSeqFrom U X_init H_out →
          totalOps H_out ≤ nOut N' →
          H_out.length ≤ kOut L a b β →
          (∃ H_bad, ∃ hwb : IsWitness N T' (β ^ eParam (L + 1) a b) Λ P H_bad,
            simOuter H_out = .abort H_bad hwb) ∨
          ∃ ost, simOuter H_out = .ok ost ∧
            ost.X_out = seqSetState X_init H_out ∧
            ost.s_cur = H_out.length ∧
            ost.ops_out = totalOps H_out := by
        intro H_out
        induction H_out using List.reverseRecOn with
        | nil =>
            intro _ _ _
            exact Or.inr ⟨initState, rfl, rfl, rfl, rfl⟩
        | append_singleton xs batch ih_xs =>
            intro hval hops hlen
            rw [IsValidBatchSeqFrom_append] at hval
            rw [totalOps_append] at hops
            simp only [totalOps_cons, totalOps_nil, add_zero] at hops
            rw [List.length_append, List.length_singleton] at hlen
            have hsim_eq : simOuter (xs ++ [batch]) = fStep (simOuter xs) batch := by
              dsimp [simOuter]
              exact List.foldl_concat _ _ _ _
            rcases ih_xs hval.1 (by omega) (by omega) with ⟨H_bad, hwb, hsim_ab⟩ |
                ⟨ost_prev, hsim_ok, hXeq, hseq, hopseq⟩
            · left
              refine ⟨H_bad, hwb, ?_⟩
              rw [hsim_eq, hsim_ab]
              rfl
            · have hcond : IsValidBatch U ost_prev.X_out batch ∧
                  ost_prev.s_cur + 1 ≤ kOut L a b β ∧
                  ost_prev.ops_out + batch.length ≤ nOut N' := by
                rw [hXeq, hseq, hopseq]
                exact ⟨hval.2.1, hlen, hops⟩
              cases hres : fStep (.ok ost_prev) batch with
              | ok ost_next =>
                  obtain ⟨ost_prev', hprev_eq, _, hXn, hsn, hopsn⟩ :=
                    hfStep_ok (.ok ost_prev) batch ost_next hres
                  cases hprev_eq
                  right
                  refine ⟨ost_next, by rw [hsim_eq, hsim_ok, hres], ?_, ?_, ?_⟩
                  · rw [hXn, hXeq, seqSetState_append]; rfl
                  · rw [hsn, hseq, List.length_append, List.length_singleton]
                  · rw [hopsn, hopseq, totalOps_append]; simp
              | abort H_bad hwb =>
                  left
                  exact ⟨H_bad, hwb, by rw [hsim_eq, hsim_ok, hres]⟩
              | invalid =>
                  exfalso
                  dsimp [fStep, outerStep] at hres
                  rw [dite_eq_left hcond] at hres
                  by_cases hclean :
                      AllPrefixesValid N Λ P
                        (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                         then ost_prev.H_end
                         else ost_prev.H_end ++
                           [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ∧
                      P.totalCost
                        (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                         then ost_prev.H_end
                         else ost_prev.H_end ++
                           [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ≤
                        T' * N'
                  · rw [dite_eq_left hclean] at hres
                    cases hrun : runCollapse ih hStep hS hrr hitQ hitU hHitQ_card hHitU_sub
                        hHitU_lo hHitU_hi hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi
                        hU hXinit hInitValid P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                    | abort _ _ => rw [hrun] at hres; cases hres
                    | succeeded _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hrun] at hres; cases hres
                  · rw [dite_eq_right hclean] at hres; cases hres
      -- Construct outer player `P_out`.
      let M_out0 := P.memOf H_mw0
      let P_out : DecOnlinePlayer stOut X_init (nOut N') M_out0 v_out0 := {
        step := fun H_pref =>
          match simOuter H_pref with
          | .ok ost => (P.memOf ost.H_mw, ost.v_out, ost.stepCost)
          | _ => (M_out0, v_out0, C * N)
        hStepDist := fun H_out _ i hi1 hi2 => by
          have hj_lt : i - 1 < H_out.length := by omega
          have hi_eq : i = (i - 1) + 1 := by omega
          cases hcur : simOuter (H_out.take i) with
          | abort _ _ => exact Internal.hammingDist_le_card _ _
          | invalid => exact Internal.hammingDist_le_card _ _
          | ok ost_next =>
              have hstep_eq :
                  fStep (simOuter (H_out.take (i - 1))) (H_out[i - 1]'hj_lt) = .ok ost_next := by
                have := hsim_take_succ H_out (i - 1) hj_lt
                rw [← hi_eq] at this
                rwa [← this]
              obtain ⟨ost_prev, hprev_ok, hprev_mw, _, _, _⟩ :=
                hfStep_ok _ _ ost_next hstep_eq
              have hMprev :
                  (if i = 1 then M_out0
                   else (match simOuter (H_out.take (i - 1)) with
                     | .ok ost => (P.memOf ost.H_mw, ost.v_out, ost.stepCost)
                     | _ => (M_out0, v_out0, C * N)).1) =
                    P.memOf ost_next.prevMw := by
                by_cases h1 : i = 1
                · subst h1
                  simp only [Nat.sub_self, List.take_zero] at hprev_ok
                  have heq : initState = ost_prev := OuterRes.ok.inj hprev_ok
                  rw [ite_eq_left rfl, hprev_mw, ← heq]
                · rw [ite_eq_right h1, hprev_ok, hprev_mw]
              dsimp only
              rw [hMprev, ost_next.hstepCost_eq]
              have hops_end : totalOps ost_next.H_end ≤ N' := by
                have hb := dec_ops_budget_delete_free hStep hN'lo
                have hmul :
                    ((ost_next.s_cur + 1) + ost_next.f_cur) *
                        (2 * rL L a b β * nStage N L a b β) ≤
                      (kOut L a b β + fMax N L a b β N' + 1) *
                        (2 * rL L a b β * nStage N L a b β) :=
                  Nat.mul_le_mul_right _ (by have := ost_next.hs_le; have := ost_next.hf_le; omega)
                have := ost_next.htot_ops
                have := ost_next.hops_le
                omega
              exact hammingDist_memOf_of_prefix P ost_next.hval hops_end
                ost_next.hprev_pre ost_next.hmw_pre
      }
      -- Apply the depth-`L` IH to `(stOut, P_out)`.
      obtain ⟨hnOut_lo, hnOut_hi, hnOut_cost, hnOut_pos⟩ := dec_nOut_bounds hStep hN'lo hN'hi
      obtain ⟨hρOut_lo, hΛOut_hi, hbOut_le⟩ := dec_sOut_params hStep hρlo hΛhi hB
      have hΛOut_lo : 1 ≤ ((rL L a b β + 1 : ℕ) : ℝ) * Λ := by
        have hr1R : (1 : ℝ) ≤ ((rL L a b β + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ rL L a b β + 1 by omega)
        nlinarith
      have hXinit_out : X_init.card + nOut N' ≤ N := by
        have : nOut N' ≤ N' := Nat.div_le_self N' 2
        omega
      obtain ⟨H_out, hHout_val, hHout_len, hHout_win⟩ :=
        ih (kC := kC) (Λ₀ := Λ₀) hStep.hN hStep.hC (by have := hStep.hT'; omega)
          hStep.hβ1 hStep.hw24 hStep.hbCell_le hStep.hlogS_le hStep.hβwEff (dec_hβT_out hStep)
          hStep.hΛ₀ (dec_hβN_out hStep) (dec_hβU_out hStep)
          stOut (nOut N') (((rL L a b β + 1 : ℕ) : ℝ) * Λ)
          hnOut_pos hnOut_lo hnOut_hi hρOut_lo (by linarith) hbOut_le
          hΛOut_lo hΛOut_hi hU X_init hXinit_out M_out0 v_out0 hvalid0 P_out
      rcases hsim_valid_not_invalid H_out hHout_val.2.2 hHout_val.2.1 hHout_len with
        ⟨H_bad, hwb, _⟩ | ⟨ost_final, hsim_final, _, _, _⟩
      · exact ⟨H_bad, isWitness_to_goal hwb⟩
      · exfalso
        -- If `simOuter H_out = .ok ost_final`, every prefix `H_out.take k` is also `.ok`,
        -- preserving `stOut`-validity and telescoping `P_out.totalCost`.
        have hpref_ok : ∀ k ≤ H_out.length,
            ∃ ost_k, simOuter (H_out.take k) = .ok ost_k ∧
              ost_k.X_out = seqSetState X_init (H_out.take k) ∧
              P.totalCost H_mw0 + P_out.totalCost (H_out.take k) = P.totalCost ost_k.H_mw := by
          have hdown : ∀ k ≤ H_out.length, ∃ ost_k, simOuter (H_out.take k) = .ok ost_k := by
            intro k hk
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
            induction d generalizing k with
            | zero =>
                have hk_eq : k = H_out.length := by omega
                subst hk_eq
                rw [List.take_length]
                exact ⟨ost_final, hsim_final⟩
            | succ m ihm =>
                obtain ⟨ost_s, host_s⟩ := ihm (k + 1) (by omega) (by omega)
                rw [hsim_take_succ H_out k (by omega)] at host_s
                obtain ⟨ost_k, host_k, _, _, _, _⟩ := hfStep_ok _ _ ost_s host_s
                exact ⟨ost_k, host_k⟩
          intro k hk
          induction k with
          | zero =>
              refine ⟨initState, rfl, rfl, by simp [initState]⟩
          | succ m ihm =>
              obtain ⟨ost_m, host_m, hXm, hcostm⟩ := ihm (by omega)
              obtain ⟨ost_s, host_s⟩ := hdown (m + 1) hk
              have hstep_eq : fStep (.ok ost_m) (H_out[m]'(by omega)) = .ok ost_s := by
                have := hsim_take_succ H_out m (by omega)
                rw [host_m, host_s] at this
                exact this.symm
              obtain ⟨ost_m', hmeq, hprev_mw, hXs, _, _⟩ := hfStep_ok _ _ ost_s hstep_eq
              cases hmeq
              have hcost_succ : P_out.totalCost (H_out.take (m + 1)) =
                  P_out.totalCost (H_out.take m) + ost_s.stepCost := by
                rw [List.take_succ_eq_append_getElem (by omega), P_out.totalCost_snoc]
                congr 1
                rw [← List.take_succ_eq_append_getElem (by omega)]
                dsimp [P_out]
                rw [host_s]
              have hmono : P.totalCost ost_m.H_mw ≤ P.totalCost ost_s.H_mw := by
                rw [← hprev_mw]
                exact totalCost_le_of_prefix P ost_s.hprev_pre
              refine ⟨ost_s, host_s, ?_, ?_⟩
              · rw [List.take_succ_eq_append_getElem (by omega), seqSetState_append, ← hXm, hXs]
                rfl
              · have hsc := ost_s.hstepCost_eq
                rw [hprev_mw] at hsc
                omega
        rcases hHout_win with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
        · obtain ⟨ost_i, host_i, hXi, _⟩ := hpref_ok i hi2
          have hne_i : H_out.take i ≠ [] := by
            intro h0
            have := congrArg List.length h0
            rw [List.length_take_of_le hi2, List.length_nil] at this
            omega
          have hmem_i : P_out.memOf (H_out.take i) = P.memOf ost_i.H_mw := by
            dsimp [DecOnlinePlayer.memOf, P_out]
            rw [ite_eq_right hne_i, host_i]
          have hcache_i : P_out.cacheOf (H_out.take i) = ost_i.v_out := by
            dsimp [DecOnlinePlayer.cacheOf, P_out]
            rw [ite_eq_right hne_i, host_i]
          apply hnv
          rw [hmem_i, hcache_i, ← hXi]
          exact ost_i.hvalid_out
        · obtain ⟨ost_f, host_f, _, hcostf⟩ := hpref_ok H_out.length le_rfl
          rw [List.take_length] at hcostf
          have hmw_le_end : P.totalCost ost_f.H_mw ≤ P.totalCost ost_f.H_end :=
            totalCost_le_of_prefix P ost_f.hmw_pre
          have hle_TN' : P_out.totalCost H_out ≤ T' * N' := by
            have := ost_f.hcost_le
            omega
          omega

end InductiveStep

/-! ## 4. Main Theorem: Theorem 4.1 (`dec_inductive_depth_lower_bound`) -/

set_option linter.unusedVariables false in
/-- **Decoupled Delete-Free Base-`β` Inductive Depth Lower Bound (Proposition 8.1(1)).** -/
theorem dec_inductive_depth_lower_bound
    (L : ℕ) :
    ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
      (hN : 16 ≤ N)
      (hC : 1 ≤ C)
      (hT' : 1 ≤ T')
      (hβ1 : 1000000 ≤ β)
      (hw24 : 24 ≤ wEff)
      (hbCell_le : bCell ≤ wEff)
      (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
      (hβwEff : wEff ≤ β)
      (hβT : 1000000 * 21 ^ L * T' ≤ β)
      (hΛ₀ : 1 ≤ Λ₀)
      (hβN : β ^ eMax L a b c lam ≤ N)
      (hβU : (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ * (β : ℝ) ^ eMax L a b c lam ≤ (2 : ℝ) ^ u)
      {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
      (st : DecCacheStruct u bCell (C * N) L B ρ U)
      (N' : ℕ) (Λ : ℝ)
      (hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
      (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
      (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L a b)
      (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
      (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
      (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
      (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
      (hInitValid : st.IsValidState N Λ X_init M_init v_init)
      (P : DecOnlinePlayer st X_init N' M_init v_init),
      ∃ H : List (Batch u),
        IsValidBatchSeq U X_init N' H ∧
        H.length ≤ β ^ eParam L a b ∧
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
            ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
                (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
         T' * N' < P.totalCost H) := by
  change InductiveClaim L
  induction L with
  | zero => exact base_case_zero
  | succ L ih =>
      intro N u bCell wEff C kC T' a b c lam β Λ₀ hN hC hT' hβ1 hw24 hbCell_le hlogS_le hβwEff
        hβT hΛ₀ hβN hβU B ρ U st N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
        X_init hXinit M_init v_init hInitValid P
      have hStep : DecStepHyp N u bCell wEff C L kC T' a b c lam β Λ₀ :=
        ⟨hN, hC, hT', hβ1, hw24, hbCell_le, hlogS_le, hβwEff, hβT, hΛ₀, hβN, hβU⟩
      have hS : 0 < C * N := Nat.mul_pos (by omega) (by omega)
      let stPad := st.padRoot hS (Nat.succ_pos L)
      let PPad : DecOnlinePlayer stPad X_init N' M_init v_init := ⟨P.step, P.hStepDist⟩
      have hInitPad : stPad.IsValidState N Λ X_init M_init v_init :=
        (st.padRoot_isValidState_iff hS (Nat.succ_pos L) N Λ X_init M_init v_init).mpr hInitValid
      obtain ⟨H, hval, hlen, hwin⟩ :=
        inductive_step_rootReading ih hStep stPad
          (st.padRoot_isRootReading hS (Nat.succ_pos L))
          N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
          X_init hXinit M_init v_init hInitPad PPad
      refine ⟨H, hval, hlen, ?_⟩
      rcases hwin with ⟨i, hi1, hi2, hnv⟩ | hcost
      · left
        refine ⟨i, hi1, hi2, ?_⟩
        intro hv
        exact hnv ((st.padRoot_isValidState_iff hS (Nat.succ_pos L) N Λ _ _ _).mpr hv)
      · exact Or.inr hcost

end CellProbeMembership.Decoupled
