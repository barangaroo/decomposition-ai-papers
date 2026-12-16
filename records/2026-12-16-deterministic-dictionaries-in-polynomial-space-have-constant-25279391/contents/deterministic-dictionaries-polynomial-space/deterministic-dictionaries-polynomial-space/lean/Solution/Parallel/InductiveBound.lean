import Solution.Prelims
import Solution.CleanState
import Solution.Parallel.Defs
import Solution.Parallel.Params
import Solution.Parallel.FirstProbe
import Solution.Parallel.DepthCollapse

/-!
# Proposition 10.1(1): Parallel Inductive Round-Profile Lower Bound (`Solution.Parallel.InductiveBound`)

Proves the delete-free, base-`β` inductive lower bound on `ParCacheStruct` for arbitrary
round-width profiles `ws : List ℕ` by structural induction on `ws` with inner `Nat` induction
on the head width:
- **`ws = []`:** hypergeometric hitting-set union bound yielding a single batch `[Y.toList]`.
- **`ws = 0 :: rest`:** `ParCacheStruct.collapseZeroHead` with zero parameter loss.
- **`ws = (w₁ + 1) :: rest`:** root padding (`padRoot`), Lemma 10.1 (`par_dyadic_first_probe_hitting`),
  inner pinning (`ParROTree.pinRound1` dropping `(w₁ + 1) :: rest → w₁ :: rest`), and Lemma 10.2
  (`par_direct_round_delta_collapse` collapsing the entire first parallel round `(w₁ + 1) :: rest → rest`).
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled
open scoped Classical

/-! ## 1. Prefix, Cost, and Witness Helpers -/

section PrefixHelpers

variable {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
  {st : ParCacheStruct u bCell S ws B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}

private lemma memOf_snoc (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch u)) (b : Batch u) :
    P.memOf (H ++ [b]) = (P.step H (P.memOf H, P.cacheOf H) b).1 := by
  simp only [ParOnlinePlayer.memOf, ParOnlinePlayer.cacheOf, ParOnlinePlayer.run_snoc]

private lemma cacheOf_snoc (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch u)) (b : Batch u) :
    P.cacheOf (H ++ [b]) = (P.step H (P.memOf H, P.cacheOf H) b).2 := by
  simp only [ParOnlinePlayer.memOf, ParOnlinePlayer.cacheOf, ParOnlinePlayer.run_snoc]

private lemma totalCost_le_of_prefix (P : ParOnlinePlayer st X_init N' M_init v_init)
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) :
    P.totalCost H₁ ≤ P.totalCost H₂ := by
  rcases hpre with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
      rw [← List.append_assoc, P.totalCost_snoc]
      omega

private lemma hammingDist_memOf_of_prefix (P : ParOnlinePlayer st X_init N' M_init v_init)
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) :
    Internal.hammingDist (P.memOf H₁) (P.memOf H₂) ≤ P.totalCost H₂ - P.totalCost H₁ := by
  rcases hpre with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp [Internal.hammingDist_self]
  | append_singleton xs b ih =>
      rw [← List.append_assoc, P.totalCost_snoc]
      have htri := Internal.hammingDist_triangle (P.memOf H₁) (P.memOf (H₁ ++ xs))
        (P.memOf (H₁ ++ xs ++ [b]))
      have hle : P.totalCost H₁ ≤ P.totalCost (H₁ ++ xs) :=
        totalCost_le_of_prefix P ⟨xs, rfl⟩
      omega

private def ParAllPrefixesValid (N : ℕ) (Λ : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
    st.IsValidState N Λ (seqSetState X_init (H.take i))
      (P.memOf (H.take i)) (P.cacheOf (H.take i))

private def ParIsWitness (N T' maxLen : ℕ) (Λ : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Prop :=
  IsValidBatchSeq U X_init N' H ∧
  H.length ≤ maxLen ∧
  (¬ ParAllPrefixesValid N Λ P H ∨ T' * N' < P.totalCost H)

private lemma parAllPrefixesValid_nil (N : ℕ) (Λ : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init) :
    ParAllPrefixesValid N Λ P [] := by
  intro i hi1 hi2; simp at hi2; omega

private lemma parIsValidState_of_prefix {N : ℕ} {Λ : ℝ}
    {P : ParOnlinePlayer st X_init N' M_init v_init}
    (hInit : st.IsValidState N Λ X_init M_init v_init)
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) (hval : ParAllPrefixesValid N Λ P H₂) :
    st.IsValidState N Λ (seqSetState X_init H₁) (P.memOf H₁) (P.cacheOf H₁) := by
  rcases hpre with ⟨t, rfl⟩
  cases hlen : H₁.length with
  | zero =>
      have hnil : H₁ = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simpa [ParOnlinePlayer.memOf_nil, ParOnlinePlayer.cacheOf_nil] using hInit
  | succ k =>
      have hi1 : 1 ≤ H₁.length := by omega
      have hi2 : H₁.length ≤ (H₁ ++ t).length := by simp
      have htake : (H₁ ++ t).take H₁.length = H₁ := List.take_left
      have hv := hval H₁.length hi1 hi2
      rwa [htake] at hv

private lemma parIsValidState_end {N : ℕ} {Λ : ℝ}
    {P : ParOnlinePlayer st X_init N' M_init v_init}
    (hInit : st.IsValidState N Λ X_init M_init v_init)
    {H : List (Batch u)} (hval : ParAllPrefixesValid N Λ P H) :
    st.IsValidState N Λ (seqSetState X_init H) (P.memOf H) (P.cacheOf H) :=
  parIsValidState_of_prefix hInit List.prefix_rfl hval

private lemma parAllPrefixesValid_append {N : ℕ} {Λ : ℝ}
    {P : ParOnlinePlayer st X_init N' M_init v_init}
    {H₁ H₂ : List (Batch u)}
    (h1 : ParAllPrefixesValid N Λ P H₁)
    (h2 : ∀ j : ℕ, 1 ≤ j → j ≤ H₂.length →
      st.IsValidState N Λ (seqSetState X_init (H₁ ++ H₂.take j))
        (P.memOf (H₁ ++ H₂.take j)) (P.cacheOf (H₁ ++ H₂.take j))) :
    ParAllPrefixesValid N Λ P (H₁ ++ H₂) := by
  intro i hi1 hi2
  by_cases hle : i ≤ H₁.length
  · rw [List.take_append_of_le_length hle]; exact h1 i hi1 hle
  · have hj1 : 1 ≤ i - H₁.length := by omega
    have hj2 : i - H₁.length ≤ H₂.length := by simp at hi2; omega
    have htake : (H₁ ++ H₂).take i = H₁ ++ H₂.take (i - H₁.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake]; exact h2 (i - H₁.length) hj1 hj2

private lemma seqSetState_subset_of_prefix (X : Finset (Fin (2 ^ u)))
    {H₁ H₂ : List (Batch u)} (hpre : H₁ <+: H₂) :
    seqSetState X H₁ ⊆ seqSetState X H₂ := by
  rcases hpre with ⟨t, rfl⟩
  rw [seqSetState_append]
  exact subset_seqSetState _ t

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
      rw [hk]; omega

private lemma parIsWitness_of_not_clean {N T' maxLen : ℕ} {Λ : ℝ}
    {P : ParOnlinePlayer st X_init N' M_init v_init}
    {H : List (Batch u)}
    (hval : IsValidBatchSeqFrom U X_init H) (hops : totalOps H ≤ N')
    (hlen : H.length ≤ maxLen)
    (hbad : ¬ ParAllPrefixesValid N Λ P H ∨ T' * N' < P.totalCost H) :
    ParIsWitness N T' maxLen Λ P H := by
  have hne : H ≠ [] := by
    intro hnil; subst hnil
    rcases hbad with h1 | h2
    · exact h1 (parAllPrefixesValid_nil N Λ P)
    · simp [ParOnlinePlayer.totalCost_nil] at h2
  exact ⟨⟨hne, hops, hval⟩, hlen, hbad⟩

private lemma parIsWitness_to_goal {N T' maxLen : ℕ} {Λ : ℝ}
    {P : ParOnlinePlayer st X_init N' M_init v_init}
    {H : List (Batch u)} (hw : ParIsWitness N T' maxLen Λ P H) :
    IsValidBatchSeq U X_init N' H ∧
    H.length ≤ maxLen ∧
    ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
        ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
            (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
     T' * N' < P.totalCost H) := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  rcases hw.2.2 with h1 | h2
  · left; unfold ParAllPrefixesValid at h1; push Not at h1; exact h1
  · exact Or.inr h2

private lemma probeOverlap_self_of_rootNonempty
    (st : ParCacheStruct u bCell S ws B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (v : Fin st.numCache) :
    st.probeOverlap v v = st.active v := by
  ext x
  simp only [ParCacheStruct.probeOverlap, Finset.inter_self, Finset.mem_filter,
    and_iff_left_iff_imp]
  intro hx
  exact ParROTree.rootAddrSet_nonempty (hrr v x hx)

end PrefixHelpers

/-! ## 2. Inductive Statement, Base Case (`ws = []`), and Zero-Head Step (`0 :: rest`) -/

private def ParInductiveClaim (ws : List ℕ) : Prop :=
  ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
    (_hN : 16 ≤ N)
    (_hC : 1 ≤ C)
    (_hT' : 1 ≤ T')
    (_hβ1 : 1000000 ≤ β)
    (_hw24 : 24 ≤ wEff)
    (_hbCell_le : bCell ≤ wEff)
    (_hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (_hβwEff : wEff ≤ β)
    (_hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
    (_hΛ₀ : 1 ≤ Λ₀)
    (_hβN : β ^ parEMax ws a b c lam ≤ N)
    (_hβU : (N : ℝ) * (C : ℝ) ^ (kC + ws.sum) * Λ₀ * (β : ℝ) ^ parEMax ws a b c lam ≤ (2 : ℝ) ^ u)
    {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell (C * N) ws B ρ U)
    (N' : ℕ) (Λ : ℝ)
    (_hN'pos : 1 ≤ N') (_hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (_hN'hi : N' ≤ N)
    (_hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (_hρhi : ρ ≤ 1)
    (_hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ws a b)
    (_hΛlo : 1 ≤ Λ) (_hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (_hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (X_init : Finset (Fin (2 ^ u))) (_hXinit : X_init.card + N' ≤ N)
    (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
    (_hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init),
    ∃ H : List (Batch u),
      IsValidBatchSeq U X_init N' H ∧
      H.length ≤ β ^ parEParam ws a b ∧
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
          ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
              (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
       T' * N' < P.totalCost H)

private theorem par_base_case_nil : ParInductiveClaim [] := by
  intro N u bCell wEff C kC T' a b c lam β Λ₀ hN hC _hT' hβ1 _hw24 _hbCell_le _hlogS_le _hβwEff
    _hβT hΛ₀ hβN hβU B ρ U st N' Λ hN'pos hN'lo hN'hi hρlo _hρhi hB _hΛlo hΛhi hU
    X_init hXinit M_init v_init _hInitValid P
  have hβpos_nat : 0 < β := by omega
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (show 1 ≤ β by omega)
  have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρlo
  simp only [List.sum_nil, parEMax_nil, parDParam_nil, parEParam_nil, pow_one] at hβN hβU hB ⊢
  have heval_indep : ∀ (v : Fin st.numCache) (x : Fin (2 ^ u)),
      x ∈ st.active v → ∀ M : Mem bCell (C * N),
        (st.rtree v x).eval M = (st.rtree v x).eval M_init := by
    intro v x hx M
    cases ht : st.rtree v x with
    | halt y => rfl
    | parRead addrs next =>
        have hw := st.hWidths v x hx
        rw [ht] at hw
        exact False.elim hw
  let Ppos : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (st.active v).filter (fun x => (st.rtree v x).eval M_init = true)
  let Zall : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (st.active v).filter (fun x => (st.rtree v x).eval M_init = false)
  let Vadm : Finset (Fin st.numCache) :=
    Finset.univ.filter (fun v => ((Ppos v).card : ℝ) ≤ Λ * (N : ℝ))
  let U₀ : Finset (Fin (2 ^ u)) := U \ X_init
  let Z₀ : Fin st.numCache → Finset (Fin (2 ^ u)) := fun v => Zall v \ X_init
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
      have : 2 ≤ β ^ (a + b + lam + 10) :=
        le_trans (by omega : 2 ≤ β)
          (by simpa [pow_one] using Nat.pow_le_pow_right hβpos_nat (by omega : 1 ≤ a + b + lam + 10))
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
  have hU₀_le_U : (U₀.card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hZ₀_ge : ∀ v ∈ Vadm, (ρ / 2) * (U₀.card : ℝ) ≤ ((Z₀ v).card : ℝ) := by
    intro v hv
    have hv_adm : ((Ppos v).card : ℝ) ≤ Λ * (N : ℝ) := (Finset.mem_filter.mp hv).2
    have hpart : (Ppos v).card + (Zall v).card = (st.active v).card := by
      have hff : Zall v = (st.active v).filter (fun x => ¬ ((st.rtree v x).eval M_init = true)) := by
        ext x; simp [Zall]
      rw [hff]; exact Finset.card_filter_add_card_filter_not _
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
          have : 4 ≤ β ^ (b + 10) :=
            le_trans (by omega : 4 ≤ β)
              (by simpa [pow_one] using Nat.pow_le_pow_right hβpos_nat (by omega : 1 ≤ b + 10))
          exact_mod_cast this
        have hprod : (β : ℝ)⁻¹ ^ a * ((N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10)) ≤
            ρ * (U.card : ℝ) := mul_le_mul hρlo hU_ge (by positivity) hρpos.le
        have hcancel : (β : ℝ)⁻¹ ^ a * ((N : ℝ) * Λ₀ * (β : ℝ) ^ (a + b + lam + 10)) =
            (N : ℝ) * Λ₀ * (β : ℝ) ^ lam * (β : ℝ) ^ (b + 10) := by
          rw [inv_pow, show a + b + lam + 10 = a + (lam + (b + 10)) by omega, pow_add, pow_add]
          field_simp
        rw [hcancel] at hprod
        have h4mul : 4 * ((N : ℝ) * Λ₀ * (β : ℝ) ^ lam) ≤
            (N : ℝ) * Λ₀ * (β : ℝ) ^ lam * (β : ℝ) ^ (b + 10) := by
          rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      exact le_trans h1 h2
    have hmono : (ρ / 2) * (U₀.card : ℝ) ≤ (ρ / 2) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left hU₀_le_U (by positivity)
    linarith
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
    rw [h2B_eq]; apply Real.exp_lt_exp.mpr; rw [neg_mul, neg_mul, neg_div]; linarith
  have hY_exists : ∃ Y ∈ U₀.powersetCard N', ∀ v ∈ Vadm, ¬ Disjoint Y (Z₀ v) := by
    have htot_pos : (0 : ℝ) < ((U₀.powersetCard N').card : ℝ) := by
      rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_pos hN'_le_U₀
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
            rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hVcard
          nlinarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      by_contra hall; push Not at hall
      have hfilt : (U₀.powersetCard N').filter (fun Y => ∃ v ∈ Vadm, Disjoint Y (Z₀ v)) =
          U₀.powersetCard N' := by
        ext Y; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall Y
      rw [hfilt] at hbad_lt; exact lt_irrefl _ hbad_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp (by exact_mod_cast htot_pos : 0 < (U₀.powersetCard N').card)
      exact ⟨Y, hY, fun v hv => by simp [hemp] at hv⟩
  obtain ⟨Y, hYmem, hYhit⟩ := hY_exists
  obtain ⟨hYU₀, hYcard⟩ := Finset.mem_powersetCard.mp hYmem
  let H : List (Batch u) := [Y.toList]
  have hYne : Y.toList ≠ [] := by
    intro h; have := congrArg List.length h; simp [Finset.length_toList, hYcard] at this; omega
  have hHval : IsValidBatchSeq U X_init N' H := by
    refine ⟨by simp [H], ?_, ?_⟩
    · simp [H, totalOps, Finset.length_toList, hYcard]
    · refine ⟨⟨hYne, Y.nodup_toList, fun x hx => ?_⟩, trivial⟩
      exact Finset.mem_sdiff.mp (hYU₀ (Finset.mem_toList.mp hx))
  refine ⟨H, hHval, by simp [H]; omega, Or.inl ⟨1, le_rfl, by simp [H], ?_⟩⟩
  intro hv
  have htake1 : H.take 1 = H := rfl
  rw [htake1] at hv
  set M₁ := P.memOf H
  set v₁ := P.cacheOf H
  have hv₁_adm : v₁ ∈ Vadm := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, ?_⟩
    have hfilt : Ppos v₁ = (st.active v₁).filter (fun x => (st.rtree v₁ x).eval M₁ = true) := by
      ext x; simp only [Ppos, Finset.mem_filter, and_congr_right_iff]
      intro hx; rw [heval_indep v₁ x hx M₁]
    rw [hfilt]; exact hv.2
  have hnotdisj := hYhit v₁ hv₁_adm
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨x, hxY, hxZ₀⟩ := hnotdisj
  have hxZall : x ∈ Zall v₁ := (Finset.mem_sdiff.mp hxZ₀).1
  have hxAct : x ∈ st.active v₁ := (Finset.mem_filter.mp hxZall).1
  have hxFalse : (st.rtree v₁ x).eval M_init = false := (Finset.mem_filter.mp hxZall).2
  have hxSeq : x ∈ seqSetState X_init H := by simp [H, applyBatch, hxY]
  have hxTrue : (st.rtree v₁ x).eval M₁ = true := hv.1 x (Finset.mem_inter.mpr ⟨hxSeq, hxAct⟩)
  rw [heval_indep v₁ x hxAct M₁, hxFalse] at hxTrue
  cases hxTrue

private theorem par_zero_head_step {rest : List ℕ} (ih : ParInductiveClaim rest) :
    ParInductiveClaim (0 :: rest) := by
  intro N u bCell wEff C kC T' a b c lam β Λ₀ hN hC hT' hβ1 hw24 hbCell_le hlogS_le hβwEff
    hβT hΛ₀ hβN hβU B ρ U st N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
    X_init hXinit M_init v_init hInitValid P
  simp only [List.sum_cons, zero_add, parEMax_zero_cons, parDParam_zero_cons,
    parEParam_zero_cons] at hβT hβN hβU hB ⊢
  let st' := st.collapseZeroHead
  let P' : ParOnlinePlayer st' X_init N' M_init v_init := ⟨P.step⟩
  have hrun_eq : ∀ L : List (Batch u), P'.run L = P.run L := fun L => by
    induction L with
    | nil => rfl
    | cons bt r ih => simp only [ParOnlinePlayer.run, ih]; rfl
  have hInit' : st'.IsValidState N Λ X_init M_init v_init :=
    (st.collapseZeroHead_isValidState M_init v_init).mpr hInitValid
  obtain ⟨H, hval, hlen, hwin⟩ := ih hN hC hT' hβ1 hw24 hbCell_le hlogS_le hβwEff
    hβT hΛ₀ hβN hβU st' N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
    X_init hXinit M_init v_init hInit' P'
  refine ⟨H, hval, hlen, ?_⟩
  rcases hwin with ⟨i, hi1, hi2, hnv⟩ | hcost
  · left
    refine ⟨i, hi1, hi2, fun hvalid => hnv ?_⟩
    change st'.IsValidState N Λ (seqSetState X_init (H.take i))
      (P'.run (H.take i).reverse).1 (P'.run (H.take i).reverse).2.1
    rw [hrun_eq]
    exact (st.collapseZeroHead_isValidState _ _).mpr hvalid
  · right
    change T' * N' < (P'.run H.reverse).2.2 at hcost
    rwa [hrun_eq] at hcost

/-! ## 3. Positive-Head Inductive Step (`(w₁ + 1) :: rest`) -/

section InductiveStep

/-- Inner `(w₁ :: rest)` cache structure obtained by hardcoding `M|_{Q_all}` and applying
`ParROTree.pinRound1` to every active key whose Round-1 address set intersects `Q_all`. -/
private theorem mkInnerParStruct
    {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β B : ℕ} {ρ Λ₀ : ℝ}
    {U : Finset (Fin (2 ^ u))}
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    (st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (vs : List (Fin st.numCache)) (hvs_pos : 1 ≤ vs.length)
    (hvs_le : vs.length ≤ parRL w₁ rest a b β) :
    let Q_all := vs.toFinset.biUnion hitQ
    let U_union := vs.toFinset.biUnion hitU
    let B_in := B + Q_all.card * wEff
    ∃ (stIn : ParCacheStruct u bCell (C * N) (w₁ :: rest) B_in
        (parRhoIn w₁ rest a b β ρ) U_union),
      U_union ⊆ U ∧
      (B_in : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b ∧
      (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) ≤ (U_union.card : ℝ) ∧
      (∀ (v : Fin st.numCache) (M : Mem bCell (C * N)),
        (∃ v_a ∈ vs, parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
          ((st.probeOverlap v v_a).card : ℝ)) →
        ∃ idx : Fin stIn.numCache,
          ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ),
            st.IsValidState N Λ X M v → stIn.IsValidState N Λ X M idx) := by
  dsimp only
  set Q_all := vs.toFinset.biUnion hitQ
  set U_union := vs.toFinset.biUnion hitU
  set B_in := B + Q_all.card * wEff
  let F_in : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => (U_union ∩ st.active v).filter (fun x => (st.addrSet v x ∩ Q_all).Nonempty)
  let V_in : Finset (Fin st.numCache × (Q_all → Fin (2 ^ bCell))) :=
    Finset.univ.filter (fun p =>
      parRhoIn w₁ rest a b β ρ * (U_union.card : ℝ) ≤ ((F_in p.1).card : ℝ))
  have hvs_fin_le : vs.toFinset.card ≤ parRL w₁ rest a b β :=
    le_trans (List.toFinset_card_le vs) hvs_le
  have hU_sub : U_union ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨v, _, hxv⟩
    exact st.hActiveSub v (hHitU_sub v hxv)
  have hQ_card : Q_all.card ≤ parRL w₁ rest a b β * ((w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β) := by
    calc Q_all.card ≤ ∑ v ∈ vs.toFinset, (hitQ v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ vs.toFinset, ((w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β) :=
            Finset.sum_le_sum fun v _ => hHitQ_card v
      _ = vs.toFinset.card * ((w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β) := by simp
      _ ≤ parRL w₁ rest a b β * ((w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β) :=
            Nat.mul_le_mul_right _ hvs_fin_le
  obtain ⟨hRho_lo, hBin_s, hUin_s, hrho_mul⟩ := par_sIn_params hStep hB hρlo hU
  have hBin_le : (B_in : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDIn w₁ rest a b := by
    have hQR : (Q_all.card : ℝ) ≤
        (parRL w₁ rest a b β : ℝ) *
          (((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) * (parSBurst N w₁ rest a b β : ℝ)) := by
      exact_mod_cast hQ_card
    have hw_nn : (0 : ℝ) ≤ (wEff : ℝ) := Nat.cast_nonneg wEff
    have hmul : (Q_all.card : ℝ) * (wEff : ℝ) ≤
        (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          (parSBurst N w₁ rest a b β : ℝ) * (wEff : ℝ) := by nlinarith
    dsimp [B_in]; push_cast; linarith
  have hU_lo_target :
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ (U_union.card : ℝ) := by
    let v₀ : Fin st.numCache := vs[0]'(by omega)
    have hv₀ : v₀ ∈ vs.toFinset := List.mem_toFinset.mpr (List.getElem_mem (by omega))
    have hsub : hitU v₀ ⊆ U_union := Finset.subset_biUnion_of_mem hitU hv₀
    exact le_trans (hHitU_lo v₀) (by exact_mod_cast Finset.card_le_card hsub)
  have hU_lo :
      (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) ≤ (U_union.card : ℝ) :=
    le_trans hUin_s hU_lo_target
  have huTarget_nn : 0 ≤ parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) := by
    have : 0 ≤ (2 : ℝ) ^ u / ((C : ℝ) ^ (kC + 1) * (β : ℝ) ^ parCIn w₁ rest a b c) := by positivity
    linarith
  have hU_hi :
      (U_union.card : ℝ) ≤
        2 * (parRL w₁ rest a b β : ℝ) * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) := by
    have h1 : (U_union.card : ℝ) ≤ ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ) ≤
        (vs.toFinset.card : ℝ) *
          (2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
            parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ)) := by
      calc ∑ v ∈ vs.toFinset, ((hitU v).card : ℝ)
          ≤ ∑ _v ∈ vs.toFinset,
              (2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
                parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ)) :=
            Finset.sum_le_sum fun v _ => hHitU_hi v
        _ = (vs.toFinset.card : ℝ) *
              (2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
                parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hvsR : (vs.toFinset.card : ℝ) ≤ (parRL w₁ rest a b β : ℝ) := by exact_mod_cast hvs_fin_le
    have hfac_nn :
        0 ≤ 2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) := by positivity
    nlinarith
  have hrho_nn : 0 ≤ parRhoIn w₁ rest a b β ρ :=
    le_trans (by positivity : (0 : ℝ) ≤ (β : ℝ)⁻¹ ^ parAIn w₁ rest a b) hRho_lo
  have hheavy_mem : ∀ (v : Fin st.numCache) (val : Q_all → Fin (2 ^ bCell)),
      (∃ v_a ∈ vs, parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
        ((st.probeOverlap v v_a).card : ℝ)) →
      (v, val) ∈ V_in := by
    rintro v val ⟨v_a, hva, hov⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hva_fin : v_a ∈ vs.toFinset := List.mem_toFinset.mpr hva
    have hsub :
        (hitU v_a ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v_a).Nonempty) ⊆
          F_in v := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_inter] at hx
      rcases hx.2 with ⟨q, hq⟩
      rw [Finset.mem_inter] at hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.subset_biUnion_of_mem hitU hva_fin hx.1.1, hx.1.2⟩,
         ⟨q, Finset.mem_inter.mpr ⟨hq.1, Finset.subset_biUnion_of_mem hitQ hva_fin hq.2⟩⟩⟩
    have hcard_le :
        (((hitU v_a ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v_a).Nonempty)).card : ℝ) ≤
          ((F_in v).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hstep1 := mul_le_mul_of_nonneg_left hU_hi hrho_nn
    exact le_trans hstep1 (le_trans hrho_mul (le_trans (hHit_heavy v_a v hov) hcard_le))
  have hV_pos : 0 < V_in.card := by
    let v₀ : Fin st.numCache := vs[0]'(by omega)
    have hv₀ : v₀ ∈ vs := List.getElem_mem (by omega)
    have hself : parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
        ((st.probeOverlap v₀ v₀).card : ℝ) := by
      rw [probeOverlap_self_of_rootNonempty st hrr v₀]
      have heps_le : parEpsBurst w₁ rest a b β ρ ≤ ρ := by
        have h1 := (par_epsBurst_bounds hStep hρlo).2.1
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
            dsimp [B_in]; rw [← pow_mul, ← pow_add, mul_comm wEff Q_all.card]
  let valOf : (Q_all → Fin (2 ^ bCell)) → Fin (C * N) → Option (Fin (2 ^ bCell)) :=
    fun val a => if h : a ∈ Q_all then some (val ⟨a, h⟩) else none
  let equiv := V_in.equivFin
  let stIn : ParCacheStruct u bCell (C * N) (w₁ :: rest) B_in
      (parRhoIn w₁ rest a b β ρ) U_union := {
    numCache := V_in.card
    hNumPos := hV_pos
    hNumLe := hV_le
    active := fun idx => F_in (equiv.symm idx).1.1
    hActiveSub := fun idx => (Finset.filter_subset _ _).trans Finset.inter_subset_left
    hActiveCard := fun idx => (Finset.mem_filter.mp (equiv.symm idx).2).2
    rtree := fun idx x => (st.rtree (equiv.symm idx).1.1 x).pinRound1 (valOf (equiv.symm idx).1.2)
    hWidths := fun idx x hx => by
      have hx_act : x ∈ st.active (equiv.symm idx).1.1 :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
      have hx_Q : (st.addrSet (equiv.symm idx).1.1 x ∩ Q_all).Nonempty :=
        (Finset.mem_filter.mp hx).2
      refine ParROTree.pinRound1_roundWidths (valOf (equiv.symm idx).1.2) _
        (st.hWidths _ x hx_act) fun _ => ?_
      rcases hx_Q with ⟨q, hq⟩
      rw [Finset.mem_inter] at hq
      refine ⟨q, List.mem_toFinset.mp hq.1, ?_⟩
      dsimp [valOf]; rw [dite_eq_left hq.2]; rfl
  }
  refine ⟨stIn, hU_sub, hBin_le, hU_lo, ?_⟩
  intro v M hheavy
  let uM : Q_all → Fin (2 ^ bCell) := fun q => M q.1
  have hmem : (v, uM) ∈ V_in := hheavy_mem v uM hheavy
  let idx : Fin stIn.numCache := equiv ⟨(v, uM), hmem⟩
  refine ⟨idx, fun X Λ hval => ?_⟩
  have hsymm : (equiv.symm idx).1 = (v, uM) := by dsimp [idx]; rw [Equiv.symm_apply_apply]
  have hact_eq : stIn.active idx = F_in v := by dsimp [stIn]; rw [hsymm]
  have heval_eq : ∀ x, (stIn.rtree idx x).eval M = (st.rtree v x).eval M := by
    intro x
    dsimp [stIn]; rw [hsymm]
    refine ParROTree.pinRound1_eval (valOf uM) M M ?_ (fun _ _ => rfl) (st.rtree v x)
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
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hval.2

private inductive ParOneStageOut {u bCell S w₁ B N' : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (N T' nStage eInLen : ℕ) (Λ eps : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H_cur : List (Batch u)) (G : List (List (Batch u))) where
  | abortB1 (H_bad : List (Batch u))
      (hval : IsValidBatchSeqFrom U X_init H_bad)
      (hops : totalOps H_bad ≤ totalOps H_cur + nStage)
      (hlen : H_bad.length ≤ H_cur.length + eInLen)
      (hnot : ¬ ParAllPrefixesValid N Λ P H_bad)
  | newSnap (H_next : List (Batch u))
      (hpre : H_cur <+: H_next)
      (hval : IsValidBatchSeqFrom U X_init H_next)
      (hpref : ParAllPrefixesValid N Λ P H_next)
      (hops : totalOps H_next ≤ totalOps H_cur + nStage)
      (hlen : H_next.length ≤ H_cur.length + eInLen)
      (hlow : ∀ H_a ∈ G,
        ((st.probeOverlap (P.cacheOf H_a) (P.cacheOf H_next)).card : ℝ) < eps * (U.card : ℝ))
  | costly (H_next : List (Batch u))
      (hpre : H_cur <+: H_next)
      (hval : IsValidBatchSeqFrom U X_init H_next)
      (hpref : ParAllPrefixesValid N Λ P H_next)
      (hops : totalOps H_next ≤ totalOps H_cur + nStage)
      (hlen : H_next.length ≤ H_cur.length + eInLen)
      (hcost : 21 * T' * nStage < P.totalCost H_next - P.totalCost H_cur)
      (hheavy : ∃ H_a ∈ G,
        eps * (U.card : ℝ) ≤ ((st.probeOverlap (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ))

private noncomputable def parRunOneStage
    {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β B N' : ℕ}
    {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U}
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H_cur : List (Batch u)) (G : List (List (Batch u)))
    (hG_pos : 1 ≤ G.length) (hG_le : G.length ≤ parRL w₁ rest a b β)
    (hCurVal : IsValidBatchSeqFrom U X_init H_cur)
    (hCurPref : ParAllPrefixesValid N Λ P H_cur)
    (hCurOps : totalOps H_cur + parNStage N w₁ rest a b β ≤ N')
    (hCurHeavy : ∃ H_a ∈ G,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
        ((st.probeOverlap (P.cacheOf H_cur) (P.cacheOf H_a)).card : ℝ)) :
    ParOneStageOut N T' (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
      Λ (parEpsBurst w₁ rest a b β ρ) P H_cur G := by
  let vs : List (Fin st.numCache) := G.map P.cacheOf
  have hvs_pos : 1 ≤ vs.length := by simpa [vs] using hG_pos
  have hvs_le : vs.length ≤ parRL w₁ rest a b β := by simpa [vs] using hG_le
  have hexIn := mkInnerParStruct hStep st hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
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
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v_st v_a).card : ℝ) := by
    rcases hCurHeavy with ⟨H_a, hHa, hov⟩
    exact ⟨P.cacheOf H_a, List.mem_map_of_mem hHa, hov⟩
  let v_st_in : Fin stIn.numCache := Classical.choose (hLift v_st M_st hst_heavy_vs)
  have hv_st_in_valid : stIn.IsValidState N Λ X_st M_st v_st_in :=
    Classical.choose_spec (hLift v_st M_st hst_heavy_vs) X_st Λ
      (parIsValidState_end hInitValid hCurPref)
  let isBadPrefix : List (Batch u) → Prop := fun H_pref =>
    ¬ st.IsValidState N Λ (seqSetState X_init (H_cur ++ H_pref))
        (P.memOf (H_cur ++ H_pref)) (P.cacheOf (H_cur ++ H_pref)) ∨
    ∀ v_a ∈ vs,
      ((st.probeOverlap (P.cacheOf (H_cur ++ H_pref)) v_a).card : ℝ) <
        parEpsBurst w₁ rest a b β ρ * (U.card : ℝ)
  let badIndices : List (Batch u) → Finset ℕ := fun H_sub =>
    (Finset.Icc 1 H_sub.length).filter (fun i => isBadPrefix (H_sub.take i))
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
  let P_in : ParOnlinePlayer stIn X_st (parNStage N w₁ rest a b β) M_st v_st_in := {
    step := fun H_pref prev bt =>
      let H_sub := H_pref ++ [bt]
      if h : (badIndices H_sub).Nonempty then prev
      else
        let hnotbad : ¬ isBadPrefix H_sub := by
          intro hb; apply h
          refine ⟨H_sub.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_⟩⟩
          · simp [H_sub]
          · simpa using hb
        let hheavy : ∃ v_a ∈ vs,
            parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
              ((st.probeOverlap (P.cacheOf (H_cur ++ H_sub)) v_a).card : ℝ) := by
          by_contra hno; push Not at hno; exact hnotbad (Or.inr hno)
        (P.memOf (H_cur ++ H_sub),
         Classical.choose (hLift (P.cacheOf (H_cur ++ H_sub)) (P.memOf (H_cur ++ H_sub)) hheavy))
  }
  have hrhoIn_hi : parRhoIn w₁ rest a b β ρ ≤ 1 := by
    unfold parRhoIn
    have heps := (par_epsBurst_bounds hStep hρlo).2.1
    have hr1 : (1 : ℝ) ≤ (parRL w₁ rest a b β : ℝ) := by exact_mod_cast par_rL_pos hStep
    have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by have := hStep.hβ1; exact_mod_cast (show 1 ≤ β by omega)
    have hβ4 : (1 : ℝ) ≤ (β : ℝ) ^ 4 := one_le_pow₀ hβ1R
    have hden : (1 : ℝ) ≤ 512 * (parRL w₁ rest a b β : ℝ) * (β : ℝ) ^ 4 := by nlinarith
    rw [div_le_one (by linarith)]; linarith
  have hXst : X_st.card + parNStage N w₁ rest a b β ≤ N := by
    dsimp [X_st]; have := card_seqSetState_le X_init H_cur; omega
  have hIH := ihIn (kC := kC + 1) (Λ₀ := Λ₀) hStep.hN hStep.hC (by have := hStep.hT'; omega)
    hStep.hβ1 hStep.hw24 hStep.hbCell_le hStep.hlogS_le hStep.hβwEff (par_hβT_in hStep) hStep.hΛ₀
    (par_hβN_in hStep) (par_hβU_in hStep)
    stIn (parNStage N w₁ rest a b β) Λ
    (par_nStage_bounds hStep).1 (par_nStage_bounds hStep).2.1 (par_nStage_bounds hStep).2.2.2.2
    (par_sIn_params hStep hB hρlo hU).1 hrhoIn_hi hBin_le hΛlo hΛhi hUin_lo
    X_st hXst M_st v_st_in hv_st_in_valid P_in
  let H_in : List (Batch u) := Classical.choose hIH
  have hHin_spec := Classical.choose_spec hIH
  have hHin_val : IsValidBatchSeq U_union X_st (parNStage N w₁ rest a b β) H_in := hHin_spec.1
  have hHin_len : H_in.length ≤ β ^ parEIn w₁ rest a b := hHin_spec.2.1
  have hHin_win := hHin_spec.2.2
  by_cases hbad : (badIndices H_in).Nonempty
  · let iStar := (badIndices H_in).min' hbad
    have hiStar_mem : iStar ∈ badIndices H_in := Finset.min'_mem _ hbad
    rcases Finset.mem_filter.mp hiStar_mem with ⟨hiStar_icc, hiStar_bad⟩
    rcases Finset.mem_Icc.mp hiStar_icc with ⟨hiStar_1, hiStar_le⟩
    let H_next := H_cur ++ H_in.take iStar
    have hnext_val : IsValidBatchSeqFrom U X_init H_next := by
      rw [IsValidBatchSeqFrom_append]
      exact ⟨hCurVal,
        IsValidBatchSeqFrom_prefix U X_st H_in iStar
          (IsValidBatchSeqFrom_mono_U hU_sub X_st H_in hHin_val.2.2)⟩
    have hnext_ops : totalOps H_next ≤ totalOps H_cur + parNStage N w₁ rest a b β := by
      rw [totalOps_append]
      exact Nat.add_le_add_left (le_trans (totalOps_take_le H_in iStar) hHin_val.2.1) _
    have hnext_len : H_next.length ≤ H_cur.length + β ^ parEIn w₁ rest a b := by
      rw [List.length_append, List.length_take_of_le hiStar_le]
      exact Nat.add_le_add_left (le_trans hiStar_le hHin_len) _
    by_cases hB1 :
        st.IsValidState N Λ (seqSetState X_init H_next) (P.memOf H_next) (P.cacheOf H_next)
    · have hB2 : ∀ v_a ∈ vs,
          ((st.probeOverlap (P.cacheOf H_next) v_a).card : ℝ) <
            parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) := by
        rcases hiStar_bad with h1 | h2
        · exact False.elim (h1 hB1)
        · exact h2
      have hnext_pref : ParAllPrefixesValid N Λ P H_next := by
        refine parAllPrefixesValid_append hCurPref fun j hj1 hj2 => ?_
        rw [List.length_take_of_le hiStar_le] at hj2
        rw [List.take_take, Nat.min_eq_left hj2]
        by_cases hjeq : j = iStar
        · subst hjeq; exact hB1
        · have hjlt : j < iStar := by omega
          have hj_not : j ∉ badIndices H_in := fun hm =>
            not_le_of_gt hjlt (Finset.min'_le _ j hm)
          by_contra hnv
          exact hj_not (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj1, le_trans hj2 hiStar_le⟩, Or.inl hnv⟩)
      refine ParOneStageOut.newSnap H_next ⟨H_in.take iStar, rfl⟩ hnext_val hnext_pref
        hnext_ops hnext_len ?_
      intro H_a hHa
      rw [st.probeOverlap_comm]
      exact hB2 (P.cacheOf H_a) (List.mem_map_of_mem hHa)
    · refine ParOneStageOut.abortB1 H_next hnext_val hnext_ops hnext_len ?_
      intro hall; exact hB1 (parIsValidState_end hInitValid hall)
  · let H_next := H_cur ++ H_in
    have hno_bad : ∀ i, 1 ≤ i → i ≤ H_in.length → ¬ isBadPrefix (H_in.take i) := by
      intro i hi1 hi2 hb
      exact hbad ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hb⟩⟩
    have hno_bad_set : ∀ i, i ≤ H_in.length → ¬ (badIndices (H_in.take i)).Nonempty := by
      intro i hi h1
      have hfull := hbad_mono H_in hi h1
      rw [List.take_length] at hfull
      exact hbad hfull
    have hnext_val : IsValidBatchSeqFrom U X_init H_next := by
      rw [IsValidBatchSeqFrom_append]
      exact ⟨hCurVal, IsValidBatchSeqFrom_mono_U hU_sub X_st H_in hHin_val.2.2⟩
    have hnext_pref : ParAllPrefixesValid N Λ P H_next := by
      refine parAllPrefixesValid_append hCurPref fun j hj1 hj2 => ?_
      by_contra hnv; exact hno_bad j hj1 hj2 (Or.inl hnv)
    have hnext_ops : totalOps H_next ≤ totalOps H_cur + parNStage N w₁ rest a b β := by
      rw [totalOps_append]; exact Nat.add_le_add_left hHin_val.2.1 _
    have hnext_len : H_next.length ≤ H_cur.length + β ^ parEIn w₁ rest a b := by
      rw [List.length_append]; exact Nat.add_le_add_left hHin_len _
    have hPin_track : ∀ k ≤ H_in.length,
        P_in.memOf (H_in.take k) = P.memOf (H_cur ++ H_in.take k) ∧
        (1 ≤ k → ∃ hheavy,
          P_in.cacheOf (H_in.take k) =
            Classical.choose (hLift (P.cacheOf (H_cur ++ H_in.take k))
              (P.memOf (H_cur ++ H_in.take k)) hheavy)) ∧
        P_in.totalCost (H_in.take k) =
          P.totalCost (H_cur ++ H_in.take k) - P.totalCost H_cur := by
      intro k hk
      induction k with
      | zero =>
          refine ⟨by simp [ParOnlinePlayer.memOf_nil, M_st], fun h => by omega,
            by simp [ParOnlinePlayer.totalCost_nil]⟩
      | succ m ihm =>
          obtain ⟨hmem_m, _, hcost_m⟩ := ihm (by omega)
          have hm_lt : m < H_in.length := by omega
          have htake_eq : H_in.take (m + 1) = H_in.take m ++ [H_in[m]'hm_lt] :=
            List.take_succ_eq_append_getElem hm_lt
          have hnb : ¬ (badIndices (H_in.take m ++ [H_in[m]'hm_lt])).Nonempty := by
            rw [← htake_eq]; exact hno_bad_set (m + 1) hk
          have hmem_s : P_in.memOf (H_in.take (m + 1)) = P.memOf (H_cur ++ H_in.take (m + 1)) := by
            rw [htake_eq, memOf_snoc]
            dsimp only [P_in]
            rw [dite_eq_right hnb]
          have hcache_s : 1 ≤ m + 1 → ∃ hheavy,
              P_in.cacheOf (H_in.take (m + 1)) =
                Classical.choose (hLift (P.cacheOf (H_cur ++ H_in.take (m + 1)))
                  (P.memOf (H_cur ++ H_in.take (m + 1))) hheavy) := by
            intro _
            rw [htake_eq]
            have hheavy : ∃ v_a ∈ vs,
                parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
                  ((st.probeOverlap (P.cacheOf (H_cur ++ (H_in.take m ++ [H_in[m]'hm_lt]))) v_a).card : ℝ) := by
              rw [← htake_eq]
              by_contra hno; push Not at hno
              exact hno_bad (m + 1) (Nat.succ_pos m) hk (Or.inr hno)
            refine ⟨hheavy, ?_⟩
            rw [cacheOf_snoc]
            dsimp only [P_in]
            rw [dite_eq_right hnb]
          have hcost_s :
              P_in.totalCost (H_in.take (m + 1)) =
                P.totalCost (H_cur ++ H_in.take (m + 1)) - P.totalCost H_cur := by
            rw [htake_eq, P_in.totalCost_snoc, ← htake_eq, hmem_s, hmem_m, hcost_m]
            have hPsnoc : P.totalCost (H_cur ++ H_in.take (m + 1)) =
                P.totalCost (H_cur ++ H_in.take m) +
                  Internal.hammingDist (P.memOf (H_cur ++ H_in.take m))
                    (P.memOf (H_cur ++ H_in.take (m + 1))) := by
              rw [htake_eq, ← List.append_assoc, P.totalCost_snoc]
            have hle : P.totalCost H_cur ≤ P.totalCost (H_cur ++ H_in.take m) :=
              totalCost_le_of_prefix P ⟨H_in.take m, rfl⟩
            rw [hPsnoc, Nat.sub_add_comm hle]
          exact ⟨hmem_s, hcache_s, hcost_s⟩
    have hall_in_valid : ∀ i, 1 ≤ i → i ≤ H_in.length →
        stIn.IsValidState N Λ (seqSetState X_st (H_in.take i))
          (P_in.memOf (H_in.take i)) (P_in.cacheOf (H_in.take i)) := by
      intro i hi1 hi2
      obtain ⟨hmem_i, hcache_i, _⟩ := hPin_track i hi2
      obtain ⟨hheavy, hceq⟩ := hcache_i hi1
      rw [hmem_i, hceq, ← seqSetState_append]
      refine Classical.choose_spec (hLift _ _ hheavy) _ _ ?_
      by_contra hnv; exact hno_bad i hi1 hi2 (Or.inl hnv)
    have hcost_in : 21 * T' * parNStage N w₁ rest a b β < P_in.totalCost H_in := by
      rcases hHin_win with ⟨i, hi1, hi2, hnv⟩ | hc
      · exact False.elim (hnv (hall_in_valid i hi1 hi2))
      · exact hc
    have hcost_eq : P_in.totalCost H_in = P.totalCost H_next - P.totalCost H_cur := by
      have ht := (hPin_track H_in.length le_rfl).2.2
      rwa [List.take_length] at ht
    have hlast_heavy : ∃ H_a ∈ G,
        parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
          ((st.probeOverlap (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ) := by
      have hlen_pos : 1 ≤ H_in.length := List.length_pos_of_ne_nil hHin_val.1
      by_contra hno; push Not at hno
      apply hno_bad H_in.length hlen_pos le_rfl
      rw [List.take_length]; right
      intro v_a hva
      rcases List.mem_map.mp hva with ⟨H_a, hHa, rfl⟩
      exact hno H_a hHa
    exact ParOneStageOut.costly H_next ⟨H_in, rfl⟩ hnext_val hnext_pref hnext_ops hnext_len
      (by rwa [← hcost_eq]) hlast_heavy

private inductive ParMiniWinRes {u bCell S w₁ B N' : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (N T' r dMax nStage eInLen maxLen : ℕ) (Λ eps : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H_mw : List (Batch u)) where
  | abort (H_bad : List (Batch u)) (hw : ParIsWitness N T' maxLen Λ P H_bad)
  | failed (H_end : List (Batch u))
      (hpre : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : ParAllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hcost_gt : dMax < P.totalCost H_end - P.totalCost H_mw)
      (hops : totalOps H_end ≤ totalOps H_mw + 2 * r * nStage)
      (hlen : H_end.length ≤ H_mw.length + 2 * r * eInLen)
  | succeeded (H_end : List (Batch u)) (G : List (List (Batch u)))
      (hpre : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : ParAllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hcost_mw : P.totalCost H_end - P.totalCost H_mw ≤ dMax)
      (hops : totalOps H_end ≤ totalOps H_mw + 2 * r * nStage)
      (hlen : H_end.length ≤ H_mw.length + 2 * r * eInLen)
      (hG_len : G.length = r + 1)
      (hG_head : G[0]'(by omega) = H_mw)
      (hG_pre : ∀ (a : ℕ) (ha : a < G.length), H_mw <+: G[a] ∧ G[a] <+: H_end)
      (hG_mono : ∀ (a b : ℕ) (ha : a < G.length) (hb : b < G.length), a < b → G[a] <+: G[b])
      (hG_low : ∀ (a b : ℕ) (ha : a < G.length) (hb : b < G.length), a < b →
        ((st.probeOverlap (P.cacheOf G[a]) (P.cacheOf G[b])).card : ℝ) < eps * (U.card : ℝ))

private noncomputable def parRunStages
    {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β B N' : ℕ}
    {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U}
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ))
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H_mw : List (Batch u))
    (hMwOps : totalOps H_mw + 2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β ≤ N')
    (hMwLen : H_mw.length + 2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b ≤
      β ^ parEParam ((w₁ + 1) :: rest) a b) :
    (fuel stepsDone subB : ℕ) →
    (H_cur : List (Batch u)) → (G : List (List (Batch u))) →
    fuel + stepsDone = 2 * parRL w₁ rest a b β →
    stepsDone = (G.length - 1) + subB →
    1 ≤ G.length → G.length ≤ parRL w₁ rest a b β →
    H_mw <+: H_cur →
    IsValidBatchSeqFrom U X_init H_cur →
    ParAllPrefixesValid N Λ P H_cur →
    P.totalCost H_cur ≤ T' * N' →
    P.totalCost H_cur - P.totalCost H_mw ≤ parDMax N w₁ rest T' a b β →
    subB * (21 * T' * parNStage N w₁ rest a b β + 1) ≤ P.totalCost H_cur - P.totalCost H_mw →
    totalOps H_cur ≤ totalOps H_mw + stepsDone * parNStage N w₁ rest a b β →
    H_cur.length ≤ H_mw.length + stepsDone * β ^ parEIn w₁ rest a b →
    (∀ h0 : 0 < G.length, G[0]'h0 = H_mw) →
    (∀ (i : ℕ) (hi : i < G.length), H_mw <+: G[i] ∧ G[i] <+: H_cur) →
    (∀ (i j : ℕ) (hi : i < G.length) (hj : j < G.length), i < j → G[i] <+: G[j]) →
    (∀ (i j : ℕ) (hi : i < G.length) (hj : j < G.length), i < j →
      ((st.probeOverlap (P.cacheOf G[i]) (P.cacheOf G[j])).card : ℝ) <
        parEpsBurst w₁ rest a b β ρ * (U.card : ℝ)) →
    (∃ H_a ∈ G,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
        ((st.probeOverlap (P.cacheOf H_cur) (P.cacheOf H_a)).card : ℝ)) →
    ParMiniWinRes N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
      (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
      (β ^ parEParam ((w₁ + 1) :: rest) a b) Λ (parEpsBurst w₁ rest a b β ρ) P H_mw
  | 0, stepsDone, subB, H_cur, G, hfuel, hsteps, hG_pos, hG_le,
      _, _, _, _, hcost_mw, hsubB_cost, _, _, _, _, _, _, _ => by
      exfalso
      have hr1 : 1 ≤ parRL w₁ rest a b β := par_rL_pos hStep
      have hsubB_ge : parRL w₁ rest a b β ≤ subB := by omega
      have h1 : parRL w₁ rest a b β * (21 * T' * parNStage N w₁ rest a b β + 1) ≤
          subB * (21 * T' * parNStage N w₁ rest a b β + 1) :=
        Nat.mul_le_mul_right _ hsubB_ge
      have hd : parDMax N w₁ rest T' a b β =
          20 * T' * parRL w₁ rest a b β * parNStage N w₁ rest a b β := rfl
      have h2 : 21 * T' * parRL w₁ rest a b β * parNStage N w₁ rest a b β + parRL w₁ rest a b β =
          parRL w₁ rest a b β * (21 * T' * parNStage N w₁ rest a b β + 1) := by ring
      have h20 : 20 * T' * parRL w₁ rest a b β * parNStage N w₁ rest a b β ≤
          21 * T' * parRL w₁ rest a b β * parNStage N w₁ rest a b β := by nlinarith
      omega
  | fuel + 1, stepsDone, subB, H_cur, G, hfuel, hsteps, hG_pos, hG_le,
      hpre, hval, hpref, hcost_le, hcost_mw, hsubB_cost, hops, hlen,
      hG_head, hG_pre, hG_mono, hG_low, hCurHeavy =>
      have hstep_le : stepsDone + 1 ≤ 2 * parRL w₁ rest a b β := by omega
      have hcur_ops_budget : totalOps H_cur + parNStage N w₁ rest a b β ≤ N' := by
        have h1 : (stepsDone + 1) * parNStage N w₁ rest a b β ≤
            2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β :=
          Nat.mul_le_mul_right _ hstep_le
        have h2 : stepsDone * parNStage N w₁ rest a b β + parNStage N w₁ rest a b β =
            (stepsDone + 1) * parNStage N w₁ rest a b β := by ring
        omega
      match parRunOneStage ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
          hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_cur G
          hG_pos hG_le hval hpref hcur_ops_budget hCurHeavy with
      | .abortB1 H_bad hb_val hb_ops hb_len hb_not =>
          have hbad_len : H_bad.length ≤ β ^ parEParam ((w₁ + 1) :: rest) a b := by
            have h1 : (stepsDone + 1) * β ^ parEIn w₁ rest a b ≤
                2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b :=
              Nat.mul_le_mul_right _ hstep_le
            have h2 : stepsDone * β ^ parEIn w₁ rest a b + β ^ parEIn w₁ rest a b =
                (stepsDone + 1) * β ^ parEIn w₁ rest a b := by ring
            omega
          .abort H_bad (parIsWitness_of_not_clean hb_val (le_trans hb_ops hcur_ops_budget)
            hbad_len (Or.inl hb_not))
      | .newSnap H_next hn_pre hn_val hn_pref hn_ops hn_len hn_low =>
          have hn_ops_steps :
              totalOps H_next ≤ totalOps H_mw + (stepsDone + 1) * parNStage N w₁ rest a b β := by
            have : (stepsDone + 1) * parNStage N w₁ rest a b β =
                stepsDone * parNStage N w₁ rest a b β + parNStage N w₁ rest a b β := by ring
            omega
          have hn_ops_2r :
              totalOps H_next ≤ totalOps H_mw + 2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β :=
            le_trans hn_ops_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          have hn_len_steps :
              H_next.length ≤ H_mw.length + (stepsDone + 1) * β ^ parEIn w₁ rest a b := by
            have : (stepsDone + 1) * β ^ parEIn w₁ rest a b =
                stepsDone * β ^ parEIn w₁ rest a b + β ^ parEIn w₁ rest a b := by ring
            omega
          have hn_len_2r :
              H_next.length ≤ H_mw.length + 2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b :=
            le_trans hn_len_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          if hc_tot : T' * N' < P.totalCost H_next then
            .abort H_next (parIsWitness_of_not_clean hn_val (le_trans hn_ops_2r hMwOps)
              (le_trans hn_len_2r hMwLen) (Or.inr hc_tot))
          else if hc_mw : parDMax N w₁ rest T' a b β < P.totalCost H_next - P.totalCost H_mw then
            .failed H_next (hpre.trans hn_pre) hn_val hn_pref (by omega) hc_mw
              hn_ops_2r hn_len_2r
          else
            let G' := G ++ [H_next]
            have hG'_len : G'.length = G.length + 1 := by simp [G']
            have hG'_head : ∀ h0 : 0 < G'.length, G'[0]'h0 = H_mw := by
              intro h0; dsimp [G']; rw [List.getElem_append_left (by omega)]
              exact hG_head (by omega)
            have hG'_pre : ∀ (i : ℕ) (hi : i < G'.length), H_mw <+: G'[i] ∧ G'[i] <+: H_next := by
              intro i hi; dsimp [G']
              by_cases hilt : i < G.length
              · rw [List.getElem_append_left hilt]
                exact ⟨(hG_pre i hilt).1, (hG_pre i hilt).2.trans hn_pre⟩
              · have hieq : i = G.length := by omega
                subst hieq; rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact ⟨hpre.trans hn_pre, List.prefix_rfl⟩
            have hG'_mono : ∀ (i j : ℕ) (hi : i < G'.length) (hj : j < G'.length),
                i < j → G'[i] <+: G'[j] := by
              intro i j hi hj hij; dsimp [G']
              have hilt : i < G.length := by omega
              rw [List.getElem_append_left hilt]
              by_cases hjlt : j < G.length
              · rw [List.getElem_append_left hjlt]; exact hG_mono i j hilt hjlt hij
              · have hjeq : j = G.length := by omega
                subst hjeq; rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact (hG_pre i hilt).2.trans hn_pre
            have hG'_low : ∀ (i j : ℕ) (hi : i < G'.length) (hj : j < G'.length),
                i < j →
                ((st.probeOverlap (P.cacheOf G'[i]) (P.cacheOf G'[j])).card : ℝ) <
                  parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) := by
              intro i j hi hj hij; dsimp [G']
              have hilt : i < G.length := by omega
              rw [List.getElem_append_left hilt]
              by_cases hjlt : j < G.length
              · rw [List.getElem_append_left hjlt]; exact hG_low i j hilt hjlt hij
              · have hjeq : j = G.length := by omega
                subst hjeq; rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact hn_low G[i] (List.getElem_mem hilt)
            if hdone : G'.length = parRL w₁ rest a b β + 1 then
              .succeeded H_next G' (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
                hn_ops_2r hn_len_2r hdone (hG'_head (by omega)) hG'_pre hG'_mono hG'_low
            else
              have hcost_mono : P.totalCost H_cur ≤ P.totalCost H_next :=
                totalCost_le_of_prefix P hn_pre
              have hself_heavy : ∃ H_a ∈ G',
                  parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
                    ((st.probeOverlap (P.cacheOf H_next) (P.cacheOf H_a)).card : ℝ) := by
                refine ⟨H_next, by simp [G'], ?_⟩
                rw [probeOverlap_self_of_rootNonempty st hrr]
                have heps_le : parEpsBurst w₁ rest a b β ρ ≤ ρ := by
                  have h1 := (par_epsBurst_bounds hStep hρlo).2.1
                  have hρp : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
                  linarith
                exact le_trans (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg _))
                  (st.hActiveCard _)
              parRunStages ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
                hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
                fuel (stepsDone + 1) subB H_next G'
                (by omega) (by omega) (by omega) (by omega)
                (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
                (by omega) hn_ops_steps hn_len_steps
                hG'_head hG'_pre hG'_mono hG'_low hself_heavy
      | .costly H_next hn_pre hn_val hn_pref hn_ops hn_len hn_cost hn_heavy =>
          have hn_ops_steps :
              totalOps H_next ≤ totalOps H_mw + (stepsDone + 1) * parNStage N w₁ rest a b β := by
            have : (stepsDone + 1) * parNStage N w₁ rest a b β =
                stepsDone * parNStage N w₁ rest a b β + parNStage N w₁ rest a b β := by ring
            omega
          have hn_ops_2r :
              totalOps H_next ≤ totalOps H_mw + 2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β :=
            le_trans hn_ops_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          have hn_len_steps :
              H_next.length ≤ H_mw.length + (stepsDone + 1) * β ^ parEIn w₁ rest a b := by
            have : (stepsDone + 1) * β ^ parEIn w₁ rest a b =
                stepsDone * β ^ parEIn w₁ rest a b + β ^ parEIn w₁ rest a b := by ring
            omega
          have hn_len_2r :
              H_next.length ≤ H_mw.length + 2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b :=
            le_trans hn_len_steps (Nat.add_le_add_left (Nat.mul_le_mul_right _ hstep_le) _)
          if hc_tot : T' * N' < P.totalCost H_next then
            .abort H_next (parIsWitness_of_not_clean hn_val (le_trans hn_ops_2r hMwOps)
              (le_trans hn_len_2r hMwLen) (Or.inr hc_tot))
          else if hc_mw : parDMax N w₁ rest T' a b β < P.totalCost H_next - P.totalCost H_mw then
            .failed H_next (hpre.trans hn_pre) hn_val hn_pref (by omega) hc_mw
              hn_ops_2r hn_len_2r
          else
            have hmw_le_cur : P.totalCost H_mw ≤ P.totalCost H_cur :=
              totalCost_le_of_prefix P hpre
            have hsubB' :
                (subB + 1) * (21 * T' * parNStage N w₁ rest a b β + 1) ≤
                  P.totalCost H_next - P.totalCost H_mw := by
              have : (subB + 1) * (21 * T' * parNStage N w₁ rest a b β + 1) =
                  subB * (21 * T' * parNStage N w₁ rest a b β + 1) +
                    (21 * T' * parNStage N w₁ rest a b β + 1) := by ring
              omega
            parRunStages ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
              hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
              fuel (stepsDone + 1) (subB + 1) H_next G
              (by omega) (by omega) hG_pos hG_le
              (hpre.trans hn_pre) hn_val hn_pref (by omega) (by omega)
              hsubB' hn_ops_steps hn_len_steps
              hG_head
              (fun i hi => ⟨(hG_pre i hi).1, (hG_pre i hi).2.trans hn_pre⟩)
              hG_mono hG_low hn_heavy

private inductive ParCollapseRes {u bCell S w₁ B B_out N' : ℕ} {rest : List ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : ParCacheStruct u bCell S rest B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen maxLen s_cur ops_outer : ℕ) (Λ Λ_out : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (H_start : List (Batch u)) (X_target : Finset (Fin (2 ^ u))) where
  | abort (H_bad : List (Batch u)) (hw : ParIsWitness N T' maxLen Λ P H_bad)
  | succeeded (H_mw H_end : List (Batch u)) (v_out : Fin stOut.numCache) (f_end : ℕ)
      (hpre1 : H_start <+: H_mw)
      (hpre2 : H_mw <+: H_end)
      (hval : IsValidBatchSeqFrom U X_init H_end)
      (hpref : ParAllPrefixesValid N Λ P H_end)
      (hcost_le : P.totalCost H_end ≤ T' * N')
      (hf_le : f_end ≤ fMax)
      (hf_cost : f_end * (dMax + 1) ≤ P.totalCost H_end)
      (hops : totalOps H_end ≤ ops_outer + ((s_cur + 1) + f_end) * (2 * r * nStage))
      (hlen : H_end.length ≤ s_cur + ((s_cur + 1) + f_end) * (2 * r * eInLen))
      (hvalid_out : stOut.IsValidState N Λ_out X_target (P.memOf H_mw) v_out)

private noncomputable def parRunCollapse
    {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β B N' : ℕ}
    {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U}
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ))
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (stOut : ParCacheStruct u bCell (C * N) rest (parBOut N wEff w₁ rest T' a b β ρ B) (ρ / 3) U)
    (hstOut : ∀ (X : Finset (Fin (2 ^ u))) (Λ' : ℝ), 1 ≤ Λ' →
      ∀ (M : Fin (parRL w₁ rest a b β + 1) → Mem bCell (C * N))
        (v : Fin (parRL w₁ rest a b β + 1) → Fin st.numCache)
        (Xj : Fin (parRL w₁ rest a b β + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N →
        (∑ j : Fin (parRL w₁ rest a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
          parDMax N w₁ rest T' a b β →
        (∀ i j : Fin (parRL w₁ rest a b β + 1), i < j →
          ((st.probeOverlap (v i) (v j)).card : ℝ) <
            parEpsBurst w₁ rest a b β ρ * (U.card : ℝ)) →
        (∀ j : Fin (parRL w₁ rest a b β + 1), X ⊆ Xj j ∧ st.IsValidState N Λ' (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ') X (M ⟨0, by omega⟩) vOut)
    (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (s_cur ops_outer : ℕ) (hs_le : s_cur ≤ parKOut rest a b β) (hops_le : ops_outer ≤ parNOut N')
    (H_start : List (Batch u)) (X_target : Finset (Fin (2 ^ u)))
    (hXtarget : X_target ⊆ seqSetState X_init H_start) :
    (fuel f_cur : ℕ) → (H_mw : List (Batch u)) →
    parFMax N w₁ rest a b β N' + 1 ≤ f_cur + fuel →
    f_cur ≤ parFMax N w₁ rest a b β N' →
    H_start <+: H_mw →
    IsValidBatchSeqFrom U X_init H_mw →
    ParAllPrefixesValid N Λ P H_mw →
    P.totalCost H_mw ≤ T' * N' →
    f_cur * (parDMax N w₁ rest T' a b β + 1) ≤ P.totalCost H_mw →
    totalOps H_mw ≤ ops_outer + (s_cur + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) →
    H_mw.length ≤ s_cur + (s_cur + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) →
    ParCollapseRes stOut N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
      (parFMax N w₁ rest a b β N') (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
      (β ^ parEParam ((w₁ + 1) :: rest) a b) s_cur ops_outer
      Λ (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) P H_start X_target
  | 0, f_cur, _, hfuel, hf_le, _, _, _, _, _, _, _ => by exfalso; omega
  | fuel + 1, f_cur, H_mw, hfuel, hf_le, hpre, hval, hpref, hcost_le, hf_cost, hops, hlen =>
      have hMwOps : totalOps H_mw + 2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β ≤ N' := by
        have hb := par_ops_budget_delete_free hStep hN'lo
        have hmul : (s_cur + f_cur + 1) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤
            (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
              (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) :=
          Nat.mul_le_mul_right _ (by omega)
        have hadd : (s_cur + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) +
            2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β =
            (s_cur + f_cur + 1) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) := by ring
        omega
      have hMwLen : H_mw.length + 2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b ≤
          β ^ parEParam ((w₁ + 1) :: rest) a b := by
        have hb := par_batches_budget_delete_free hStep hN'hi
        have hmul : (s_cur + f_cur + 1) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) ≤
            (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
              (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) :=
          Nat.mul_le_mul_right _ (by omega)
        have hadd : (s_cur + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) +
            2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b =
            (s_cur + f_cur + 1) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) := by ring
        omega
      have hinit_heavy : ∃ H_a ∈ [H_mw],
          parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤
            ((st.probeOverlap (P.cacheOf H_mw) (P.cacheOf H_a)).card : ℝ) := by
        refine ⟨H_mw, by simp, ?_⟩
        rw [probeOverlap_self_of_rootNonempty st hrr]
        have heps_le : parEpsBurst w₁ rest a b β ρ ≤ ρ := by
          have h1 := (par_epsBurst_bounds hStep hρlo).2.1
          have hρp : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg _)) (st.hActiveCard _)
      match parRunStages ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
          hHit_heavy hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P H_mw hMwOps hMwLen
          (2 * parRL w₁ rest a b β) 0 0 H_mw [H_mw]
          (by omega) (by simp) (by simp) (by simpa using par_rL_pos hStep)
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
          have hf_cost' : (f_cur + 1) * (parDMax N w₁ rest T' a b β + 1) ≤ P.totalCost H_end := by
            have : (f_cur + 1) * (parDMax N w₁ rest T' a b β + 1) =
                f_cur * (parDMax N w₁ rest T' a b β + 1) + (parDMax N w₁ rest T' a b β + 1) := by ring
            omega
          have hf_le' : f_cur + 1 ≤ parFMax N w₁ rest a b β N' := by
            unfold parFMax
            have hden_pos : 0 < 20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β :=
              Nat.mul_pos (Nat.mul_pos (by omega) (par_rL_pos hStep)) (par_nStage_bounds hStep).1
            rw [Nat.le_div_iff_mul_le hden_pos]
            have hT'pos : 0 < T' := by have := hStep.hT'; omega
            have hmul_T : T' * ((f_cur + 1) * (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)) ≤
                T' * N' := by
              have hd_eq : T' * ((f_cur + 1) * (20 * parRL w₁ rest a b β * parNStage N w₁ rest a b β)) =
                  (f_cur + 1) * parDMax N w₁ rest T' a b β := by unfold parDMax; ring
              have hlt : (f_cur + 1) * parDMax N w₁ rest T' a b β ≤
                  (f_cur + 1) * (parDMax N w₁ rest T' a b β + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ _)
              omega
            exact Nat.le_of_mul_le_mul_left hmul_T hT'pos
          have he_ops' :
              totalOps H_end ≤
                ops_outer + (s_cur + (f_cur + 1)) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) := by
            have : (s_cur + (f_cur + 1)) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) =
                (s_cur + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) +
                  2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β := by ring
            omega
          have he_len' :
              H_end.length ≤ s_cur + (s_cur + (f_cur + 1)) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) := by
            have : (s_cur + (f_cur + 1)) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) =
                (s_cur + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) +
                  2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b := by ring
            omega
          parRunCollapse ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
            hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
            s_cur ops_outer hs_le hops_le H_start X_target hXtarget
            fuel (f_cur + 1) H_end (by omega) hf_le' (hpre.trans he_pre) he_val he_pref
            he_cost_le hf_cost' he_ops' he_len'
      | .succeeded H_end G he_pre he_val he_pref he_cost_le he_cost_mw he_ops he_len
          hG_len hG_head hG_pre hG_mono hG_low =>
          let M : Fin (parRL w₁ rest a b β + 1) → Mem bCell (C * N) :=
            fun j => P.memOf (G[j.val]'(by omega))
          let v : Fin (parRL w₁ rest a b β + 1) → Fin st.numCache :=
            fun j => P.cacheOf (G[j.val]'(by omega))
          let Xj : Fin (parRL w₁ rest a b β + 1) → Finset (Fin (2 ^ u)) :=
            fun j => seqSetState X_init (G[j.val]'(by omega))
          have hDist :
              (∑ j : Fin (parRL w₁ rest a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
                parDMax N w₁ rest T' a b β := by
            let f : ℕ → ℕ := fun k =>
              if hk : k < G.length then P.totalCost (G[k]'hk) else P.totalCost H_end
            have hterm : ∀ j : Fin (parRL w₁ rest a b β),
                Internal.hammingDist (M j.castSucc) (M j.succ) ≤ f (j.val + 1) - f j.val := by
              intro j
              have h1 : j.val < G.length := by omega
              have h2 : j.val + 1 < G.length := by omega
              dsimp [M, f]
              rw [dite_eq_left h2, dite_eq_left h1]
              exact hammingDist_memOf_of_prefix P
                (hG_mono j.val (j.val + 1) h1 h2 (Nat.lt_succ_self _))
            have hmono : ∀ k < parRL w₁ rest a b β, f k ≤ f (k + 1) := by
              intro k hk
              have h1 : k < G.length := by omega
              have h2 : k + 1 < G.length := by omega
              dsimp [f]; rw [dite_eq_left h1, dite_eq_left h2]
              exact totalCost_le_of_prefix P (hG_mono k (k + 1) h1 h2 (Nat.lt_succ_self _))
            have htel := sum_nat_sub_telescope f hmono
            have hf0 : f 0 = P.totalCost H_mw := by
              dsimp [f]; rw [dite_eq_left (by omega), hG_head]
            have hfr : f (parRL w₁ rest a b β) ≤ P.totalCost H_end := by
              dsimp [f]; rw [dite_eq_left (by omega)]
              exact totalCost_le_of_prefix P (hG_pre (parRL w₁ rest a b β) (by omega)).2
            have hsum_le :
                (∑ j : Fin (parRL w₁ rest a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
                  ∑ j : Fin (parRL w₁ rest a b β), (f (j.val + 1) - f j.val) :=
              Finset.sum_le_sum fun j _ => hterm j
            omega
          have hOverlap : ∀ i j : Fin (parRL w₁ rest a b β + 1), i < j →
              ((st.probeOverlap (v i) (v j)).card : ℝ) <
                parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) :=
            fun i j hij => hG_low i.val j.val (by omega) (by omega) hij
          have hValid : ∀ j : Fin (parRL w₁ rest a b β + 1),
              X_target ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j) := by
            intro j
            have hj : j.val < G.length := by omega
            refine ⟨hXtarget.trans (seqSetState_subset_of_prefix X_init
              (hpre.trans (hG_pre j.val hj).1)),
              parIsValidState_of_prefix hInitValid (hG_pre j.val hj).2 he_pref⟩
          have hM0 : M ⟨0, by omega⟩ = P.memOf H_mw := by
            dsimp [M]; exact congrArg P.memOf hG_head
          have hBaseDist : Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N := by
            rw [hM0]
            have h1 := P.hammingDist_le_totalCost H_mw
            have h2 : P.totalCost H_mw ≤ P.totalCost H_end := totalCost_le_of_prefix P he_pre
            have h3 : T' * N' ≤ T' * N := Nat.mul_le_mul_left T' hN'hi
            omega
          have hexOut := hstOut X_target Λ hΛlo M v Xj hBaseDist hDist hOverlap hValid
          let v_out : Fin stOut.numCache := Classical.choose hexOut
          have hv_out_valid :
              stOut.IsValidState N (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) X_target
                (P.memOf H_mw) v_out := by
            have hspec := Classical.choose_spec hexOut
            exact hM0 ▸ hspec
          have hmw_le_end : P.totalCost H_mw ≤ P.totalCost H_end :=
            totalCost_le_of_prefix P he_pre
          have he_ops' :
              totalOps H_end ≤
                ops_outer + ((s_cur + 1) + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) := by
            have : ((s_cur + 1) + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) =
                (s_cur + f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) +
                  2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β := by ring
            omega
          have he_len' :
              H_end.length ≤ s_cur + ((s_cur + 1) + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) := by
            have : ((s_cur + 1) + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) =
                (s_cur + f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) +
                  2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b := by ring
            omega
          .succeeded H_mw H_end v_out f_cur hpre he_pre he_val he_pref he_cost_le hf_le
            (le_trans hf_cost hmw_le_end) he_ops' he_len' hv_out_valid

private structure ParOuterState {u bCell S w₁ B B_out N' : ℕ} {rest : List ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : ParCacheStruct u bCell S rest B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen kOut nOut : ℕ) (Λ Λ_out : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init) where
  X_out : Finset (Fin (2 ^ u))
  s_cur : ℕ
  ops_out : ℕ
  prevMw : List (Batch u)
  H_mw : List (Batch u)
  H_end : List (Batch u)
  v_out : Fin stOut.numCache
  f_cur : ℕ
  hs_le : s_cur ≤ kOut
  hops_le : ops_out ≤ nOut
  hf_le : f_cur ≤ fMax
  hXsub : X_out ⊆ seqSetState X_init H_end
  hprev_pre : prevMw <+: H_mw
  hmw_pre : H_mw <+: H_end
  hval : IsValidBatchSeqFrom U X_init H_end
  hpref : ParAllPrefixesValid N Λ P H_end
  hcost_le : P.totalCost H_end ≤ T' * N'
  hf_cost : f_cur * (dMax + 1) ≤ P.totalCost H_end
  htot_ops : totalOps H_end ≤ ops_out + ((s_cur + 1) + f_cur) * (2 * r * nStage)
  hlen : H_end.length ≤ s_cur + ((s_cur + 1) + f_cur) * (2 * r * eInLen)
  hvalid_out : stOut.IsValidState N Λ_out X_out (P.memOf H_mw) v_out

private inductive ParOuterRes {u bCell S w₁ B B_out N' : ℕ} {rest : List ℕ} {ρ ρ_out : ℝ}
    {U X_init : Finset (Fin (2 ^ u))}
    {st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (stOut : ParCacheStruct u bCell S rest B_out ρ_out U)
    (N T' r dMax fMax nStage eInLen kOut nOut maxLen : ℕ) (Λ Λ_out : ℝ)
    (P : ParOnlinePlayer st X_init N' M_init v_init) where
  | ok (ost : ParOuterState stOut N T' r dMax fMax nStage eInLen kOut nOut Λ Λ_out P)
  | abort (H_bad : List (Batch u)) (hw : ParIsWitness N T' maxLen Λ P H_bad)
  | invalid

private noncomputable def parOuterStep
    {N u bCell wEff C w₁ : ℕ} {rest : List ℕ} {kC T' a b c lam β B N' : ℕ}
    {ρ Λ₀ Λ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U}
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (hitQ : Fin st.numCache → Finset (Fin (C * N)))
    (hitU : Fin st.numCache → Finset (Fin (2 ^ u)))
    (hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β)
    (hHitU_sub : ∀ v, hitU v ⊆ st.active v)
    (hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ))
    (hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ))
    (hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ))
    {M_init : Mem bCell (C * N)} {v_init : Fin st.numCache}
    (stOut : ParCacheStruct u bCell (C * N) rest (parBOut N wEff w₁ rest T' a b β ρ B) (ρ / 3) U)
    (hstOut : ∀ (X : Finset (Fin (2 ^ u))) (Λ' : ℝ), 1 ≤ Λ' →
      ∀ (M : Fin (parRL w₁ rest a b β + 1) → Mem bCell (C * N))
        (v : Fin (parRL w₁ rest a b β + 1) → Fin st.numCache)
        (Xj : Fin (parRL w₁ rest a b β + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_init (M ⟨0, by omega⟩) ≤ T' * N →
        (∑ j : Fin (parRL w₁ rest a b β), Internal.hammingDist (M j.castSucc) (M j.succ)) ≤
          parDMax N w₁ rest T' a b β →
        (∀ i j : Fin (parRL w₁ rest a b β + 1), i < j →
          ((st.probeOverlap (v i) (v j)).card : ℝ) <
            parEpsBurst w₁ rest a b β ρ * (U.card : ℝ)) →
        (∀ j : Fin (parRL w₁ rest a b β + 1), X ⊆ Xj j ∧ st.IsValidState N Λ' (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ') X (M ⟨0, by omega⟩) vOut)
    (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (hXinit : X_init.card + N' ≤ N)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init)
    (res : ParOuterRes stOut N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
      (parFMax N w₁ rest a b β N') (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
      (parKOut rest a b β) (parNOut N') (β ^ parEParam ((w₁ + 1) :: rest) a b)
      Λ (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) P)
    (batch : Batch u) :
    ParOuterRes stOut N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
      (parFMax N w₁ rest a b β N') (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
      (parKOut rest a b β) (parNOut N') (β ^ parEParam ((w₁ + 1) :: rest) a b)
      Λ (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) P :=
  match res with
  | .abort H_bad hw => .abort H_bad hw
  | .invalid => .invalid
  | .ok ost =>
      if hcond : IsValidBatch U ost.X_out batch ∧
          ost.s_cur + 1 ≤ parKOut rest a b β ∧
          ost.ops_out + batch.length ≤ parNOut N' then
        let X_next := applyBatch ost.X_out batch
        let s_next := ost.s_cur + 1
        let ops_next := ost.ops_out + batch.length
        let bFilt := filterBatch (seqSetState X_init ost.H_end) batch
        let H_start := if bFilt = [] then ost.H_end else ost.H_end ++ [bFilt]
        have hstart_pre : ost.H_end <+: H_start := by
          dsimp [H_start]; split_ifs
          · exact List.prefix_rfl
          · exact ⟨[bFilt], rfl⟩
        have hstart_val : IsValidBatchSeqFrom U X_init H_start := by
          dsimp [H_start]; split_ifs with hbf
          · exact ost.hval
          · rw [IsValidBatchSeqFrom_append]
            exact ⟨ost.hval, ⟨filterBatch_valid ost.hXsub hcond.1 hbf, trivial⟩⟩
        have hstart_ops :
            totalOps H_start ≤
              ops_next + (s_next + ost.f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) := by
          dsimp [H_start, ops_next, s_next]; split_ifs
          · have := ost.htot_ops; omega
          · rw [totalOps_append]; simp only [totalOps_cons, totalOps_nil, add_zero]
            have hfl : bFilt.length ≤ batch.length :=
              filterBatch_length_le (seqSetState X_init ost.H_end) batch
            have := ost.htot_ops; omega
        have hstart_len :
            H_start.length ≤ s_next + (s_next + ost.f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) := by
          dsimp [H_start, s_next]; split_ifs
          · have := ost.hlen; omega
          · rw [List.length_append, List.length_singleton]; have := ost.hlen; omega
        have hstart_ops_N' : totalOps H_start ≤ N' := by
          have hb := par_ops_budget_delete_free hStep hN'lo
          have hmul : (s_next + ost.f_cur) * (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) ≤
              (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
                (2 * parRL w₁ rest a b β * parNStage N w₁ rest a b β) :=
            Nat.mul_le_mul_right _ (by have := ost.hf_le; have := hcond.2.1; omega)
          have := hcond.2.2; omega
        have hstart_len_max : H_start.length ≤ β ^ parEParam ((w₁ + 1) :: rest) a b := by
          have hb := par_batches_budget_delete_free hStep hN'hi
          have hmul : (s_next + ost.f_cur) * (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) ≤
              (parKOut rest a b β + parFMax N w₁ rest a b β N' + 1) *
                (2 * parRL w₁ rest a b β * β ^ parEIn w₁ rest a b) :=
            Nat.mul_le_mul_right _ (by have := ost.hf_le; have := hcond.2.1; omega)
          have := hcond.2.1; omega
        have hXnext_sub : X_next ⊆ seqSetState X_init H_start := by
          have hsup := applyBatch_filterBatch_supset ost.hXsub batch
          dsimp [H_start, X_next]; split_ifs with hbf
          · simpa [bFilt, hbf, applyBatch] using hsup
          · rw [seqSetState_append]; simpa [bFilt] using hsup
        if hclean : ParAllPrefixesValid N Λ P H_start ∧ P.totalCost H_start ≤ T' * N' then
          have hf_cost_start : ost.f_cur * (parDMax N w₁ rest T' a b β + 1) ≤ P.totalCost H_start :=
            le_trans ost.hf_cost (totalCost_le_of_prefix P hstart_pre)
          match parRunCollapse ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
              hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
              s_next ops_next hcond.2.1 hcond.2.2 H_start X_next hXnext_sub
              (parFMax N w₁ rest a b β N' + 1 - ost.f_cur) ost.f_cur H_start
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
                hf_cost := hf_cost'
                htot_ops := hops'
                hlen := hlen'
                hvalid_out := hvalid_out'
              }
        else
          have hbad : ¬ ParAllPrefixesValid N Λ P H_start ∨ T' * N' < P.totalCost H_start := by
            by_cases hp : ParAllPrefixesValid N Λ P H_start
            · right; exact Nat.lt_of_not_ge (fun hle => hclean ⟨hp, hle⟩)
            · exact Or.inl hp
          .abort H_start (parIsWitness_of_not_clean hstart_val hstart_ops_N' hstart_len_max hbad)
      else
        .invalid

private lemma par_inductive_step_rootNonempty
    {w₁ : ℕ} {rest : List ℕ}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (ihOut : ParInductiveClaim rest)
    {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
    (hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀)
    {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell (C * N) ((w₁ + 1) :: rest) B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (N' : ℕ) (Λ : ℝ)
    (_hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
    (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
    (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ((w₁ + 1) :: rest) a b)
    (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
    (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
    (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
    (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
    (hInitValid : st.IsValidState N Λ X_init M_init v_init)
    (P : ParOnlinePlayer st X_init N' M_init v_init) :
    ∃ H : List (Batch u),
      IsValidBatchSeq U X_init N' H ∧
      H.length ≤ β ^ parEParam ((w₁ + 1) :: rest) a b ∧
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
          ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
              (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
       T' * N' < P.totalCost H) := by
  have hS2 : 2 ≤ C * N := by
    have := hStep.hC; have := hStep.hN; nlinarith
  have hS : 0 < C * N := by omega
  have hρpos : 0 < ρ := lt_of_lt_of_le (by have := hStep.hβ1; positivity) hρlo
  -- Step 1: Extract multi-coordinate Round-1 hitting pairs `(hitQ v, hitU v)` via Lemma 10.1.
  have hL101 : ∀ v₀ : Fin st.numCache,
      ∃ (Q : Finset (Fin (C * N))) (U' : Finset (Fin (2 ^ u))),
        Q.card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β ∧
        U' ⊆ st.active v₀ ∧
        (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ (U'.card : ℝ) ∧
        (U'.card : ℝ) ≤
          2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
            parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ∧
        (∀ x ∈ U', (st.addrSet v₀ x ∩ Q).Nonempty) ∧
        (∀ v : Fin st.numCache,
          parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
          (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
            parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
            (((U' ∩ st.active v).filter (fun x => (st.addrSet v x ∩ Q).Nonempty)).card : ℝ)) := by
    intro v₀
    obtain ⟨heps_pos, heps_le, _⟩ := par_epsBurst_bounds hStep hρlo
    obtain ⟨hs_pos, _, hs_le, _⟩ := par_sBurst_bounds hStep
    exact par_dyadic_first_probe_hitting hStep.hw24 hS2 st hrr v₀ (parEpsBurst w₁ rest a b β ρ)
      heps_pos heps_le hρhi (par_lemma101_4S_le hStep hρlo)
      (parSBurst N w₁ rest a b β) hs_pos hs_le
      (par_lemma101_s_hyp hStep hB hρlo)
      (par_lemma101_uTarget_hyp hStep hB hρlo hU)
  let hitQ : Fin st.numCache → Finset (Fin (C * N)) := fun v => Classical.choose (hL101 v)
  let hitU : Fin st.numCache → Finset (Fin (2 ^ u)) :=
    fun v => Classical.choose (Classical.choose_spec (hL101 v))
  have hHit_spec := fun v => Classical.choose_spec (Classical.choose_spec (hL101 v))
  have hHitQ_card : ∀ v, (hitQ v).card ≤ (w₁ + 1) * (wEff + 1) * parSBurst N w₁ rest a b β :=
    fun v => (hHit_spec v).1
  have hHitU_sub : ∀ v, hitU v ⊆ st.active v := fun v => (hHit_spec v).2.1
  have hHitU_lo : ∀ v,
      (1 / 2 : ℝ) * parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤ ((hitU v).card : ℝ) :=
    fun v => (hHit_spec v).2.2.1
  have hHitU_hi : ∀ v,
      ((hitU v).card : ℝ) ≤
        2 * ((w₁ + 1 : ℕ) : ℝ) * ((wEff + 1 : ℕ) : ℝ) *
          parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) :=
    fun v => (hHit_spec v).2.2.2.1
  have hHit_heavy : ∀ v₀ v,
      parEpsBurst w₁ rest a b β ρ * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
      (parEpsBurst w₁ rest a b β ρ / ((w₁ + 1 : ℕ) : ℝ)) / (128 * (wEff : ℝ)) *
        parUTarget N wEff C w₁ rest a b β ρ (U.card : ℝ) ≤
        (((hitU v₀ ∩ st.active v).filter (fun x => (st.addrSet v x ∩ hitQ v₀).Nonempty)).card : ℝ) :=
    fun v₀ => (hHit_spec v₀).2.2.2.2.2
  -- Step 2: Collapse the entire first parallel round (`(w₁ + 1) :: rest → rest`) via Lemma 10.2.
  obtain ⟨hCN_le, hB_le, hr_le, hTN_le, hdMax_le, hp1_hi, hr1, hTN1, hdMax1⟩ :=
    par_lemma102_hyps hStep hB hρlo
  obtain ⟨stOutRaw, hstOut⟩ :=
    par_direct_round_delta_collapse (N := N) hStep.hw24 hStep.hbCell_le hS hCN_le
      hρpos hρhi st hB_le M_init (parRL w₁ rest a b β) (T' * N) (parDMax N w₁ rest T' a b β)
      hr1 hr_le hTN1 hTN_le hdMax1 hdMax_le hp1_hi
  let stOut : ParCacheStruct u bCell (C * N) rest (parBOut N wEff w₁ rest T' a b β ρ B) (ρ / 3) U :=
    stOutRaw
  -- Step 3: Initial collapse `COLLAPSE_0` from `H_start = []`.
  match parRunCollapse ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
      hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
      0 0 (Nat.zero_le _) (Nat.zero_le _) [] X_init (Finset.Subset.refl X_init)
      (parFMax N w₁ rest a b β N' + 1) 0 []
      (by omega) (Nat.zero_le _) List.prefix_rfl trivial (parAllPrefixesValid_nil N Λ P)
      (by simp [ParOnlinePlayer.totalCost_nil]) (by simp) (by simp) (by simp) with
  | .abort H_bad hw => exact ⟨H_bad, parIsWitness_to_goal hw⟩
  | .succeeded H_mw0 H_end0 v_out0 f_0 _ hpre0 hval0 hpref0 hcost0 hf0_le hf0_cost
      hops0 hlen0 hvalid0 =>
      let initState : ParOuterState stOut N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
          (parFMax N w₁ rest a b β N') (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
          (parKOut rest a b β) (parNOut N')
          Λ (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) P := {
        X_out := X_init
        s_cur := 0
        ops_out := 0
        prevMw := H_mw0
        H_mw := H_mw0
        H_end := H_end0
        v_out := v_out0
        f_cur := f_0
        hs_le := Nat.zero_le _
        hops_le := Nat.zero_le _
        hf_le := hf0_le
        hXsub := subset_seqSetState X_init H_end0
        hprev_pre := List.prefix_rfl
        hmw_pre := hpre0
        hval := hval0
        hpref := hpref0
        hcost_le := hcost0
        hf_cost := hf0_cost
        htot_ops := hops0
        hlen := hlen0
        hvalid_out := hvalid0
      }
      let fStep := parOuterStep ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo hHitU_hi
        hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit hInitValid P
      let simOuter : List (Batch u) →
          ParOuterRes stOut N T' (parRL w₁ rest a b β) (parDMax N w₁ rest T' a b β)
            (parFMax N w₁ rest a b β N') (parNStage N w₁ rest a b β) (β ^ parEIn w₁ rest a b)
            (parKOut rest a b β) (parNOut N') (β ^ parEParam ((w₁ + 1) :: rest) a b)
            Λ (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ) P :=
        fun H_out => H_out.foldl fStep (.ok initState)
      have hsim_take_succ : ∀ (H_out : List (Batch u)) (j : ℕ) (hj : j < H_out.length),
          simOuter (H_out.take (j + 1)) = fStep (simOuter (H_out.take j)) (H_out[j]'hj) := by
        intro H_out j hj
        dsimp [simOuter]; rw [List.take_succ_eq_append_getElem hj, List.foldl_concat]
      have hfStep_ok : ∀ r batch ost_next,
          fStep r batch = .ok ost_next →
          ∃ ost_prev, r = .ok ost_prev ∧ ost_next.prevMw = ost_prev.H_mw ∧
            ost_next.X_out = applyBatch ost_prev.X_out batch ∧
            ost_next.s_cur = ost_prev.s_cur + 1 ∧
            ost_next.ops_out = ost_prev.ops_out + batch.length := by
        intro r batch ost_next h
        cases r with
        | abort _ _ => simp [fStep, parOuterStep] at h
        | invalid => simp [fStep, parOuterStep] at h
        | ok ost_prev =>
            refine ⟨ost_prev, rfl, ?_⟩
            dsimp [fStep, parOuterStep] at h
            by_cases hcond : IsValidBatch U ost_prev.X_out batch ∧
                ost_prev.s_cur + 1 ≤ parKOut rest a b β ∧
                ost_prev.ops_out + batch.length ≤ parNOut N'
            · rw [dite_eq_left hcond] at h
              by_cases hclean :
                  ParAllPrefixesValid N Λ P
                    (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                     then ost_prev.H_end
                     else ost_prev.H_end ++ [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ∧
                  P.totalCost
                    (if filterBatch (seqSetState X_init ost_prev.H_end) batch = []
                     then ost_prev.H_end
                     else ost_prev.H_end ++ [filterBatch (seqSetState X_init ost_prev.H_end) batch]) ≤
                    T' * N'
              · rw [dite_eq_left hclean] at h
                cases hrun : parRunCollapse ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub hHitU_lo
                    hHitU_hi hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi hU hXinit
                    hInitValid P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                | abort _ _ => rw [hrun] at h; cases h
                | succeeded _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                    rw [hrun] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
              · rw [dite_eq_right hclean] at h; cases h
            · rw [dite_eq_right hcond] at h; cases h
      have hsim_valid_not_invalid : ∀ H_out : List (Batch u),
          IsValidBatchSeqFrom U X_init H_out →
          totalOps H_out ≤ parNOut N' →
          H_out.length ≤ parKOut rest a b β →
          (∃ H_bad, ∃ hwb : ParIsWitness N T' (β ^ parEParam ((w₁ + 1) :: rest) a b) Λ P H_bad,
            simOuter H_out = .abort H_bad hwb) ∨
          ∃ ost, simOuter H_out = .ok ost ∧
            ost.X_out = seqSetState X_init H_out ∧
            ost.s_cur = H_out.length ∧
            ost.ops_out = totalOps H_out := by
        intro H_out
        induction H_out using List.reverseRecOn with
        | nil => intro _ _ _; exact Or.inr ⟨initState, rfl, rfl, rfl, rfl⟩
        | append_singleton xs batch ih_xs =>
            intro hval hops hlen
            rw [IsValidBatchSeqFrom_append] at hval
            rw [totalOps_append] at hops
            simp only [totalOps_cons, totalOps_nil, add_zero] at hops
            rw [List.length_append, List.length_singleton] at hlen
            have hsim_eq : simOuter (xs ++ [batch]) = fStep (simOuter xs) batch := by
              dsimp [simOuter]; exact List.foldl_concat _ _ _ _
            rcases ih_xs hval.1 (by omega) (by omega) with ⟨H_bad, hwb, hsim_ab⟩ |
                ⟨ost_prev, hsim_ok, hXeq, hseq, hopseq⟩
            · left; refine ⟨H_bad, hwb, ?_⟩; rw [hsim_eq, hsim_ab]; rfl
            · have hcond : IsValidBatch U ost_prev.X_out batch ∧
                  ost_prev.s_cur + 1 ≤ parKOut rest a b β ∧
                  ost_prev.ops_out + batch.length ≤ parNOut N' := by
                rw [hXeq, hseq, hopseq]; exact ⟨hval.2.1, hlen, hops⟩
              cases hres : fStep (.ok ost_prev) batch with
              | ok ost_next =>
                  obtain ⟨ost_prev', hprev_eq, _, hXn, hsn, hopsn⟩ :=
                    hfStep_ok (.ok ost_prev) batch ost_next hres
                  cases hprev_eq; right
                  refine ⟨ost_next, by rw [hsim_eq, hsim_ok, hres], ?_, ?_, ?_⟩
                  · rw [hXn, hXeq, seqSetState_append]; rfl
                  · rw [hsn, hseq, List.length_append, List.length_singleton]
                  · rw [hopsn, hopseq, totalOps_append]; simp
              | abort H_bad hwb =>
                  left; exact ⟨H_bad, hwb, by rw [hsim_eq, hsim_ok, hres]⟩
              | invalid =>
                  exfalso
                  dsimp [fStep, parOuterStep] at hres
                  rw [dite_eq_left hcond] at hres
                  by_cases hclean :
                      ParAllPrefixesValid N Λ P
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
                    cases hrun : parRunCollapse ihIn hStep hrr hitQ hitU hHitQ_card hHitU_sub
                        hHitU_lo hHitU_hi hHit_heavy stOut hstOut hN'lo hN'hi hB hρlo hρhi hΛlo hΛhi
                        hU hXinit hInitValid P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                    | abort _ _ => rw [hrun] at hres; cases hres
                    | succeeded _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hrun] at hres; cases hres
                  · rw [dite_eq_right hclean] at hres; cases hres
      -- Construct outer player `P_out` on collapsed round profile `rest`!
      let M_out0 := P.memOf H_mw0
      let P_out : ParOnlinePlayer stOut X_init (parNOut N') M_out0 v_out0 := {
        step := fun H_pref prev b =>
          match simOuter (H_pref ++ [b]) with
          | .ok ost => (P.memOf ost.H_mw, ost.v_out)
          | _ => prev
      }
      obtain ⟨hnOut_lo, hnOut_hi, hnOut_cost, hnOut_pos⟩ := par_nOut_bounds hStep hN'lo hN'hi
      obtain ⟨hρOut_lo, hΛOut_hi, hbOut_le⟩ := par_sOut_params hStep hρlo hΛhi hB
      have hΛOut_lo : 1 ≤ ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ := by
        have hr1R : (1 : ℝ) ≤ ((parRL w₁ rest a b β + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ parRL w₁ rest a b β + 1 by omega)
        nlinarith
      have hXinit_out : X_init.card + parNOut N' ≤ N := by
        have : parNOut N' ≤ N' := by unfold parNOut; omega
        omega
      obtain ⟨H_out, hHout_val, hHout_len, hHout_win⟩ :=
        ihOut (kC := kC) (Λ₀ := Λ₀) hStep.hN hStep.hC (by have := hStep.hT'; omega)
          hStep.hβ1 hStep.hw24 hStep.hbCell_le hStep.hlogS_le hStep.hβwEff (par_hβT_out hStep)
          hStep.hΛ₀ (par_hβN_out hStep) (par_hβU_out hStep)
          stOut (parNOut N') (((parRL w₁ rest a b β + 1 : ℕ) : ℝ) * Λ)
          hnOut_pos hnOut_lo hnOut_hi hρOut_lo (by linarith) hbOut_le
          hΛOut_lo hΛOut_hi hU X_init hXinit_out M_out0 v_out0 hvalid0 P_out
      rcases hsim_valid_not_invalid H_out hHout_val.2.2 hHout_val.2.1 hHout_len with
        ⟨H_bad, hwb, _⟩ | ⟨ost_final, hsim_final, _, _, _⟩
      · exact ⟨H_bad, parIsWitness_to_goal hwb⟩
      · exfalso
        have hpref_ok : ∀ k ≤ H_out.length,
            ∃ ost_k, simOuter (H_out.take k) = .ok ost_k ∧
              ost_k.X_out = seqSetState X_init (H_out.take k) ∧
              P_out.memOf (H_out.take k) = P.memOf ost_k.H_mw ∧
              P_out.cacheOf (H_out.take k) = ost_k.v_out ∧
              P.totalCost H_mw0 + P_out.totalCost (H_out.take k) ≤ P.totalCost ost_k.H_mw := by
          have hdown : ∀ k ≤ H_out.length, ∃ ost_k, simOuter (H_out.take k) = .ok ost_k := by
            intro k hk
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
            induction d generalizing k with
            | zero =>
                have hk_eq : k = H_out.length := by omega
                subst hk_eq; rw [List.take_length]; exact ⟨ost_final, hsim_final⟩
            | succ m ihm =>
                obtain ⟨ost_s, host_s⟩ := ihm (k + 1) (by omega) (by omega)
                rw [hsim_take_succ H_out k (by omega)] at host_s
                obtain ⟨ost_k, host_k, _, _, _, _⟩ := hfStep_ok _ _ ost_s host_s
                exact ⟨ost_k, host_k⟩
          intro k hk
          induction k with
          | zero =>
              refine ⟨initState, rfl, rfl, by simp [ParOnlinePlayer.memOf_nil, M_out0, initState],
                by simp [ParOnlinePlayer.cacheOf_nil, initState],
                by simp [ParOnlinePlayer.totalCost_nil, initState]⟩
          | succ m ihm =>
              obtain ⟨ost_m, host_m, hXm, hmem_m, _, hcostm⟩ := ihm (by omega)
              obtain ⟨ost_s, host_s⟩ := hdown (m + 1) hk
              have htake_eq : H_out.take (m + 1) = H_out.take m ++ [H_out[m]'(by omega)] :=
                List.take_succ_eq_append_getElem (by omega)
              have hstep_eq : fStep (.ok ost_m) (H_out[m]'(by omega)) = .ok ost_s := by
                have := hsim_take_succ H_out m (by omega)
                rw [host_m, host_s] at this; exact this.symm
              obtain ⟨ost_m', hmeq, hprev_mw, hXs, _, _⟩ := hfStep_ok _ _ ost_s hstep_eq
              cases hmeq
              have hmem_s : P_out.memOf (H_out.take (m + 1)) = P.memOf ost_s.H_mw := by
                rw [htake_eq, memOf_snoc]
                dsimp only [P_out]; rw [← htake_eq, host_s]
              have hcache_s : P_out.cacheOf (H_out.take (m + 1)) = ost_s.v_out := by
                rw [htake_eq, cacheOf_snoc]
                dsimp only [P_out]; rw [← htake_eq, host_s]
              have hpre_ms : ost_m.H_mw <+: ost_s.H_mw := hprev_mw ▸ ost_s.hprev_pre
              have hhd : Internal.hammingDist (P.memOf ost_m.H_mw) (P.memOf ost_s.H_mw) ≤
                  P.totalCost ost_s.H_mw - P.totalCost ost_m.H_mw :=
                hammingDist_memOf_of_prefix P hpre_ms
              have hmono : P.totalCost ost_m.H_mw ≤ P.totalCost ost_s.H_mw :=
                totalCost_le_of_prefix P hpre_ms
              have hcost_succ : P_out.totalCost (H_out.take (m + 1)) =
                  P_out.totalCost (H_out.take m) +
                    Internal.hammingDist (P.memOf ost_m.H_mw) (P.memOf ost_s.H_mw) := by
                rw [htake_eq, P_out.totalCost_snoc, ← htake_eq, hmem_m, hmem_s]
              refine ⟨ost_s, host_s, ?_, hmem_s, hcache_s, by omega⟩
              rw [htake_eq, seqSetState_append, ← hXm, hXs]; rfl
        rcases hHout_win with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
        · obtain ⟨ost_i, _, hXi, hmem_i, hcache_i, _⟩ := hpref_ok i hi2
          apply hnv
          rw [hmem_i, hcache_i, ← hXi]
          exact ost_i.hvalid_out
        · obtain ⟨ost_f, _, _, _, _, hcostf⟩ := hpref_ok H_out.length le_rfl
          rw [List.take_length] at hcostf
          have hmw_le_end : P.totalCost ost_f.H_mw ≤ P.totalCost ost_f.H_end :=
            totalCost_le_of_prefix P ost_f.hmw_pre
          have := ost_f.hcost_le
          omega

private theorem par_succ_head_step {w₁ : ℕ} {rest : List ℕ}
    (ihIn : ParInductiveClaim (w₁ :: rest))
    (ihOut : ParInductiveClaim rest) :
    ParInductiveClaim ((w₁ + 1) :: rest) := by
  intro N u bCell wEff C kC T' a b c lam β Λ₀ hN hC hT' hβ1 hw24 hbCell_le hlogS_le hβwEff
    hβT hΛ₀ hβN hβU B ρ U st N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
    X_init hXinit M_init v_init hInitValid P
  have hStep : ParStepHyp N u bCell wEff C w₁ rest kC T' a b c lam β Λ₀ :=
    ⟨hN, hC, hT', hβ1, hw24, hbCell_le, hlogS_le, hβwEff, hβT, hΛ₀, hβN, hβU⟩
  have hS : 0 < C * N := Nat.mul_pos (by omega) (by omega)
  let stPad := st.padRoot hS
  let PPad : ParOnlinePlayer stPad X_init N' M_init v_init := ⟨P.step⟩
  have hrun_eq : ∀ L : List (Batch u), PPad.run L = P.run L := fun L => by
    induction L with
    | nil => rfl
    | cons bt r ih => simp only [ParOnlinePlayer.run, ih]; rfl
  have hInitPad : stPad.IsValidState N Λ X_init M_init v_init :=
    (st.padRoot_isValidState hS M_init v_init).mpr hInitValid
  obtain ⟨H, hval, hlen, hwin⟩ :=
    par_inductive_step_rootNonempty ihIn ihOut hStep stPad
      (fun v x _ => st.padRoot_isRootNonempty hS v x)
      N' Λ hN'pos hN'lo hN'hi hρlo hρhi hB hΛlo hΛhi hU
      X_init hXinit M_init v_init hInitPad PPad
  refine ⟨H, hval, hlen, ?_⟩
  rcases hwin with ⟨i, hi1, hi2, hnv⟩ | hcost
  · left
    refine ⟨i, hi1, hi2, fun hvalid => hnv ?_⟩
    change stPad.IsValidState N Λ (seqSetState X_init (H.take i))
      (PPad.run (H.take i).reverse).1 (PPad.run (H.take i).reverse).2.1
    rw [hrun_eq]
    exact (st.padRoot_isValidState hS _ _).mpr hvalid
  · right
    change T' * N' < (PPad.run H.reverse).2.2 at hcost
    rwa [hrun_eq] at hcost

end InductiveStep

/-! ## 4. Main Theorem: Proposition 10.1(1) (`par_inductive_depth_lower_bound`) -/

set_option linter.unusedVariables false in
/-- **Proposition 10.1(1) (Parallel Delete-Free Base-`β` Inductive Round-Profile Lower Bound).** -/
theorem par_inductive_depth_lower_bound
    (ws : List ℕ) :
    ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
      (hN : 16 ≤ N)
      (hC : 1 ≤ C)
      (hT' : 1 ≤ T')
      (hβ1 : 1000000 ≤ β)
      (hw24 : 24 ≤ wEff)
      (hbCell_le : bCell ≤ wEff)
      (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
      (hβwEff : wEff ≤ β)
      (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
      (hΛ₀ : 1 ≤ Λ₀)
      (hβN : β ^ parEMax ws a b c lam ≤ N)
      (hβU : (N : ℝ) * (C : ℝ) ^ (kC + ws.sum) * Λ₀ * (β : ℝ) ^ parEMax ws a b c lam ≤ (2 : ℝ) ^ u)
      {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
      (st : ParCacheStruct u bCell (C * N) ws B ρ U)
      (N' : ℕ) (Λ : ℝ)
      (hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
      (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
      (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ws a b)
      (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
      (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
      (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
      (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
      (hInitValid : st.IsValidState N Λ X_init M_init v_init)
      (P : ParOnlinePlayer st X_init N' M_init v_init),
      ∃ H : List (Batch u),
        IsValidBatchSeq U X_init N' H ∧
        H.length ≤ β ^ parEParam ws a b ∧
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
            ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
                (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
         T' * N' < P.totalCost H) := by
  change ParInductiveClaim ws
  induction ws with
  | nil => exact par_base_case_nil
  | cons w rest ihRest =>
      induction w with
      | zero => exact par_zero_head_step ihRest
      | succ w₁ ihHead => exact par_succ_head_step ihHead ihRest

end CellProbeMembership.Parallel
