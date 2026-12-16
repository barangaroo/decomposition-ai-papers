import Solution.InductiveBound

/-!
# Endgame: Closing All Target Theorems

Connects the clean-state batch-player reductions (`Solution.CleanState`) with Theorem 4.1
(`inductive_depth_lower_bound` in `Solution.InductiveBound`) via the singleton-cache structure
`mkSingletonCacheStruct`, deriving:
- `depthExp_le_thm` (from `Solution.Params`),
- `asymmetric_worst_case_query_thm` (Theorem 1.1(a)),
- `asymmetric_amortized_query_thm` (Theorem 1.1(b)),
- `symmetric_quantitative_bound_thm` (Corollary 1.2),
- `positive_resolution_delete_free_thm`, and
- `positive_resolution_thm`.
-/

namespace CellProbeMembership.Internal

/-! ## 1. Singleton-Cache Structure and Player Lifting -/

/-- Singleton-cache `(L, 0, 1)`-structure on `Finset.univ` assigning `R x` to every key `x`. -/
def mkSingletonCacheStruct (w S L : ℕ)
    (R : Fin (2 ^ w) → ROTree w S) (hDepth : ∀ x, (R x).depth ≤ L) :
    CacheStruct w S L 0 1 Finset.univ where
  numCache := 1
  hNumPos := Nat.zero_lt_one
  hNumLe := le_rfl
  active := fun _ => Finset.univ
  hActiveSub := fun _ => Finset.Subset.refl _
  hActiveCard := fun _ => by simp
  rtree := fun _ x => R x
  hDepth := fun _ x _ => hDepth x

/-- Lift a cache-free `(M₀, step)` batch player from `Solution.CleanState` to an `OnlinePlayer`
over `mkSingletonCacheStruct`. -/
def mkSingletonOnlinePlayer {w S L : ℕ}
    {R : Fin (2 ^ w) → ROTree w S} {hDepth : ∀ x, (R x).depth ≤ L}
    (N' : ℕ) (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ)
    (hDist : ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
      ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
          (step (H.take i)).1 ≤ (step (H.take i)).2) :
    OnlinePlayer (mkSingletonCacheStruct w S L R hDepth) ∅ N' M₀ ⟨0, Nat.zero_lt_one⟩ where
  step := fun H => ((step H).1, ⟨0, Nat.zero_lt_one⟩, (step H).2)
  hStepDist := hDist

/-- Common space-independent AMQ contradiction driver applying `inductive_depth_lower_bound`
with `(a, b, c, lam) = (0, 1, 0, 0)`, `kC = 0`, `B = 0`, `ρ = 1`, `Λ = Λ₀`, `U = Finset.univ`,
`X_init = ∅` (and **no upper bound `C ≤ β`**). -/
theorem contradiction_of_clean_amq_player
    {N w C L T' β N' : ℕ} {Λ₀ : ℝ}
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hΛ₀ : 1 ≤ Λ₀)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * Λ₀ * (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ w)
    (hN'pos : 1 ≤ N')
    (hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ))
    (hN'hi : N' ≤ N)
    (R : Fin (2 ^ w) → ROTree w (C * N))
    (hDepth : ∀ x, (R x).depth ≤ L)
    (M₀ : Mem w (C * N))
    (step : List (Batch w) → Mem w (C * N) × ℕ)
    (hM₀ : ((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true).card : ℝ) ≤
      Λ₀ * (N : ℝ))
    (hPlay : ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        (∀ x ∈ seqSetState ∅ (H.take i), (R x).eval (step (H.take i)).1 = true) ∧
        (((Finset.univ.filter fun x : Fin (2 ^ w) =>
            (R x).eval (step (H.take i)).1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
          (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
      ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ T' * N') :
    False := by
  let st := mkSingletonCacheStruct w (C * N) L R hDepth
  let v₀ : Fin st.numCache := ⟨0, Nat.zero_lt_one⟩
  have hInitValid : st.IsValidState N Λ₀ ∅ M₀ v₀ := by
    refine ⟨by simp [st, mkSingletonCacheStruct], ?_⟩
    have heq : (st.active v₀).filter (fun x => (st.rtree v₀ x).eval M₀ = true) =
        Finset.univ.filter (fun x => (R x).eval M₀ = true) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [st, mkSingletonCacheStruct]
    rw [heq]
    exact hM₀
  let P := mkSingletonOnlinePlayer (hDepth := hDepth) N' M₀ step (fun H hH => (hPlay H hH).2.1)
  have hU : (2 : ℝ) ^ w / ((C : ℝ) ^ 0 * (β : ℝ) ^ 0) ≤
      ((Finset.univ : Finset (Fin (2 ^ w))).card : ℝ) := by
    simp
  have hβU' : (N : ℝ) * (C : ℝ) ^ (0 + L) * Λ₀ * (β : ℝ) ^ eMax L 0 1 0 0 ≤ (2 : ℝ) ^ w := by
    simpa [depthExp] using hβU
  obtain ⟨H, hH, _, hbad⟩ :=
    inductive_depth_lower_bound L (kC := 0) (a := 0) (b := 1) (c := 0) (lam := 0) (Λ₀ := Λ₀)
      hN hw hC hT' hβ1 hβw hβT hΛ₀ hβN hβU'
      st N' Λ₀ hN'pos (by simpa using hN'lo) hN'hi
      (by simp) le_rfl (by simp; positivity) hΛ₀ (by simp) hU
      ∅ (by simpa using hN'hi) M₀ v₀ hInitValid P
  obtain ⟨hEval, _, hCost⟩ := hPlay H hH
  rcases hbad with ⟨i, hi1, hi2, hnv⟩ | hgt
  · apply hnv
    have hne : H.take i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_take_of_le hi2] at hlen
      simp at hlen
      omega
    have hmem : P.memOf (H.take i) = (step (H.take i)).1 := by
      simp [OnlinePlayer.memOf, hne, P, mkSingletonOnlinePlayer]
    have hcache : P.cacheOf (H.take i) = v₀ := by
      simp [OnlinePlayer.cacheOf, hne, P, mkSingletonOnlinePlayer, v₀]
    rw [hmem, hcache]
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hEval i hi1 hi2).1 x (Finset.mem_inter.mp hx).1
    · have heq : (st.active v₀).filter (fun x => (st.rtree v₀ x).eval (step (H.take i)).1 = true) =
          Finset.univ.filter (fun x => (R x).eval (step (H.take i)).1 = true) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [st, mkSingletonCacheStruct]
      rw [heq]
      exact (hEval i hi1 hi2).2
  · have hPcost : P.totalCost H = ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 := rfl
    omega

/-- Specialization of `contradiction_of_clean_amq_player` to exact membership (`Λ₀ = 1`, no `C ≤ β`). -/
theorem contradiction_of_clean_player
    {N w C L T' β N' : ℕ}
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ w)
    (hN'pos : 1 ≤ N')
    (hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ))
    (hN'hi : N' ≤ N)
    (R : Fin (2 ^ w) → ROTree w (C * N))
    (hDepth : ∀ x, (R x).depth ≤ L)
    (M₀ : Mem w (C * N))
    (step : List (Batch w) → Mem w (C * N) × ℕ)
    (hM₀ : ∀ x : Fin (2 ^ w), (R x).eval M₀ = false)
    (hPlay : ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        ∀ x : Fin (2 ^ w),
          (R x).eval (step (H.take i)).1 = decide (x ∈ seqSetState ∅ (H.take i))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
          (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
      ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ T' * N') :
    False := by
  refine contradiction_of_clean_amq_player (Λ₀ := 1) hN hw hC hT' hβ1 hβw hβT le_rfl hβN
    (by simpa using hβU) hN'pos hN'lo hN'hi R hDepth M₀ step ?_ ?_
  · have hemp : (Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true) = ∅ := by
      ext x; simp [hM₀ x]
    rw [hemp]; simp
  · intro H hH
    obtain ⟨hEval, hDist, hCost⟩ := hPlay H hH
    refine ⟨fun i hi1 hi2 => ⟨fun x hx => by simpa [hEval i hi1 hi2 x] using hx, ?_⟩, hDist, hCost⟩
    have hfilt :
        (Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval (step (H.take i)).1 = true) =
          seqSetState ∅ (H.take i) := by
      ext x; simp [hEval i hi1 hi2 x]
    rw [hfilt, one_mul]
    have hcard : (seqSetState ∅ (H.take i)).card ≤ N := by
      have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) (H.take i)
      have ht := totalOps_take_le H i
      have htot := hH.2.1
      simp only [Finset.card_empty, zero_add] at hc
      omega
    exact_mod_cast hcard

/-! ## 2. Analytic Helper for Corollary 1.2 -/

private lemma eventually_mul_logb_pow_six_le_self (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, B ≤ t → M * (Real.logb 2 t) ^ 6 ≤ t := by
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  let c : ℝ := M' * (32 : ℝ) ^ 6
  have hc : 0 ≤ c := by positivity
  refine ⟨max 1 (c ^ 2), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htc : c ^ 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 ≤ t := by linarith
  let t₁ : ℝ := Real.sqrt t
  let t₂ : ℝ := Real.sqrt t₁
  let t₃ : ℝ := Real.sqrt t₂
  let t₄ : ℝ := Real.sqrt t₃
  have ht₁_ge : 1 ≤ t₁ := by simpa [t₁] using Real.sqrt_le_sqrt ht1
  have ht₂_ge : 1 ≤ t₂ := by simpa [t₂] using Real.sqrt_le_sqrt ht₁_ge
  have ht₃_ge : 1 ≤ t₃ := by simpa [t₃] using Real.sqrt_le_sqrt ht₂_ge
  have ht₄_ge : 1 ≤ t₄ := by simpa [t₄] using Real.sqrt_le_sqrt ht₃_ge
  have hsq1 : t₁ ^ 2 = t := Real.sq_sqrt ht0
  have hsq2 : t₂ ^ 2 = t₁ := Real.sq_sqrt (by linarith)
  have hsq3 : t₃ ^ 2 = t₂ := Real.sq_sqrt (by linarith)
  have hsq4 : t₄ ^ 2 = t₃ := Real.sq_sqrt (by linarith)
  have hpow8 : t₄ ^ 8 = t₁ := by
    calc t₄ ^ 8 = ((t₄ ^ 2) ^ 2) ^ 2 := by ring
      _ = (t₃ ^ 2) ^ 2 := by rw [hsq4]
      _ = t₂ ^ 2 := by rw [hsq3]
      _ = t₁ := hsq2
  have hpow16 : t₄ ^ 16 = t := by
    calc t₄ ^ 16 = (t₄ ^ 8) ^ 2 := by ring
      _ = t₁ ^ 2 := by rw [hpow8]
      _ = t := hsq1
  have hlog_le : Real.log t ≤ 16 * t₄ := by
    conv_lhs => rw [← hpow16]
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < t₄ by linarith)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [four_thirds_lt_two_mul_log_two]
  have hlogb_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht1
  have hlogb_le : Real.logb 2 t ≤ 32 * t₄ := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
    nlinarith
  have hpow6_le : t₄ ^ 6 ≤ t₁ := by
    rw [← hpow8]
    exact pow_le_pow_right₀ ht₄_ge (by norm_num)
  have hlogb6 : (Real.logb 2 t) ^ 6 ≤ (32 : ℝ) ^ 6 * t₁ := by
    calc (Real.logb 2 t) ^ 6 ≤ (32 * t₄) ^ 6 := pow_le_pow_left₀ hlogb_nonneg hlogb_le 6
      _ = (32 : ℝ) ^ 6 * t₄ ^ 6 := by ring
      _ ≤ (32 : ℝ) ^ 6 * t₁ := mul_le_mul_of_nonneg_left hpow6_le (by positivity)
  have hc_le : c ≤ t₁ := by
    rw [← Real.sqrt_sq hc]
    exact Real.sqrt_le_sqrt htc
  calc M * (Real.logb 2 t) ^ 6
      ≤ M' * (Real.logb 2 t) ^ 6 :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg hlogb_nonneg 6)
    _ ≤ M' * ((32 : ℝ) ^ 6 * t₁) := mul_le_mul_of_nonneg_left hlogb6 (by linarith)
    _ = c * t₁ := by dsimp [c]; ring
    _ ≤ t₁ * t₁ := mul_le_mul_of_nonneg_right hc_le (by linarith)
    _ = t := Real.mul_self_sqrt ht0

private lemma two_mul_le_nine_pow (T : ℕ) : 2 * T ≤ 9 ^ T := by
  induction T with
  | zero => simp
  | succ k ih =>
      have h1 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      omega

private lemma twentyone_pow_mul_le_four_pow_six (T : ℕ) :
    21 ^ (2 * T) * (2 * T) ≤ (4 ^ T) ^ 6 := by
  calc 21 ^ (2 * T) * (2 * T)
      = (21 ^ 2) ^ T * (2 * T) := by rw [pow_mul]
    _ ≤ 441 ^ T * 9 ^ T := Nat.mul_le_mul_left _ (two_mul_le_nine_pow T)
    _ = (441 * 9) ^ T := (Nat.mul_pow 441 9 T).symm
    _ ≤ 4096 ^ T := Nat.pow_le_pow_left (by norm_num) T
    _ = (4 ^ 6) ^ T := by norm_num
    _ = (4 ^ T) ^ 6 := by rw [← pow_mul, mul_comm 6 T, pow_mul]

/-! ## 3. Target Theorems -/

/-- Space-independent worst-case query lower bound (no `C ≤ β` required). -/
theorem asymmetric_worst_case_query_thm
    (N w C d β : ℕ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hd : 1 ≤ d)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (tu : ℝ)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) - 2 * (d : ℝ) - 1)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsTrailingLookupSeq seq ∧
      seq.length = N ∧
      ¬ CorrectlyExecutesWorstCaseQuery D seq tu d := by
  by_contra hAll
  push Not at hAll
  obtain ⟨M₀, step, hM₀, hPlay⟩ := worst_case_query_reduction N d hN hd tu htu0 D hAll
  let T' : ℕ := Nat.ceil tu + 2 * d
  have hT' : 1 ≤ T' := by dsimp [T']; omega
  have hβT : 1000000 * 21 ^ d * T' ≤ β := by
    have hden_pos : (0 : ℝ) < 1000000 * (21 : ℝ) ^ d := by positivity
    have hceil : (Nat.ceil tu : ℝ) < tu + 1 := Nat.ceil_lt_add_one htu0
    have hT'_le : (T' : ℝ) ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) := by
      have : (T' : ℝ) = (Nat.ceil tu : ℝ) + 2 * (d : ℝ) := by dsimp [T']; push_cast; ring
      linarith
    have hmul : 1000000 * (21 : ℝ) ^ d * (T' : ℝ) ≤ (β : ℝ) := by
      have h1 := (le_div_iff₀ hden_pos).mp hT'_le
      linarith
    exact_mod_cast hmul
  have hN'lo : (N : ℝ) / (β : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
    rw [div_le_iff₀ hβ_pos]
    have hnat : N ≤ (N - 1) * β :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  exact contradiction_of_clean_player hN hw hC hT' hβ1 hβw hβT hβN hβU
    (by omega) hN'lo (Nat.sub_le N 1)
    (fun x => extractROTree d (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le d (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-- Space-independent amortized query lower bound (no `C ≤ β` required). -/
theorem asymmetric_amortized_query_thm
    (N w C β : ℕ) (tq tu : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (htq0 : 0 ≤ tq)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp (Nat.floor (2 * tq) + 1) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (Nat.floor (2 * tq) + 1) *
      (β : ℝ) ^ depthExp (Nat.floor (2 * tq) + 1) ≤ (2 : ℝ) ^ w)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) /
      (10000000 * ((Nat.floor (2 * tq) + 2 : ℕ) : ℝ) *
        (21 : ℝ) ^ (Nat.floor (2 * tq) + 1)) - 2)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesAsymmetric D seq tu tq := by
  by_contra hAll
  push Not at hAll
  set d : ℕ := Nat.floor (2 * tq) + 1 with hd_def
  have hd : 1 ≤ d := by omega
  let qu : ℕ := Nat.ceil tu + 1
  have hqu1 : 1 ≤ qu := by dsimp [qu]; omega
  let N' : ℕ := (N - 1) / qu
  let T' : ℕ := 2 * (d + 1) * qu
  have hT' : 1 ≤ T' := by dsimp [T']; nlinarith
  have hqu_β : 10000000 * (d + 1) * 21 ^ d * qu ≤ β := by
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    have hceil : (Nat.ceil tu : ℝ) < tu + 1 := Nat.ceil_lt_add_one htu0
    have hqu_le : (qu : ℝ) ≤ (β : ℝ) / (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by
      have hcast_qu : (qu : ℝ) = (Nat.ceil tu : ℝ) + 1 := by dsimp [qu]; push_cast; ring
      have hd1 : Nat.floor (2 * tq) + 2 = d + 1 := by omega
      rw [hd1] at htu
      linarith
    have hmul : 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (qu : ℝ) ≤ (β : ℝ) := by
      have h1 := (le_div_iff₀ hden_pos).mp hqu_le
      linarith
    exact_mod_cast hmul
  have hβT : 1000000 * 21 ^ d * T' ≤ β := by
    have hle : 1000000 * 21 ^ d * T' ≤ 10000000 * (d + 1) * 21 ^ d * qu := by
      dsimp [T']
      have : 1000000 * 21 ^ d * (2 * (d + 1) * qu) = 2000000 * (d + 1) * 21 ^ d * qu := by ring
      rw [this]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    exact le_trans hle hqu_β
  have h4qu_β : 4 * qu ≤ β := by
    have h21 : 1 ≤ 21 ^ d := Nat.one_le_pow _ _ (by omega)
    have hfac : 4 ≤ 10000000 * (d + 1) * 21 ^ d := by nlinarith
    exact le_trans (Nat.mul_le_mul_right qu hfac) hqu_β
  have hβ_le_N : β ≤ N := by
    have hE : 1 ≤ depthExp d := le_trans (by omega) (depthExp_pos d)
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ depthExp d := Nat.pow_le_pow_right (by omega) hE
      _ ≤ N := hβN
  have hN'pos : 1 ≤ N' := Nat.div_pos (by omega) (by omega)
  have hN'hi : N' ≤ N - 1 := Nat.div_le_self (N - 1) qu
  have hN_le_two_qu_N' : N ≤ 2 * qu * N' := by
    have hdiv := Nat.div_add_mod (N - 1) qu
    have hmod : (N - 1) % qu < qu := Nat.mod_lt (N - 1) (by omega)
    change qu * N' + (N - 1) % qu = N - 1 at hdiv
    have hqu_le : qu ≤ qu * N' := Nat.le_mul_of_pos_right qu hN'pos
    have h2eq : 2 * qu * N' = qu * N' + qu * N' := by ring
    omega
  have hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ) := by
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
    rw [div_le_iff₀ hβ_pos]
    have hnat : N ≤ N' * β := by nlinarith
    exact_mod_cast hnat
  have htu_lt_qu : tu < (qu : ℝ) := by
    have hle : tu ≤ (Nat.ceil tu : ℝ) := Nat.le_ceil tu
    have hcast : (qu : ℝ) = (Nat.ceil tu : ℝ) + 1 := by dsimp [qu]; push_cast; ring
    linarith
  have h2tq_lt_d : 2 * tq < (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * tq)
    have hcast : (d : ℝ) = (Nat.floor (2 * tq) : ℝ) + 1 := by rw [hd_def]; push_cast; ring
    linarith
  have hSlow : tu * (N' : ℝ) + tq * (N : ℝ) < ((d + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have hquN'_lt : (qu : ℝ) * (N' : ℝ) < (N : ℝ) := by
      have hnat : qu * N' < N := lt_of_le_of_lt (Nat.mul_div_le (N - 1) qu) (by omega)
      exact_mod_cast hnat
    have h1 : tu * (N' : ℝ) ≤ (qu : ℝ) * (N' : ℝ) :=
      mul_le_mul_of_nonneg_right htu_lt_qu.le (Nat.cast_nonneg N')
    have h2 : tq * (N : ℝ) ≤ (d : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    push_cast
    linarith
  have hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ) := by
    intro mu mq hmu hsum
    have h1 : tu * (mu : ℝ) ≤ (qu : ℝ) * (N' : ℝ) :=
      mul_le_mul htu_lt_qu.le (by exact_mod_cast hmu) (Nat.cast_nonneg mu) (Nat.cast_nonneg qu)
    have hmq_le : (mq : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show mq ≤ 2 * N by omega)
    have h2 : tq * (mq : ℝ) ≤ (d : ℝ) * (N : ℝ) := by
      calc tq * (mq : ℝ) ≤ tq * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hmq_le htq0
        _ = (2 * tq) * (N : ℝ) := by ring
        _ ≤ (d : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h2tq_lt_d.le (Nat.cast_nonneg N)
    have hN_real : (N : ℝ) ≤ 2 * (qu : ℝ) * (N' : ℝ) := by exact_mod_cast hN_le_two_qu_N'
    have h3 : (d : ℝ) * (N : ℝ) ≤ 2 * (d : ℝ) * (qu : ℝ) * (N' : ℝ) := by
      calc (d : ℝ) * (N : ℝ) ≤ (d : ℝ) * (2 * (qu : ℝ) * (N' : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_real (Nat.cast_nonneg d)
        _ = 2 * (d : ℝ) * (qu : ℝ) * (N' : ℝ) := by ring
    have hquN'_nonneg : (0 : ℝ) ≤ (qu : ℝ) * (N' : ℝ) := by positivity
    have hT'cast : (T' : ℝ) * (N' : ℝ) = 2 * ((d : ℝ) + 1) * (qu : ℝ) * (N' : ℝ) := by
      dsimp [T']; push_cast; ring
    linarith
  obtain ⟨M₀, step, hM₀, hPlay⟩ :=
    amortized_clean_reduction N d N' hN hd hN'pos hN'hi tu tq htu0 htq0 hSlow T' hCost D hAll
  exact contradiction_of_clean_player hN hw hC hT' hβ1 hβw hβT hβN hβU
    hN'pos hN'lo (by omega)
    (fun x => extractROTree d (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le d (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-- Proof of Corollary 1.2 (`symmetric_quantitative_bound`). -/
theorem symmetric_quantitative_bound_thm
    (w : ℕ → ℕ) (hw : IsAdmissible w) (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ D : MembershipStructure (w N) (C * N),
        ∃ seq : List (Op (w N)),
          IsValidSeq N (w N) seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesWithinAmortized D seq
            ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2
              (min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) /
                Real.logb 2 (w N : ℝ))) - 5 / 2) := by
  let Φ : ℕ → ℝ := fun N =>
    min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w N : ℝ)
  obtain ⟨B, _, hB⟩ := eventually_mul_logb_pow_six_le_self 1000000
  have hΦ_ev : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ (64 : ℕ) ≤ Φ N :=
    (admissible_phi_tendsto w hw).eventually_ge_atTop _
  have hw_ev1 : ∀ᶠ N : ℕ in Filter.atTop, ((max 1000000 (1000000 * C) : ℕ) : ℝ) ≤ (w N : ℝ) :=
    (admissible_tendsto_atTop w hw).eventually_ge_atTop _
  have hw_ev2 : ∀ᶠ N : ℕ in Filter.atTop, B ≤ (w N : ℝ) :=
    (admissible_tendsto_atTop w hw).eventually_ge_atTop B
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      (2 : ℝ) ^ (64 : ℕ) ≤ Φ N ∧
      max 1000000 (1000000 * C) ≤ w N ∧
      1000000 * (Real.logb 2 (w N : ℝ)) ^ 6 ≤ (w N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hΦ_ev, hw_ev1, hw_ev2] with N hN hΦ hw1 hw2
    exact ⟨hN, hΦ, by exact_mod_cast hw1, hB (w N : ℝ) hw2⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge D => ?_⟩
  obtain ⟨hN, hΦ, hw_big, hlog6⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hβ1 : 1000000 ≤ w N := le_trans (le_max_left _ _) hw_big
  have hβC : 1000000 * C ≤ w N := le_trans (le_max_right _ _) hw_big
  have hlogΦ_ge : (64 : ℝ) ≤ Real.logb 2 (Φ N) := by
    have h64 : Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) = 64 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := h64.symm
      _ ≤ Real.logb 2 (Φ N) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hΦ
  have hllΦ_ge : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 (Φ N)) := by
    have h6 : Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) = 6 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := h6.symm
      _ ≤ Real.logb 2 (Real.logb 2 (Φ N)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlogΦ_ge)
  let x : ℝ := (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (Φ N)) - 3 / 2
  let T : ℕ := Nat.floor x
  have hx_ge : (1 : ℝ) ≤ x := by dsimp [x]; linarith
  have hT : 1 ≤ T := Nat.le_floor (by simpa using hx_ge)
  have hx_lt_T : x - 1 < (T : ℝ) := by linarith [Nat.lt_floor_add_one x]
  by_contra hAll
  push Not at hAll
  have hDT : ∀ seq : List (Op (w N)),
      IsValidSeq N (w N) seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesWithinAmortized D seq (T : ℝ) := by
    intro seq hval hdf hlo hhi
    have hc := hAll seq hval hdf hlo hhi
    refine ⟨hc.1, le_trans hc.2 ?_⟩
    have hle : (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (Φ N)) - 5 / 2 ≤ (T : ℝ) := by
      dsimp [x] at hx_lt_T; linarith
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  obtain ⟨M₀, step, hM₀, hPlay⟩ := symmetric_clean_reduction N T hN hT D hDT
  have hT_le_x : (T : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hexp1 : ((2 * T + 3 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 (Φ N)) := by
    push_cast; dsimp [x] at hT_le_x; linarith
  have h8pow_le : ((8 * 2 ^ (2 * T) : ℕ) : ℝ) ≤ Real.logb 2 (Φ N) := by
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp1
    have hlhs : (2 : ℝ) ^ ((2 * T + 3 : ℕ) : ℝ) = ((8 * 2 ^ (2 * T) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_add]; norm_num; ring
    have hrhs : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (Φ N)) = Real.logb 2 (Φ N) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    rwa [hlhs, hrhs] at hr
  have hE_le_Φ : (depthExp (2 * T) : ℝ) ≤ Φ N := by
    have h7_le : ((7 * 2 ^ (2 * T) : ℕ) : ℝ) ≤ Real.logb 2 (Φ N) :=
      le_trans (by exact_mod_cast (show 7 * 2 ^ (2 * T) ≤ 8 * 2 ^ (2 * T) by omega)) h8pow_le
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h7_le
    have hlhs : (2 : ℝ) ^ ((7 * 2 ^ (2 * T) : ℕ) : ℝ) = ((128 ^ (2 ^ (2 * T)) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ (7 * 2 ^ (2 * T)) = 128 ^ (2 ^ (2 * T)) := by
        rw [pow_mul]; norm_num
      exact_mod_cast hnat
    have hrhs : (2 : ℝ) ^ Real.logb 2 (Φ N) = Φ N :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [hlhs, hrhs] at hr
    exact le_trans (by exact_mod_cast depthExp_le_thm (2 * T)) hr
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 2 ≤ w N by omega)
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw_ge2
  have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) := by linarith
  have hEmul : (depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ) ≤
      min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) :=
    (le_div_iff₀ hlogw_pos).mp hE_le_Φ
  have hβN : (w N) ^ depthExp (2 * T) ≤ N := by
    have h1 : (depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) :=
      le_trans hEmul (min_le_left _ _)
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have hlhs : (2 : ℝ) ^ ((depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ)) =
        (((w N) ^ depthExp (2 * T) : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβU : N * (w N) ^ depthExp (2 * T) ≤ 2 ^ (w N) := by
    have h1 : (depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ) ≤
        (w N : ℝ) - Real.logb 2 (N : ℝ) :=
      le_trans hEmul (min_le_right _ _)
    have hsum : Real.logb 2 (N : ℝ) + (depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ) ≤
        (w N : ℝ) := by linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum
    have hlhs : (2 : ℝ) ^ (Real.logb 2 (N : ℝ) +
          (depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ)) =
        ((N * (w N) ^ depthExp (2 * T) : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        mul_comm (depthExp (2 * T) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ (w N : ℝ) = ((2 ^ (w N) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ w N := by
    have hΦ_le_w : Φ N ≤ (w N : ℝ) := by
      have hlogN_nonneg : 0 ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
      have hnum_le : min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) ≤ (w N : ℝ) :=
        le_trans (min_le_right _ _) (by linarith)
      have hnum_nonneg : 0 ≤ min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) := by
        have hpos : 0 ≤ Φ N := by positivity
        exact (div_nonneg_iff.mp hpos).elim (fun h => h.1) (fun h => by linarith)
      calc Φ N = min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) /
              Real.logb 2 (w N : ℝ) := rfl
        _ ≤ min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) / 1 :=
            div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hlogw_ge1
        _ ≤ (w N : ℝ) := by simpa using hnum_le
    have h4T_le : ((4 ^ T : ℕ) : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
      have h4_eq : 4 ^ T = 2 ^ (2 * T) := by rw [pow_mul]; norm_num
      have h1 : ((4 ^ T : ℕ) : ℝ) ≤ ((8 * 2 ^ (2 * T) : ℕ) : ℝ) := by
        rw [h4_eq]; exact_mod_cast (show 2 ^ (2 * T) ≤ 8 * 2 ^ (2 * T) by omega)
      have h2 : Real.logb 2 (Φ N) ≤ Real.logb 2 (w N : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hΦ_le_w
      exact le_trans (le_trans h1 h8pow_le) h2
    have h4T6_le : (((4 ^ T) ^ 6 : ℕ) : ℝ) ≤ (Real.logb 2 (w N : ℝ)) ^ 6 := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg (4 ^ T)) h4T_le 6
      exact_mod_cast hp
    have hreal : ((1000000 * 21 ^ (2 * T) * (2 * T) : ℕ) : ℝ) ≤ (w N : ℝ) := by
      have hnat : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ 1000000 * (4 ^ T) ^ 6 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 1000000 (twentyone_pow_mul_le_four_pow_six T)
      calc ((1000000 * 21 ^ (2 * T) * (2 * T) : ℕ) : ℝ)
          ≤ ((1000000 * (4 ^ T) ^ 6 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 1000000 * (((4 ^ T) ^ 6 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 1000000 * (Real.logb 2 (w N : ℝ)) ^ 6 := by linarith
        _ ≤ (w N : ℝ) := hlog6
    exact_mod_cast hreal
  have hN'lo : (N : ℝ) / (w N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by positivity
    rw [div_le_iff₀ hw_pos]
    have hnat : N ≤ (N - 1) * w N :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  have hβU_C : (N : ℝ) * (C : ℝ) ^ (2 * T) * (w N : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ (w N) := by
    -- Here `C ≤ w N` and `2 * T + depthExp (2 * T) ≤ 2 * depthExp (2 * T)`?
    -- Better: use the fact that `w N` has enough headroom for `C ^ (2 * T) * (w N) ^ depthExp (2 * T)`.
    have hC_le_w : (C : ℝ) ≤ (w N : ℝ) := by
      have : C ≤ w N := by omega
      exact_mod_cast this
    have h2T_le : 2 * T + depthExp (2 * T) ≤ 2 * depthExp (2 * T) := by
      have heMax_ge : ∀ L a b c lam : ℕ, a + b + L + 10 ≤ eMax L a b c lam := by
        intro L
        induction L with
        | zero =>
            intro a b c lam
            rw [eMax_zero]; omega
        | succ L ih =>
            intro a b c lam
            have h1 := ih (a + 1) (b + 1) c (lamOut L a b lam)
            have h2 := eMax_out_le_eMax L a b c lam
            omega
      have hlin : 2 * T ≤ depthExp (2 * T) := by
        have h := heMax_ge (2 * T) 0 1 0 0
        change 0 + 1 + 2 * T + 10 ≤ depthExp (2 * T) at h
        omega
      omega
    have hE2 : (2 * depthExp (2 * T) : ℝ) ≤ Φ N := by
      have h7_le : ((7 * 2 ^ (2 * T) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Φ N) := by
        have : 7 * 2 ^ (2 * T) + 1 ≤ 8 * 2 ^ (2 * T) := by
          have := Nat.one_le_two_pow (n := 2 * T); omega
        exact le_trans (by exact_mod_cast this) h8pow_le
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h7_le
      have hlhs : (2 : ℝ) ^ ((7 * 2 ^ (2 * T) + 1 : ℕ) : ℝ) = ((2 * 128 ^ (2 ^ (2 * T)) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have hnat : 2 ^ (7 * 2 ^ (2 * T) + 1) = 2 * 128 ^ (2 ^ (2 * T)) := by
          rw [pow_succ', pow_mul]; norm_num
        exact_mod_cast hnat
      have hrhs : (2 : ℝ) ^ Real.logb 2 (Φ N) = Φ N :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [hlhs, hrhs] at hr
      have hd2 : 2 * depthExp (2 * T) ≤ 2 * 128 ^ (2 ^ (2 * T)) :=
        Nat.mul_le_mul_left 2 (depthExp_le_thm (2 * T))
      exact le_trans (by exact_mod_cast hd2) hr
    have hEmul2 : (2 * depthExp (2 * T) : ℝ) * Real.logb 2 (w N : ℝ) ≤
        (w N : ℝ) - Real.logb 2 (N : ℝ) :=
      le_trans ((le_div_iff₀ hlogw_pos).mp hE2) (min_le_right _ _)
    have hsum2 : Real.logb 2 (N : ℝ) +
        ((2 * T + depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) := by
      have hcast : ((2 * T + depthExp (2 * T) : ℕ) : ℝ) ≤ (2 * depthExp (2 * T) : ℝ) := by
        exact_mod_cast h2T_le
      have hm := mul_le_mul_of_nonneg_right hcast hlogw_pos.le
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum2
    have hlhs : (2 : ℝ) ^ (Real.logb 2 (N : ℝ) +
          ((2 * T + depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (w N : ℝ)) =
        (N : ℝ) * (w N : ℝ) ^ (2 * T + depthExp (2 * T)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        mul_comm ((2 * T + depthExp (2 * T) : ℕ) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
    have hrhs : (2 : ℝ) ^ (w N : ℝ) = (2 : ℝ) ^ (w N) := Real.rpow_natCast 2 (w N)
    rw [hlhs, hrhs] at hr
    calc (N : ℝ) * (C : ℝ) ^ (2 * T) * (w N : ℝ) ^ depthExp (2 * T)
        ≤ (N : ℝ) * (w N : ℝ) ^ (2 * T) * (w N : ℝ) ^ depthExp (2 * T) := by gcongr
      _ = (N : ℝ) * (w N : ℝ) ^ (2 * T + depthExp (2 * T)) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ (w N) := hr
  exact contradiction_of_clean_player hN (hw.1 N hN) hC (by omega : 1 ≤ 2 * T)
    hβ1 le_rfl hβT hβN hβU_C
    (by omega) hN'lo (Nat.sub_le N 1)
    (fun x => extractROTree (2 * T) (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le (2 * T) (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-- Proof of delete-free positive resolution (`positive_resolution_delete_free`). -/
theorem positive_resolution_delete_free_thm
    (w : ℕ → ℕ) (hw : IsAdmissible w) (C : ℕ) (hC : 1 ≤ C) (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ D : MembershipStructure (w N) (C * N),
        ∃ seq : List (Op (w N)),
          IsValidSeq N (w N) seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesWithinAmortized D seq (T : ℝ) := by
  obtain ⟨N₁, hN₁_16, hN₁⟩ := admissible_scaling w hw (depthExp (2 * T) + 2 * T)
  let M : ℕ := max (1000000 * C) (1000000 * 21 ^ (2 * T) * (2 * T))
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp ((admissible_tendsto_atTop w hw).eventually_ge_atTop (M : ℝ))
  refine ⟨max N₁ N₂, le_trans hN₁_16 (le_max_left _ _), fun N hNge D => ?_⟩
  have hN : 16 ≤ N := le_trans hN₁_16 (le_trans (le_max_left _ _) hNge)
  obtain ⟨hw1, hβN_big, hβU_big⟩ := hN₁ N (le_trans (le_max_left _ _) hNge)
  have hw2 : M ≤ w N := by exact_mod_cast hN₂ N (le_trans (le_max_right _ _) hNge)
  have hβ1 : 1000000 ≤ w N := le_trans (le_max_left _ _) hw1
  have hβC : 1000000 * C ≤ w N := le_trans (le_max_left _ _) hw2
  have hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ w N := le_trans (le_max_right _ _) hw2
  have hβN : (w N) ^ depthExp (2 * T) ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hβN_big
  have hβU : (N : ℝ) * (C : ℝ) ^ (2 * T) * (w N : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ (w N) := by
    have hnat : N * C ^ (2 * T) * (w N) ^ depthExp (2 * T) ≤ 2 ^ (w N) := by
      calc N * C ^ (2 * T) * (w N) ^ depthExp (2 * T)
          ≤ N * (w N) ^ (2 * T) * (w N) ^ depthExp (2 * T) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) _))
        _ = N * (w N) ^ (depthExp (2 * T) + 2 * T) := by rw [pow_add]; ring
        _ ≤ 2 ^ (w N) := hβU_big
    exact_mod_cast hnat
  by_contra hAll
  push Not at hAll
  obtain ⟨M₀, step, hM₀, hPlay⟩ := symmetric_clean_reduction N T hN hT D hAll
  have hN'lo : (N : ℝ) / (w N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by positivity
    rw [div_le_iff₀ hw_pos]
    have hnat : N ≤ (N - 1) * w N :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  exact contradiction_of_clean_player hN (hw.1 N hN) hC (by omega : 1 ≤ 2 * T)
    hβ1 le_rfl hβT hβN hβU
    (by omega) hN'lo (Nat.sub_le N 1)
    (fun x => extractROTree (2 * T) (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le (2 * T) (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-- Proof of verbatim positive resolution (`positive_resolution`). -/
theorem positive_resolution_thm
    (w : ℕ → ℕ) (hw : IsAdmissible w) (C : ℕ) (hC : 1 ≤ C) (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ D : MembershipStructure (w N) (C * N),
        ∃ seq : List (Op (w N)),
          IsValidSeq N (w N) seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesWithinAmortized D seq (T : ℝ) := by
  obtain ⟨N₀, hN₀, h⟩ := positive_resolution_delete_free_thm w hw C hC T hT
  refine ⟨N₀, hN₀, fun N hN D => ?_⟩
  obtain ⟨seq, hval, _, hlo, hhi, hbad⟩ := h N hN D
  exact ⟨seq, hval, hlo, hhi, hbad⟩

end CellProbeMembership.Internal
