import Mathlib

open scoped BigOperators

namespace CompactAbelianHaralambis

/-!
### Lemma 4.1: Balanced ±1 signs on any finite even-degree multigraph

Given finite sets `V, E` with endpoint maps `u, v : E → V` where every vertex has even
total incidence degree, there exists `σ : E → ℤ` with `σ e ∈ {-1, 1}` such that at every
vertex `x`, the sum of `σ e` over outgoing edges (`u e = x`) equals the sum over incoming
edges (`v e = x`).

Proof: Strong induction on `S.card`. Loops are assigned `+1` and deleted. In a loopless
nonempty even-degree multigraph, a maximum-length trail `W` of distinct directed edges
automatically closes (`dst W.getLast = src W.head`), because otherwise the endpoint has
odd degree inside `W` and therefore an unused incident edge in `S`. Removing the edges of `W`
decreases every vertex degree by an even number and contributes net `0` at every vertex.
-/

section BalancedSigns

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private def stepSrc (u v : E → V) : E × Bool → V
  | (e, true)  => u e
  | (e, false) => v e

private def stepDst (u v : E → V) : E × Bool → V
  | (e, true)  => v e
  | (e, false) => u e

private def stepSign : E × Bool → ℤ
  | (_, true)  => 1
  | (_, false) => -1

private def IsTrail (u v : E → V) (S : Finset E) (W : List (E × Bool)) : Prop :=
  W ≠ [] ∧
  (∀ s ∈ W, s.1 ∈ S) ∧
  (W.map Prod.fst).Nodup ∧
  W.IsChain (fun a b => stepDst u v a = stepSrc u v b)

omit [DecidableEq E] in
/-- Count of occurrences of `x` as `stepSrc` minus count as `stepDst` along a chain `W`. -/
private lemma chain_src_sub_dst_count (u v : E → V) :
    ∀ (W : List (E × Bool)) (hW : W ≠ [])
      (_hch : W.IsChain (fun a b => stepDst u v a = stepSrc u v b)) (x : V),
      ((W.countP (fun s => decide (stepSrc u v s = x)) : ℤ) -
       (W.countP (fun s => decide (stepDst u v s = x)) : ℤ)) =
      (if stepSrc u v (W.head hW) = x then (1 : ℤ) else 0) -
      (if stepDst u v (W.getLast hW) = x then (1 : ℤ) else 0)
  | [], hW, _, _ => absurd rfl hW
  | [a], _, _, x => by
    simp only [List.countP_cons, List.countP_nil, List.head_cons, List.getLast_singleton,
      decide_eq_true_eq]
    by_cases h1 : stepSrc u v a = x <;> by_cases h2 : stepDst u v a = x <;> simp [h1, h2]
  | a :: b :: rest, _, hch, x => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    cases hch with
    | cons_cons hab htail =>
      have ih := chain_src_sub_dst_count u v (b :: rest) hne htail x
      simp only [List.countP_cons, List.head_cons, List.getLast_cons hne, decide_eq_true_eq] at ih ⊢
      by_cases h1 : stepSrc u v a = x <;>
      by_cases h2 : stepDst u v a = x <;>
      by_cases h3 : stepDst u v ((b :: rest).getLast hne) = x
      all_goals
        have h2' : stepSrc u v b = x ↔ stepDst u v a = x := by rw [hab]
        simp only [h1, h2, h3, h2', ↓reduceIte] at ih ⊢
        push_cast at ih ⊢
        omega

/-- For a loopless edge set, each edge in a `Nodup` list `W` contributes `1` to the
    `u`-incidence plus `v`-incidence at `x` iff `stepSrc = x` or `stepDst = x` (exclusively). -/
private lemma loopless_inc_eq_src_add_dst (u v : E → V) (S : Finset E)
    (hnoloop : ∀ e ∈ S, u e ≠ v e) (W : List (E × Bool))
    (hmem : ∀ s ∈ W, s.1 ∈ S) (hnodup : (W.map Prod.fst).Nodup) (x : V) :
    let T := (W.map Prod.fst).toFinset
    (T.filter (fun e => u e = x)).card + (T.filter (fun e => v e = x)).card =
      W.countP (fun s => decide (stepSrc u v s = x)) +
      W.countP (fun s => decide (stepDst u v s = x)) := by
  induction W with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.toFinset_cons] at hnodup ⊢
    have ha_mem : a.1 ∈ S := hmem a (by simp)
    have htl_mem : ∀ s ∈ tl, s.1 ∈ S := fun s hs => hmem s (List.mem_cons_of_mem a hs)
    have ha_not : a.1 ∉ (tl.map Prod.fst).toFinset := by
      simpa using hnodup.1
    have ih' := ih htl_mem hnodup.2
    set T' := (tl.map Prod.fst).toFinset
    have hfilt_u : ((insert a.1 T').filter (fun e => u e = x)).card =
        (if u a.1 = x then 1 else 0) + (T'.filter (fun e => u e = x)).card := by
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [ha_not])]; omega
      · omega
    have hfilt_v : ((insert a.1 T').filter (fun e => v e = x)).card =
        (if v a.1 = x then 1 else 0) + (T'.filter (fun e => v e = x)).card := by
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [ha_not])]; omega
      · omega
    dsimp only at ih' ⊢
    rw [hfilt_u, hfilt_v]
    simp only [List.countP_cons, decide_eq_true_eq]
    rcases a with ⟨e, b⟩
    have hne : u e ≠ v e := hnoloop e ha_mem
    cases b
    · have h1 : stepSrc u v (e, false) = v e := rfl
      have h2 : stepDst u v (e, false) = u e := rfl
      rw [h1, h2]
      dsimp only
      split_ifs <;> omega
    · have h1 : stepSrc u v (e, true) = u e := rfl
      have h2 : stepDst u v (e, true) = v e := rfl
      rw [h1, h2]
      dsimp only
      split_ifs <;> omega

/-- Net signed flow at `x` from orienting the edges of a `Nodup` trail `W`. -/
private lemma trail_signed_flow (u v : E → V) (W : List (E × Bool))
    (hnodup : (W.map Prod.fst).Nodup) (x : V) :
    let T := (W.map Prod.fst).toFinset
    let σW : E → ℤ := fun e => if (e, true) ∈ W then 1 else -1
    (∑ e ∈ T.filter (fun e => u e = x), σW e) -
    (∑ e ∈ T.filter (fun e => v e = x), σW e) =
      (W.countP (fun s => decide (stepSrc u v s = x)) : ℤ) -
      (W.countP (fun s => decide (stepDst u v s = x)) : ℤ) := by
  induction W with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.toFinset_cons] at hnodup ⊢
    have ha_not : a.1 ∉ (tl.map Prod.fst).toFinset := by simpa using hnodup.1
    have ih' := ih hnodup.2
    set T' := (tl.map Prod.fst).toFinset
    -- On `T'`, `σ(a :: tl)` agrees with `σ tl` because `a.1 ∉ T'`.
    have hagree_u :
        ∑ e ∈ T'.filter (fun e => u e = x), (if (e, true) ∈ a :: tl then (1 : ℤ) else -1) =
        ∑ e ∈ T'.filter (fun e => u e = x), (if (e, true) ∈ tl then (1 : ℤ) else -1) := by
      apply Finset.sum_congr rfl
      intro e he
      have heT' : e ∈ T' := (Finset.mem_filter.mp he).1
      have hne : e ≠ a.1 := fun h => ha_not (h ▸ heT')
      have hnot : (e, true) ≠ a := fun h => hne (congr_arg Prod.fst h)
      simp [hnot]
    have hagree_v :
        ∑ e ∈ T'.filter (fun e => v e = x), (if (e, true) ∈ a :: tl then (1 : ℤ) else -1) =
        ∑ e ∈ T'.filter (fun e => v e = x), (if (e, true) ∈ tl then (1 : ℤ) else -1) := by
      apply Finset.sum_congr rfl
      intro e he
      have heT' : e ∈ T' := (Finset.mem_filter.mp he).1
      have hne : e ≠ a.1 := fun h => ha_not (h ▸ heT')
      have hnot : (e, true) ≠ a := fun h => hne (congr_arg Prod.fst h)
      simp [hnot]
    have hsum_u :
        ∑ e ∈ (insert a.1 T').filter (fun e => u e = x), (if (e, true) ∈ a :: tl then (1 : ℤ) else -1) =
        (if u a.1 = x then (if (a.1, true) ∈ a :: tl then (1 : ℤ) else -1) else 0) +
        ∑ e ∈ T'.filter (fun e => u e = x), (if (e, true) ∈ tl then (1 : ℤ) else -1) := by
      rw [Finset.filter_insert]
      by_cases hu : u a.1 = x
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_insert (by simp [ha_not]), hagree_u]
      · simp only [hu, ↓reduceIte, zero_add]
        exact hagree_u
    have hsum_v :
        ∑ e ∈ (insert a.1 T').filter (fun e => v e = x), (if (e, true) ∈ a :: tl then (1 : ℤ) else -1) =
        (if v a.1 = x then (if (a.1, true) ∈ a :: tl then (1 : ℤ) else -1) else 0) +
        ∑ e ∈ T'.filter (fun e => v e = x), (if (e, true) ∈ tl then (1 : ℤ) else -1) := by
      rw [Finset.filter_insert]
      by_cases hv : v a.1 = x
      · simp only [hv, ↓reduceIte]
        rw [Finset.sum_insert (by simp [ha_not]), hagree_v]
      · simp only [hv, ↓reduceIte, zero_add]
        exact hagree_v
    dsimp only at ih' ⊢
    rw [hsum_u, hsum_v]
    simp only [List.countP_cons, decide_eq_true_eq]
    have hnot_tl : (a.1, true) ∉ tl := fun hmem =>
      hnodup.1 (List.mem_map.mpr ⟨(a.1, true), hmem, rfl⟩)
    rcases a with ⟨e, b⟩
    cases b
    · -- `b = false`: `(e, true) ∉ (e, false) :: tl`
      have hne_pair : (e, true) ≠ (e, false) := fun h => by cases h
      have h1 : stepSrc u v (e, false) = v e := rfl
      have h2 : stepDst u v (e, false) = u e := rfl
      rw [h1, h2]
      simp only [List.mem_cons, hne_pair, hnot_tl, or_self, ↓reduceIte]
      split_ifs at ih' ⊢ <;> push_cast at ih' ⊢ <;> omega
    · -- `b = true`: `(e, true) ∈ (e, true) :: tl`
      have h1 : stepSrc u v (e, true) = u e := rfl
      have h2 : stepDst u v (e, true) = v e := rfl
      rw [h1, h2]
      simp only [List.mem_cons, true_or, ↓reduceIte]
      split_ifs at ih' ⊢ <;> push_cast at ih' ⊢ <;> omega

/-- Every trail of distinct edges in `S` has length at most `S.card`. -/
private lemma trail_length_le (u v : E → V) (S : Finset E) (W : List (E × Bool))
    (hW : IsTrail u v S W) : W.length ≤ S.card := by
  have _ : DecidableEq V := inferInstance
  have hsub : (W.map Prod.fst).toFinset ⊆ S := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact hW.2.1 s hs
  calc W.length = (W.map Prod.fst).length := (List.length_map _).symm
    _ = (W.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hW.2.2.1).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- In a loopless nonempty even-degree finite multigraph, there exists a closed trail of distinct edges. -/
private lemma exists_closed_trail (u v : E → V) (S : Finset E)
    (hne : S.Nonempty) (hnoloop : ∀ e ∈ S, u e ≠ v e)
    (heven : ∀ x : V, Even ((S.filter (fun e => u e = x)).card +
                            (S.filter (fun e => v e = x)).card)) :
    ∃ W : List (E × Bool), IsTrail u v S W ∧
      ∃ hW : W ≠ [], stepDst u v (W.getLast hW) = stepSrc u v (W.head hW) := by
  classical
  -- Find the maximum length among all trails in `S`.
  let P : ℕ → Prop := fun k => ∃ W : List (E × Bool), IsTrail u v S W ∧ W.length = k
  have hex1 : ∃ k, P k := by
    obtain ⟨e₀, he₀⟩ := hne
    refine ⟨1, [(e₀, true)], ⟨List.cons_ne_nil _ _, ?_, by simp, by simp⟩, rfl⟩
    intro s hs
    simp only [List.mem_singleton] at hs
    rw [hs]
    exact he₀
  have hbd : ∀ k, P k → k ≤ S.card := by
    rintro k ⟨W, hW, rfl⟩
    exact trail_length_le u v S W hW
  -- Pick `k` maximizing `P k` inside `Finset.range (S.card + 1)`.
  let ks : Finset ℕ := (Finset.range (S.card + 1)).filter (fun k => P k)
  have hks_ne : ks.Nonempty := by
    obtain ⟨k, hk⟩ := hex1
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd k hk)), hk⟩⟩
  let kmax := ks.max' hks_ne
  have hkmax_mem : kmax ∈ ks := Finset.max'_mem ks hks_ne
  obtain ⟨W, hW, hWlen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  refine ⟨W, hW, hW.1, ?_⟩
  by_contra hneq
  set z := stepDst u v (W.getLast hW.1)
  set T := (W.map Prod.fst).toFinset
  have hTsub : T ⊆ S := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact hW.2.1 s hs
  -- Compute parity of `T`-incidence at `z`: since `z ≠ src W.head`, it is odd!
  have hdiff := chain_src_sub_dst_count u v W hW.1 hW.2.2.2 z
  have hinc := loopless_inc_eq_src_add_dst u v S hnoloop W hW.2.1 hW.2.2.1 z
  have hhead_ne : stepSrc u v (W.head hW.1) ≠ z := Ne.symm hneq
  have hdst_eq : stepDst u v (W.getLast hW.1) = z := rfl
  simp only [hhead_ne, hdst_eq, ↓reduceIte] at hdiff
  dsimp only at hinc
  have hT_odd : ¬ Even ((T.filter (fun e => u e = z)).card + (T.filter (fun e => v e = z)).card) := by
    rw [show (T.filter (fun e => u e = z)).card + (T.filter (fun e => v e = z)).card =
        W.countP (fun s => decide (stepSrc u v s = z)) +
        W.countP (fun s => decide (stepDst u v s = z)) from hinc]
    intro ⟨m, hm⟩
    have hmZ : (W.countP (fun s => decide (stepSrc u v s = z)) : ℤ) +
               (W.countP (fun s => decide (stepDst u v s = z)) : ℤ) = (m : ℤ) + (m : ℤ) := by
      exact_mod_cast hm
    omega
  -- Since `S`-incidence at `z` is even and `T ⊆ S`, `S \ T` must contain an edge incident to `z`.
  have hsplit_u : (S.filter (fun e => u e = z)).card =
      (T.filter (fun e => u e = z)).card + ((S \ T).filter (fun e => u e = z)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨heS, hu⟩
        by_cases heT : e ∈ T
        · exact Or.inl ⟨heT, hu⟩
        · exact Or.inr ⟨⟨heS, heT⟩, hu⟩
      · rintro (⟨heT, hu⟩ | ⟨⟨heS, _⟩, hu⟩)
        · exact ⟨hTsub heT, hu⟩
        · exact ⟨heS, hu⟩
    · rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 (Finset.mem_filter.mp he1).1
  have hsplit_v : (S.filter (fun e => v e = z)).card =
      (T.filter (fun e => v e = z)).card + ((S \ T).filter (fun e => v e = z)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨heS, hv⟩
        by_cases heT : e ∈ T
        · exact Or.inl ⟨heT, hv⟩
        · exact Or.inr ⟨⟨heS, heT⟩, hv⟩
      · rintro (⟨heT, hv⟩ | ⟨⟨heS, _⟩, hv⟩)
        · exact ⟨hTsub heT, hv⟩
        · exact ⟨heS, hv⟩
    · rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2 (Finset.mem_filter.mp he1).1
  have hrem_pos : 0 < ((S \ T).filter (fun e => u e = z)).card +
                      ((S \ T).filter (fun e => v e = z)).card := by
    by_contra h0
    have h0' : ((S \ T).filter (fun e => u e = z)).card +
               ((S \ T).filter (fun e => v e = z)).card = 0 := by omega
    have hSev := heven z
    rw [hsplit_u, hsplit_v] at hSev
    have heq : (T.filter (fun e => u e = z)).card + (T.filter (fun e => v e = z)).card =
        (T.filter (fun e => u e = z)).card + ((S \ T).filter (fun e => u e = z)).card +
        ((T.filter (fun e => v e = z)).card + ((S \ T).filter (fun e => v e = z)).card) := by omega
    rw [← heq] at hSev
    exact hT_odd hSev
  -- Pick such an unused edge `e' ∈ S \ T` incident to `z` and append it to `W`.
  have hex_step : ∃ s : E × Bool, s.1 ∈ S \ T ∧ stepSrc u v s = z := by
    by_cases hu : 0 < ((S \ T).filter (fun e => u e = z)).card
    · obtain ⟨e', he'⟩ := Finset.card_pos.mp hu
      exact ⟨(e', true), (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
    · have hv : 0 < ((S \ T).filter (fun e => v e = z)).card := by omega
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hv
      exact ⟨(e', false), (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  obtain ⟨s, hsST, hsSrc⟩ := hex_step
  have hsS : s.1 ∈ S := (Finset.mem_sdiff.mp hsST).1
  have hsNotW : s.1 ∉ W.map Prod.fst := by
    intro hmem
    exact (Finset.mem_sdiff.mp hsST).2 (List.mem_toFinset.mpr hmem)
  let W' := W ++ [s]
  have hW'_trail : IsTrail u v S W' := by
    refine ⟨List.append_ne_nil_of_right_ne_nil W (List.cons_ne_nil s []), ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hW.2.1 t ht
      · simp only [List.mem_singleton] at ht; rw [ht]; exact hsS
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hW.2.2.1, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      subst hab
      exact hsNotW ha
    · exact hW.2.2.2.append (List.isChain_singleton s) (fun x hx y hy => by
        have hx' : x = W.getLast hW.1 := by
          have hget : W.getLast? = some (W.getLast hW.1) := List.getLast?_eq_getLast_of_ne_nil hW.1
          rw [hget] at hx
          exact Option.some.inj hx.symm
        have hy' : y = s := by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          exact hy.symm
        rw [hx', hy', hsSrc])
  have hW'len : W'.length = kmax + 1 := by simp [W', hWlen]
  have hmem_ks : kmax + 1 ∈ ks :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd _ ⟨W', hW'_trail, hW'len⟩)),
      ⟨W', hW'_trail, hW'len⟩⟩
  have hle_max := Finset.le_max' ks (kmax + 1) hmem_ks
  omega

/-- **Lemma 4.1 (Subset version):** Balanced `±1` signs on any finite even-degree multigraph. -/
theorem exists_balanced_signs_finset
    (u v : E → V) (S : Finset E)
    (heven : ∀ x : V, Even ((S.filter (fun e => u e = x)).card +
                            (S.filter (fun e => v e = x)).card)) :
    ∃ σ : E → ℤ,
      (∀ e ∈ S, σ e = 1 ∨ σ e = -1) ∧
      (∀ x : V, (∑ e ∈ S.filter (fun e => u e = x), σ e) -
                (∑ e ∈ S.filter (fun e => v e = x), σ e) = 0) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset E, S.card = n →
      (∀ x : V, Even ((S.filter (fun e => u e = x)).card +
                      (S.filter (fun e => v e = x)).card)) →
      ∃ σ : E → ℤ,
        (∀ e ∈ S, σ e = 1 ∨ σ e = -1) ∧
        (∀ x : V, (∑ e ∈ S.filter (fun e => u e = x), σ e) -
                  (∑ e ∈ S.filter (fun e => v e = x), σ e) = 0) by
    exact h S.card S rfl heven
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard heven
    by_cases hEmpty : S = ∅
    · subst hEmpty
      exact ⟨fun _ => 1, by simp, by simp⟩
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    by_cases hloop : ∃ e₀ ∈ S, u e₀ = v e₀
    · -- Loop case: delete `e₀`, recurse, set `σ e₀ = 1`.
      obtain ⟨e₀, he₀S, hloop_eq⟩ := hloop
      let S' := S.erase e₀
      have hS'card : S'.card < n := by
        rw [← hScard]
        exact Finset.card_erase_lt_of_mem he₀S
      have hS'even : ∀ x : V, Even ((S'.filter (fun e => u e = x)).card +
                                    (S'.filter (fun e => v e = x)).card) := by
        intro x
        have hu : (S.filter (fun e => u e = x)).card =
            (S'.filter (fun e => u e = x)).card + (if u e₀ = x then 1 else 0) := by
          by_cases hx : u e₀ = x
          · simp only [hx, ↓reduceIte]
            have hmem : e₀ ∈ S.filter (fun e => u e = x) := Finset.mem_filter.mpr ⟨he₀S, hx⟩
            have herase : S'.filter (fun e => u e = x) = (S.filter (fun e => u e = x)).erase e₀ := by
              ext e; simp [S', and_assoc]
            rw [herase, Finset.card_erase_add_one hmem]
          · simp only [hx, ↓reduceIte, add_zero]
            congr 1; ext e
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨heS, hue⟩ => ⟨⟨fun h => hx (h ▸ hue), heS⟩, hue⟩, fun ⟨⟨_, heS⟩, hue⟩ => ⟨heS, hue⟩⟩
        have hv : (S.filter (fun e => v e = x)).card =
            (S'.filter (fun e => v e = x)).card + (if v e₀ = x then 1 else 0) := by
          by_cases hx : v e₀ = x
          · simp only [hx, ↓reduceIte]
            have hmem : e₀ ∈ S.filter (fun e => v e = x) := Finset.mem_filter.mpr ⟨he₀S, hx⟩
            have herase : S'.filter (fun e => v e = x) = (S.filter (fun e => v e = x)).erase e₀ := by
              ext e; simp [S', and_assoc]
            rw [herase, Finset.card_erase_add_one hmem]
          · simp only [hx, ↓reduceIte, add_zero]
            congr 1; ext e
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨heS, hve⟩ => ⟨⟨fun h => hx (h ▸ hve), heS⟩, hve⟩, fun ⟨⟨_, heS⟩, hve⟩ => ⟨heS, hve⟩⟩
        obtain ⟨m, hm⟩ := heven x
        rw [hu, hv, ← hloop_eq] at hm
        by_cases hx : u e₀ = x
        · simp only [hx, ↓reduceIte] at hm
          refine ⟨m - 1, ?_⟩; omega
        · simp only [hx, ↓reduceIte] at hm
          exact ⟨m, by omega⟩
      obtain ⟨σ', hσ'pm, hσ'bal⟩ := ih S'.card hS'card S' rfl hS'even
      let σ : E → ℤ := fun e => if e = e₀ then 1 else σ' e
      refine ⟨σ, ?_, ?_⟩
      · intro e he
        by_cases h : e = e₀
        · simp [σ, h]
        · simp only [σ, h, ↓reduceIte]
          exact hσ'pm e (Finset.mem_erase.mpr ⟨h, he⟩)
      · intro x
        have hsum_u : ∑ e ∈ S.filter (fun e => u e = x), σ e =
            (if u e₀ = x then 1 else 0) + ∑ e ∈ S'.filter (fun e => u e = x), σ' e := by
          have hcongr : ∑ e ∈ S'.filter (fun e => u e = x), σ e =
              ∑ e ∈ S'.filter (fun e => u e = x), σ' e := by
            apply Finset.sum_congr rfl
            intro e he
            have hne : e ≠ e₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1
            simp [σ, hne]
          rw [← hcongr]
          by_cases hx : u e₀ = x
          · simp only [hx, ↓reduceIte]
            have hmem : e₀ ∈ S.filter (fun e => u e = x) := Finset.mem_filter.mpr ⟨he₀S, hx⟩
            have herase : S'.filter (fun e => u e = x) = (S.filter (fun e => u e = x)).erase e₀ := by
              ext e; simp [S', and_assoc]
            rw [herase, ← Finset.add_sum_erase _ _ hmem]
            simp [σ]
          · simp only [hx, ↓reduceIte, zero_add]
            congr 1; ext e
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨heS, hue⟩ => ⟨⟨fun h => hx (h ▸ hue), heS⟩, hue⟩, fun ⟨⟨_, heS⟩, hue⟩ => ⟨heS, hue⟩⟩
        have hsum_v : ∑ e ∈ S.filter (fun e => v e = x), σ e =
            (if v e₀ = x then 1 else 0) + ∑ e ∈ S'.filter (fun e => v e = x), σ' e := by
          have hcongr : ∑ e ∈ S'.filter (fun e => v e = x), σ e =
              ∑ e ∈ S'.filter (fun e => v e = x), σ' e := by
            apply Finset.sum_congr rfl
            intro e he
            have hne : e ≠ e₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1
            simp [σ, hne]
          rw [← hcongr]
          by_cases hx : v e₀ = x
          · simp only [hx, ↓reduceIte]
            have hmem : e₀ ∈ S.filter (fun e => v e = x) := Finset.mem_filter.mpr ⟨he₀S, hx⟩
            have herase : S'.filter (fun e => v e = x) = (S.filter (fun e => v e = x)).erase e₀ := by
              ext e; simp [S', and_assoc]
            rw [herase, ← Finset.add_sum_erase _ _ hmem]
            simp [σ]
          · simp only [hx, ↓reduceIte, zero_add]
            congr 1; ext e
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨heS, hve⟩ => ⟨⟨fun h => hx (h ▸ hve), heS⟩, hve⟩, fun ⟨⟨_, heS⟩, hve⟩ => ⟨heS, hve⟩⟩
        rw [hsum_u, hsum_v, ← hloop_eq]
        have := hσ'bal x
        omega
    · -- Loopless case: extract a closed trail `W`, delete `T`, recurse.
      push Not at hloop
      obtain ⟨W, hW, hWne, hclosed⟩ := exists_closed_trail u v S hne hloop heven
      set T := (W.map Prod.fst).toFinset
      have hTsub : T ⊆ S := by
        intro e he
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact hW.2.1 s hs
      have hTne : T.Nonempty := by
        refine ⟨(W.head hWne).1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨W.head hWne, List.head_mem hWne, rfl⟩)⟩
      let S' := S \ T
      have hS'card : S'.card < n := by
        rw [← hScard]
        have h1 : S'.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTsub
        have h2 : 0 < T.card := Finset.card_pos.mpr hTne
        omega
      have hTeven : ∀ x : V, Even ((T.filter (fun e => u e = x)).card +
                                   (T.filter (fun e => v e = x)).card) := by
        intro x
        have hinc := loopless_inc_eq_src_add_dst u v S hloop W hW.2.1 hW.2.2.1 x
        have hdiff := chain_src_sub_dst_count u v W hWne hW.2.2.2 x
        rw [hclosed, sub_self] at hdiff
        have heq_cnt : W.countP (fun s => decide (stepSrc u v s = x)) =
            W.countP (fun s => decide (stepDst u v s = x)) := by omega
        rw [hinc, heq_cnt]
        exact ⟨W.countP (fun s => decide (stepDst u v s = x)), by ring⟩
      have hS'even : ∀ x : V, Even ((S'.filter (fun e => u e = x)).card +
                                    (S'.filter (fun e => v e = x)).card) := by
        intro x
        have hsplit_u : (S.filter (fun e => u e = x)).card =
            (T.filter (fun e => u e = x)).card + (S'.filter (fun e => u e = x)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e; simp only [S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · intro ⟨heS, hu⟩
              by_cases heT : e ∈ T
              · exact Or.inl ⟨heT, hu⟩
              · exact Or.inr ⟨⟨heS, heT⟩, hu⟩
            · rintro (⟨heT, hu⟩ | ⟨⟨heS, _⟩, hu⟩)
              · exact ⟨hTsub heT, hu⟩
              · exact ⟨heS, hu⟩
          · rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        have hsplit_v : (S.filter (fun e => v e = x)).card =
            (T.filter (fun e => v e = x)).card + (S'.filter (fun e => v e = x)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e; simp only [S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · intro ⟨heS, hv⟩
              by_cases heT : e ∈ T
              · exact Or.inl ⟨heT, hv⟩
              · exact Or.inr ⟨⟨heS, heT⟩, hv⟩
            · rintro (⟨heT, hv⟩ | ⟨⟨heS, _⟩, hv⟩)
              · exact ⟨hTsub heT, hv⟩
              · exact ⟨heS, hv⟩
          · rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        obtain ⟨a, ha⟩ := heven x
        obtain ⟨b, hb⟩ := hTeven x
        rw [hsplit_u, hsplit_v] at ha
        exact ⟨a - b, by omega⟩
      obtain ⟨σ', hσ'pm, hσ'bal⟩ := ih S'.card hS'card S' rfl hS'even
      let σW : E → ℤ := fun e => if (e, true) ∈ W then 1 else -1
      let σ : E → ℤ := fun e => if e ∈ T then σW e else σ' e
      refine ⟨σ, ?_, ?_⟩
      · intro e he
        by_cases heT : e ∈ T
        · simp only [σ, heT, ↓reduceIte, σW]
          split_ifs <;> simp
        · simp only [σ, heT, ↓reduceIte]
          exact hσ'pm e (Finset.mem_sdiff.mpr ⟨he, heT⟩)
      · intro x
        have hsplit_sum_u : ∑ e ∈ S.filter (fun e => u e = x), σ e =
            (∑ e ∈ T.filter (fun e => u e = x), σW e) +
            (∑ e ∈ S'.filter (fun e => u e = x), σ' e) := by
          have hdisj : Disjoint (T.filter (fun e => u e = x)) (S'.filter (fun e => u e = x)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hunion : S.filter (fun e => u e = x) =
              (T.filter (fun e => u e = x)) ∪ (S'.filter (fun e => u e = x)) := by
            ext e; simp only [S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · intro ⟨heS, hu⟩
              by_cases heT : e ∈ T
              · exact Or.inl ⟨heT, hu⟩
              · exact Or.inr ⟨⟨heS, heT⟩, hu⟩
            · rintro (⟨heT, hu⟩ | ⟨⟨heS, _⟩, hu⟩)
              · exact ⟨hTsub heT, hu⟩
              · exact ⟨heS, hu⟩
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · apply Finset.sum_congr rfl; intro e he
            simp [σ, (Finset.mem_filter.mp he).1]
          · apply Finset.sum_congr rfl; intro e he
            simp [σ, (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2]
        have hsplit_sum_v : ∑ e ∈ S.filter (fun e => v e = x), σ e =
            (∑ e ∈ T.filter (fun e => v e = x), σW e) +
            (∑ e ∈ S'.filter (fun e => v e = x), σ' e) := by
          have hdisj : Disjoint (T.filter (fun e => v e = x)) (S'.filter (fun e => v e = x)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hunion : S.filter (fun e => v e = x) =
              (T.filter (fun e => v e = x)) ∪ (S'.filter (fun e => v e = x)) := by
            ext e; simp only [S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · intro ⟨heS, hv⟩
              by_cases heT : e ∈ T
              · exact Or.inl ⟨heT, hv⟩
              · exact Or.inr ⟨⟨heS, heT⟩, hv⟩
            · rintro (⟨heT, hv⟩ | ⟨⟨heS, _⟩, hv⟩)
              · exact ⟨hTsub heT, hv⟩
              · exact ⟨heS, hv⟩
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · apply Finset.sum_congr rfl; intro e he
            simp [σ, (Finset.mem_filter.mp he).1]
          · apply Finset.sum_congr rfl; intro e he
            simp [σ, (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2]
        have hflow := trail_signed_flow u v W hW.2.2.1 x
        have hdiff := chain_src_sub_dst_count u v W hWne hW.2.2.2 x
        rw [hclosed, sub_self] at hdiff
        rw [hsplit_sum_u, hsplit_sum_v]
        have hbal := hσ'bal x
        linarith

/-- **Lemma 4.1:** Balanced `±1` signs on a finite even-degree multigraph (`Fintype E`). -/
theorem exists_balanced_signs [Fintype E]
    (u v : E → V)
    (heven : ∀ x : V, Even ((Finset.univ.filter (fun e => u e = x)).card +
                            (Finset.univ.filter (fun e => v e = x)).card)) :
    ∃ σ : E → ℤ,
      (∀ e : E, σ e = 1 ∨ σ e = -1) ∧
      (∀ x : V, (∑ e ∈ Finset.univ.filter (fun e => u e = x), σ e) -
                (∑ e ∈ Finset.univ.filter (fun e => v e = x), σ e) = 0) := by
  obtain ⟨σ, hpm, hbal⟩ := exists_balanced_signs_finset u v Finset.univ heven
  exact ⟨σ, fun e => hpm e (Finset.mem_univ e), hbal⟩

end BalancedSigns

end CompactAbelianHaralambis
