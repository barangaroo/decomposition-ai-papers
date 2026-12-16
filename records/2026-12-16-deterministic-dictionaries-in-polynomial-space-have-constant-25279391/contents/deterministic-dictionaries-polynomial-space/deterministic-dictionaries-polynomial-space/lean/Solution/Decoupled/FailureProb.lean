import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Solution.Decoupled.Theorems

/-!
# Unconditional Failure-Probability Lower Bounds with Unlimited Randomness (Theorem 8)

Formalizes Section 9 (Lemmas 9.1–9.2 and Theorem 8(a)–(d)) of `PROOF.md`:
unconditional failure-probability lower bounds for randomized `(u, bCell, S, M_ram)` dynamic
dictionaries over an **arbitrary** probability space `(Ω, μ)` (finite, countable, or uncountable —
unlimited randomness `R = ∞`, zero entropy or random-bit restriction).

1. **Lemma 9.1 (`restrictKeysIOStructure`):** Key-universe restriction `Fin (2 ^ u₀) ↪ Fin (2 ^ u)`
   preserving external I/Os, external block changes, internal RAM transitions, and exact validity.
2. **Lemma 9.2 (`card_shortList_le`, `geom_sum_le_two_mul_pow`):** Exact geometric-sum counting
   bounds for sequences of length `≤ M`, per-operation events across all prefixes, and delete-free
   operation sequences of length `≤ 2 M`.
3. **Theorem 8(a) (`thm8a_unlimited_randomness_seq_failure`,
   `thm8a_unlimited_randomness_per_op_failure`, `thm8a_unlimited_randomness_amortized_failure`):**
   Master unlimited-randomness lower bounds via outer-measure finite subadditivity
   (`MeasureTheory.measure_biUnion_finset_le`) and Proposition 8.1(2)–(3).
4. **Theorem 8(b)–(d):** Concrete and asymptotic corollaries matching Kuszmaul's FOCS 2022
   `N^{-N^{1 - Θ(κ/d)}}` scaling, proving the sharp `d = 2` collapse to `2^{-polylog(N)}`,
   and refuting `1 / N^{ω(N)}` (and collapsing to `2^{-polylog(N)}` / `N^{-N^α}`) for long keys
   `w = ω(log N)` and sub-polynomial cell/block widths `bCell = N^{o(1)}`.
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal
open MeasureTheory
open scoped Classical

/-! ## 1. Key-Universe Restriction (Lemma 9.1) -/

/-- Canonical embedding `Fin (2 ^ u₀) ↪ Fin (2 ^ u)` for `u₀ ≤ u`. -/
def embedKey {u₀ u : ℕ} (hu : u₀ ≤ u) : Fin (2 ^ u₀) ↪ Fin (2 ^ u) :=
  Fin.castLEEmb (Nat.pow_le_pow_right (by norm_num) hu)

/-- Lift a single operation from key bit-length `u₀` to `u` via `embedKey hu`. -/
def mapOp {u₀ u : ℕ} (hu : u₀ ≤ u) : Op u₀ → Op u
  | .insert x => .insert (embedKey hu x)
  | .delete x => .delete (embedKey hu x)
  | .lookup x => .lookup (embedKey hu x)

/-- Restrict a `(u, bCell, S, M_ram)` structure to the sub-universe `Fin (2 ^ u₀)` (`u₀ ≤ u`). -/
def restrictKeysIOStructure {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram) :
    IOMembershipStructure u₀ bCell S M_ram where
  tree c σ := D.tree c (mapOp hu σ)

private lemma applyOp_mapOp {u₀ u : ℕ} (hu : u₀ ≤ u) (X : Finset (Fin (2 ^ u₀))) (σ : Op u₀) :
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

theorem execIOSeqFrom_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀)) :
    let r0 := execIOSeqFrom (restrictKeysIOStructure hu D) M c X seq
    let r1 := execIOSeqFrom D M c (X.map (embedKey hu)) (seq.map (mapOp hu))
    r0.1 = r1.1 ∧ r0.2.1 = r1.2.1 ∧ r0.2.2.1.map (embedKey hu) = r1.2.2.1 ∧
      r0.2.2.2.1 = r1.2.2.2.1 ∧ r0.2.2.2.2 = r1.2.2.2.2 := by
  induction seq generalizing M c X with
  | nil => simp [execIOSeqFrom]
  | cons σ rest ih =>
      have hih := ih (execIOTree M (D.tree c (mapOp hu σ))).1
        (execIOTree M (D.tree c (mapOp hu σ))).2.1 (applyOp X σ)
      simp only [List.map_cons, execIOSeqFrom]
      have htree : (restrictKeysIOStructure hu D).tree c σ = D.tree c (mapOp hu σ) := rfl
      rw [htree, applyOp_mapOp hu X σ]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hih
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · rw [h4]; cases σ <;> simp [mapOp]
      · rw [h5]

theorem ioCellChangesFrom_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (seq : List (Op u₀)) :
    ioCellChangesFrom (restrictKeysIOStructure hu D) M c seq =
      ioCellChangesFrom D M c (seq.map (mapOp hu)) := by
  induction seq generalizing M c with
  | nil => rfl
  | cons σ rest ih =>
      simp only [List.map_cons, ioCellChangesFrom, restrictKeysIOStructure]
      exact congrArg (Internal.hammingDist M _ + ·) (ih _ _)

/-- Exact validity (`δ = 0`) is equivalent to every key `x` returning `decide (x ∈ X)`. -/
theorem isIODeltaValid_zero_iff {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    IsIODeltaValid D 0 M c X ↔
      ∀ x : Fin (2 ^ u), (execIOTree M (D.tree c (.lookup x))).2.2.1 = decide (x ∈ X) := by
  constructor
  · rintro ⟨h1, h2⟩ x
    by_cases hx : x ∈ X
    · simp [hx, h1 x hx]
    · simp only [hx, decide_false]
      by_contra hne
      have htrue : (execIOTree M (D.tree c (.lookup x))).2.2.1 = true := by
        cases h : (execIOTree M (D.tree c (.lookup x))).2.2.1 <;> simp_all
      have hmem : x ∈ Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execIOTree M (D.tree c (.lookup y))).2.2.1 = true) := by
        simp [hx, htrue]
      have hpos : 0 < (Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execIOTree M (D.tree c (.lookup y))).2.2.1 = true)).card :=
        Finset.card_pos.mpr ⟨x, hmem⟩
      have hle : ((Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execIOTree M (D.tree c (.lookup y))).2.2.1 = true)).card : ℝ) ≤ 0 := by
        simpa using h2
      have hposR : (0 : ℝ) < ((Finset.univ.filter (fun y : Fin (2 ^ u) =>
          y ∉ X ∧ (execIOTree M (D.tree c (.lookup y))).2.2.1 = true)).card : ℝ) := by
        exact_mod_cast hpos
      linarith
  · intro hall
    refine ⟨fun x hx => by simpa [hx] using hall x, ?_⟩
    have hemp : Finset.univ.filter (fun x : Fin (2 ^ u) =>
        x ∉ X ∧ (execIOTree M (D.tree c (.lookup x))).2.2.1 = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hnx htrue
      have := hall x
      simp [hnx] at this
      rw [this] at htrue
      exact Bool.false_ne_true htrue
    simp [hemp]

theorem isIODeltaValid_zero_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u₀)))
    (h : IsIODeltaValid D 0 M c (X.map (embedKey hu))) :
    IsIODeltaValid (restrictKeysIOStructure hu D) 0 M c X := by
  rw [isIODeltaValid_zero_iff] at h ⊢
  intro x
  have hx := h (embedKey hu x)
  simpa [restrictKeysIOStructure, mapOp] using hx

theorem allStepsIODeltaValidFrom_zero_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀))
    (h : allStepsIODeltaValidFrom D 0 M c (X.map (embedKey hu)) (seq.map (mapOp hu))) :
    allStepsIODeltaValidFrom (restrictKeysIOStructure hu D) 0 M c X seq := by
  induction seq generalizing M c X with
  | nil => exact isIODeltaValid_zero_restrictKeys hu D M c X h
  | cons σ rest ih =>
      simp only [List.map_cons, allStepsIODeltaValidFrom] at h
      simp only [allStepsIODeltaValidFrom, restrictKeysIOStructure]
      refine ⟨isIODeltaValid_zero_restrictKeys hu D M c X h.1, ?_⟩
      apply ih
      rw [← applyOp_mapOp hu X σ]
      exact h.2

private lemma isValidSeqFrom_mapOp {N u₀ u : ℕ} (hu : u₀ ≤ u)
    (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀))
    (h : IsValidSeqFrom N X seq) :
    IsValidSeqFrom N (X.map (embedKey hu)) (seq.map (mapOp hu)) := by
  induction seq generalizing X with
  | nil => trivial
  | cons σ rest ih =>
      simp only [List.map_cons, IsValidSeqFrom] at h ⊢
      rw [applyOp_mapOp hu X σ, Finset.card_map]
      exact ⟨h.1, ih (applyOp X σ) h.2⟩

theorem isValidSeq_mapOp {N u₀ u : ℕ} (hu : u₀ ≤ u) (seq : List (Op u₀))
    (h : IsValidSeq N u₀ seq) : IsValidSeq N u (seq.map (mapOp hu)) := by
  refine ⟨by simpa using h.1, ?_⟩
  have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu) := by simp
  rw [h0]
  exact isValidSeqFrom_mapOp hu ∅ seq h.2

private lemma isDeleteFreeDistinctFrom_mapOp {u₀ u : ℕ} (hu : u₀ ≤ u)
    (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀))
    (h : IsDeleteFreeDistinctFrom X seq) :
    IsDeleteFreeDistinctFrom (X.map (embedKey hu)) (seq.map (mapOp hu)) := by
  induction seq generalizing X with
  | nil => trivial
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          simp only [List.map_cons, mapOp, IsDeleteFreeDistinctFrom] at h ⊢
          exact ih X h
      | insert x =>
          simp only [List.map_cons, mapOp, IsDeleteFreeDistinctFrom] at h ⊢
          refine ⟨by simpa using h.1, ?_⟩
          have hins : insert (embedKey hu x) (X.map (embedKey hu)) =
              (insert x X).map (embedKey hu) := by
            ext y; simp
          rw [hins]
          exact ih (insert x X) h.2
      | delete x =>
          simp [IsDeleteFreeDistinctFrom] at h

theorem isDeleteFreeDistinct_mapOp {u₀ u : ℕ} (hu : u₀ ≤ u) (seq : List (Op u₀))
    (h : IsDeleteFreeDistinct seq) : IsDeleteFreeDistinct (seq.map (mapOp hu)) := by
  unfold IsDeleteFreeDistinct at h ⊢
  have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu) := by simp
  rw [h0]
  exact isDeleteFreeDistinctFrom_mapOp hu ∅ seq h

private lemma toFinset_map_embed {u₀ u : ℕ} (hu : u₀ ≤ u) (ks : List (Fin (2 ^ u₀))) :
    (ks.map (embedKey hu)).toFinset = ks.toFinset.map (embedKey hu) := by
  ext y; simp

theorem isIOGoodOnInserts_zero_restrictKeys {u₀ u bCell S M_ram : ℕ} (hu : u₀ ≤ u)
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (d maxChanges : ℕ) (ks : List (Fin (2 ^ u₀)))
    (hgood : IsIOGoodOnInserts D M_init c_init d 0 maxChanges (ks.map (embedKey hu))) :
    IsIOGoodOnInserts (restrictKeysIOStructure hu D) M_init c_init d 0 maxChanges ks := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have hgt := hgood.1 t (by simpa using ht)
    have hmap : ((ks.take t).map Op.insert).map (mapOp hu) =
        ((ks.map (embedKey hu)).take t).map Op.insert := by
      rw [← List.map_take, List.map_map, List.map_map]
      rfl
    have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu) := by simp
    have hres := execIOSeqFrom_restrictKeys hu D M_init c_init ∅ ((ks.take t).map Op.insert)
    rw [hmap, ← h0] at hres
    refine ⟨?_, ?_⟩
    · rw [hres.1, hres.2.1]
      apply isIODeltaValid_zero_restrictKeys hu
      rw [← toFinset_map_embed hu (ks.take t)]
      simpa [List.map_take] using hgt.1
    · intro x
      rw [hres.1, hres.2.1]
      exact hgt.2 (embedKey hu x)
  · have hcc := ioCellChangesFrom_restrictKeys hu D M_init c_init (ks.map Op.insert)
    have hmap : (ks.map Op.insert).map (mapOp hu) = (ks.map (embedKey hu)).map Op.insert := by
      rw [List.map_map, List.map_map]; rfl
    rw [hcc, hmap]
    exact hgood.2

/-! ## 2. Sequence and Per-Operation Counting Bounds (Lemma 9.2) -/

/-- Exact geometric sum upper bound: for `q ≥ 2`, `∑_{k=0}^{n} q^k ≤ 2 * q^n`. -/
theorem geom_sum_le_two_mul_pow {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), q ^ k ≤ 2 * q ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hmul : 2 * q ^ m ≤ q ^ (m + 1) := by
        rw [pow_succ, mul_comm (q ^ m) q]
        exact Nat.mul_le_mul_right (q ^ m) hq
      omega

/-- Indexed finite type of all lists over `α` of length at most `M`. -/
abbrev ShortList (α : Type*) (M : ℕ) := Σ k : Fin (M + 1), Fin k.val → α

/-- Convert a `ShortList α M` to a `List α`. -/
def ShortList.toList {α : Type*} {M : ℕ} (sl : ShortList α M) : List α :=
  List.ofFn sl.2

lemma ShortList.exists_repr {α : Type*} {M : ℕ} (l : List α) (hl : l.length ≤ M) :
    ∃ sl : ShortList α M, sl.toList = l := by
  refine ⟨⟨⟨l.length, by omega⟩, fun i => l[i.val]⟩, ?_⟩
  simp [ShortList.toList]

theorem card_shortList_le (α : Type*) [Fintype α] (M : ℕ) (hα : 2 ≤ Fintype.card α) :
    Fintype.card (ShortList α M) ≤ 2 * (Fintype.card α) ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hsum : ∑ k : Fin (M + 1), (Fintype.card α) ^ k.val =
      ∑ k ∈ Finset.range (M + 1), (Fintype.card α) ^ k := Fin.sum_univ_eq_sum_range _ _
  rw [hsum]
  exact geom_sum_le_two_mul_pow hα M

/-- Decode a `ShortList (Bool × Fin (2 ^ u₀)) (2 * M)` into a delete-free operation list. -/
def decodeDelFreeOps {u₀ M : ℕ} (sl : ShortList (Bool × Fin (2 ^ u₀)) (2 * M)) : List (Op u₀) :=
  sl.toList.map fun p => if p.1 then Op.insert p.2 else Op.lookup p.2

private lemma no_delete_of_isDeleteFreeDistinctFrom {u₀ : ℕ}
    (X : Finset (Fin (2 ^ u₀))) (seq : List (Op u₀))
    (hdf : IsDeleteFreeDistinctFrom X seq) :
    ∀ σ ∈ seq, ∀ x, σ ≠ Op.delete x := by
  induction seq generalizing X with
  | nil => intro σ hσ; cases hσ
  | cons τ rest ih =>
      intro σ hσ x
      rcases List.mem_cons.mp hσ with rfl | hmem
      · cases σ with
        | lookup _ => simp
        | insert _ => simp
        | delete _ => simp [IsDeleteFreeDistinctFrom] at hdf
      · cases τ with
        | lookup _ => exact ih X hdf σ hmem x
        | insert y => exact ih (insert y X) hdf.2 σ hmem x
        | delete _ => simp [IsDeleteFreeDistinctFrom] at hdf

private lemma exists_decodeDelFreeOps {u₀ M : ℕ} (seq : List (Op u₀))
    (hdf : IsDeleteFreeDistinct seq) (hlen : seq.length ≤ 2 * M) :
    ∃ sl : ShortList (Bool × Fin (2 ^ u₀)) (2 * M), decodeDelFreeOps sl = seq := by
  let enc : Op u₀ → Bool × Fin (2 ^ u₀)
    | .insert x => (true, x)
    | .lookup x => (false, x)
    | .delete x => (false, x)
  obtain ⟨sl, hsl⟩ := ShortList.exists_repr (seq.map enc) (by simpa using hlen)
  refine ⟨sl, ?_⟩
  unfold decodeDelFreeOps
  rw [hsl, List.map_map]
  conv_rhs => rw [← List.map_id seq]
  refine List.map_congr_left fun σ hσ => ?_
  have hnd := no_delete_of_isDeleteFreeDistinctFrom ∅ seq hdf σ hσ
  cases σ with
  | insert x => rfl
  | lookup x => rfl
  | delete x => exact absurd rfl (hnd x)

private lemma ceil_div_le_mul_fp {S N : ℕ} (hN : 1 ≤ N) :
    S ≤ max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (S : ℝ) / (N : ℝ) ≤ (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (S : ℝ) ≤ (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) * (N : ℝ) := (div_le_iff₀ hNpos).mp h1
  have h3 : (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h4 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) * (N : ℝ) := by nlinarith
  have h5 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact h4
  exact_mod_cast h5

/-! ## 3. Theorem 8(a): Master Unlimited-Randomness Failure-Probability Lower Bounds -/

/-- Outer-measure finite union-bound helper: if a finite family of bad sets indexed by `I : Finset ι`
each has measure `≤ ENNReal.ofReal γ` and `I.card * γ < 1`, then some `ω : Ω` avoids all of them. -/
private lemma exists_good_of_finset_outer_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} (I : Finset ι) (bad : ι → Set Ω) {γ : ℝ} (_hγ : 0 ≤ γ)
    (hbad : ∀ i ∈ I, μ (bad i) ≤ ENNReal.ofReal γ)
    (hsum_lt : (I.card : ℝ) * γ < 1) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ bad i := by
  have hle : μ (⋃ i ∈ I, bad i) ≤ ENNReal.ofReal ((I.card : ℝ) * γ) := by
    calc μ (⋃ i ∈ I, bad i)
        ≤ ∑ i ∈ I, μ (bad i) := MeasureTheory.measure_biUnion_finset_le I bad
      _ ≤ ∑ _i ∈ I, ENNReal.ofReal γ := Finset.sum_le_sum hbad
      _ = (I.card : ENNReal) * ENNReal.ofReal γ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (I.card : ℝ) * ENNReal.ofReal γ := by rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((I.card : ℝ) * γ) := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  have hlt1 : μ (⋃ i ∈ I, bad i) < 1 :=
    lt_of_le_of_lt hle (ENNReal.ofReal_lt_one.mpr hsum_lt)
  have hne : (⋃ i ∈ I, bad i) ≠ Set.univ := by
    intro heq
    rw [heq, MeasureTheory.measure_univ] at hlt1
    exact lt_irrefl _ hlt1
  have hnonempty : (Set.univ \ ⋃ i ∈ I, bad i).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (Set.Subset.antisymm (Set.subset_univ _) hemp)
  obtain ⟨ω, _, hω⟩ := hnonempty
  exact ⟨ω, fun i hi hmem => hω (Set.mem_biUnion hi hmem)⟩

/-- Helper: per-step external block-change count of the final insertion in `ks`. -/
def lastInsertCellChanges {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (ks : List (Fin (2 ^ u))) : ℕ :=
  match ks.reverse with
  | [] => 0
  | x :: revPref =>
      let prev := execIOSeqFrom D M_init c_init ∅ (revPref.reverse.map Op.insert)
      Internal.hammingDist prev.1 (execIOTree prev.1 (D.tree prev.2.1 (.insert x))).1

private lemma ioCellChangesFrom_snoc_insert {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (pref : List (Fin (2 ^ u))) (x : Fin (2 ^ u)) :
    ioCellChangesFrom D M_init c_init ((pref ++ [x]).map Op.insert) =
      ioCellChangesFrom D M_init c_init (pref.map Op.insert) +
        lastInsertCellChanges D M_init c_init (pref ++ [x]) := by
  have hrev : (pref ++ [x]).reverse = x :: pref.reverse := by simp
  have hlast : lastInsertCellChanges D M_init c_init (pref ++ [x]) =
      let prev := execIOSeqFrom D M_init c_init ∅ (pref.map Op.insert)
      Internal.hammingDist prev.1 (execIOTree prev.1 (D.tree prev.2.1 (.insert x))).1 := by
    simp [lastInsertCellChanges, hrev]
  rw [hlast]
  suffices h : ∀ (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
      (l : List (Fin (2 ^ u))),
      ioCellChangesFrom D M c ((l ++ [x]).map Op.insert) =
        ioCellChangesFrom D M c (l.map Op.insert) +
          let prev := execIOSeqFrom D M c X (l.map Op.insert)
          Internal.hammingDist prev.1 (execIOTree prev.1 (D.tree prev.2.1 (.insert x))).1 by
    exact h M_init c_init ∅ pref
  intro M c X l
  induction l generalizing M c X with
  | nil => simp [ioCellChangesFrom, execIOSeqFrom]
  | cons y rest ih =>
      simp only [List.cons_append, List.map_cons, ioCellChangesFrom, execIOSeqFrom]
      rw [ih (execIOTree M (D.tree c (.insert y))).1 (execIOTree M (D.tree c (.insert y))).2.1
        (applyOp X (.insert y)), Nat.add_assoc]

/-- **Theorem 8(a)(1) (Master unlimited-randomness sequence failure lower bound):**
For an arbitrary (possibly uncountable) probability space `(Ω, μ)`, worst-case `d`-I/O lookups,
and `≤ T * M` external block changes on pairwise-distinct sequences of length `≤ M`. -/
theorem thm8a_unlimited_randomness_seq_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram d T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (_hd : 1 ≤ d)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ d * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβM : β ^ depthExp d ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFail : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω | ¬ IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d 0 (T * M) ks} ≤
        ENNReal.ofReal γ) :
    (2 : ℝ) ^ (-( (u₀ * M + 1 : ℕ) : ℝ)) ≤ γ := by
  by_contra hlt
  push Not at hlt
  let C_M : ℕ := max 1 (Nat.ceil ((S : ℝ) / (M : ℝ)))
  have hCM1 : 1 ≤ C_M := le_max_left 1 _
  have hSCM : S ≤ C_M * M := ceil_div_le_mul_fp (by omega)
  let I : Finset (ShortList (Fin (2 ^ u₀)) M) :=
    Finset.univ.filter fun sl => sl.toList.Nodup
  let bad : ShortList (Fin (2 ^ u₀)) M → Set Ω := fun sl =>
    {ω : Ω | ¬ IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d 0 (T * M)
      (sl.toList.map (embedKey hu₀_le))}
  have hbad_le : ∀ sl ∈ I, μ (bad sl) ≤ ENNReal.ofReal γ := by
    intro sl hsl
    have hnd : sl.toList.Nodup := (Finset.mem_filter.mp hsl).2
    have hnd' : (sl.toList.map (embedKey hu₀_le)).Nodup := hnd.map (embedKey hu₀_le).injective
    have hlen' : (sl.toList.map (embedKey hu₀_le)).length ≤ M := by
      simp [ShortList.toList]; exact Nat.lt_succ_iff.mp sl.1.isLt
    exact hFail _ hnd' hlen'
  have h2u0 : 2 ≤ Fintype.card (Fin (2 ^ u₀)) := by
    rw [Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hu₀)
  have hcard : I.card ≤ 2 ^ (u₀ * M + 1) := by
    calc I.card ≤ Fintype.card (ShortList (Fin (2 ^ u₀)) M) := Finset.card_le_univ _
      _ ≤ 2 * (Fintype.card (Fin (2 ^ u₀))) ^ M := card_shortList_le _ M h2u0
      _ = 2 * (2 ^ u₀) ^ M := by rw [Fintype.card_fin]
      _ = 2 ^ (u₀ * M + 1) := by rw [← pow_mul, pow_succ, mul_comm]
  have hsum_lt : (I.card : ℝ) * γ < 1 := by
    have hcardR : (I.card : ℝ) ≤ (2 : ℝ) ^ (u₀ * M + 1) := by exact_mod_cast hcard
    have hprod : (2 : ℝ) ^ (u₀ * M + 1) * (2 : ℝ) ^ (-((u₀ * M + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hstrict : (2 : ℝ) ^ (u₀ * M + 1) * γ < 1 := by
      calc (2 : ℝ) ^ (u₀ * M + 1) * γ
          < (2 : ℝ) ^ (u₀ * M + 1) * (2 : ℝ) ^ (-((u₀ * M + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = 1 := hprod
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcardR hγ) hstrict
  obtain ⟨ω, hω⟩ := exists_good_of_finset_outer_measure μ I bad hγ hbad_le hsum_lt
  let D_emb := embedIOStructure hSCM (D ω)
  let M_emb := padIOMem hSCM (M_init ω)
  let D_res := restrictKeysIOStructure hu₀_le D_emb
  obtain ⟨ks, hnd, hlen, hnotgood⟩ :=
    dec_worst_case_io_lower_bound M u₀ bCell (effWidth bCell (C_M * M)) C_M d T β M_ram 0
      hM hCM1 hT le_rfl hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) hβW hβT hMram hβM
      (by simpa [C_M] using hβU) D_res M_emb (c_init ω)
  obtain ⟨sl, hsl⟩ := ShortList.exists_repr ks hlen
  have hslI : sl ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsl]⟩
  have hgood_orig : IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d 0 (T * M)
      (ks.map (embedKey hu₀_le)) := by
    have hnot := hω sl hslI
    simp only [bad, Set.mem_ofPred_eq, not_not] at hnot
    rwa [hsl] at hnot
  have hgood_emb : IsIOGoodOnInserts D_emb M_emb (c_init ω) d 0 (T * M)
      (ks.map (embedKey hu₀_le)) :=
    (isIOGoodOnInserts_embedIOStructure hSCM (D ω) (M_init ω) (c_init ω) d 0 (T * M) _).mpr
      hgood_orig
  exact hnotgood (isIOGoodOnInserts_zero_restrictKeys hu₀_le D_emb M_emb (c_init ω) d (T * M) ks hgood_emb)

/-- **Theorem 8(a)(2) (Master unlimited-randomness per-operation failure lower bound — Kuszmaul model):**
For an arbitrary probability space `(Ω, μ)`, if each individual lookup (validity + `≤ d` I/Os) and
each individual insertion (`≤ T` block changes) fails with probability `≤ γ`, then
`γ ≥ (1 / 3) * 2 ^ (-(u₀ * (M + 1)))`. -/
theorem thm8a_unlimited_randomness_per_op_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram d T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (_hd : 1 ≤ d)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ d * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβM : β ^ depthExp d ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFailLkp : ∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω |
          let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
          let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
          lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ)
    (hFailIns : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M → ks ≠ [] →
      μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤ ENNReal.ofReal γ) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) ≤ γ := by
  by_contra hlt
  push Not at hlt
  let C_M : ℕ := max 1 (Nat.ceil ((S : ℝ) / (M : ℝ)))
  have hCM1 : 1 ≤ C_M := le_max_left 1 _
  have hSCM : S ≤ C_M * M := ceil_div_le_mul_fp (by omega)
  let I_ins : Finset (ShortList (Fin (2 ^ u₀)) M) :=
    Finset.univ.filter fun sl => sl.toList.Nodup ∧ sl.toList ≠ []
  let I_lkp : Finset (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀)) :=
    Finset.univ.filter fun p => p.1.toList.Nodup
  let I : Finset (ShortList (Fin (2 ^ u₀)) M ⊕ (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀))) :=
    I_ins.disjSum I_lkp
  let bad : (ShortList (Fin (2 ^ u₀)) M ⊕ (ShortList (Fin (2 ^ u₀)) M × Fin (2 ^ u₀))) → Set Ω
    | .inl sl =>
        {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω)
          (sl.toList.map (embedKey hu₀_le))}
    | .inr (sl, x) =>
        {ω : Ω |
          let ks' := sl.toList.map (embedKey hu₀_le)
          let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks'.map Op.insert)
          let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup (embedKey hu₀_le x)))
          lres.2.2.1 ≠ decide (embedKey hu₀_le x ∈ ks'.toFinset) ∨ d < lres.2.2.2}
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
  obtain ⟨ω, hω⟩ := exists_good_of_finset_outer_measure μ I bad hγ hbad_le hsum_lt
  let D_emb := embedIOStructure hSCM (D ω)
  let M_emb := padIOMem hSCM (M_init ω)
  let D_res := restrictKeysIOStructure hu₀_le D_emb
  obtain ⟨ks, hnd, hlen, hnotgood⟩ :=
    dec_worst_case_io_lower_bound M u₀ bCell (effWidth bCell (C_M * M)) C_M d T β M_ram 0
      hM hCM1 hT le_rfl hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) hβW hβT hMram hβM
      (by simpa [C_M] using hβU) D_res M_emb (c_init ω)
  -- Show `D_res` is actually good on `ks` from `ω ∉ bad e`.
  have hgood_res : IsIOGoodOnInserts D_res M_emb (c_init ω) d 0 (T * M) ks := by
    refine ⟨?_, ?_⟩
    · intro t ht
      have htk_nd : (ks.take t).Nodup := hnd.sublist (List.take_sublist t ks)
      have htk_len : (ks.take t).length ≤ M := by
        rw [List.length_take]; omega
      obtain ⟨sl, hsl⟩ := ShortList.exists_repr (ks.take t) htk_len
      have hmap : ((ks.take t).map Op.insert).map (mapOp hu₀_le) =
          ((ks.take t).map (embedKey hu₀_le)).map Op.insert := by
        rw [List.map_map, List.map_map]; rfl
      have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu₀_le) := by
        simp
      have hres_res := execIOSeqFrom_restrictKeys hu₀_le D_emb M_emb (c_init ω) ∅
        ((ks.take t).map Op.insert)
      have hres_emb := execIOSeqFrom_embedIOStructure hSCM (D ω) M_emb (c_init ω) ∅
        (((ks.take t).map (embedKey hu₀_le)).map Op.insert)
      rw [restrictIOMem_padIOMem] at hres_emb
      rw [hmap, ← h0] at hres_res
      have hkey_ok : ∀ x : Fin (2 ^ u₀),
          let res := execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)
          let lres := execIOTree res.1 (D_res.tree res.2.1 (.lookup x))
          lres.2.2.1 = decide (x ∈ (ks.take t).toFinset) ∧ lres.2.2.2 ≤ d := by
        intro x
        have heI : Sum.inr (sl, x) ∈ I :=
          Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsl]⟩)
        have hnot := hω (.inr (sl, x)) heI
        simp only [bad, Set.mem_ofPred_eq] at hnot
        rw [hsl] at hnot
        push Not at hnot
        have hM_rest : restrictIOMem hSCM (execIOSeqFrom D_res M_emb (c_init ω) ∅
            ((ks.take t).map Op.insert)).1 =
            (execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
              (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).1 := by
          rw [hres_res.1]; exact hres_emb.1
        have hc_eq : (execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1 =
            (execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
              (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).2.1 := by
          rw [hres_res.2.1]; exact congrArg Prod.fst hres_emb.2
        have htree_emb := execIOTree_embedIOTree hSCM
          (execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).1
          ((D ω).tree (execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1
            (.lookup (embedKey hu₀_le x)))
        dsimp only
        have hlres_eq :
            (execIOTree (execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).1
              (D_res.tree (execIOSeqFrom D_res M_emb (c_init ω) ∅ ((ks.take t).map Op.insert)).2.1
                (.lookup x))).2 =
            (execIOTree (execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
                (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).1
              ((D ω).tree (execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅
                  (((ks.take t).map (embedKey hu₀_le)).map Op.insert)).2.1
                (.lookup (embedKey hu₀_le x)))).2 := by
          change (execIOTree _ (embedIOTree hSCM ((D ω).tree _ (.lookup (embedKey hu₀_le x))))).2 = _
          rw [htree_emb.2.2, hM_rest, hc_eq]
        rw [congrArg (fun p => p.2.1) hlres_eq, congrArg (fun p => p.2.2) hlres_eq]
        refine ⟨?_, hnot.2⟩
        rw [hnot.1, toFinset_map_embed hu₀_le (ks.take t)]
        simp
      refine ⟨(isIODeltaValid_zero_iff D_res _ _ _).mpr (fun x => (hkey_ok x).1),
        fun x => (hkey_ok x).2⟩
    · -- Bound total external block changes by `T * ks.length ≤ T * M`.
      have hcc_eq : ioCellChangesFrom D_res M_emb (c_init ω) (ks.map Op.insert) =
          ioCellChangesFrom (D ω) (M_init ω) (c_init ω) ((ks.map (embedKey hu₀_le)).map Op.insert) := by
        rw [ioCellChangesFrom_restrictKeys hu₀_le D_emb M_emb (c_init ω) (ks.map Op.insert)]
        have hmap : (ks.map Op.insert).map (mapOp hu₀_le) =
            (ks.map (embedKey hu₀_le)).map Op.insert := by
          rw [List.map_map, List.map_map]; rfl
        rw [hmap, ioCellChangesFrom_embedIOStructure hSCM (D ω) M_emb (c_init ω),
          restrictIOMem_padIOMem]
      rw [hcc_eq]
      suffices hpref : ∀ t : ℕ, t ≤ ks.length →
          ioCellChangesFrom (D ω) (M_init ω) (c_init ω)
            (((ks.take t).map (embedKey hu₀_le)).map Op.insert) ≤ T * t by
        have h1 := hpref ks.length le_rfl
        rw [List.take_length] at h1
        exact le_trans h1 (Nat.mul_le_mul_left T hlen)
      intro t ht
      induction t with
      | zero => simp [ioCellChangesFrom]
      | succ k ih =>
          have htk : ks.take (k + 1) = ks.take k ++ [ks[k]] :=
            List.take_succ_eq_append_getElem (by omega)
          have hmap_snoc : (ks.take (k + 1)).map (embedKey hu₀_le) =
              (ks.take k).map (embedKey hu₀_le) ++ [embedKey hu₀_le ks[k]] := by
            rw [htk, List.map_append, List.map_singleton]
          rw [hmap_snoc, ioCellChangesFrom_snoc_insert, ← hmap_snoc]
          have htk_nd : (ks.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
          have htk_len : (ks.take (k + 1)).length ≤ M := by rw [List.length_take]; omega
          have htk_ne : ks.take (k + 1) ≠ [] := by
            rw [htk]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
          obtain ⟨sl, hsl⟩ := ShortList.exists_repr (ks.take (k + 1)) htk_len
          have heI : Sum.inl sl ∈ I :=
            Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [hsl]; exact ⟨htk_nd, htk_ne⟩⟩)
          have hnot := hω (.inl sl) heI
          simp only [bad, Set.mem_ofPred_eq] at hnot
          rw [hsl] at hnot
          have hstep_le : lastInsertCellChanges (D ω) (M_init ω) (c_init ω)
              ((ks.take (k + 1)).map (embedKey hu₀_le)) ≤ T := Nat.le_of_not_lt hnot
          have hprev := ih (by omega)
          have hmul : T * (k + 1) = T * k + T := Nat.mul_succ T k
          omega
  exact hnotgood hgood_res

/-- **Theorem 8(a)(3) (Master unlimited-randomness prefix-amortized failure lower bound):**
Zero worst-case lookup assumption, arbitrary probability space `(Ω, μ)`. -/
theorem thm8a_unlimited_randomness_amortized_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1)
    (hβM : β ^ depthExp (2 * T) ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ (2 * T) *
      (β : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFail : ∀ seq : List (Op u),
      IsValidSeq M u seq → IsDeleteFreeDistinct seq → M ≤ seq.length → seq.length ≤ 2 * M →
      μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
          0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) :
    (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) ≤ γ := by
  by_contra hlt
  push Not at hlt
  let C_M : ℕ := max 1 (Nat.ceil ((S : ℝ) / (M : ℝ)))
  have hCM1 : 1 ≤ C_M := le_max_left 1 _
  have hSCM : S ≤ C_M * M := ceil_div_le_mul_fp (by omega)
  let I : Finset (ShortList (Bool × Fin (2 ^ u₀)) (2 * M)) :=
    Finset.univ.filter fun sl =>
      IsValidSeq M u₀ (decodeDelFreeOps sl) ∧
      IsDeleteFreeDistinct (decodeDelFreeOps sl) ∧
      M ≤ (decodeDelFreeOps sl).length ∧
      (decodeDelFreeOps sl).length ≤ 2 * M
  let bad : ShortList (Bool × Fin (2 ^ u₀)) (2 * M) → Set Ω := fun sl =>
    {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
      0 ((decodeDelFreeOps sl).map (mapOp hu₀_le)) (T : ℝ)}
  have hbad_le : ∀ sl ∈ I, μ (bad sl) ≤ ENNReal.ofReal γ := by
    intro sl hsl
    obtain ⟨hv, hdf, hlo, hhi⟩ := (Finset.mem_filter.mp hsl).2
    exact hFail _ (isValidSeq_mapOp hu₀_le _ hv) (isDeleteFreeDistinct_mapOp hu₀_le _ hdf)
      (by simpa using hlo) (by simpa using hhi)
  have hcard_prod : Fintype.card (Bool × Fin (2 ^ u₀)) = 2 ^ (u₀ + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_succ, mul_comm]
  have hge2 : 2 ≤ Fintype.card (Bool × Fin (2 ^ u₀)) := by
    rw [hcard_prod]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcard : I.card ≤ 2 ^ (2 * M * (u₀ + 1) + 1) := by
    calc I.card ≤ Fintype.card (ShortList (Bool × Fin (2 ^ u₀)) (2 * M)) := Finset.card_le_univ _
      _ ≤ 2 * (Fintype.card (Bool × Fin (2 ^ u₀))) ^ (2 * M) := card_shortList_le _ (2 * M) hge2
      _ = 2 * (2 ^ (u₀ + 1)) ^ (2 * M) := by rw [hcard_prod]
      _ = 2 ^ (2 * M * (u₀ + 1) + 1) := by
            rw [← pow_mul, pow_succ, mul_comm (u₀ + 1) (2 * M), mul_comm 2 _]
  have hsum_lt : (I.card : ℝ) * γ < 1 := by
    have hcardR : (I.card : ℝ) ≤ (2 : ℝ) ^ (2 * M * (u₀ + 1) + 1) := by exact_mod_cast hcard
    have hprod : (2 : ℝ) ^ (2 * M * (u₀ + 1) + 1) *
        (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hstrict : (2 : ℝ) ^ (2 * M * (u₀ + 1) + 1) * γ < 1 := by
      calc (2 : ℝ) ^ (2 * M * (u₀ + 1) + 1) * γ
          < (2 : ℝ) ^ (2 * M * (u₀ + 1) + 1) *
              (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = 1 := hprod
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcardR hγ) hstrict
  obtain ⟨ω, hω⟩ := exists_good_of_finset_outer_measure μ I bad hγ hbad_le hsum_lt
  let D_emb := embedIOStructure hSCM (D ω)
  let M_emb := padIOMem hSCM (M_init ω)
  let D_res := restrictKeysIOStructure hu₀_le D_emb
  obtain ⟨seq, hval, hdf, hlo, hhi, hnotok⟩ :=
    dec_symmetric_amortized_io_lower_bound M u₀ bCell (effWidth bCell (C_M * M)) C_M T β M_ram 0
      hM hCM1 hT le_rfl hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) hβW hβT hMram hβM
      (by simpa [C_M] using hβU) D_res M_emb (c_init ω)
  obtain ⟨sl, hsl⟩ := exists_decodeDelFreeOps seq hdf hhi
  have hslI : sl ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsl]; exact ⟨hval, hdf, hlo, hhi⟩⟩
  have hok_orig : CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
      0 (seq.map (mapOp hu₀_le)) (T : ℝ) := by
    have hnot := hω sl hslI
    simp only [bad, Set.mem_ofPred_eq, not_not] at hnot
    rwa [hsl] at hnot
  have hok_emb : CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D_emb M_emb (c_init ω)
      0 (seq.map (mapOp hu₀_le)) (T : ℝ) :=
    (correctlyExecutesIODeltaAMQWithinAmortizedFrom_embedIOStructure hSCM (D ω) (M_init ω) (c_init ω)
      0 (seq.map (mapOp hu₀_le)) (T : ℝ)).mpr hok_orig
  have hok_res : CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D_res M_emb (c_init ω)
      0 seq (T : ℝ) := by
    have h0 : (∅ : Finset (Fin (2 ^ u))) = (∅ : Finset (Fin (2 ^ u₀))).map (embedKey hu₀_le) := by
      simp
    have hres := execIOSeqFrom_restrictKeys hu₀_le D_emb M_emb (c_init ω) ∅ seq
    rw [← h0] at hres
    refine ⟨allStepsIODeltaValidFrom_zero_restrictKeys hu₀_le D_emb M_emb (c_init ω) ∅ seq
      (by rw [← h0]; exact hok_emb.1), ?_⟩
    show ((execIOSeqFrom D_res M_emb (c_init ω) ∅ seq).2.2.2.2 : ℝ) ≤ (T : ℝ) * (seq.length : ℝ)
    rw [hres.2.2.2.2]
    simpa [List.length_map] using hok_emb.2
  exact hnotok hok_res

/-! ## 4. Theorem 8(b)–(d): Concrete and Asymptotic Unlimited-Randomness Corollaries -/

section Corollaries

open CellProbeMembership.Internal
open MeasureTheory

private lemma logb_two_pow_nat_fp (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma log_div_rpow_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ) / (N : ℝ) ^ p) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ p) Filter.atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
  simpa [Real.logb, div_div, mul_comm ((_ : ℝ) ^ p), zero_div] using h2

private lemma rpow_log_div_rpow_tendsto_zero (q p : ℝ) (hq : 0 ≤ q) (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ => (Real.logb 2 (N : ℝ)) ^ q / (N : ℝ) ^ p) Filter.atTop (nhds 0) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ p) Filter.atTop (nhds 0) := by
      have hc := tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def, one_div] using hc
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N _
    simp
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hbase := log_div_rpow_tendsto_zero (p / q) (by positivity)
    have hpow := hbase.rpow_const (p := q) (Or.inr hq)
    simp only [Real.zero_rpow hq0] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    rw [Real.div_rpow hlognn (by positivity), ← Real.rpow_mul hNpos.le, div_mul_cancel₀ _ hq0]

private lemma isValidSeqFrom_mono_N {N₁ N₂ u : ℕ} (hN : N₁ ≤ N₂)
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u))
    (h : IsValidSeqFrom N₁ X seq) : IsValidSeqFrom N₂ X seq := by
  induction seq generalizing X with
  | nil => trivial
  | cons σ rest ih =>
      simp only [IsValidSeqFrom] at h ⊢
      exact ⟨le_trans h.1 hN, ih _ h.2⟩

private lemma isValidSeq_mono_N {N₁ N₂ u : ℕ} (hN : N₁ ≤ N₂) (seq : List (Op u))
    (h : IsValidSeq N₁ u seq) : IsValidSeq N₂ u seq :=
  ⟨h.1, isValidSeqFrom_mono_N hN ∅ seq h.2⟩

private lemma two_clog_le_poly_log {N : ℕ} {c : ℝ} (hN : 16 ≤ N) (hc : 1 ≤ c) :
    (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤
      (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
  have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (Nat.ceil c) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  have harg : ((2 * N ^ (Nat.ceil c) + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
    have ha : ((2 * N ^ (Nat.ceil c) + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ (Nat.ceil c) := by
      push_cast; linarith
    have hb : 4 * (N : ℝ) ^ (Nat.ceil c) =
        (2 : ℝ) ^ ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
        mul_comm (Nat.ceil c : ℝ), Real.rpow_mul (by norm_num), ← hN_rpow, Real.rpow_natCast]
      ring
    linarith
  have hk : Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) ≤
      Nat.ceil ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hpow : ((2 * N ^ (Nat.ceil c) + 1 : ℕ) : ℝ) ≤
        ((2 ^ Nat.ceil ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact le_trans harg (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    exact_mod_cast hpow
  have hcl : (Nat.ceil ((Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2) : ℝ) ≤
      (Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 3 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 2)
    linarith
  have hclogR : (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤
      (Nat.ceil c : ℝ) * Real.logb 2 (N : ℝ) + 3 :=
    le_trans (Nat.cast_le.mpr hk) hcl
  nlinarith

private lemma effWidth_le_of_S_le {bCell S M S_hi : ℕ} (hM : 1 ≤ M)
    (hS : S ≤ S_hi) (hM_hi : M ≤ S_hi) :
    effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤
      max 24 (max bCell (2 * Nat.clog 2 (2 * S_hi + 1))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hC_le : max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M ≤ 2 * S_hi := by
    by_cases h1 : Nat.ceil ((S : ℝ) / (M : ℝ)) ≤ 1
    · have hmax : max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) = 1 := max_eq_left h1
      rw [hmax, one_mul]; omega
    · push Not at h1
      have hmax : max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) = Nat.ceil ((S : ℝ) / (M : ℝ)) :=
        max_eq_right (by omega)
      rw [hmax]
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
      have hmul : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) * (M : ℝ) ≤ (S : ℝ) + (M : ℝ) := by
        have h1' : ((S : ℝ) / (M : ℝ) + 1) * (M : ℝ) = (S : ℝ) + (M : ℝ) := by
          field_simp [hMpos.ne']
        nlinarith
      have hnat : Nat.ceil ((S : ℝ) / (M : ℝ)) * M ≤ S + M := by exact_mod_cast hmul
      omega
  unfold effWidth
  have hclog : Nat.clog 2 (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M + 1) ≤
      Nat.clog 2 (2 * S_hi + 1) := Nat.clog_mono_right 2 (by omega)
  omega

private lemma C_M_le_two_div {S M S_hi : ℕ} (hM : 1 ≤ M) (hS : (S : ℝ) ≤ (S_hi : ℝ))
    (hM_hi : (M : ℝ) ≤ (S_hi : ℝ)) :
    ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * (S_hi : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (S_hi : ℝ) / (M : ℝ) := (one_le_div hMpos).mpr hM_hi
  have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
  have hdiv : (S : ℝ) / (M : ℝ) ≤ (S_hi : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hS hMpos.le
  have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ 2 * (S_hi : ℝ) / (M : ℝ) := by
    have : 2 * (S_hi : ℝ) / (M : ℝ) = (S_hi : ℝ) / (M : ℝ) + (S_hi : ℝ) / (M : ℝ) := by ring
    linarith
  rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
  · rw [max_eq_right h]; exact hcl
  · rw [max_eq_left h]; push_cast
    have h2 : 2 * (S_hi : ℝ) / (M : ℝ) = 2 * ((S_hi : ℝ) / (M : ℝ)) := by ring
    linarith

private lemma one_third_two_pow_neg_ge {X Y : ℝ} (hXY : X + 2 ≤ Y) :
    (2 : ℝ) ^ (-Y) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-X) := by
  have h1 : (2 : ℝ) ^ (-Y) ≤ (2 : ℝ) ^ (-(X + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(X + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-X) := by
    rw [show -(X + 2) = (-2 : ℝ) + (-X) by ring, Real.rpow_add (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-X) := by positivity
  linarith

private lemma two_pow_neg_mul_log_eq_rpow {N : ℕ} (hN : 1 ≤ N) (E : ℝ) :
    (2 : ℝ) ^ (-(E * Real.logb 2 (N : ℝ))) = (N : ℝ) ^ (-E) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [show -(E * Real.logb 2 (N : ℝ)) = Real.logb 2 (N : ℝ) * (-E) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hNpos]

/-- **Theorem 8(b) (Matching Kuszmaul's FOCS 2022 `N^{-N^{1 - Θ(κ/d)}}` scaling — per-operation):**
With unlimited randomness, `d ≥ 3` probe lookups, `w = κ log₂ N` (`1 < κ < d`), and linear space
`S ≤ C₀ N`, every randomized dictionary has per-operation failure probability
`γ ≥ N ^ (-N ^ (1 - (κ - 1)/(d - 1) + ε))`. -/
theorem thm8b_kuszmaul_scaling_per_op
    (d C₀ T : ℕ) (hd : 3 ≤ d) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T)
    (κ ε : ℝ) (hκ1 : 1 < κ) (hκd : κ < (d : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil (κ * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ max (Nat.ceil (κ * Real.logb 2 (N : ℝ))) (2 * Nat.ceil (Real.logb 2 (N : ℝ))) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (N : ℝ) ^ (-(N : ℝ) ^ (1 - (κ - 1) / ((d : ℝ) - 1) + ε)) ≤ γ := by
  set θ : ℝ := 1 - (κ - 1) / ((d : ℝ) - 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hθ_pos : 0 < θ := by
    dsimp [θ]; rw [sub_pos, div_lt_one hd1_pos]; linarith
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]; linarith [div_pos (by linarith : 0 < κ - 1) hd1_pos]
  set E : ℕ := depthExp d
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ d * (T : ℝ)) (max 24 (max (κ + 1) (2 * (C₀ : ℝ) + 10)))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  -- Asymptotic inequalities in `N`.
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (K_β * Real.logb 2 (N : ℝ)) ^ E ≤ (N : ℝ) ^ θ := by
    have hlim := rpow_log_div_rpow_tendsto_zero (E : ℝ) θ (by positivity) hθ_pos
    have hlt := (tendsto_order.mp hlim).2 (1 / (K_β ^ E + 1)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ θ)).mp hdiv
    rw [mul_pow, ← Real.rpow_natCast (Real.logb 2 (N : ℝ)) E]
    have hKpos : 0 < K_β ^ E := by positivity
    have hle1 : K_β ^ E * (1 / (K_β ^ E + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (E : ℝ)
        ≤ K_β ^ E * (1 / (K_β ^ E + 1) * (N : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_left hmul.le hKpos.le
      _ = (K_β ^ E * (1 / (K_β ^ E + 1))) * (N : ℝ) ^ θ := by ring
      _ ≤ 1 * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (N : ℝ) ^ θ := one_mul _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) *
        (N : ℝ) ^ θ + 1 ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero ((E : ℝ) / ((d : ℝ) - 1)) (1 - θ) (by positivity) (by linarith)
    set A : ℝ := ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ ((E : ℝ) / ((d : ℝ) - 1))
    have hA_pos : 0 < A := by positivity
    have hlt := (tendsto_order.mp hlim).2 (1 / (2 * A)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 - θ))).mp hdiv
    have hmulA : A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) ≤ (1 / 2) * (N : ℝ) ^ (1 - θ) := by
      have hm := mul_le_mul_of_nonneg_left hmul.le hA_pos.le
      have heq : A * (1 / (2 * A) * (N : ℝ) ^ (1 - θ)) = (1 / 2) * (N : ℝ) ^ (1 - θ) := by
        field_simp [hA_pos.ne']
      linarith
    have hprod : (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have h1 : ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) *
        (N : ℝ) ^ θ ≤ (1 / 2) * (N : ℝ) := by
      rw [Real.mul_rpow hKβ_pos.le hlognn]
      calc ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β ^ ((E : ℝ) / ((d : ℝ) - 1)) *
              (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1))) * (N : ℝ) ^ θ
          = (A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1))) * (N : ℝ) ^ θ := by
              dsimp [A]; ring
        _ ≤ ((1 / 2) * (N : ℝ) ^ (1 - θ)) * (N : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_right hmulA (by positivity)
        _ = (1 / 2) * ((N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ) := by ring
        _ = (1 / 2) * (N : ℝ) := by rw [hprod]
    have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      (κ + 1) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) *
        (N : ℝ) ^ θ + 2) + 2 ≤ (N : ℝ) ^ (θ + ε) := by
    have hlim := rpow_log_div_rpow_tendsto_zero ((E : ℝ) / ((d : ℝ) - 1)) ε (by positivity) hε
    set A : ℝ := (κ + 1) * ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ ((E : ℝ) / ((d : ℝ) - 1))
    have hA_pos : 0 < A := by positivity
    have hlt := (tendsto_order.mp hlim).2 (1 / (2 * A)) (by positivity)
    have hpow := Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop (by linarith : 0 < θ + ε)).comp tendsto_natCast_atTop_atTop)
      (2 * (2 * (κ + 1) + 2))
    filter_upwards [Filter.eventually_ge_atTop 16, hlt, hpow] with N hN hdiv hbig
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ ε)).mp hdiv
    have hmulA : A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) ≤ (1 / 2) * (N : ℝ) ^ ε := by
      have hm := mul_le_mul_of_nonneg_left hmul.le hA_pos.le
      have heq : A * (1 / (2 * A) * (N : ℝ) ^ ε) = (1 / 2) * (N : ℝ) ^ ε := by
        field_simp [hA_pos.ne']
      linarith
    have hprod : (N : ℝ) ^ ε * (N : ℝ) ^ θ = (N : ℝ) ^ (θ + ε) := by
      rw [← Real.rpow_add hNpos, add_comm]
    have h1 : (κ + 1) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) *
        (N : ℝ) ^ θ) ≤ (1 / 2) * (N : ℝ) ^ (θ + ε) := by
      rw [Real.mul_rpow hKβ_pos.le hlognn]
      calc (κ + 1) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β ^ ((E : ℝ) / ((d : ℝ) - 1)) *
              (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1))) * (N : ℝ) ^ θ)
          = (A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1))) * (N : ℝ) ^ θ := by
              dsimp [A]; ring
        _ ≤ ((1 / 2) * (N : ℝ) ^ ε) * (N : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_right hmulA (by positivity)
        _ = (1 / 2) * ((N : ℝ) ^ ε * (N : ℝ) ^ θ) := by ring
        _ = (1 / 2) * (N : ℝ) ^ (θ + ε) := by rw [hprod]
    dsimp only [Function.comp_apply] at hbig
    linarith
  have hev4 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ (2 * (C₀ : ℝ) + 10) * Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 16 (2 * C₀))] with N hN
    have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
    have hN2C : 2 * C₀ ≤ N := le_trans (le_max_right _ _) hN
    have h2CN : 2 * (C₀ * N) + 1 ≤ 2 * N ^ 2 + 1 := by
      have hsq : C₀ * N ≤ N ^ 2 := by
        have : C₀ ≤ N := by omega
        calc C₀ * N ≤ N * N := Nat.mul_le_mul_right N this
          _ = N ^ 2 := by ring
      omega
    have hclog := Nat.clog_mono_right 2 h2CN
    have hpoly := two_clog_le_poly_log (c := 2) hN16 (by norm_num)
    have hc2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    rw [hc2] at hpoly
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hC0 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hleR : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤
        (2 * Nat.clog 2 (2 * N ^ 2 + 1) : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hclog)
    push_cast at hpoly ⊢
    nlinarith
  have hevAll := ((((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3).and hev4
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hbu hS1 hSC Ω _ μ _ γ hγ D M_init c_init
    hFailLkp hFailIns => ?_⟩
  obtain ⟨⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩, h4⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  set u₀ : ℕ := Nat.ceil (κ * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by nlinarith)
  have hu₀_leR : (u₀ : ℝ) ≤ (κ + 1) * Real.logb 2 (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ κ * Real.logb 2 (N : ℝ))
    nlinarith
  have h2ceil_le_clog : 2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ 2 * Nat.clog 2 (2 * (C₀ * N) + 1) := by
    apply Nat.mul_le_mul_left 2
    have hN_le_pow : N ≤ 2 ^ Nat.clog 2 (2 * (C₀ * N) + 1) := by
      have h1' : N ≤ 2 * (C₀ * N) + 1 := by
        have := Nat.le_mul_of_pos_left N hC₀; omega
      exact le_trans h1' (Nat.le_pow_clog (by norm_num) _)
    refine Nat.ceil_le.mpr ?_
    have h1' : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (2 * (C₀ * N) + 1)) := by exact_mod_cast hN_le_pow
    have h2' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hNpos h1'
    rwa [logb_two_pow_nat_fp] at h2'
  set β₀ : ℕ := max (1000000 * 21 ^ d * T) (max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ d * T := Nat.mul_pos (Nat.pow_pos (by norm_num)) hT
    have hmul : 1000000 ≤ 1000000 * (21 ^ d * T) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ d * T) = 1000000 * 21 ^ d * T := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have h1' : (1000000 * (21 : ℝ) ^ d * (T : ℝ)) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK : (1000000 * (21 : ℝ) ^ d * (T : ℝ)) ≤ K_β := le_max_left _ _
      exact le_trans hK (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h2' : (24 : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK : (24 : ℝ) ≤ K_β := le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans hK (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h3' : (u₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK : κ + 1 ≤ K_β :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans hu₀_leR (mul_le_mul_of_nonneg_right hK (by linarith))
    have h4' : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK : 2 * (C₀ : ℝ) + 10 ≤ K_β :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans h4 (mul_le_mul_of_nonneg_right hK (by linarith))
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ d * (T : ℝ))
        (max (24 : ℝ) (max (u₀ : ℝ) (2 * (Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
  have hβ₀_ge1 : 1 ≤ β₀ := le_trans (by norm_num) h100_le_β₀
  set M_real : ℝ := ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ ((E : ℝ) / ((d : ℝ) - 1)) * (N : ℝ) ^ θ
  set M : ℕ := Nat.ceil M_real
  have hMr_le : M_real ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 *
      (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) * (N : ℝ) ^ θ := by
    dsimp [M_real]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hβ₀_le (by positivity))
        (by positivity))
      (by positivity)
  have hβ₀_E_le_M : (β₀ : ℝ) ^ E ≤ (M : ℝ) := by
    have h1' : (β₀ : ℝ) ^ E ≤ (K_β * Real.logb 2 (N : ℝ)) ^ E :=
      pow_le_pow_left₀ (by positivity) hβ₀_le E
    have hNθ_le : (N : ℝ) ^ θ ≤ M_real := by
      have hC1 : (1 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * C₀ by omega)
        exact one_le_pow₀ this
      have hβp : (1 : ℝ) ≤ (β₀ : ℝ) ^ ((E : ℝ) / ((d : ℝ) - 1)) :=
        Real.one_le_rpow (by exact_mod_cast hβ₀_ge1) (by positivity)
      have h12 : (1 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ ((E : ℝ) / ((d : ℝ) - 1)) :=
        one_le_mul_of_one_le_of_one_le hC1 hβp
      dsimp [M_real]
      exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hNpos θ).le h12
    exact le_trans h1' (le_trans h1 (le_trans hNθ_le (Nat.le_ceil M_real)))
  have hβ₀E_nat : β₀ ^ E ≤ M := by exact_mod_cast hβ₀_E_le_M
  have hM16 : 16 ≤ M := by
    have hE1 : 1 ≤ E := le_trans (by norm_num) (eMax_ge_ten d 0 1 0 0)
    have hpow : β₀ ≤ β₀ ^ E := Nat.le_self_pow (by omega) β₀
    omega
  have hM_le_N : M ≤ N := by
    have hcl := Nat.ceil_lt_add_one (by positivity : 0 ≤ M_real)
    have hMR : (M : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hMR
  have hM_le_C0N : M ≤ C₀ * N := le_trans hM_le_N (Nat.le_mul_of_pos_left N hC₀)
  have hW_le : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := C₀ * N) (by omega) hSC hM_le_C0N
    have hb_le_max : bCell ≤ max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1)) := by
      have : max u₀ (2 * Nat.ceil (Real.logb 2 (N : ℝ))) ≤
          max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1)) := max_le_max_left u₀ h2ceil_le_clog
      exact le_trans hbu this
    have hmax : max 24 (max bCell (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) ≤
        max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) := by omega
    exact le_trans hw (le_trans hmax (le_max_right _ _))
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ) :=
      C_M_le_two_div (by omega) (by exact_mod_cast hSC) (by exact_mod_cast hM_le_C0N)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMd1 : (M : ℝ) ^ (d - 1) ≥ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((d : ℝ) - κ) := by
      have hMge : M_real ≤ (M : ℝ) := Nat.le_ceil _
      have hpow := pow_le_pow_left₀ (by positivity) hMge (d - 1)
      have h2d1 : (M_real) ^ (d - 1) = ((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) *
          (β₀ : ℝ) ^ E * (N : ℝ) ^ ((d : ℝ) - κ) := by
        dsimp [M_real]
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((β₀ : ℝ) ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ θ),
          ← Real.rpow_mul hNpos.le]
        have hd1cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hd1cast, div_mul_cancel₀ _ hd1_pos.ne', Real.rpow_natCast]
        have hθeq : θ * ((d : ℝ) - 1) = (d : ℝ) - κ := by
          dsimp [θ]; field_simp [hd1_pos.ne']; ring
        rw [hθeq]
      rw [← h2d1]; exact hpow
    have hC2d : ((2 * C₀ : ℕ) : ℝ) ^ d ≤ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) := by
      have h2C1 : (1 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * C₀ by omega)
      exact pow_le_pow_right₀ h2C1 (by omega)
    have hNd_split : (N : ℝ) ^ d = (N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ) := by
      rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_natCast]
    have hM_split : (M : ℝ) ^ d = (M : ℝ) * (M : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hLHS : (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E ≤ (N : ℝ) ^ κ := by
      rw [div_pow, hM_split]
      have hsimp : (M : ℝ) * ((2 * ((C₀ * N : ℕ) : ℝ)) ^ d / ((M : ℝ) * (M : ℝ) ^ (d - 1))) * (β₀ : ℝ) ^ E =
          ((2 * C₀ : ℕ) : ℝ) ^ d * (N : ℝ) ^ d * (β₀ : ℝ) ^ E / (M : ℝ) ^ (d - 1) := by
        have h2CN : 2 * ((C₀ * N : ℕ) : ℝ) = ((2 * C₀ : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
        rw [h2CN, mul_pow]
        field_simp [hMpos.ne']
      rw [hsimp, div_le_iff₀ (by positivity), hNd_split]
      have h1' : ((2 * C₀ : ℕ) : ℝ) ^ d * ((N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ)) * (β₀ : ℝ) ^ E ≤
          (N : ℝ) ^ κ * (((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((d : ℝ) - κ)) := by
        have hnn : 0 ≤ (N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ) * (β₀ : ℝ) ^ E := by positivity
        calc ((2 * C₀ : ℕ) : ℝ) ^ d * ((N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ)) * (β₀ : ℝ) ^ E
            = ((2 * C₀ : ℕ) : ℝ) ^ d * ((N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ) * (β₀ : ℝ) ^ E) := by ring
          _ ≤ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) * ((N : ℝ) ^ κ * (N : ℝ) ^ ((d : ℝ) - κ) * (β₀ : ℝ) ^ E) :=
              mul_le_mul_of_nonneg_right hC2d hnn
          _ = (N : ℝ) ^ κ * (((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((d : ℝ) - κ)) := by ring
      have h2' : (N : ℝ) ^ κ * (((2 * C₀ : ℕ) : ℝ) ^ (2 * (d - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((d : ℝ) - κ)) ≤
          (N : ℝ) ^ κ * (M : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hMd1 (by positivity)
      linarith
    have h2u0 : (N : ℝ) ^ κ ≤ (2 : ℝ) ^ u₀ := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      calc (N : ℝ) ^ κ = ((2 : ℝ) ^ (Real.logb 2 (N : ℝ))) ^ κ := by rw [← hN_rpow]
        _ = (2 : ℝ) ^ (κ * Real.logb 2 (N : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E := by
          gcongr
      _ ≤ (N : ℝ) ^ κ := hLHS
      _ ≤ (2 : ℝ) ^ u₀ := h2u0
  have hlow := thm8a_unlimited_randomness_per_op_failure μ M u₀ u bCell S 0 d T β₀ γ
    hM16 hu₀_ge1 hu hS1 (by omega) hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hβ₀E_nat hβU D M_init c_init
    (fun ks x hnd hlen => hFailLkp ks x hnd (le_trans hlen hM_le_N))
    (fun ks hnd hlen hne => hFailIns ks hnd (le_trans hlen hM_le_N) hne)
  -- Compare `(1 / 3) * 2 ^ (-(u₀ * (M + 1)))` with `N ^ (-N ^ (θ + ε))`.
  have hexp : ((u₀ * (M + 1) : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ (θ + ε) * Real.logb 2 (N : ℝ) := by
    have hM_le_R : (M : ℝ) + 1 ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 *
        (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) * (N : ℝ) ^ θ + 2 := by
      have hcl := Nat.ceil_lt_add_one (by positivity : 0 ≤ M_real)
      linarith
    have hmul : (u₀ : ℝ) * ((M : ℝ) + 1) ≤
        ((κ + 1) * Real.logb 2 (N : ℝ)) *
          (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((d : ℝ) - 1)) *
            (N : ℝ) ^ θ + 2) :=
      mul_le_mul hu₀_leR hM_le_R (by positivity) (by positivity)
    have h3m := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ Real.logb 2 (N : ℝ))
    have h2le : (2 : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by linarith
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith
  calc (N : ℝ) ^ (-(N : ℝ) ^ (θ + ε))
      = (2 : ℝ) ^ (-((N : ℝ) ^ (θ + ε) * Real.logb 2 (N : ℝ))) :=
        (two_pow_neg_mul_log_eq_rpow (by omega) _).symm
    _ ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) :=
        one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

private theorem thm8c_two_probe_collapse_aux
    (d : ℕ) (hd2 : d = 2)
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
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp d + 2)) ≤ γ := by
  set E2 : ℕ := depthExp d
  have hE2_ge10 : 10 ≤ E2 := eMax_ge_ten d 0 1 0 0
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ d * (T : ℝ)) (max 24 (2 * (C₀ : ℝ) + 10))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ E2 ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero (E2 : ℝ) 1 (by positivity) zero_lt_one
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
    have hpoly := two_clog_le_poly_log (c := 2) hN16 (by norm_num)
    have hc2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    rw [hc2] at hpoly
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hC0 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hleR : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤
        (2 * Nat.clog 2 (2 * N ^ 2 + 1) : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hclog)
    push_cast at hpoly ⊢
    nlinarith
  have hevAll := (((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hbu hS1 hSC Ω _ μ _ γ hγ D M_init c_init
    hFailLkp hFailIns => ?_⟩
  obtain ⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  set u₀ : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := by
    have : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by exact_mod_cast le_trans hlogN4 (Nat.le_ceil _)
    dsimp [u₀]; omega
  have hu₀_leR : (u₀ : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.logb 2 (N : ℝ))
    dsimp [u₀]; push_cast; nlinarith
  set β₀ : ℕ := max (1000000 * 21 ^ d * T) (max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := le_trans (by
    have hmul : 1000000 ≤ 1000000 * (21 ^ d * T) :=
      Nat.le_mul_of_pos_right 1000000 (Nat.mul_pos (Nat.pow_pos (by norm_num)) hT)
    have hassoc : 1000000 * (21 ^ d * T) = 1000000 * 21 ^ d * T := by ring
    exact hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have h1' : (1000000 * (21 : ℝ) ^ d * (T : ℝ)) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h2' : (24 : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h3' : (u₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK4 : (4 : ℝ) ≤ K_β := le_trans (by norm_num : (4 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hu₀_leR (mul_le_mul_of_nonneg_right hK4 (by linarith))
    have h4' : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans h3 (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith))
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ d * (T : ℝ))
        (max (24 : ℝ) (max (u₀ : ℝ) (2 * (Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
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
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := C₀ * N) (by omega) hSC hM_le_C0N
    have hmax : max 24 (max bCell (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) ≤
        max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) := by omega
    exact le_trans hw (le_trans hmax (le_max_right _ _))
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β₀ : ℝ) ^ E2 ≤ (2 : ℝ) ^ u₀ := by
    rw [hd2]
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ) :=
      C_M_le_two_div (by omega) (by exact_mod_cast hSC) (by exact_mod_cast hM_le_C0N)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLHS : (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ 2 * (β₀ : ℝ) ^ E2 = (N : ℝ) ^ 2 := by
      have hMeq : (M : ℝ) = ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2 := by
        dsimp [M]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have h2CN : 2 * ((C₀ * N : ℕ) : ℝ) = ((2 * C₀ : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
      rw [h2CN, div_pow, mul_pow]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      calc (M : ℝ) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 / (M : ℝ) ^ 2) * (β₀ : ℝ) ^ E2
          = (((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ E2) * (N : ℝ) ^ 2 / (M : ℝ) := by
              field_simp [hMne]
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
  have hlow := thm8a_unlimited_randomness_per_op_failure μ M u₀ u bCell S 0 d T β₀ γ
    hM16 hu₀_ge1 hu hS1 (by omega) hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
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
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := by
      rw [pow_succ']
    have hpow_split2 : (Real.logb 2 (N : ℝ)) ^ (E2 + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ E2 := by
      rw [pow_succ']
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
        one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

/-- **Theorem 8(c) (Sharp `d = 2` collapse to `2^{-polylog(N)}` on standard `2⌈log₂ N⌉`-bit keys):**
Even with unlimited randomness, no 2-probe randomized linear-space dictionary on `2⌈log₂ N⌉`-bit
keys can achieve failure probability below `2 ^ (-(log₂ N) ^ (depthExp 2 + 2))`. -/
theorem thm8c_two_probe_collapse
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
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ 2 < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp 2 + 2)) ≤ γ :=
  thm8c_two_probe_collapse_aux 2 rfl C₀ T hC₀ hT

/-- **Theorem 8(d)(1) (Long keys with polylogarithmic cell width `bCell ≤ (log₂ N)^a` in polynomial space `S ≤ N^c`):**
Even with unlimited randomness, `γ_op ≥ 2 ^ (-(log₂ N) ^ (max 1 a * depthExp d + 2))`. -/
theorem thm8d_polylog_long_keys_collapse
    (c a η : ℝ) (hc : 1 ≤ c) (ha : 0 ≤ a) (hη : 0 < η)
    (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (depthExp d : ℝ) + 2)) ≤ γ := by
  set a' : ℝ := max 1 a
  have ha'1 : 1 ≤ a' := le_max_left 1 a
  have ha_le : a ≤ a' := le_max_right 1 a
  have _ha_nonneg : 0 ≤ a' := le_trans ha ha_le
  set E : ℕ := depthExp d
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ d * (T : ℝ)) (max 24 (2 * (Nat.ceil c : ℝ) + 4))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (K_β * (Real.logb 2 (N : ℝ)) ^ a') ^ E ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero (a' * (E : ℝ)) 1 (by positivity) zero_lt_one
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
        ≤ K_β ^ E * (1 / (K_β ^ E + 1) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul.le (by positivity)
      _ = (K_β ^ E * (1 / (K_β ^ E + 1))) * (N : ℝ) := by ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hle1 hNpos.le
      _ = (N : ℝ) := one_mul _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      (d : ℝ) + (E : ℝ) * Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') + 2 ≤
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
      simp only [Function.comp_apply, Real.logb]
      ring
    have hlt := (tendsto_order.mp hlim_log).2 (η / (2 * ((E : ℝ) * a' + 1))) (by positivity)
    have hbig := Filter.tendsto_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      ((2 / η) * ((d : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2))
    filter_upwards [Filter.eventually_ge_atTop 16, hlt, hbig] with N hN hdiv hlg
    have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hlog_expand : Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') =
        Real.logb 2 K_β + a' * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      rw [Real.logb_mul hKβ_pos.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hlogpos]
    have hmul := (div_lt_iff₀ hlogpos).mp hdiv
    have hEap : (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      have hEa_le : (E : ℝ) * a' ≤ (E : ℝ) * a' + 1 := by linarith
      have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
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
    have hlg2 : (d : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      dsimp only [Function.comp_apply] at hlg
      have hlg' : (2 / η) * ((d : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2) ≤ Real.logb 2 (N : ℝ) := by
        simpa [Real.logb] using hlg
      have hm := mul_le_mul_of_nonneg_left hlg' (by positivity : 0 ≤ η / 2)
      have heq : (η / 2) * ((2 / η) * ((d : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2)) =
          (d : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 := by field_simp [hη.ne']
      linarith
    rw [hlog_expand]
    have habs : Real.logb 2 K_β ≤ |Real.logb 2 K_β| := le_abs_self _
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      (c * (d : ℝ) + η + 1) * (K_β ^ E + 1) + 2 ≤ Real.logb 2 (N : ℝ) := by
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
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  have hS_nat : S ≤ N ^ (Nat.ceil c) := by
    have hSc' : (S : ℝ) ≤ ((N ^ (Nat.ceil c) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact le_trans hSc (Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil c))
    exact_mod_cast hSc'
  set β₀ : ℕ := max (1000000 * 21 ^ d * T) (max 24 (max bCell (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1))))
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlog_a'_ge1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := Real.one_le_rpow hlog_ge1 (by positivity)
    have hlog_le_a' : Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha'1
    have h1' : (1000000 * (21 : ℝ) ^ d * (T : ℝ)) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h2' : (24 : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h3' : (bCell : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hba' : (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' :=
        le_trans hba (Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha_le)
      have hK1 : (1 : ℝ) ≤ K_β := le_trans (by norm_num : (1 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hba' (le_mul_of_one_le_left (by positivity) hK1)
    have h4' : (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hpoly := two_clog_le_poly_log hN16 hc
      have hK4 : 2 * (Nat.ceil c : ℝ) + 4 ≤ K_β := le_trans (le_max_right _ _) (le_max_right _ _)
      calc (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)
          ≤ (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) := hpoly
        _ ≤ K_β * Real.logb 2 (N : ℝ) := mul_le_mul_of_nonneg_right hK4 (by linarith)
        _ ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := mul_le_mul_of_nonneg_left hlog_le_a' hKβ_pos.le
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ d * (T : ℝ))
        (max (24 : ℝ) (max (bCell : ℝ) (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)))) := by
      dsimp [β₀]; push_cast; rfl
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
  set M : ℕ := β₀ ^ E
  have hM16 : 16 ≤ M := by
    have h100 : 1000000 ≤ β₀ := by
      have hpos : 1 ≤ 21 ^ d * T := Nat.mul_pos (Nat.pow_pos (by norm_num)) hT
      have hmul : 1000000 ≤ 1000000 * (21 ^ d * T) := Nat.le_mul_of_pos_right 1000000 hpos
      have hassoc : 1000000 * (21 ^ d * T) = 1000000 * 21 ^ d * T := by ring
      exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
    have hE1 : 1 ≤ E := le_trans (by norm_num) (eMax_ge_ten d 0 1 0 0)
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
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := N ^ (Nat.ceil c)) (by omega) hS_nat hM_le_Nceil
    exact le_trans hw (le_max_right _ _)
  set u₀ : ℕ := Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hcd : (1 : ℝ) ≤ c * (d : ℝ) := by nlinarith
    positivity)
  have hβ₀_pos : (0 : ℝ) < (β₀ : ℝ) := by positivity
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := (one_le_div hMpos).mpr hM_le_Nc
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
      have hdiv : (S : ℝ) / (M : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := div_le_div_of_nonneg_right hSc hMpos.le
      have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = (N : ℝ) ^ c / (M : ℝ) + (N : ℝ) ^ c / (M : ℝ) := by ring
        linarith
      rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
      · rw [max_eq_right h]; exact hcl
      · rw [max_eq_left h]; push_cast
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = 2 * ((N : ℝ) ^ c / (M : ℝ)) := by ring
        linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLHS_le : (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E ≤
        (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E := by
      rw [div_pow, mul_pow]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMd_ge : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ d := pow_le_pow_right₀ hM_ge1 hd
      rw [pow_one] at hMd_ge
      have hfrac : (M : ℝ) / (M : ℝ) ^ d ≤ 1 := (div_le_one (by positivity)).mpr hMd_ge
      have hre : (M : ℝ) * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d / (M : ℝ) ^ d) * (β₀ : ℝ) ^ E =
          ((M : ℝ) / (M : ℝ) ^ d) * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E) := by ring
      rw [hre]
      exact le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) (by rw [one_mul])
    have hlogβ : Real.logb 2 (β₀ : ℝ) ≤ Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') :=
      Real.logb_le_logb_of_le (by norm_num) hβ₀_pos hβ₀_le
    have hRHS_eq : (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E =
        (2 : ℝ) ^ ((d : ℝ) + c * (d : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      have hβ_rpow : (β₀ : ℝ) = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hβ₀_pos).symm
      have hNc : ((N : ℝ) ^ c) ^ d = (2 : ℝ) ^ (c * (d : ℝ) * Real.logb 2 (N : ℝ)) := by
        calc ((N : ℝ) ^ c) ^ d = ((N : ℝ) ^ c) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ (c * (d : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (c * (d : ℝ)) := by rw [← hN_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * (c * (d : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (c * (d : ℝ) * Real.logb 2 (N : ℝ)) := by ring_nf
      have hβE : (β₀ : ℝ) ^ E = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
        calc (β₀ : ℝ) ^ E = (β₀ : ℝ) ^ (E : ℝ) := (Real.rpow_natCast _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (β₀ : ℝ)) ^ (E : ℝ) := by rw [← hβ_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ) * (E : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by ring_nf
      rw [hNc, hβE, ← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E := by gcongr
      _ ≤ (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E := hLHS_le
      _ = (2 : ℝ) ^ ((d : ℝ) + c * (d : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := hRHS_eq
      _ ≤ (2 : ℝ) ^ ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hElog := mul_le_mul_of_nonneg_left hlogβ (Nat.cast_nonneg E)
          linarith
      _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ d * T := Nat.mul_pos (Nat.pow_pos (by norm_num)) hT
    have hmul : 1000000 ≤ 1000000 * (21 ^ d * T) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ d * T) = 1000000 * 21 ^ d * T := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hlow := thm8a_unlimited_randomness_per_op_failure μ M u₀ u bCell S 0 d T β₀ γ
    hM16 hu₀_ge1 hu hS1 hd hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    le_rfl hβU D M_init c_init
    (fun ks x hnd hlen => hFailLkp ks x hnd (le_trans hlen hM_le_N))
    (fun ks hnd hlen hne => hFailIns ks hnd (le_trans hlen hM_le_N) hne)
  have hexp : ((u₀ * (M + 1) : ℕ) : ℝ) + 2 ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hu₀_le : (u₀ : ℝ) ≤ (c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (c * (d : ℝ) + η) * Real.logb 2 (N : ℝ))
      linarith
    have hM_le_R : (M : ℝ) + 1 ≤ (K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      have h1' : (M : ℝ) ≤ K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
        dsimp [M]; push_cast
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β₀) hβ₀_le E
        rw [mul_pow, ← Real.rpow_natCast ((Real.logb 2 (N : ℝ)) ^ a') E, ← Real.rpow_mul hlogpos.le] at this
        exact this
      have hlogE : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) :=
        Real.one_le_rpow hlog1 (by positivity)
      linarith
    have hsplit1 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
      rw [show a' * (E : ℝ) + 2 = 1 + (a' * (E : ℝ) + 1) by ring, Real.rpow_add hlogpos, Real.rpow_one]
    have hsplit2 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      rw [show a' * (E : ℝ) + 1 = 1 + a' * (E : ℝ) by ring, Real.rpow_add hlogpos, Real.rpow_one]
    have hge1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
      Real.one_le_rpow hlog1 (by positivity)
    have hmul : (u₀ : ℝ) * ((M : ℝ) + 1) ≤
        ((c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ)) *
          ((K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) :=
      mul_le_mul hu₀_le hM_le_R (by positivity) (by positivity)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (u₀ : ℝ) * ((M : ℝ) + 1) + 2
        ≤ ((c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ)) *
            ((K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) + 2 :=
            add_le_add hmul le_rfl
      _ = ((c * (d : ℝ) + η + 1) * (K_β ^ E + 1)) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) + 2 := by
          rw [hsplit2]; ring
      _ ≤ ((c * (d : ℝ) + η + 1) * (K_β ^ E + 1) + 2) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
          linarith
      _ ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := hsplit1.symm
  calc (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2))
      ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) :=
        one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

/-- **Theorem 8(d)(2) (General sub-polynomial cell width `bCell(N) = N^{o(1)}` — refuting `1/N^{N^α}`):**
For every `α > 0`, if `log₂(bCell(N)) / log₂ N → 0` and eventually `u(N) ≥ ⌈(c d + η) log₂ N⌉`,
then eventually every randomized dictionary with `S ≤ N^c` and unlimited randomness satisfies
`γ_op ≥ N ^ (-N ^ α)`. -/
theorem thm8d_subpoly_long_keys_collapse
    (c η α : ℝ) (hc : 1 ≤ c) (hη : 0 < η) (hα : 0 < α)
    (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T)
    (u bCell : ℕ → ℕ)
    (hu : ∀ᶠ N : ℕ in Filter.atTop, Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u N)
    (hb1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (bCell N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (S : ℕ), 1 ≤ S → (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
          0 ≤ γ →
          ∀ (D : Ω → IOMembershipStructure (u N) (bCell N) S 0)
            (M_init : Ω → Mem (bCell N) S)
            (c_init : Ω → Fin (2 ^ 0)),
            (∀ (ks : List (Fin (2 ^ u N))) (x : Fin (2 ^ u N)), ks.Nodup → ks.length ≤ N →
              μ {ω : Ω |
                  let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                  let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                  lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
            (∀ ks : List (Fin (2 ^ u N)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
              μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                ENNReal.ofReal γ) →
            (N : ℝ) ^ (-(N : ℝ) ^ α) ≤ γ := by
  set E : ℕ := depthExp d
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have : 10 ≤ E := eMax_ge_ten d 0 1 0 0
    exact_mod_cast (show 0 < E by omega)
  set δ₀ : ℝ := min (1 / (2 * (E : ℝ))) (min (η / (2 * (E : ℝ))) (α / (2 * (E : ℝ))))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hb_lt := (tendsto_order.mp hb_sub).2 δ₀ hδ₀_pos
  have hconst_lt : ∀ᶠ N : ℕ in Filter.atTop,
      max (1000000 * (21 : ℝ) ^ d * (T : ℝ)) (max 24 ((2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ))) ≤
        (N : ℝ) ^ δ₀ := by
    have hlog := (tendsto_order.mp (log_div_rpow_tendsto_zero δ₀ hδ₀_pos)).2
      (1 / (2 * (Nat.ceil c : ℝ) + 5)) (by positivity)
    have hpow := Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop hδ₀_pos).comp tendsto_natCast_atTop_atTop)
      (max (1000000 * (21 : ℝ) ^ d * (T : ℝ)) 24)
    filter_upwards [Filter.eventually_ge_atTop 16, hlog, hpow] with N hN hld hp
    dsimp only [Function.comp_apply] at hp
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ δ₀)).mp hld
    have h1' : (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) ≤ (N : ℝ) ^ δ₀ := by
      have hpos : (0 : ℝ) < 2 * (Nat.ceil c : ℝ) + 5 := by positivity
      have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
      have hm := mul_le_mul_of_nonneg_left hmul.le hpos.le
      have heq : (2 * (Nat.ceil c : ℝ) + 5) * (1 / (2 * (Nat.ceil c : ℝ) + 5) * (N : ℝ) ^ δ₀) =
          (N : ℝ) ^ δ₀ := by field_simp [hpos.ne']
      nlinarith
    exact max_le (le_trans (le_max_left _ _) hp) (max_le (le_trans (le_max_right _ _) hp) h1')
  have hη_margin : ∀ᶠ N : ℕ in Filter.atTop, (d : ℝ) ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    filter_upwards [Filter.tendsto_atTop.mp hlog_top (2 * (d : ℝ) / η)] with N hlg
    have hm := mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ η / 2)
    have heq : (η / 2) * (2 * (d : ℝ) / η) = (d : ℝ) := by field_simp [hη.ne']
    linarith
  have hα_margin : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (c * (d : ℝ) + η + 1) + 2 ≤ (N : ℝ) ^ (α / 2) :=
    Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop (by positivity : 0 < α / 2)).comp tendsto_natCast_atTop_atTop) _
  filter_upwards [Filter.eventually_ge_atTop 16, hu, hb1, hb_lt, hconst_lt, hη_margin, hα_margin]
    with N hN16 huN hb1N hb_div hc_le hηm hαm S hS1 hSc Ω _ μ _ γ hγ D M_init c_init hFailLkp hFailIns
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  have hb_le_rpow : (bCell N : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hb_div
    have hN_rpow : (N : ℝ) ^ δ₀ = (2 : ℝ) ^ (δ₀ * Real.logb 2 (N : ℝ)) := by
      have hN2 : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      conv_lhs => rw [hN2]
      rw [← Real.rpow_mul (by norm_num), mul_comm]
    have hb2 : (bCell N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (bCell N : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < bCell N by omega))).symm
    rw [hb2, hN_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul.le
  have hS_nat : S ≤ N ^ (Nat.ceil c) := by
    have hSc' : (S : ℝ) ≤ ((N ^ (Nat.ceil c) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact le_trans hSc (Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil c))
    exact_mod_cast hSc'
  set β₀ : ℕ := max (1000000 * 21 ^ d * T) (max 24 (max (bCell N) (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1))))
  have hβ₀_le : (β₀ : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    have hpoly := two_clog_le_poly_log hN16 hc
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ d * (T : ℝ))
        (max (24 : ℝ) (max (bCell N : ℝ) (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)))) := by
      dsimp [β₀]; push_cast; rfl
    rw [hmaxR]
    exact max_le (le_trans (le_max_left _ _) hc_le)
      (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc_le))
        (max_le hb_le_rpow (le_trans hpoly (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc_le)))))
  set M : ℕ := β₀ ^ E
  have hEδ_half : (E : ℝ) * δ₀ ≤ 1 / 2 := by
    have h1' : δ₀ ≤ 1 / (2 * (E : ℝ)) := min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left h1' hE_pos.le
    have heq : (E : ℝ) * (1 / (2 * (E : ℝ))) = 1 / 2 := by field_simp [hE_pos.ne']
    linarith
  have hEδ_η : (E : ℝ) * δ₀ ≤ η / 2 := by
    have h1' : δ₀ ≤ η / (2 * (E : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h1' hE_pos.le
    have heq : (E : ℝ) * (η / (2 * (E : ℝ))) = η / 2 := by field_simp [hE_pos.ne']
    linarith
  have hEδ_α : (E : ℝ) * δ₀ ≤ α / 2 := by
    have h1' : δ₀ ≤ α / (2 * (E : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h1' hE_pos.le
    have heq : (E : ℝ) * (α / (2 * (E : ℝ))) = α / 2 := by field_simp [hE_pos.ne']
    linarith
  have hM_le_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((E : ℝ) * δ₀) := by
    dsimp [M]; push_cast
    calc (β₀ : ℝ) ^ E ≤ ((N : ℝ) ^ δ₀) ^ E := pow_le_pow_left₀ (by positivity) hβ₀_le E
      _ = (N : ℝ) ^ ((E : ℝ) * δ₀) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ δ₀) E, ← Real.rpow_mul hNpos.le, mul_comm]
  have hM_le_N : M ≤ N := by
    have h1' : (N : ℝ) ^ ((E : ℝ) * δ₀) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (E : ℝ) * δ₀ ≤ 1)
    have hMR : (M : ℝ) ≤ (N : ℝ) := le_trans hM_le_rpow h1'
    exact_mod_cast hMR
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ d * T := Nat.mul_pos (Nat.pow_pos (by norm_num)) hT
    have hmul : 1000000 ≤ 1000000 * (21 ^ d * T) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ d * T) = 1000000 * 21 ^ d * T := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hM16 : 16 ≤ M := by
    have hE1 : 1 ≤ E := le_trans (by norm_num) (eMax_ge_ten d 0 1 0 0)
    have hpow : β₀ ≤ β₀ ^ E := Nat.le_self_pow (by omega) β₀
    dsimp [M]; omega
  have hM_le_Nc : (M : ℝ) ≤ (N : ℝ) ^ c := by
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le_N
    have hNc : (N : ℝ) ≤ (N : ℝ) ^ c := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hc
    exact le_trans hMN hNc
  have hM_le_Nceil : M ≤ N ^ (Nat.ceil c) := by
    have : N ≤ N ^ (Nat.ceil c) := Nat.le_self_pow (Nat.ne_of_gt (Nat.ceil_pos.mpr (by linarith))) N
    omega
  have hW_le : effWidth (bCell N) (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := effWidth_le_of_S_le (bCell := bCell N) (S := S) (M := M) (S_hi := N ^ (Nat.ceil c)) (by omega) hS_nat hM_le_Nceil
    exact le_trans hw (le_max_right _ _)
  set u₀ : ℕ := Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hcd : (1 : ℝ) ≤ c * (d : ℝ) := by nlinarith
    positivity)
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := (one_le_div hMpos).mpr hM_le_Nc
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
      have hdiv : (S : ℝ) / (M : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := div_le_div_of_nonneg_right hSc hMpos.le
      have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = (N : ℝ) ^ c / (M : ℝ) + (N : ℝ) ^ c / (M : ℝ) := by ring
        linarith
      rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
      · rw [max_eq_right h]; exact hcl
      · rw [max_eq_left h]; push_cast
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = 2 * ((N : ℝ) ^ c / (M : ℝ)) := by ring
        linarith
    have hLHS_le : (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E ≤
        (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀) := by
      rw [div_pow, mul_pow]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMd_ge : (M : ℝ) ≤ (M : ℝ) ^ d := by simpa [pow_one] using pow_le_pow_right₀ hM_ge1 hd
      have hfrac : (M : ℝ) / (M : ℝ) ^ d ≤ 1 := (div_le_one (by positivity)).mpr hMd_ge
      have hre : (M : ℝ) * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d / (M : ℝ) ^ d) * (β₀ : ℝ) ^ E =
          ((M : ℝ) / (M : ℝ) ^ d) * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E) := by ring
      rw [hre]
      have hβE_le : (β₀ : ℝ) ^ E ≤ (N : ℝ) ^ ((E : ℝ) * δ₀) := by
        simpa [M] using hM_le_rpow
      calc ((M : ℝ) / (M : ℝ) ^ d) * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E)
          ≤ 1 * ((2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (β₀ : ℝ) ^ E := one_mul _
        _ ≤ (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀) :=
            mul_le_mul_of_nonneg_left hβE_le (by positivity)
    have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
    have hRHS_eq : (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀) =
        (2 : ℝ) ^ ((d : ℝ) + (c * (d : ℝ) + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
      have h1' : ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀) =
          (2 : ℝ) ^ ((c * (d : ℝ) + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
        calc ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀)
            = ((N : ℝ) ^ c) ^ (d : ℝ) * (N : ℝ) ^ ((E : ℝ) * δ₀) := by rw [Real.rpow_natCast]
          _ = (N : ℝ) ^ (c * (d : ℝ)) * (N : ℝ) ^ ((E : ℝ) * δ₀) := by rw [← Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ (c * (d : ℝ) + (E : ℝ) * δ₀) := (Real.rpow_add hNpos _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (c * (d : ℝ) + (E : ℝ) * δ₀) := by rw [← hN_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * (c * (d : ℝ) + (E : ℝ) * δ₀)) :=
              (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((c * (d : ℝ) + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by ring_nf
      rw [mul_assoc, h1', ← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num)]
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ d * (β₀ : ℝ) ^ E := by gcongr
      _ ≤ (2 : ℝ) ^ d * ((N : ℝ) ^ c) ^ d * (N : ℝ) ^ ((E : ℝ) * δ₀) := hLHS_le
      _ = (2 : ℝ) ^ ((d : ℝ) + (c * (d : ℝ) + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := hRHS_eq
      _ ≤ (2 : ℝ) ^ ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
      _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
  have hlow := thm8a_unlimited_randomness_per_op_failure μ M u₀ (u N) (bCell N) S 0 d T β₀ γ
    hM16 hu₀_ge1 huN hS1 hd hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    le_rfl hβU D M_init c_init
    (fun ks x hnd hlen => hFailLkp ks x hnd (le_trans hlen hM_le_N))
    (fun ks hnd hlen hne => hFailIns ks hnd (le_trans hlen hM_le_N) hne)
  have hexp : ((u₀ * (M + 1) : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ α * Real.logb 2 (N : ℝ) := by
    have hu₀_le : (u₀ : ℝ) ≤ (c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (c * (d : ℝ) + η) * Real.logb 2 (N : ℝ))
      linarith
    have hM_le_α2 : (M : ℝ) ≤ (N : ℝ) ^ (α / 2) :=
      le_trans hM_le_rpow (Real.rpow_le_rpow_of_exponent_le hN1 hEδ_α)
    have hNα2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (α / 2) := Real.one_le_rpow hN1 (by positivity)
    have hM1_le : (M : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (α / 2) := by linarith
    have hNα_split : (N : ℝ) ^ α = (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hmul : (u₀ : ℝ) * ((M : ℝ) + 1) ≤
        ((c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ)) * (2 * (N : ℝ) ^ (α / 2)) :=
      mul_le_mul hu₀_le hM1_le (by positivity) (by positivity)
    have h1' : (1 : ℝ) ≤ (N : ℝ) ^ (α / 2) * Real.logb 2 (N : ℝ) :=
      one_le_mul_of_one_le_of_one_le hNα2_ge1 (by linarith)
    have hαm' : 2 * (c * (d : ℝ) + η + 1) + 2 ≤ (N : ℝ) ^ (α / 2) := hαm
    have hstep3 := mul_le_mul_of_nonneg_right hαm' (show 0 ≤ (N : ℝ) ^ (α / 2) * Real.logb 2 (N : ℝ) by positivity)
    push_cast
    calc (u₀ : ℝ) * ((M : ℝ) + 1) + 2
        ≤ ((c * (d : ℝ) + η + 1) * Real.logb 2 (N : ℝ)) * (2 * (N : ℝ) ^ (α / 2)) + 2 := by linarith
      _ ≤ (2 * (c * (d : ℝ) + η + 1) + 2) * ((N : ℝ) ^ (α / 2) * Real.logb 2 (N : ℝ)) := by linarith
      _ ≤ (N : ℝ) ^ (α / 2) * ((N : ℝ) ^ (α / 2) * Real.logb 2 (N : ℝ)) := hstep3
      _ = (N : ℝ) ^ α * Real.logb 2 (N : ℝ) := by rw [← mul_assoc, hNα_split]
  calc (N : ℝ) ^ (-(N : ℝ) ^ α)
      = (2 : ℝ) ^ (-((N : ℝ) ^ α * Real.logb 2 (N : ℝ))) :=
        (two_pow_neg_mul_log_eq_rpow (by omega) _).symm
    _ ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) :=
        one_third_two_pow_neg_ge hexp
    _ ≤ γ := hlow

/-- **Theorem 8(d)(3) (Full-length `N`-operation amortization refuting `1 / N^{ω(N)}` even with
arbitrary `O(N)` additive startup potential):**
For `bCell(N) = N^{o(1)}` and eventually `u(N) ≥ ⌈((c - 1) * 2T + 1 + η) log₂ N⌉`, every randomized
dictionary with `S ≤ N^c` and unlimited randomness satisfies
`γ_am(N) ≥ N ^ (-( (2 * ((c - 1) * 2T + 1) + 2 η) * N ))`. -/
theorem thm8d_full_length_refutes_superexp
    (c η : ℝ) (hc : 1 ≤ c) (hη : 0 < η)
    (T : ℕ) (hT : 1 ≤ T)
    (u bCell : ℕ → ℕ)
    (hu : ∀ᶠ N : ℕ in Filter.atTop,
      Nat.ceil (((c - 1) * ((2 * T : ℕ) : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u N)
    (hb1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (bCell N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (S : ℕ), 1 ≤ S → (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
          0 ≤ γ →
          ∀ (D : Ω → IOMembershipStructure (u N) (bCell N) S 0)
            (M_init : Ω → Mem (bCell N) S)
            (c_init : Ω → Fin (2 ^ 0)),
            (∀ seq : List (Op (u N)),
              IsValidSeq N (u N) seq → IsDeleteFreeDistinct seq →
              N ≤ seq.length → seq.length ≤ 2 * N →
              μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                  0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
            (N : ℝ) ^ (-((2 * ((c - 1) * ((2 * T : ℕ) : ℝ) + 1) + 2 * η) * (N : ℝ))) ≤ γ := by
  set L : ℕ := 2 * T
  set E : ℕ := depthExp L
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have : 10 ≤ E := eMax_ge_ten L 0 1 0 0
    exact_mod_cast (show 0 < E by omega)
  set δ₀ : ℝ := min (1 / (2 * (E : ℝ))) (η / (4 * (E : ℝ)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hb_lt := (tendsto_order.mp hb_sub).2 δ₀ hδ₀_pos
  have hconst_lt : ∀ᶠ N : ℕ in Filter.atTop,
      max (1000000 * (21 : ℝ) ^ L * (L : ℝ)) (max 24 ((2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ))) ≤
        (N : ℝ) ^ δ₀ := by
    have hlog := (tendsto_order.mp (log_div_rpow_tendsto_zero δ₀ hδ₀_pos)).2
      (1 / (2 * (Nat.ceil c : ℝ) + 5)) (by positivity)
    have hpow := Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop hδ₀_pos).comp tendsto_natCast_atTop_atTop)
      (max (1000000 * (21 : ℝ) ^ L * (L : ℝ)) 24)
    filter_upwards [Filter.eventually_ge_atTop 16, hlog, hpow] with N hN hld hp
    dsimp only [Function.comp_apply] at hp
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ δ₀)).mp hld
    have h1' : (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) ≤ (N : ℝ) ^ δ₀ := by
      have hpos : (0 : ℝ) < 2 * (Nat.ceil c : ℝ) + 5 := by positivity
      have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
      have hm := mul_le_mul_of_nonneg_left hmul.le hpos.le
      have heq : (2 * (Nat.ceil c : ℝ) + 5) * (1 / (2 * (Nat.ceil c : ℝ) + 5) * (N : ℝ) ^ δ₀) =
          (N : ℝ) ^ δ₀ := by field_simp [hpos.ne']
      nlinarith
    exact max_le (le_trans (le_max_left _ _) hp) (max_le (le_trans (le_max_right _ _) hp) h1')
  have hη_margin : ∀ᶠ N : ℕ in Filter.atTop,
      (L : ℝ) + 5 ≤ (η / 4) * Real.logb 2 (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    filter_upwards [Filter.tendsto_atTop.mp hlog_top (4 * ((L : ℝ) + 5) / η)] with N hlg
    have hm := mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ η / 4)
    have heq : (η / 4) * (4 * ((L : ℝ) + 5) / η) = (L : ℝ) + 5 := by field_simp [hη.ne']
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16, hu, hb1, hb_lt, hconst_lt, hη_margin]
    with N hN16 huN hb1N hb_div hc_le hηm S hS1 hSc Ω _ μ _ γ hγ D M_init c_init hFail
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  have hb_le_rpow : (bCell N : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hb_div
    have hN_rpow : (N : ℝ) ^ δ₀ = (2 : ℝ) ^ (δ₀ * Real.logb 2 (N : ℝ)) := by
      have hN2 : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      conv_lhs => rw [hN2]
      rw [← Real.rpow_mul (by norm_num), mul_comm]
    have hb2 : (bCell N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (bCell N : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < bCell N by omega))).symm
    rw [hb2, hN_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul.le
  have hS_nat : S ≤ N ^ (Nat.ceil c) := by
    have hSc' : (S : ℝ) ≤ ((N ^ (Nat.ceil c) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact le_trans hSc (Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil c))
    exact_mod_cast hSc'
  set β₀ : ℕ := max (1000000 * 21 ^ L * L) (max 24 (max (bCell N) (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1))))
  have hβ₀_le : (β₀ : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    have hpoly := two_clog_le_poly_log hN16 hc
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ L * (L : ℝ))
        (max (24 : ℝ) (max (bCell N : ℝ) (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)))) := by
      dsimp [β₀]; push_cast; rfl
    rw [hmaxR]
    exact max_le (le_trans (le_max_left _ _) hc_le)
      (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc_le))
        (max_le hb_le_rpow (le_trans hpoly (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc_le)))))
  have hEδ_half : (E : ℝ) * δ₀ ≤ 1 / 2 := by
    have h1' : δ₀ ≤ 1 / (2 * (E : ℝ)) := min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left h1' hE_pos.le
    have heq : (E : ℝ) * (1 / (2 * (E : ℝ))) = 1 / 2 := by field_simp [hE_pos.ne']
    linarith
  have hEδ_η : (E : ℝ) * δ₀ ≤ η / 4 := by
    have h1' : δ₀ ≤ η / (4 * (E : ℝ)) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h1' hE_pos.le
    have heq : (E : ℝ) * (η / (4 * (E : ℝ))) = η / 4 := by field_simp [hE_pos.ne']
    linarith
  have hβE_le_rpow : (β₀ : ℝ) ^ E ≤ (N : ℝ) ^ ((E : ℝ) * δ₀) := by
    calc (β₀ : ℝ) ^ E ≤ ((N : ℝ) ^ δ₀) ^ E := pow_le_pow_left₀ (by positivity) hβ₀_le E
      _ = (N : ℝ) ^ ((E : ℝ) * δ₀) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ δ₀) E, ← Real.rpow_mul hNpos.le, mul_comm]
  have hβE_le_N : β₀ ^ E ≤ N := by
    have h1' : (N : ℝ) ^ ((E : ℝ) * δ₀) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (E : ℝ) * δ₀ ≤ 1)
    have hR : (β₀ : ℝ) ^ E ≤ (N : ℝ) := le_trans hβE_le_rpow h1'
    exact_mod_cast hR
  have hN_le_Nceil : N ≤ N ^ (Nat.ceil c) :=
    Nat.le_self_pow (Nat.ne_of_gt (Nat.ceil_pos.mpr (by linarith))) N
  have hW_le : effWidth (bCell N) (max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) * N) ≤ β₀ := by
    have hw := effWidth_le_of_S_le (bCell := bCell N) (S := S) (M := N) (S_hi := N ^ (Nat.ceil c)) (by omega) hS_nat hN_le_Nceil
    exact le_trans hw (le_max_right _ _)
  set u₀ : ℕ := Nat.ceil (((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by
    have hc0 : 0 ≤ c - 1 := by linarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1' : (0 : ℝ) < (c - 1) * (L : ℝ) + 1 + η / 2 := by nlinarith
    exact mul_pos h1' (by linarith))
  have hu₀_le_u : u₀ ≤ u N := by
    have h1 : ((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ) ≤
        ((c - 1) * (L : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) := by nlinarith
    exact le_trans (Nat.ceil_mono h1) huN
  have hβU : (N : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) ^ L *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCN : ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := by
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ (c - 1) := Real.one_le_rpow hN1 (by linarith)
      have hdiv : (S : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (c - 1) := by
        rw [div_le_iff₀ hNpos, ← Real.rpow_add_one hNpos.ne', sub_add_cancel]
        exact hSc
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (N : ℝ))
      rcases le_total 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; push_cast; linarith
    have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
    have hRHS_eq : (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) ^ L * (N : ℝ) ^ ((E : ℝ) * δ₀) =
        (2 : ℝ) ^ ((L : ℝ) + ((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (c - 1)) L, ← Real.rpow_mul hNpos.le]
      have hprod : (N : ℝ) * ((N : ℝ) ^ ((c - 1) * (L : ℝ))) * (N : ℝ) ^ ((E : ℝ) * δ₀) =
          (2 : ℝ) ^ (((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
        calc (N : ℝ) * ((N : ℝ) ^ ((c - 1) * (L : ℝ))) * (N : ℝ) ^ ((E : ℝ) * δ₀)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((c - 1) * (L : ℝ)) * (N : ℝ) ^ ((E : ℝ) * δ₀) := by
                rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + (c - 1) * (L : ℝ)) * (N : ℝ) ^ ((E : ℝ) * δ₀) := by
                rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (1 + (c - 1) * (L : ℝ) + (E : ℝ) * δ₀) := (Real.rpow_add hNpos _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (1 + (c - 1) * (L : ℝ) + (E : ℝ) * δ₀) := by
                rw [← hN_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * (1 + (c - 1) * (L : ℝ) + (E : ℝ) * δ₀)) :=
                (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by ring_nf
      calc (N : ℝ) * ((2 : ℝ) ^ L * (N : ℝ) ^ ((c - 1) * (L : ℝ))) * (N : ℝ) ^ ((E : ℝ) * δ₀)
          = (2 : ℝ) ^ L * ((N : ℝ) * (N : ℝ) ^ ((c - 1) * (L : ℝ)) * (N : ℝ) ^ ((E : ℝ) * δ₀)) := by ring
        _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
            rw [hprod]
        _ = (2 : ℝ) ^ ((L : ℝ) + ((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := by
            rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]
    calc (N : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) ^ L * (β₀ : ℝ) ^ E
        ≤ (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) ^ L * (N : ℝ) ^ ((E : ℝ) * δ₀) := by gcongr
      _ = (2 : ℝ) ^ ((L : ℝ) + ((c - 1) * (L : ℝ) + 1 + (E : ℝ) * δ₀) * Real.logb 2 (N : ℝ)) := hRHS_eq
      _ ≤ (2 : ℝ) ^ (((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
      _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hL1 : 1 ≤ L := by dsimp [L]; omega
    have hpos : 1 ≤ 21 ^ L * L := Nat.mul_pos (Nat.pow_pos (by norm_num)) hL1
    have hmul : 1000000 ≤ 1000000 * (21 ^ L * L) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ L * L) = 1000000 * 21 ^ L * L := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hlow := thm8a_unlimited_randomness_amortized_failure μ N u₀ (u N) (bCell N) S 0 T β₀ γ
    hN16 hu₀_ge1 hu₀_le_u hS1 hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hβE_le_N hβU D M_init c_init hFail
  have hexp : ((2 * N * (u₀ + 1) + 1 : ℕ) : ℝ) ≤
      (2 * ((c - 1) * (L : ℝ) + 1) + 2 * η) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
    have hu₀_le : (u₀ : ℝ) ≤ ((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ) + 1 := by
      have hnn : 0 ≤ ((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ) := by
        have hc0 : 0 ≤ c - 1 := by linarith
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have h1' : (0 : ℝ) ≤ (c - 1) * (L : ℝ) + 1 + η / 2 := by nlinarith
        exact mul_nonneg h1' (by linarith)
      have hlt := Nat.ceil_lt_add_one hnn
      linarith
    have hmul : 2 * (N : ℝ) * ((u₀ : ℝ) + 1) ≤
        2 * (N : ℝ) * (((c - 1) * (L : ℝ) + 1 + η / 2) * Real.logb 2 (N : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hηm' : (5 : ℝ) ≤ (η / 4) * Real.logb 2 (N : ℝ) := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    have h5N := mul_le_mul_of_nonneg_left hηm' (by positivity : (0 : ℝ) ≤ (N : ℝ))
    have h1leN : (1 : ℝ) ≤ (N : ℝ) := hN1
    push_cast
    linarith
  calc (N : ℝ) ^ (-((2 * ((c - 1) * (L : ℝ) + 1) + 2 * η) * (N : ℝ)))
      = (2 : ℝ) ^ (-((2 * ((c - 1) * (L : ℝ) + 1) + 2 * η) * (N : ℝ) * Real.logb 2 (N : ℝ))) :=
        (two_pow_neg_mul_log_eq_rpow (by omega) _).symm
    _ ≤ (2 : ℝ) ^ (-((2 * N * (u₀ + 1) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ γ := hlow

/-- **Theorem 8(b) (Amortized companion — matching Kuszmaul's scaling without worst-case lookup bound):**
For `T ≥ 2`, `1 < κ < 2T`, `ε > 0`, and `S ≤ C₀ N`, every randomized dictionary satisfying
prefix-amortized cost `T` with failure probability `γ` up to capacity `N` satisfies
`γ ≥ N ^ (-N ^ (1 - (κ - 1) / (2T - 1) + ε))`. -/
theorem thm8b_kuszmaul_scaling_amortized
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 2 ≤ T)
    (κ ε : ℝ) (hκ1 : 1 < κ) (hκT : κ < ((2 * T : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil (κ * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ max (Nat.ceil (κ * Real.logb 2 (N : ℝ))) (2 * Nat.ceil (Real.logb 2 (N : ℝ))) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
              (N : ℝ) ^ (-(N : ℝ) ^ (1 - (κ - 1) / (((2 * T : ℕ) : ℝ) - 1) + ε)) ≤ γ := by
  set L : ℕ := 2 * T
  have hL3 : 3 ≤ L := by dsimp [L]; omega
  set θ : ℝ := 1 - (κ - 1) / ((L : ℝ) - 1)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
    linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; rw [sub_pos, div_lt_one hL1_pos]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith [div_pos (by linarith : 0 < κ - 1) hL1_pos]
  set E : ℕ := depthExp L
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ L * (L : ℝ)) (max 24 (max (κ + 1) (2 * (C₀ : ℝ) + 10)))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (K_β * Real.logb 2 (N : ℝ)) ^ E ≤ (N : ℝ) ^ θ := by
    have hlim := rpow_log_div_rpow_tendsto_zero (E : ℝ) θ (by positivity) hθ_pos
    have hlt := (tendsto_order.mp hlim).2 (1 / (K_β ^ E + 1)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ θ)).mp hdiv
    rw [mul_pow, ← Real.rpow_natCast (Real.logb 2 (N : ℝ)) E]
    have hle1 : K_β ^ E * (1 / (K_β ^ E + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (E : ℝ)
        ≤ K_β ^ E * (1 / (K_β ^ E + 1) * (N : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_left hmul.le (by positivity)
      _ = (K_β ^ E * (1 / (K_β ^ E + 1))) * (N : ℝ) ^ θ := by ring
      _ ≤ 1 * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (N : ℝ) ^ θ := one_mul _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) *
        (N : ℝ) ^ θ + 1 ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero ((E : ℝ) / ((L : ℝ) - 1)) (1 - θ) (by positivity) (by linarith)
    set A : ℝ := ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ ((E : ℝ) / ((L : ℝ) - 1))
    have hA_pos : 0 < A := by positivity
    have hlt := (tendsto_order.mp hlim).2 (1 / (2 * A)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 - θ))).mp hdiv
    have hmulA : A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) ≤ (1 / 2) * (N : ℝ) ^ (1 - θ) := by
      have hm := mul_le_mul_of_nonneg_left hmul.le hA_pos.le
      have heq : A * (1 / (2 * A) * (N : ℝ) ^ (1 - θ)) = (1 / 2) * (N : ℝ) ^ (1 - θ) := by
        field_simp [hA_pos.ne']
      linarith
    have hprod : (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have h1 : ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) *
        (N : ℝ) ^ θ ≤ (1 / 2) * (N : ℝ) := by
      rw [Real.mul_rpow hKβ_pos.le hlognn]
      calc ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β ^ ((E : ℝ) / ((L : ℝ) - 1)) *
              (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1))) * (N : ℝ) ^ θ
          = (A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1))) * (N : ℝ) ^ θ := by dsimp [A]; ring
        _ ≤ ((1 / 2) * (N : ℝ) ^ (1 - θ)) * (N : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_right hmulA (by positivity)
        _ = (1 / 2) * ((N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ) := by ring
        _ = (1 / 2) * (N : ℝ) := by rw [hprod]
    have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (κ + 2) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) *
        (N : ℝ) ^ θ + 1) + 1 ≤ (N : ℝ) ^ (θ + ε) := by
    have hlim := rpow_log_div_rpow_tendsto_zero ((E : ℝ) / ((L : ℝ) - 1)) ε (by positivity) hε
    set A : ℝ := 2 * (κ + 2) * ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ ((E : ℝ) / ((L : ℝ) - 1))
    have hA_pos : 0 < A := by positivity
    have hlt := (tendsto_order.mp hlim).2 (1 / (2 * A)) (by positivity)
    have hpow := Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop (by linarith : 0 < θ + ε)).comp tendsto_natCast_atTop_atTop)
      (2 * (2 * (κ + 2) + 1))
    filter_upwards [Filter.eventually_ge_atTop 16, hlt, hpow] with N hN hdiv hbig
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN1
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ ε)).mp hdiv
    have hmulA : A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) ≤ (1 / 2) * (N : ℝ) ^ ε := by
      have hm := mul_le_mul_of_nonneg_left hmul.le hA_pos.le
      have heq : A * (1 / (2 * A) * (N : ℝ) ^ ε) = (1 / 2) * (N : ℝ) ^ ε := by
        field_simp [hA_pos.ne']
      linarith
    have hprod : (N : ℝ) ^ ε * (N : ℝ) ^ θ = (N : ℝ) ^ (θ + ε) := by
      rw [← Real.rpow_add hNpos, add_comm]
    have h1 : 2 * (κ + 2) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) *
        (N : ℝ) ^ θ) ≤ (1 / 2) * (N : ℝ) ^ (θ + ε) := by
      rw [Real.mul_rpow hKβ_pos.le hlognn]
      calc 2 * (κ + 2) * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β ^ ((E : ℝ) / ((L : ℝ) - 1)) *
              (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1))) * (N : ℝ) ^ θ)
          = (A * (Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1))) * (N : ℝ) ^ θ := by dsimp [A]; ring
        _ ≤ ((1 / 2) * (N : ℝ) ^ ε) * (N : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_right hmulA (by positivity)
        _ = (1 / 2) * ((N : ℝ) ^ ε * (N : ℝ) ^ θ) := by ring
        _ = (1 / 2) * (N : ℝ) ^ (θ + ε) := by rw [hprod]
    dsimp only [Function.comp_apply] at hbig
    linarith
  have hev4 : ∀ᶠ N : ℕ in Filter.atTop,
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
    have hpoly := two_clog_le_poly_log (c := 2) hN16 (by norm_num)
    have hc2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    rw [hc2] at hpoly
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hC0 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hleR : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤
        (2 * Nat.clog 2 (2 * N ^ 2 + 1) : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hclog)
    push_cast at hpoly ⊢
    nlinarith
  have hevAll := ((((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3).and hev4
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hbu hS1 hSC Ω _ μ _ γ hγ D M_init c_init
    hFail => ?_⟩
  obtain ⟨⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩, h4⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  set u₀ : ℕ := Nat.ceil (κ * Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by nlinarith)
  have hu₀_leR : (u₀ : ℝ) ≤ (κ + 1) * Real.logb 2 (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ κ * Real.logb 2 (N : ℝ))
    nlinarith
  have h2ceil_le_clog : 2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ 2 * Nat.clog 2 (2 * (C₀ * N) + 1) := by
    apply Nat.mul_le_mul_left 2
    have hN_le_pow : N ≤ 2 ^ Nat.clog 2 (2 * (C₀ * N) + 1) := by
      have h1' : N ≤ 2 * (C₀ * N) + 1 := by
        have := Nat.le_mul_of_pos_left N hC₀; omega
      exact le_trans h1' (Nat.le_pow_clog (by norm_num) _)
    refine Nat.ceil_le.mpr ?_
    have h1' : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (2 * (C₀ * N) + 1)) := by exact_mod_cast hN_le_pow
    have h2' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hNpos h1'
    rwa [logb_two_pow_nat_fp] at h2'
  set β₀ : ℕ := max (1000000 * 21 ^ L * L) (max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ L * L := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have hmul : 1000000 ≤ 1000000 * (21 ^ L * L) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ L * L) = 1000000 * 21 ^ L * L := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have h1' : (1000000 * (21 : ℝ) ^ L * (L : ℝ)) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h2' : (24 : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h3' : (u₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans hu₀_leR (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (by linarith))
    have h4' : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans h4 (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (by linarith))
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ L * (L : ℝ))
        (max (24 : ℝ) (max (u₀ : ℝ) (2 * (Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
  have hβ₀_ge1 : 1 ≤ β₀ := le_trans (by norm_num) h100_le_β₀
  set M_real : ℝ := ((2 * C₀ : ℕ) : ℝ) ^ 2 * (β₀ : ℝ) ^ ((E : ℝ) / ((L : ℝ) - 1)) * (N : ℝ) ^ θ
  set M : ℕ := Nat.ceil M_real
  have hMr_le : M_real ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 *
      (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) * (N : ℝ) ^ θ := by
    dsimp [M_real]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hβ₀_le (by positivity))
        (by positivity))
      (by positivity)
  have hβ₀E_nat : β₀ ^ E ≤ M := by
    have h1' : (β₀ : ℝ) ^ E ≤ (K_β * Real.logb 2 (N : ℝ)) ^ E :=
      pow_le_pow_left₀ (by positivity) hβ₀_le E
    have hNθ_le : (N : ℝ) ^ θ ≤ M_real := by
      have hC1 : (1 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * C₀ by omega))
      have hβp : (1 : ℝ) ≤ (β₀ : ℝ) ^ ((E : ℝ) / ((L : ℝ) - 1)) :=
        Real.one_le_rpow (by exact_mod_cast hβ₀_ge1) (by positivity)
      dsimp [M_real]
      exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hNpos θ).le (one_le_mul_of_one_le_of_one_le hC1 hβp)
    exact_mod_cast le_trans h1' (le_trans h1 (le_trans hNθ_le (Nat.le_ceil M_real)))
  have hM16 : 16 ≤ M := by
    have hE1 : 1 ≤ E := le_trans (by norm_num) (eMax_ge_ten L 0 1 0 0)
    have hpow : β₀ ≤ β₀ ^ E := Nat.le_self_pow (by omega) β₀
    omega
  have hM_le_N : M ≤ N := by
    have hcl := Nat.ceil_lt_add_one (by positivity : 0 ≤ M_real)
    exact_mod_cast (show (M : ℝ) ≤ (N : ℝ) by linarith)
  have hM_le_C0N : M ≤ C₀ * N := le_trans hM_le_N (Nat.le_mul_of_pos_left N hC₀)
  have hW_le : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := C₀ * N) (by omega) hSC hM_le_C0N
    have hb_le_max : bCell ≤ max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1)) :=
      le_trans hbu (max_le_max_left u₀ h2ceil_le_clog)
    have hmax : max 24 (max bCell (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) ≤
        max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) := by omega
    exact le_trans hw (le_trans hmax (le_max_right _ _))
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ L *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ) :=
      C_M_le_two_div (by omega) (by exact_mod_cast hSC) (by exact_mod_cast hM_le_C0N)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hML1 : (M : ℝ) ^ (L - 1) ≥ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((L : ℝ) - κ) := by
      have hpow := pow_le_pow_left₀ (by positivity) (Nat.le_ceil M_real) (L - 1)
      have h2L1 : (M_real) ^ (L - 1) = ((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) *
          (β₀ : ℝ) ^ E * (N : ℝ) ^ ((L : ℝ) - κ) := by
        dsimp [M_real]
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((β₀ : ℝ) ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ θ),
          ← Real.rpow_mul hNpos.le]
        have hL1cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hL1cast, div_mul_cancel₀ _ hL1_pos.ne', Real.rpow_natCast]
        have hθeq : θ * ((L : ℝ) - 1) = (L : ℝ) - κ := by dsimp [θ]; field_simp [hL1_pos.ne']; ring
        rw [hθeq]
      rw [← h2L1]; exact hpow
    have hC2L : ((2 * C₀ : ℕ) : ℝ) ^ L ≤ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2 * C₀ by omega)) (by omega)
    have hNL_split : (N : ℝ) ^ L = (N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ) := by
      rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_natCast]
    have hM_split : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hLHS : (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ L * (β₀ : ℝ) ^ E ≤ (N : ℝ) ^ κ := by
      rw [div_pow, hM_split]
      have hsimp : (M : ℝ) * ((2 * ((C₀ * N : ℕ) : ℝ)) ^ L / ((M : ℝ) * (M : ℝ) ^ (L - 1))) * (β₀ : ℝ) ^ E =
          ((2 * C₀ : ℕ) : ℝ) ^ L * (N : ℝ) ^ L * (β₀ : ℝ) ^ E / (M : ℝ) ^ (L - 1) := by
        have h2CN : 2 * ((C₀ * N : ℕ) : ℝ) = ((2 * C₀ : ℕ) : ℝ) * (N : ℝ) := by push_cast; ring
        rw [h2CN, mul_pow]; field_simp [hMpos.ne']
      rw [hsimp, div_le_iff₀ (by positivity), hNL_split]
      have h1' : ((2 * C₀ : ℕ) : ℝ) ^ L * ((N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ)) * (β₀ : ℝ) ^ E ≤
          (N : ℝ) ^ κ * (((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((L : ℝ) - κ)) := by
        have hnn : 0 ≤ (N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ) * (β₀ : ℝ) ^ E := by positivity
        calc ((2 * C₀ : ℕ) : ℝ) ^ L * ((N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ)) * (β₀ : ℝ) ^ E
            = ((2 * C₀ : ℕ) : ℝ) ^ L * ((N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ) * (β₀ : ℝ) ^ E) := by ring
          _ ≤ ((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) * ((N : ℝ) ^ κ * (N : ℝ) ^ ((L : ℝ) - κ) * (β₀ : ℝ) ^ E) :=
              mul_le_mul_of_nonneg_right hC2L hnn
          _ = (N : ℝ) ^ κ * (((2 * C₀ : ℕ) : ℝ) ^ (2 * (L - 1)) * (β₀ : ℝ) ^ E * (N : ℝ) ^ ((L : ℝ) - κ)) := by ring
      have h2' := mul_le_mul_of_nonneg_left hML1 (by positivity : 0 ≤ (N : ℝ) ^ κ)
      linarith
    have h2u0 : (N : ℝ) ^ κ ≤ (2 : ℝ) ^ u₀ := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      calc (N : ℝ) ^ κ = ((2 : ℝ) ^ (Real.logb 2 (N : ℝ))) ^ κ := by rw [← hN_rpow]
        _ = (2 : ℝ) ^ (κ * Real.logb 2 (N : ℝ)) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ L * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ)) ^ L * (β₀ : ℝ) ^ E := by gcongr
      _ ≤ (N : ℝ) ^ κ := hLHS
      _ ≤ (2 : ℝ) ^ u₀ := h2u0
  have hlow := thm8a_unlimited_randomness_amortized_failure μ M u₀ u bCell S 0 T β₀ γ
    hM16 hu₀_ge1 hu hS1 (by omega) hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hβ₀E_nat hβU D M_init c_init
    (fun seq hval hdf hlen1 hlen2 =>
      hFail seq (isValidSeq_mono_N hM_le_N seq hval) hdf (by omega) (by omega))
  have hexp : ((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (θ + ε) * Real.logb 2 (N : ℝ) := by
    have hM_le_R : (M : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 *
        (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) * (N : ℝ) ^ θ + 1 := by
      have hcl := Nat.ceil_lt_add_one (by positivity : 0 ≤ M_real)
      linarith
    have hu1_le : (u₀ : ℝ) + 1 ≤ (κ + 2) * Real.logb 2 (N : ℝ) := by linarith
    have hmul : 2 * (M : ℝ) * ((u₀ : ℝ) + 1) ≤
        2 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ ((E : ℝ) / ((L : ℝ) - 1)) *
          (N : ℝ) ^ θ + 1) * ((κ + 2) * Real.logb 2 (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_le_R zero_le_two) hu1_le (by positivity) (by positivity)
    have h3m := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ Real.logb 2 (N : ℝ))
    have h1le : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  calc (N : ℝ) ^ (-(N : ℝ) ^ (θ + ε))
      = (2 : ℝ) ^ (-((N : ℝ) ^ (θ + ε) * Real.logb 2 (N : ℝ))) :=
        (two_pow_neg_mul_log_eq_rpow (by omega) _).symm
    _ ≤ (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ γ := hlow

private theorem thm8c_amortized_one_collapse_aux
    (T : ℕ) (hT1 : T = 1) (C₀ : ℕ) (hC₀ : 1 ≤ C₀) :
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
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp (2 * T) + 2)) ≤ γ := by
  set L : ℕ := 2 * T
  have hL2 : L = 2 := by dsimp [L]; omega
  set E2 : ℕ := depthExp L
  have hE2_ge10 : 10 ≤ E2 := eMax_ge_ten L 0 1 0 0
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ L * (L : ℝ)) (max 24 (2 * (C₀ : ℝ) + 10))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      ((2 * C₀ : ℕ) : ℝ) ^ 2 * (K_β * Real.logb 2 (N : ℝ)) ^ E2 ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero (E2 : ℝ) 1 (by positivity) zero_lt_one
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
      10 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2) + 1 ≤ Real.logb 2 (N : ℝ) := by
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
    have hpoly := two_clog_le_poly_log (c := 2) hN16 (by norm_num)
    have hc2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    rw [hc2] at hpoly
    have hlognn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hC0 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hleR : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤
        (2 * Nat.clog 2 (2 * N ^ 2 + 1) : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hclog)
    push_cast at hpoly ⊢
    nlinarith
  have hevAll := (((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hbu hS1 hSC Ω _ μ _ γ hγ D M_init c_init
    hFail => ?_⟩
  obtain ⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  set u₀ : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hu₀_ge1 : 1 ≤ u₀ := by
    have : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by exact_mod_cast le_trans hlogN4 (Nat.le_ceil _)
    dsimp [u₀]; omega
  have hu₀_leR : (u₀ : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.logb 2 (N : ℝ))
    dsimp [u₀]; push_cast; nlinarith
  set β₀ : ℕ := max (1000000 * 21 ^ L * L) (max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))))
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ L * L := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have hmul : 1000000 ≤ 1000000 * (21 ^ L * L) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ L * L) = 1000000 * 21 ^ L * L := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have h1' : (1000000 * (21 : ℝ) ^ L * (L : ℝ)) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h2' : (24 : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog1)
    have h3' : (u₀ : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) := by
      have hK4 : (4 : ℝ) ≤ K_β := le_trans (by norm_num : (4 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hu₀_leR (mul_le_mul_of_nonneg_right hK4 (by linarith))
    have h4' : (2 * Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ) ≤ K_β * Real.logb 2 (N : ℝ) :=
      le_trans h3 (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith))
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ L * (L : ℝ))
        (max (24 : ℝ) (max (u₀ : ℝ) (2 * (Nat.clog 2 (2 * (C₀ * N) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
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
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := C₀ * N) (by omega) hSC hM_le_C0N
    have hmax : max 24 (max bCell (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) ≤
        max 24 (max u₀ (2 * Nat.clog 2 (2 * (C₀ * N) + 1))) := by omega
    exact le_trans hw (le_trans hmax (le_max_right _ _))
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ L *
      (β₀ : ℝ) ^ E2 ≤ (2 : ℝ) ^ u₀ := by
    rw [hL2]
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * ((C₀ * N : ℕ) : ℝ) / (M : ℝ) :=
      C_M_le_two_div (by omega) (by exact_mod_cast hSC) (by exact_mod_cast hM_le_C0N)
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
  have hlow := thm8a_unlimited_randomness_amortized_failure μ M u₀ u bCell S 0 T β₀ γ
    hM16 hu₀_ge1 hu hS1 (by omega) hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hβ₀E_le_M hβU D M_init c_init
    (fun seq hval hdf hlen1 hlen2 =>
      hFail seq (isValidSeq_mono_N hM_le_N seq hval) hdf (by omega) (by omega))
  have hexp : ((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (E2 + 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlogE1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := one_le_pow₀ hlog1
    have hM_le_R : (M : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 * (Real.logb 2 (N : ℝ)) ^ E2 := by
      dsimp [M]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β₀) hβ₀_le E2
      rw [mul_pow] at hp
      have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ ((2 * C₀ : ℕ) : ℝ) ^ 2 by positivity)
      linarith
    have hu1_le : (u₀ : ℝ) + 1 ≤ 5 * Real.logb 2 (N : ℝ) := by linarith
    have hpow_split : (Real.logb 2 (N : ℝ)) ^ (E2 + 2) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := by rw [pow_succ']
    have hpow_split2 : (Real.logb 2 (N : ℝ)) ^ (E2 + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ E2 := by rw [pow_succ']
    have hmul : 2 * (M : ℝ) * ((u₀ : ℝ) + 1) ≤
        2 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 * (Real.logb 2 (N : ℝ)) ^ E2) *
          (5 * Real.logb 2 (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_le_R zero_le_two) hu1_le (by positivity) (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    calc 2 * (M : ℝ) * ((u₀ : ℝ) + 1) + 1
        ≤ 2 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2 * (Real.logb 2 (N : ℝ)) ^ E2) *
            (5 * Real.logb 2 (N : ℝ)) + 1 := add_le_add hmul le_rfl
      _ = (10 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2)) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) + 1 := by
          rw [hpow_split2]; ring
      _ ≤ (10 * (((2 * C₀ : ℕ) : ℝ) ^ 2 * K_β ^ E2) + 1) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) := by
          linarith
      _ ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (E2 + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (Real.logb 2 (N : ℝ)) ^ (E2 + 2) := hpow_split.symm
  calc (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (E2 + 2))
      ≤ (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ γ := hlow

/-- **Theorem 8(c) (Amortized `T = 1` companion — sharp collapse to `2^{-polylog(N)}`):**
Even with unlimited randomness and zero worst-case lookup bound, no linear-space dictionary on
`2⌈log₂ N⌉`-bit keys can achieve prefix-amortized cost `1` with failure probability below
`2 ^ (-(log₂ N) ^ (depthExp 2 + 2))`. -/
theorem thm8c_amortized_one_collapse (C₀ : ℕ) (hC₀ : 1 ≤ C₀) :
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
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (1 : ℝ)} ≤ ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp 2 + 2)) ≤ γ := by
  simpa using thm8c_amortized_one_collapse_aux 1 rfl C₀ hC₀

/-- **Theorem 8(d)(1) (Amortized companion — polylogarithmic cell width in polynomial space):**
Even with unlimited randomness and zero worst-case lookup bound, every randomized dictionary with
`u ≥ ⌈(2 c T + η) log₂ N⌉`, `bCell ≤ (log₂ N)^a`, `S ≤ N^c`, and prefix-amortized cost `T` up to
capacity `N` satisfies `γ ≥ 2 ^ (-(log₂ N) ^ (max 1 a * depthExp (2T) + 2))`. -/
theorem thm8d_polylog_long_keys_amortized
    (c a η : ℝ) (hc : 1 ≤ c) (ha : 0 ≤ a) (hη : 0 < η)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((2 * c * (T : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (depthExp (2 * T) : ℝ) + 2)) ≤ γ := by
  set L : ℕ := 2 * T
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  set a' : ℝ := max 1 a
  have ha'1 : 1 ≤ a' := le_max_left 1 a
  have ha_le : a ≤ a' := le_max_right 1 a
  have _ha_nonneg : 0 ≤ a' := le_trans ha ha_le
  set E : ℕ := depthExp L
  set K_β : ℝ := max (1000000 * (21 : ℝ) ^ L * (L : ℝ)) (max 24 (2 * (Nat.ceil c : ℝ) + 4))
  have hKβ_pos : 0 < K_β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 24 _) (le_max_right _ _))
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (K_β * (Real.logb 2 (N : ℝ)) ^ a') ^ E ≤ (N : ℝ) := by
    have hlim := rpow_log_div_rpow_tendsto_zero (a' * (E : ℝ)) 1 (by positivity) zero_lt_one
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
        ≤ K_β ^ E * (1 / (K_β ^ E + 1) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul.le (by positivity)
      _ = (K_β ^ E * (1 / (K_β ^ E + 1))) * (N : ℝ) := by ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hle1 hNpos.le
      _ = (N : ℝ) := one_mul _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop,
      (L : ℝ) + (E : ℝ) * Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') + 2 ≤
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
      simp only [Function.comp_apply, Real.logb]
      ring
    have hlt := (tendsto_order.mp hlim_log).2 (η / (2 * ((E : ℝ) * a' + 1))) (by positivity)
    have hbig := Filter.tendsto_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      ((2 / η) * ((L : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2))
    filter_upwards [Filter.eventually_ge_atTop 16, hlt, hbig] with N hN hdiv hlg
    have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hlog_expand : Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') =
        Real.logb 2 K_β + a' * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      rw [Real.logb_mul hKβ_pos.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hlogpos]
    have hmul := (div_lt_iff₀ hlogpos).mp hdiv
    have hEap : (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      have hEa_le : (E : ℝ) * a' ≤ (E : ℝ) * a' + 1 := by linarith
      have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have h1' : (E : ℝ) * a' * Real.logb 2 (Real.logb 2 (N : ℝ)) ≤
          ((E : ℝ) * a' + 1) * (η / (2 * ((E : ℝ) * a' + 1)) * Real.logb 2 (N : ℝ)) :=
        le_trans (mul_le_mul_of_nonneg_right hEa_le hll_nn)
          (mul_le_mul_of_nonneg_left hmul.le (by positivity))
      have heq : ((E : ℝ) * a' + 1) * (η / (2 * ((E : ℝ) * a' + 1)) * Real.logb 2 (N : ℝ)) =
          (η / 2) * Real.logb 2 (N : ℝ) := by
        have hne : ((E : ℝ) * a' + 1) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hlg2 : (L : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 ≤ (η / 2) * Real.logb 2 (N : ℝ) := by
      dsimp only [Function.comp_apply] at hlg
      have hlg' : (2 / η) * ((L : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2) ≤ Real.logb 2 (N : ℝ) := by
        simpa [Real.logb] using hlg
      have hm := mul_le_mul_of_nonneg_left hlg' (by positivity : 0 ≤ η / 2)
      have heq : (η / 2) * ((2 / η) * ((L : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2)) =
          (L : ℝ) + (E : ℝ) * |Real.logb 2 K_β| + 2 := by field_simp [hη.ne']
      linarith
    rw [hlog_expand]
    have habs : (E : ℝ) * Real.logb 2 K_β ≤ (E : ℝ) * |Real.logb 2 K_β| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg E)
    linarith
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (c * (L : ℝ) + η + 2) * K_β ^ E + 1 ≤ Real.logb 2 (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    exact Filter.tendsto_atTop.mp hlog_top _
  have hevAll := (((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN u bCell S hu hb1 hba hS1 hSc Ω _ μ _ γ hγ D M_init c_init
    hFail => ?_⟩
  obtain ⟨⟨⟨hN16, h1⟩, h2⟩, h3⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_fp 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN16)
  have hS_nat : S ≤ N ^ (Nat.ceil c) := by
    have hSc' : (S : ℝ) ≤ ((N ^ (Nat.ceil c) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact le_trans hSc (Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil c))
    exact_mod_cast hSc'
  set β₀ : ℕ := max (1000000 * 21 ^ L * L) (max 24 (max bCell (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1))))
  have hβ₀_le : (β₀ : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlog_a'_ge1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := Real.one_le_rpow hlog_ge1 (by positivity)
    have hlog_le_a' : Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha'1
    have h1' : (1000000 * (21 : ℝ) ^ L * (L : ℝ)) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_max_left _ _) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h2' : (24 : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_mul_of_one_le_right hKβ_pos.le hlog_a'_ge1)
    have h3' : (bCell : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hba' : (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a' :=
        le_trans hba (Real.rpow_le_rpow_of_exponent_le hlog_ge1 ha_le)
      have hK1 : (1 : ℝ) ≤ K_β := le_trans (by norm_num : (1 : ℝ) ≤ 24) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans hba' (le_mul_of_one_le_left (by positivity) hK1)
    have h4' : (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ) ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := by
      have hpoly := two_clog_le_poly_log hN16 hc
      have hK4 : 2 * (Nat.ceil c : ℝ) + 4 ≤ K_β := le_trans (le_max_right _ _) (le_max_right _ _)
      calc (2 * Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)
          ≤ (2 * (Nat.ceil c : ℝ) + 4) * Real.logb 2 (N : ℝ) := hpoly
        _ ≤ K_β * Real.logb 2 (N : ℝ) := mul_le_mul_of_nonneg_right hK4 (by linarith)
        _ ≤ K_β * (Real.logb 2 (N : ℝ)) ^ a' := mul_le_mul_of_nonneg_left hlog_le_a' hKβ_pos.le
    have hmaxR : (β₀ : ℝ) = max (1000000 * (21 : ℝ) ^ L * (L : ℝ))
        (max (24 : ℝ) (max (bCell : ℝ) (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c) + 1) : ℝ)))) := by
      simp only [β₀, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hmaxR]
    exact max_le h1' (max_le h2' (max_le h3' h4'))
  set M : ℕ := β₀ ^ E
  have h100_le_β₀ : 1000000 ≤ β₀ := by
    have hpos : 1 ≤ 21 ^ L * L := Nat.mul_pos (Nat.pow_pos (by norm_num)) hL1
    have hmul : 1000000 ≤ 1000000 * (21 ^ L * L) := Nat.le_mul_of_pos_right 1000000 hpos
    have hassoc : 1000000 * (21 ^ L * L) = 1000000 * 21 ^ L * L := by ring
    exact le_trans (hassoc ▸ hmul) (le_max_left _ _)
  have hM16 : 16 ≤ M := by
    have hE1 : 1 ≤ E := le_trans (by norm_num) (eMax_ge_ten L 0 1 0 0)
    have hpow : β₀ ≤ β₀ ^ E := Nat.le_self_pow (by omega) β₀
    dsimp [M]; omega
  have hM_le_N : M ≤ N := by
    have hMR : (M : ℝ) ≤ (N : ℝ) := by
      dsimp [M]; push_cast
      exact le_trans (pow_le_pow_left₀ (by positivity) hβ₀_le E) h1
    exact_mod_cast hMR
  have hM_le_Nc : (M : ℝ) ≤ (N : ℝ) ^ c :=
    le_trans (by exact_mod_cast hM_le_N : (M : ℝ) ≤ (N : ℝ))
      (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hc)
  have hM_le_Nceil : M ≤ N ^ (Nat.ceil c) := by
    have : N ≤ N ^ (Nat.ceil c) := Nat.le_self_pow (Nat.ne_of_gt (Nat.ceil_pos.mpr (by linarith))) N
    omega
  have hW_le : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β₀ := by
    have hw := effWidth_le_of_S_le (bCell := bCell) (S := S) (M := M) (S_hi := N ^ (Nat.ceil c)) (by omega) hS_nat hM_le_Nceil
    exact le_trans hw (le_max_right _ _)
  set u₀ : ℕ := Nat.ceil ((c * (L : ℝ) + η) * Real.logb 2 (N : ℝ))
  have hu₀_le_u : u₀ ≤ u := by
    have heq : c * (L : ℝ) + η = 2 * c * (T : ℝ) + η := by dsimp [L]; push_cast; ring
    simpa [u₀, heq] using hu
  have hu₀_ge1 : 1 ≤ u₀ := Nat.ceil_pos.mpr (by
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hcL : (1 : ℝ) ≤ c * (L : ℝ) := one_le_mul_of_one_le_of_one_le hc hL1R
    exact mul_pos (by linarith) (by linarith))
  have hβ₀_pos : (0 : ℝ) < (β₀ : ℝ) := by positivity
  have hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ L *
      (β₀ : ℝ) ^ E ≤ (2 : ℝ) ^ u₀ := by
    have hCM : ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have h1' : (1 : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := (one_le_div hMpos).mpr hM_le_Nc
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (M : ℝ))
      have hdiv : (S : ℝ) / (M : ℝ) ≤ (N : ℝ) ^ c / (M : ℝ) := div_le_div_of_nonneg_right hSc hMpos.le
      have hcl : (Nat.ceil ((S : ℝ) / (M : ℝ)) : ℝ) ≤ 2 * (N : ℝ) ^ c / (M : ℝ) := by
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = (N : ℝ) ^ c / (M : ℝ) + (N : ℝ) ^ c / (M : ℝ) := by ring
        linarith
      rcases le_total 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) with h | h
      · rw [max_eq_right h]; exact hcl
      · rw [max_eq_left h]; push_cast
        have : 2 * (N : ℝ) ^ c / (M : ℝ) = 2 * ((N : ℝ) ^ c / (M : ℝ)) := by ring
        linarith
    have hLHS_le : (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ L * (β₀ : ℝ) ^ E ≤
        (2 : ℝ) ^ L * ((N : ℝ) ^ c) ^ L * (β₀ : ℝ) ^ E := by
      rw [div_pow, mul_pow]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hML_ge : (M : ℝ) ≤ (M : ℝ) ^ L := by simpa [pow_one] using pow_le_pow_right₀ hM_ge1 hL1
      have hfrac : (M : ℝ) / (M : ℝ) ^ L ≤ 1 := (div_le_one (by positivity)).mpr hML_ge
      have hre : (M : ℝ) * ((2 : ℝ) ^ L * ((N : ℝ) ^ c) ^ L / (M : ℝ) ^ L) * (β₀ : ℝ) ^ E =
          ((M : ℝ) / (M : ℝ) ^ L) * ((2 : ℝ) ^ L * ((N : ℝ) ^ c) ^ L * (β₀ : ℝ) ^ E) := by ring
      rw [hre]
      exact le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) (by rw [one_mul])
    have hlogβ : Real.logb 2 (β₀ : ℝ) ≤ Real.logb 2 (K_β * (Real.logb 2 (N : ℝ)) ^ a') :=
      Real.logb_le_logb_of_le (by norm_num) hβ₀_pos hβ₀_le
    have hRHS_eq : (2 : ℝ) ^ L * ((N : ℝ) ^ c) ^ L * (β₀ : ℝ) ^ E =
        (2 : ℝ) ^ ((L : ℝ) + c * (L : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      have hβ_rpow : (β₀ : ℝ) = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hβ₀_pos).symm
      have hNc : ((N : ℝ) ^ c) ^ L = (2 : ℝ) ^ (c * (L : ℝ) * Real.logb 2 (N : ℝ)) := by
        calc ((N : ℝ) ^ c) ^ L = ((N : ℝ) ^ c) ^ (L : ℝ) := (Real.rpow_natCast _ _).symm
          _ = (N : ℝ) ^ (c * (L : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ (c * (L : ℝ)) := by rw [← hN_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * (c * (L : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (c * (L : ℝ) * Real.logb 2 (N : ℝ)) := by ring_nf
      have hβE : (β₀ : ℝ) ^ E = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by
        calc (β₀ : ℝ) ^ E = (β₀ : ℝ) ^ (E : ℝ) := (Real.rpow_natCast _ _).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (β₀ : ℝ)) ^ (E : ℝ) := by rw [← hβ_rpow]
          _ = (2 : ℝ) ^ (Real.logb 2 (β₀ : ℝ) * (E : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((E : ℝ) * Real.logb 2 (β₀ : ℝ)) := by ring_nf
      rw [hNc, hβE, ← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    calc (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ L * (β₀ : ℝ) ^ E
        ≤ (M : ℝ) * (2 * (N : ℝ) ^ c / (M : ℝ)) ^ L * (β₀ : ℝ) ^ E := by gcongr
      _ ≤ (2 : ℝ) ^ L * ((N : ℝ) ^ c) ^ L * (β₀ : ℝ) ^ E := hLHS_le
      _ = (2 : ℝ) ^ ((L : ℝ) + c * (L : ℝ) * Real.logb 2 (N : ℝ) + (E : ℝ) * Real.logb 2 (β₀ : ℝ)) := hRHS_eq
      _ ≤ (2 : ℝ) ^ ((c * (L : ℝ) + η) * Real.logb 2 (N : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hElog := mul_le_mul_of_nonneg_left hlogβ (Nat.cast_nonneg E)
          linarith
      _ ≤ (2 : ℝ) ^ (u₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ u₀ := Real.rpow_natCast 2 u₀
  have hlow := thm8a_unlimited_randomness_amortized_failure μ M u₀ u bCell S 0 T β₀ γ
    hM16 hu₀_ge1 hu₀_le_u hS1 hT hγ h100_le_β₀
    hW_le (le_max_left _ _)
    (by rw [Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    le_rfl hβU D M_init c_init
    (fun seq hval hdf hlen1 hlen2 =>
      hFail seq (isValidSeq_mono_N hM_le_N seq hval) hdf (by omega) (by omega))
  have hexp : ((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
    have hlogpos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hu1_le : (u₀ : ℝ) + 1 ≤ (c * (L : ℝ) + η + 2) * Real.logb 2 (N : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (c * (L : ℝ) + η) * Real.logb 2 (N : ℝ))
      linarith
    have hM_le_R : (M : ℝ) ≤ K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      dsimp [M]; rw [Nat.cast_pow]
      have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β₀) hβ₀_le E
      rw [mul_pow, ← Real.rpow_natCast ((Real.logb 2 (N : ℝ)) ^ a') E, ← Real.rpow_mul hlogpos.le] at hp
      exact hp
    have hsplit1 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
      rw [show a' * (E : ℝ) + 2 = 1 + (a' * (E : ℝ) + 1) by ring, Real.rpow_add hlogpos, Real.rpow_one]
    have hsplit2 : (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) =
        Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ)) := by
      rw [show a' * (E : ℝ) + 1 = 1 + a' * (E : ℝ) by ring, Real.rpow_add hlogpos, Real.rpow_one]
    have hge1 : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
      Real.one_le_rpow hlog1 (by positivity)
    have hmul : 2 * (M : ℝ) * ((u₀ : ℝ) + 1) ≤
        2 * (K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) *
          ((c * (L : ℝ) + η + 2) * Real.logb 2 (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_le_R zero_le_two) hu1_le (by positivity) (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    calc 2 * (M : ℝ) * ((u₀ : ℝ) + 1) + 1
        ≤ 2 * (K_β ^ E * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ))) *
            ((c * (L : ℝ) + η + 2) * Real.logb 2 (N : ℝ)) + 1 := add_le_add hmul le_rfl
      _ = (2 * (c * (L : ℝ) + η + 2) * K_β ^ E) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) + 1 := by
          rw [hsplit2]; ring
      _ ≤ (2 * (c * (L : ℝ) + η + 2) * K_β ^ E + 1) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) := by
          linarith
      _ ≤ Real.logb 2 (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2) := hsplit1.symm
  calc (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (a' * (E : ℝ) + 2))
      ≤ (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ γ := hlow

end Corollaries

end CellProbeMembership.Decoupled
