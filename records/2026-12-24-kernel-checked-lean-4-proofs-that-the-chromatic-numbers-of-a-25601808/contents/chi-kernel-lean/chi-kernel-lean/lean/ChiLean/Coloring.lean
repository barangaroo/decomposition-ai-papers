import ChiLean.Core

/-!
# From a checked certificate to a proper colouring of the unit-distance graph

The colour of a point `p` is `colorZ (z p)`, where `p ∈ L (z p) + V` (`exists_cell`) and
`colorZ` reduces fixed integer linear forms of `z` modulo fixed moduli.
-/

open scoped RealInnerProductSpace

namespace ChiLean

variable {n : ℕ}

/-- The colour of the lattice point `L z`: residues of integer linear forms. -/
def colorZ {r : ℕ} (rows : Fin r → Fin n → ℤ) (mods : Fin r → ℕ) (z : Fin n → ℤ) :
    Fin r → ℤ :=
  fun i => (∑ j, rows i j * z j) % (mods i : ℤ)

lemma colorZ_sub {r : ℕ} (rows : Fin r → Fin n → ℤ) (mods : Fin r → ℕ) (z z' : Fin n → ℤ)
    (h : colorZ rows mods z = colorZ rows mods z') : colorZ rows mods (z' - z) = 0 := by
  funext i
  have hi := congrFun h i
  simp only [colorZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at hi ⊢
  rw [Int.sub_emod, ← hi, sub_self, Int.zero_emod]

/-- Colour classes are counted by this finite set. -/
def colorSet {r : ℕ} (mods : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (mods i)

lemma colorZ_mem {r : ℕ} (rows : Fin r → Fin n → ℤ) (mods : Fin r → ℕ)
    (hm : ∀ i, 0 < mods i) (z : Fin n → ℤ) : colorZ rows mods z ∈ colorSet mods := by
  simp only [colorSet, Fintype.mem_piFinset, Finset.mem_Ico, colorZ]
  intro i
  have h : (0 : ℤ) < mods i := by exact_mod_cast hm i
  exact ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩

lemma card_colorSet {r : ℕ} (mods : Fin r → ℕ) : (colorSet mods).card = ∏ i, mods i := by
  simp [colorSet, Fintype.card_piFinset]

lemma dotQ_neg_left (g w : Fin n → ℚ) : dotQ (-g) w = -dotQ g w := by
  simp [dotQ, Finset.sum_neg_distrib]

/-- A separation certificate: the hyperplane with normal `g` separates `s` from `V - V`
by more than `1`. `M1`, `M2` bound `g·w` and `-g·w` over the vertex list. -/
def SepOK (W : List (Fin n → ℚ)) (s g : Fin n → ℚ) (M1 M2 : ℚ) : Prop :=
  (∀ w ∈ W, dotQ g w ≤ M1) ∧ (∀ w ∈ W, -dotQ g w ≤ M2) ∧
  0 < dotQ s g - M1 - M2 ∧ dotQ g g < (dotQ s g - M1 - M2) ^ 2

instance (W : List (Fin n → ℚ)) (s g : Fin n → ℚ) (M1 M2 : ℚ) :
    Decidable (SepOK W s g M1 M2) := by
  unfold SepOK; infer_instance

def SepFor (W : List (Fin n → ℚ)) (s : Fin n → ℚ) (M : (Fin n → ℚ) → ℚ) :
    Option (Fin n → ℚ) → Prop
  | none => False
  | some g => SepOK W s g (M g) (M (-g))

instance (W : List (Fin n → ℚ)) (s : Fin n → ℚ) (M : (Fin n → ℚ) → ℚ)
    (o : Option (Fin n → ℚ)) : Decidable (SepFor W s M o) := by
  cases o <;> unfold SepFor <;> infer_instance

/-- The box of integer vectors outside which `|L d|² > 4` (given `hB` below). -/
def boxB (B : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (-(B j : ℤ)) (B j)

theorem coloring_of_cert {r : ℕ} (L Minv : Fin n → Fin n → ℚ)
    (hM : ∀ i j, ∑ k, Minv i k * L k j = if i = j then 1 else 0)
    (W : List (Fin n → ℚ)) (hW : W ≠ []) (vd : (Fin n → ℚ) → VData n)
    (hok : ∀ w ∈ W, VOK L W w (vd w)) (hR : ∀ w ∈ W, 4 * dotQ w w < 1)
    (rows : Fin r → Fin n → ℤ) (mods : Fin r → ℕ)
    (B : Fin n → ℕ) (hB : ∀ j, 4 * ∑ k, Minv j k ^ 2 ≤ (B j : ℚ) ^ 2)
    (sep : (Fin n → ℤ) → Option (Fin n → ℚ)) (M : (Fin n → ℚ) → ℚ)
    (hwin : ∀ d ∈ boxB B, d ≠ 0 → colorZ rows mods d = 0 →
        4 ≤ dotQ (latQ L d) (latQ L d) ∨ SepFor W (latQ L d) M (sep d)) :
    ∃ zf : E n → (Fin n → ℤ), ∀ p q, dist p q = 1 →
      colorZ rows mods (zf p) ≠ colorZ rows mods (zf q) := by
  choose zf hzf using exists_cell L Minv hM
  refine ⟨zf, fun p q hpq hcol => ?_⟩
  set x := p - ofQ (latQ L (zf p)) with hxdef
  set y := q - ofQ (latQ L (zf q)) with hydef
  have hx : InCell L x := hzf p
  have hy : InCell L y := hzf q
  have hdiam : ‖y - x‖ < 1 := diam_lt_one L W hW vd hok hR y x hy hx
  set dd := zf q - zf p with hdd
  set s := ofQ (latQ L dd) with hsdef
  have hqp : q - p = s + (y - x) := by
    rw [hsdef, hdd, latQ_sub, ofQ_sub, hxdef, hydef]; abel
  have hd1 : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hpq
  by_cases hz : dd = 0
  · rw [hsdef, hz, latQ_zero, ofQ_zero, zero_add] at hqp
    rw [hqp] at hd1; linarith
  have hc0 : colorZ rows mods dd = 0 := colorZ_sub rows mods _ _ hcol
  -- far case: |s| ≥ 2
  have caseA : 4 ≤ dotQ (latQ L dd) (latQ L dd) → False := by
    intro h4
    have hs : 2 ≤ ‖s‖ := by
      have : (4 : ℝ) ≤ ‖s‖ ^ 2 := by rw [hsdef, norm_sq_ofQ]; exact_mod_cast h4
      nlinarith [norm_nonneg s]
    have htri : ‖s‖ - ‖y - x‖ ≤ ‖q - p‖ := by
      rw [hqp]
      have := norm_sub_le (s + (y - x)) (y - x)
      rw [add_sub_cancel_right] at this
      linarith
    linarith
  by_cases hbox : dd ∈ boxB B
  · rcases hwin dd hbox hz hc0 with h4 | hsep
    · exact caseA h4
    · cases hg : sep dd with
      | none => rw [hg] at hsep; exact hsep
      | some g =>
        rw [hg] at hsep
        obtain ⟨hM1, hM2, hgap, hgap2⟩ := hsep
        obtain ⟨w1, hw1, h1⟩ := walk L W hW vd hok (ofQ g) x hx
        obtain ⟨w2, hw2, h2⟩ := walk L W hW vd hok (ofQ (-g)) y hy
        rw [inner_ofQ] at h1 h2
        rw [dotQ_neg_left, ofQ_neg, inner_neg_left] at h2
        have hM1' : ((dotQ g w1 : ℚ) : ℝ) ≤ ((M g : ℚ) : ℝ) := by exact_mod_cast hM1 w1 hw1
        have hM2' : -((dotQ g w2 : ℚ) : ℝ) ≤ ((M (-g) : ℚ) : ℝ) := by
          have := hM2 w2 hw2; exact_mod_cast this
        have hin : ⟪ofQ g, q - p⟫ = ((dotQ (latQ L dd) g : ℚ) : ℝ) + ⟪ofQ g, y⟫ - ⟪ofQ g, x⟫ := by
          rw [hqp, inner_add_right, inner_sub_right, hsdef, real_inner_comm, inner_ofQ]; ring
        set gap : ℚ := dotQ (latQ L dd) g - M g - M (-g)
        have hgapR : ((gap : ℚ) : ℝ) ≤ ⟪ofQ g, q - p⟫ := by
          rw [hin]; simp only [gap]; push_cast; push_cast at h2; linarith
        have hcs : ⟪ofQ g, q - p⟫ ≤ ‖ofQ g‖ * ‖q - p‖ := real_inner_le_norm _ _
        rw [hd1, mul_one] at hcs
        have hgap0 : (0 : ℝ) < gap := by exact_mod_cast hgap
        have hsq : ((gap : ℚ) : ℝ) ^ 2 ≤ ‖ofQ g‖ ^ 2 := by
          apply pow_le_pow_left₀ hgap0.le; linarith
        rw [norm_sq_ofQ] at hsq
        have : ((dotQ g g : ℚ) : ℝ) < ((gap : ℚ) : ℝ) ^ 2 := by exact_mod_cast hgap2
        linarith
  · apply caseA
    simp only [boxB, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hbox
    obtain ⟨j, hj⟩ := hbox
    have hc := coord_sq_le L Minv hM dd j
    have hBj : 4 * ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2 ≤ ((B j : ℝ)) ^ 2 := by
      have := hB j; exact_mod_cast this
    have hjB : (B j : ℝ) < |(dd j : ℝ)| := by
      have : (B j : ℤ) < |dd j| := by
        rcases le_or_gt 0 (dd j) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      exact_mod_cast this
    have hzsq : ((B j : ℝ)) ^ 2 < (dd j : ℝ) ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg ((dd j : ℝ)), (Nat.cast_nonneg (B j) : (0:ℝ) ≤ B j)]) hjB
      simpa [sq_abs] using this
    set Sj := ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2
    have hSj0 : 0 ≤ Sj := Finset.sum_nonneg fun k _ => sq_nonneg _
    rw [norm_sq_ofQ] at hc
    set a : ℝ := ((dotQ (latQ L dd) (latQ L dd) : ℚ) : ℝ)
    have : (4 : ℝ) ≤ a := by
      by_contra hcon; push Not at hcon
      nlinarith
    exact_mod_cast (show ((4 : ℚ) : ℝ) ≤ ((dotQ (latQ L dd) (latQ L dd) : ℚ) : ℝ) by
      simpa [a] using this)

/-- The colouring with exactly `k = ∏ mods` colour names. -/
theorem fin_coloring_of_cert {r k : ℕ} (L Minv : Fin n → Fin n → ℚ)
    (hM : ∀ i j, ∑ k, Minv i k * L k j = if i = j then 1 else 0)
    (W : List (Fin n → ℚ)) (hW : W ≠ []) (vd : (Fin n → ℚ) → VData n)
    (hok : ∀ w ∈ W, VOK L W w (vd w)) (hR : ∀ w ∈ W, 4 * dotQ w w < 1)
    (rows : Fin r → Fin n → ℤ) (mods : Fin r → ℕ) (hm : ∀ i, 0 < mods i)
    (hk : ∏ i, mods i = k)
    (B : Fin n → ℕ) (hB : ∀ j, 4 * ∑ k, Minv j k ^ 2 ≤ (B j : ℚ) ^ 2)
    (sep : (Fin n → ℤ) → Option (Fin n → ℚ)) (M : (Fin n → ℚ) → ℚ)
    (hwin : ∀ d ∈ boxB B, d ≠ 0 → colorZ rows mods d = 0 →
        4 ≤ dotQ (latQ L d) (latQ L d) ∨ SepFor W (latQ L d) M (sep d)) :
    ∃ f : E n → Fin k, ∀ p q, dist p q = 1 → f p ≠ f q := by
  obtain ⟨zf, hzf⟩ := coloring_of_cert L Minv hM W hW vd hok hR rows mods B hB sep M hwin
  have hcard : (colorSet mods).card = k := by rw [card_colorSet, hk]
  let e := (colorSet mods).equivFinOfCardEq hcard
  refine ⟨fun p => e ⟨colorZ rows mods (zf p), colorZ_mem rows mods hm _⟩, fun p q hpq h => ?_⟩
  exact hzf p q hpq (congrArg Subtype.val (e.injective h))

end ChiLean
