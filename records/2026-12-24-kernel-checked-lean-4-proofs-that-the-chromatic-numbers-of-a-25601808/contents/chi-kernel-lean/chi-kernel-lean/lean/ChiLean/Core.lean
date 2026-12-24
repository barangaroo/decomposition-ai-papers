import Mathlib

/-!
# Lattice Voronoi colourings: the soundness argument

Everything here is about general `n`. The certificate-specific facts are hypotheses,
each a decidable statement about rational/integer data.

* `ofQ`, `latQ`, `dotQ`: rational vectors, lattice points `L z`, rational dot products.
* `InCell L x`: `x` is in the (closed) Voronoi cell of `0` in the lattice `L ℤⁿ`.
* `exists_cell`: every point lies in some cell `L z + V`.
* `walk`: if a finite list `W` of rational points is closed under "edge walks"
  (each `w ∈ W` has `n` tight facets with an explicit dual basis of edge directions,
  and stepping along each edge lands in `W`), then every linear functional is maximised
  over the cell at a point of `W`.
* `diam_lt_one`: if moreover `4 |w|² < 1` for all `w ∈ W`, then the cell has diameter `< 1`.
-/

open scoped RealInnerProductSpace

namespace ChiLean

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A rational vector as a point of Euclidean space. -/
def ofQ (x : Fin n → ℚ) : E n := WithLp.toLp 2 (fun i => ((x i : ℚ) : ℝ))

/-- Rational dot product. -/
def dotQ (x y : Fin n → ℚ) : ℚ := ∑ i, x i * y i

/-- The lattice point `L z` (columns of `L` are the basis). -/
def latQ (L : Fin n → Fin n → ℚ) (z : Fin n → ℤ) : Fin n → ℚ := fun i => ∑ j, L i j * z j

lemma inner_eq_sum (a b : E n) : ⟪a, b⟫ = ∑ i, a.ofLp i * b.ofLp i := by
  simp [PiLp.inner_apply, mul_comm]

@[simp] lemma ofQ_apply (x : Fin n → ℚ) (i : Fin n) : (ofQ x).ofLp i = (x i : ℝ) := rfl

lemma inner_ofQ (x y : Fin n → ℚ) : ⟪ofQ x, ofQ y⟫ = (dotQ x y : ℝ) := by
  rw [inner_eq_sum]; simp [dotQ]

lemma norm_sq_ofQ (x : Fin n → ℚ) : ‖ofQ x‖ ^ 2 = (dotQ x x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_ofQ]

lemma ofQ_add (x y : Fin n → ℚ) : ofQ (x + y) = ofQ x + ofQ y := by
  ext i; simp [ofQ]

lemma ofQ_sub (x y : Fin n → ℚ) : ofQ (x - y) = ofQ x - ofQ y := by
  ext i; simp [ofQ]

lemma ofQ_neg (x : Fin n → ℚ) : ofQ (-x) = -ofQ x := by
  ext i; simp [ofQ]

lemma ofQ_zero : ofQ (0 : Fin n → ℚ) = 0 := by
  ext i; simp [ofQ]

lemma latQ_add (L : Fin n → Fin n → ℚ) (z z' : Fin n → ℤ) :
    latQ L (z + z') = latQ L z + latQ L z' := by
  ext i; simp [latQ, mul_add, Finset.sum_add_distrib]

lemma latQ_sub (L : Fin n → Fin n → ℚ) (z z' : Fin n → ℤ) :
    latQ L (z - z') = latQ L z - latQ L z' := by
  ext i; simp [latQ, mul_sub, Finset.sum_sub_distrib]

lemma latQ_zero (L : Fin n → Fin n → ℚ) : latQ L 0 = 0 := by
  ext i; simp [latQ]

/-- `x` lies in the closed Voronoi cell of the origin of the lattice `L ℤⁿ`. -/
def InCell (L : Fin n → Fin n → ℚ) (x : E n) : Prop :=
  ∀ z : Fin n → ℤ, ⟪x, ofQ (latQ L z)⟫ ≤ ‖ofQ (latQ L z)‖ ^ 2 / 2

/-! ### Every point lies in a cell -/

/-- With a left inverse `Minv` of `L`, each coordinate of `z` is bounded by `|L z|`. -/
lemma coord_sq_le (L Minv : Fin n → Fin n → ℚ)
    (hM : ∀ i j, ∑ k, Minv i k * L k j = if i = j then 1 else 0) (z : Fin n → ℤ) (j : Fin n) :
    ((z j : ℝ)) ^ 2 ≤ (∑ k, ((Minv j k : ℚ) : ℝ) ^ 2) * ‖ofQ (latQ L z)‖ ^ 2 := by
  have hz : ((z j : ℚ)) = ∑ k, Minv j k * latQ L z k := by
    simp only [latQ, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ k, Minv j k * (L k l * (z l : ℚ)) = (if j = l then 1 else 0) * z l := by
      intro l; rw [← hM j l, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    simp [this]
  have hzR : ((z j : ℝ)) = ∑ k, ((Minv j k : ℚ) : ℝ) * ((latQ L z k : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢; simpa using this
  rw [hzR, norm_sq_ofQ]
  have hd : ((dotQ (latQ L z) (latQ L z) : ℚ) : ℝ) = ∑ k, ((latQ L z k : ℚ) : ℝ) ^ 2 := by
    simp [dotQ, sq]
  rw [hd]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem exists_cell (L Minv : Fin n → Fin n → ℚ)
    (hM : ∀ i j, ∑ k, Minv i k * L k j = if i = j then 1 else 0) (p : E n) :
    ∃ z : Fin n → ℤ, InCell L (p - ofQ (latQ L z)) := by
  classical
  set S : ℝ := ∑ j, ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2 with hS
  set B : ℕ := ⌈4 * S * ‖p‖ ^ 2⌉₊ + 1 with hB
  set box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B
  have h0 : (0 : Fin n → ℤ) ∈ box := by
    simp [box, Fintype.mem_piFinset]
  obtain ⟨z, -, hmin⟩ := box.exists_min_image (fun z => ‖p - ofQ (latQ L z)‖) ⟨0, h0⟩
  -- z is a global minimiser
  have hglob : ∀ z', ‖p - ofQ (latQ L z)‖ ≤ ‖p - ofQ (latQ L z')‖ := by
    intro z'
    by_cases hz' : z' ∈ box
    · exact hmin z' hz'
    · have hle0 : ‖p - ofQ (latQ L z)‖ ≤ ‖p‖ := by
        simpa [latQ_zero, ofQ_zero] using hmin 0 h0
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hz'
      obtain ⟨j, hj⟩ := hz'
      have hjB : (B : ℝ) < |(z' j : ℝ)| := by
        have : (B : ℤ) < |z' j| := by
          rcases le_or_gt 0 (z' j) with h | h
          · rw [abs_of_nonneg h]; omega
          · rw [abs_of_neg h]; omega
        exact_mod_cast this
      have hB1 : (1 : ℝ) ≤ B := by simp [hB]
      have hBge : 4 * S * ‖p‖ ^ 2 ≤ (B : ℝ) := by
        have := Nat.le_ceil (4 * S * ‖p‖ ^ 2); simp only [hB]; push_cast; linarith
      have hSj : ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun j => ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2)
          (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have hc := coord_sq_le L Minv hM z' j
      set Sj := ∑ k, ((Minv j k : ℚ) : ℝ) ^ 2
      set a := ‖ofQ (latQ L z')‖
      have hzsq : (B : ℝ) ^ 2 < (z' j : ℝ) ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg ((z' j : ℝ))]) hjB
        simpa [sq_abs] using this
      have hSj0 : 0 ≤ Sj := Finset.sum_nonneg fun k _ => sq_nonneg _
      have hp2 : 4 * Sj * ‖p‖ ^ 2 < Sj * a ^ 2 := by
        have : 4 * Sj * ‖p‖ ^ 2 ≤ 4 * S * ‖p‖ ^ 2 := by
          have := sq_nonneg ‖p‖; nlinarith
        nlinarith
      have ha : 2 * ‖p‖ < a := by
        have h4 : 4 * ‖p‖ ^ 2 < a ^ 2 := by
          by_contra hcon; push Not at hcon; nlinarith
        nlinarith [norm_nonneg p, norm_nonneg (ofQ (latQ L z'))]
      have htri : a - ‖p‖ ≤ ‖p - ofQ (latQ L z')‖ := by
        have := norm_sub_norm_le (ofQ (latQ L z')) p
        rw [norm_sub_rev] at this; linarith
      linarith
  refine ⟨z, fun z'' => ?_⟩
  set x := p - ofQ (latQ L z)
  set v := ofQ (latQ L z'')
  have h1 : ‖x‖ ≤ ‖x - v‖ := by
    have := hglob (z + z'')
    rw [latQ_add, ofQ_add] at this
    simpa [x, v, sub_sub] using this
  have h2 : ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := norm_sub_sq_real x v
  linarith

/-! ### The simplex-walk lemma -/

lemma dual_id (V Ev : Fin n → Fin n → ℝ)
    (h : ∀ k l, ∑ j, Ev j k * V j l = if k = l then -1 else 0) (c y : Fin n → ℝ) :
    ∑ k, c k * y k = -∑ j, (∑ l, V j l * y l) * (∑ k, c k * Ev j k) := by
  have : ∑ j, (∑ l, V j l * y l) * (∑ k, c k * Ev j k)
      = ∑ k, ∑ l, c k * y l * (∑ j, Ev j k * V j l) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  simp [h, mul_ite, Finset.sum_ite_eq]

/-- Per-vertex witness: tight facets, edge directions, step lengths. -/
structure VData (n : ℕ) where
  T : Fin n → Fin n → ℤ
  e : Fin n → Fin n → ℚ
  t : Fin n → ℚ

/-- The checked conditions at one listed vertex `w`. -/
def VOK (L : Fin n → Fin n → ℚ) (W : List (Fin n → ℚ)) (w : Fin n → ℚ) (d : VData n) :
    Prop :=
  (∀ j, dotQ (latQ L (d.T j)) w = dotQ (latQ L (d.T j)) (latQ L (d.T j)) / 2) ∧
  (∀ k l, ∑ j, d.e j k * latQ L (d.T j) l = if k = l then -1 else 0) ∧
  (∀ j, 0 < d.t j ∧ (w + d.t j • d.e j) ∈ W)

instance (L : Fin n → Fin n → ℚ) (W : List (Fin n → ℚ)) (w : Fin n → ℚ) (d : VData n) :
    Decidable (VOK L W w d) := by
  unfold VOK; infer_instance

theorem walk (L : Fin n → Fin n → ℚ) (W : List (Fin n → ℚ)) (hW : W ≠ [])
    (vd : (Fin n → ℚ) → VData n) (hok : ∀ w ∈ W, VOK L W w (vd w))
    (c x : E n) (hx : InCell L x) :
    ∃ w ∈ W, ⟪c, x⟫ ≤ ⟪c, ofQ w⟫ := by
  classical
  have hne : W.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil W hW with ⟨w, hw⟩
    exact ⟨w, List.mem_toFinset.mpr hw⟩
  obtain ⟨w0, hw0, hmax⟩ := W.toFinset.exists_max_image (fun w => ⟪c, ofQ w⟫) hne
  have hw0' := List.mem_toFinset.mp hw0
  refine ⟨w0, hw0', ?_⟩
  obtain ⟨htight, hdual, hstep⟩ := hok w0 hw0'
  set d := vd w0
  let V : Fin n → Fin n → ℝ := fun j l => ((latQ L (d.T j) l : ℚ) : ℝ)
  let Ev : Fin n → Fin n → ℝ := fun j k => ((d.e j k : ℚ) : ℝ)
  have hdualR : ∀ k l, ∑ j, Ev j k * V j l = if k = l then -1 else 0 := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hdual k l)
    simp only [V, Ev]
    push_cast at this
    rw [this]; split_ifs <;> simp
  let y : Fin n → ℝ := fun k => x.ofLp k - ((w0 k : ℚ) : ℝ)
  have key := dual_id V Ev hdualR (fun k => c.ofLp k) y
  have ha : ∀ j, ∑ l, V j l * y l ≤ 0 := by
    intro j
    have h1 := hx (d.T j)
    rw [inner_eq_sum, norm_sq_ofQ] at h1
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) (htight j)
    simp only [dotQ] at h2 h1
    push_cast at h2 h1
    simp only [V, y, mul_sub, Finset.sum_sub_distrib, ofQ_apply] at h1 ⊢
    have e1 : ∑ l, ((latQ L (d.T j) l : ℚ) : ℝ) * x.ofLp l
        = ∑ l, x.ofLp l * ((latQ L (d.T j) l : ℚ) : ℝ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1]; linarith
  by_cases hb : ∀ j, ∑ k, c.ofLp k * Ev j k ≤ 0
  · have hcy : ∑ k, c.ofLp k * y k ≤ 0 := by
      rw [key, neg_nonpos]
      exact Finset.sum_nonneg fun j _ => mul_nonneg_of_nonpos_of_nonpos (ha j) (hb j)
    simp only [y, mul_sub, Finset.sum_sub_distrib] at hcy
    rw [inner_eq_sum, inner_eq_sum]
    simp only [ofQ_apply]
    linarith
  · push Not at hb
    obtain ⟨j, hj⟩ := hb
    obtain ⟨ht, hmem⟩ := hstep j
    have hle := hmax _ (List.mem_toFinset.mpr hmem)
    rw [inner_eq_sum, inner_eq_sum] at hle
    simp only [ofQ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    push_cast at hle
    simp only [mul_add, Finset.sum_add_distrib] at hle
    have : 0 < ∑ i, c.ofLp i * (((d.t j : ℚ) : ℝ) * ((d.e j i : ℚ) : ℝ)) := by
      have e2 : ∑ i, c.ofLp i * (((d.t j : ℚ) : ℝ) * ((d.e j i : ℚ) : ℝ))
          = ((d.t j : ℚ) : ℝ) * ∑ i, c.ofLp i * Ev j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Ev]; ring
      rw [e2]; exact mul_pos (by exact_mod_cast ht) hj
    linarith

/-! ### Diameter -/

theorem diam_lt_one (L : Fin n → Fin n → ℚ) (W : List (Fin n → ℚ)) (hW : W ≠ [])
    (vd : (Fin n → ℚ) → VData n) (hok : ∀ w ∈ W, VOK L W w (vd w))
    (hR : ∀ w ∈ W, 4 * dotQ w w < 1)
    (x y : E n) (hx : InCell L x) (hy : InCell L y) : ‖x - y‖ < 1 := by
  set c := x - y
  obtain ⟨w1, hw1, h1⟩ := walk L W hW vd hok c x hx
  obtain ⟨w2, hw2, h2⟩ := walk L W hW vd hok (-c) y hy
  have hhalf : ∀ w ∈ W, ‖ofQ w‖ < 1 / 2 := by
    intro w hw
    have := hR w hw
    have hq : ‖ofQ w‖ ^ 2 < (1 / 2) ^ 2 := by
      rw [norm_sq_ofQ]; have : ((4 * dotQ w w : ℚ) : ℝ) < 1 := by exact_mod_cast this
      push_cast at this; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hq
  have hcc : ‖c‖ ^ 2 ≤ ⟪c, ofQ w1 - ofQ w2⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have e : ⟪c, c⟫ = ⟪c, x⟫ - ⟪c, y⟫ := by simp only [c, inner_sub_right]
    rw [e, inner_sub_right]
    simp only [inner_neg_left] at h2
    linarith
  have hcs : ⟪c, ofQ w1 - ofQ w2⟫ ≤ ‖c‖ * ‖ofQ w1 - ofQ w2‖ := real_inner_le_norm _ _
  have htri : ‖ofQ w1 - ofQ w2‖ ≤ ‖ofQ w1‖ + ‖ofQ w2‖ := norm_sub_le _ _
  have := hhalf w1 hw1
  have := hhalf w2 hw2
  have hc0 := norm_nonneg c
  by_contra hcon
  push Not at hcon
  nlinarith

end ChiLean
