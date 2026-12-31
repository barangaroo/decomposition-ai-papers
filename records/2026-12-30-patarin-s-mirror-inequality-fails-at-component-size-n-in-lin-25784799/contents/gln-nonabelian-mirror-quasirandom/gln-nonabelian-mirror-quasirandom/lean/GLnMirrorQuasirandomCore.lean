import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Core Algebraic, Spectral, Combinatorial, and Non-Abelian Fourier Theorems for `GL_n(F_q)` Mirror & PRF Security

Lean 4.37 formalization of algebraic, finite and rational steps used in the proofs of all four
theorems of the accompanying paper (the interface theorems are listed in its Section 7.1):

* **Suite A (Theorem 1 & Lemma 1.3):** Universal non-abelian ring-affine group `RingAffine R = Rˣ ⋉ R`
  over any associative unital ring `R`, exact cardinality `|Rˣ| * |R|`, conjugate subgroups `H_x`
  of cardinality `|Rˣ|`, trivial intersection `H_x ∩ H_y = {1}` and exact product size `|H_x * H_y| = |Rˣ|^2`
  whenever `IsUnit (x - y)`, the **exact non-abelian triple overlap theorem**
  `#{h ∈ H_y | h ∈ H_x * H_z} = #{u : Rˣ | IsUnit ((u : R) + 1)}`, alternating matrix-derangement
  bounds (`≥ 2/7` at `q = 2, m ≥ 2`; `≥ (q - 2)/(q - 1) ≥ 1/2` at `q ≥ 3, m ≥ 1`), `φ_m(q) > 9/32 > 1/4`,
  the odd-`n` Theorem 1(3) ceiling separation `φ_m(q)^2 * q^(m^2 - m - 1) > 1` for all
  `m ≥ 2, (m, q) ≠ (2, 2)` (with exact failure `9/32 < 1` at `(2, 2)`), and the exact affine-line
  Rook's-graph probability `p_m = 2 * (q)_m / q^(2m - 1)` (`m ≥ 2`; `p_0 = p_1 = 1`) for `K(F_q)`.
* **Suite B (Theorem 2):** Left-convolution operator orthogonality and trace identity
  `tr(T_S^* T_S) - λ_triv^2 = |S| * (N - |S|)` over arbitrary finite groups `G`, sharp unbalanced
  Gowers spectral inequality `α₂ * δ₁ * δ₂ ≤ (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D ≤ 1 / D` (with
  equality at index-2 subgroups), the `t`-way chain-rule upper bound
  `α_t ≤ 1 / (t - 1)! * (1 / (D * δ^2))^(t - 1)` on arbitrary finite groups, elementary parabolic
  transitivity of `SL_k(F)` (`k ≥ 2`) on nonzero vectors of `Fin k → F` forcing every nonempty
  `SL_k(F)`-invariant subset of `(Fin k → F) \ {0}` to have cardinality `|F|^k - 1`, and the exact
  cyclic-quotient `t`-way separated-domain formula `α_t = ∏_{j=1}^{t-1} (1 - (t*m - j)/r)` with
  Weierstrass lower bound `≥ 1 - C(t, 2) * (2*m - 1) / r ≥ 1/2` and `M / N ≥ 1 / (3 * t * (t - 1))`.
* **Suite C (Theorem 3 & Lemmas 3.1, 3.3, 3.4):** Single-query `K_out`-averaging invariance
  (`#{K : G | K * z = y} = 1`), the exact non-abelian alternating inclusion-exclusion identity
  (Lemma 3.4(1) and its multi-set sandwiched generalization of Theorem 3(3)) over every finite
  group `G`, every `V : Finset G`, every `s ≥ 1`, and every `λ : G`, zero-mean and variance bounds
  (Lemma 3.4(2)), and exact rational simplifications of Lemma 3.3 (`≤ 3 * t^2` for `t ≥ 3`) and
  the `t = 3` multi-set constant (`9728 / 343 < 29`).
* **Suite D (Theorem 4, Lemma 4.3 & Proposition 4.4):** Exact non-abelian `q = 2` `k`-product
  pointwise law, collision count `(N * (N - 1))^k / N * (1 + (-1)^k / (N - 1)^(k - 1))`, exact
  collision probability, exact `TV = 1 / (N * (N - 1)^(k - 1))`, and exact
  `χ² = 1 / (N - 1)^(2*k - 1)` over every finite group `G` (`N ≥ 2`) and every `k ≥ 1`; exact
  `D_8` vs. `Q_8` weight-4 Frobenius-Schur separation `10^(2k) + 2 * 2^(2k) > 3 * 6^(2k)` (`k ≥ 2`)
  and `k = 2` difference `2048 / 40516875`; exact Lemma 4.3 partial sum (`5744/27`), tail bound
  (`6033713/192 < 32000`), `377/125 < 4`, and `B_w(N) ≤ B_4(N)` monotonicity for all
  `N ≥ 16, 4 ≤ w ≤ N/4`; and the exact full-domain `q = N` abelianization theorem for arbitrary
  homomorphisms `φ : G →* A` (specialized to both `Group.Abelianization.of` and
  `Matrix.GeneralLinearGroup.det` with `∏ M : GL (Fin n) F, M.det = 1` for `n ≥ 2`).
-/

namespace GLnMirrorQuasirandomCore

open scoped Pointwise BigOperators

private local instance decidablePairwise {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] : Decidable (Pairwise r) :=
  decidable_of_iff (∀ i j : α, i ≠ j → r i j) Iff.rfl

lemma card_left_smul_finset {G : Type*} [Group G] [DecidableEq G]
    (g : G) (s : Finset G) : (g • s).card = s.card :=
  Finset.card_image_of_injective s (mul_right_injective g)

/-! ## Suite A: Universal Ring-Affine Construction `K(R)`, Triple Overlap `η(R)`, Matrix Derangements & Rook's Graph -/

/-- The ring-affine semidirect product `K(R) = Rˣ ⋉ R` over an arbitrary associative unital ring `R`,
representing upper-triangular matrices `[[u, b], [0, 1]]` with `u ∈ Rˣ` and `b ∈ R`. -/
@[ext]
structure RingAffine (R : Type*) [Ring R] where
  u : Rˣ
  b : R

/-- Bijection between `RingAffine R` and the product `Rˣ × R`. -/
def ringAffineEquiv (R : Type*) [Ring R] : RingAffine R ≃ Rˣ × R where
  toFun g := (g.u, g.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type*} [Ring R] [DecidableEq R] : DecidableEq (RingAffine R) :=
  Equiv.decidableEq (ringAffineEquiv R)

instance {R : Type*} [Ring R] [Fintype R] [Fintype Rˣ] : Fintype (RingAffine R) :=
  Fintype.ofEquiv (Rˣ × R) (ringAffineEquiv R).symm

instance {R : Type*} [Ring R] : Group (RingAffine R) where
  one := ⟨1, 0⟩
  mul g₁ g₂ := ⟨g₁.u * g₂.u, g₁.b + (g₁.u : R) * g₂.b⟩
  inv g := ⟨g.u⁻¹, -((g.u⁻¹ : Rˣ) : R) * g.b⟩
  mul_assoc g₁ g₂ g₃ := by
    refine RingAffine.ext (mul_assoc g₁.u g₂.u g₃.u) ?_
    change g₁.b + (g₁.u : R) * g₂.b + ((g₁.u * g₂.u : Rˣ) : R) * g₃.b =
      g₁.b + (g₁.u : R) * (g₂.b + (g₂.u : R) * g₃.b)
    rw [Units.val_mul, mul_add, add_assoc, mul_assoc]
  one_mul g := by
    refine RingAffine.ext (one_mul g.u) ?_
    change 0 + ((1 : Rˣ) : R) * g.b = g.b
    simp
  mul_one g := by
    refine RingAffine.ext (mul_one g.u) ?_
    change g.b + (g.u : R) * 0 = g.b
    simp
  inv_mul_cancel g := by
    refine RingAffine.ext (inv_mul_cancel g.u) ?_
    change -((g.u⁻¹ : Rˣ) : R) * g.b + ((g.u⁻¹ : Rˣ) : R) * g.b = 0
    rw [neg_mul, neg_add_cancel]

@[simp] lemma ringAffine_one_u {R : Type*} [Ring R] : (1 : RingAffine R).u = 1 := rfl
@[simp] lemma ringAffine_one_b {R : Type*} [Ring R] : (1 : RingAffine R).b = 0 := rfl
@[simp] lemma ringAffine_mul_u {R : Type*} [Ring R] (g₁ g₂ : RingAffine R) :
    (g₁ * g₂).u = g₁.u * g₂.u := rfl
@[simp] lemma ringAffine_mul_b {R : Type*} [Ring R] (g₁ g₂ : RingAffine R) :
    (g₁ * g₂).b = g₁.b + (g₁.u : R) * g₂.b := rfl
@[simp] lemma ringAffine_inv_u {R : Type*} [Ring R] (g : RingAffine R) :
    g⁻¹.u = g.u⁻¹ := rfl
@[simp] lemma ringAffine_inv_b {R : Type*} [Ring R] (g : RingAffine R) :
    g⁻¹.b = -((g.u⁻¹ : Rˣ) : R) * g.b := rfl

/-- **Lemma 1.3(1) (Cardinality of `K(R)`, `ringAffine_card`):**
Over every finite associative unital ring `R`, `|RingAffine R| = |Rˣ| * |R|`. -/
theorem ringAffine_card {R : Type*} [Ring R] [Fintype R] [Fintype Rˣ] :
    Fintype.card (RingAffine R) = Fintype.card Rˣ * Fintype.card R := by
  rw [Fintype.card_congr (ringAffineEquiv R), Fintype.card_prod]

/-- Translation element `τ_x = (1, x) ∈ RingAffine R`. -/
def ringAffineTau {R : Type*} [Ring R] (x : R) : RingAffine R := ⟨1, x⟩

/-- Conjugate subgroup `H_x = {(u, (1 - u) * x) | u ∈ Rˣ} ≤ RingAffine R`. -/
def ringAffineSubgroup {R : Type*} [Ring R] (x : R) : Subgroup (RingAffine R) where
  carrier := {g : RingAffine R | g.b = (1 - (g.u : R)) * x}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁.b + (g₁.u : R) * g₂.b = (1 - ((g₁.u * g₂.u : Rˣ) : R)) * x
    rw [h₁, h₂, Units.val_mul, sub_mul, one_mul, sub_mul, one_mul, mul_sub, ← mul_assoc,
      sub_add_sub_cancel, sub_mul, one_mul]
  inv_mem' {g} hg := by
    change -((g.u⁻¹ : Rˣ) : R) * g.b = (1 - ((g.u⁻¹ : Rˣ) : R)) * x
    rw [hg, neg_mul, sub_mul, one_mul, mul_sub, ← mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul, neg_sub, sub_mul, one_mul]

/-- `H_x` is the exact conjugate `τ_x H_0 τ_x⁻¹` inside `RingAffine R`. -/
theorem mem_ringAffineSubgroup_iff_conj {R : Type*} [Ring R] (x : R) (g : RingAffine R) :
    g ∈ ringAffineSubgroup x ↔ ∃ u : Rˣ, g = ringAffineTau x * ⟨u, 0⟩ * (ringAffineTau x)⁻¹ := by
  constructor
  · intro hg
    refine ⟨g.u, ?_⟩
    refine RingAffine.ext (by simp [ringAffineTau]) ?_
    change g.b = x + (1 : R) * 0 + ((1 * g.u : Rˣ) : R) * (-((1⁻¹ : Rˣ) : R) * x)
    rw [hg, sub_mul, one_mul]
    simp [sub_eq_add_neg]
  · rintro ⟨u, rfl⟩
    change x + (1 : R) * 0 + ((1 * u : Rˣ) : R) * (-((1⁻¹ : Rˣ) : R) * x) =
      (1 - ((1 * u * 1⁻¹ : Rˣ) : R)) * x
    rw [sub_mul, one_mul]
    simp [sub_eq_add_neg]

instance {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ] (x : R) :
    Fintype (ringAffineSubgroup x) :=
  Fintype.ofEquiv Rˣ
    { toFun := fun u ↦ ⟨⟨u, (1 - (u : R)) * x⟩, rfl⟩
      invFun := fun g ↦ g.1.u
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ Subtype.ext (RingAffine.ext rfl g.2.symm) }

/-- Explicit finset realization of `H_x ⊆ RingAffine R`. -/
def ringAffineSubgroupFinset {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ] (x : R) :
    Finset (RingAffine R) :=
  Finset.univ.image fun u : Rˣ ↦ ⟨u, (1 - (u : R)) * x⟩

lemma mem_ringAffineSubgroupFinset_iff {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ]
    (x : R) (g : RingAffine R) :
    g ∈ ringAffineSubgroupFinset x ↔ g ∈ ringAffineSubgroup x := by
  simp only [ringAffineSubgroupFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hg
    exact ⟨g.u, RingAffine.ext rfl hg.symm⟩

/-- **Lemma 1.3(1) (Subgroup cardinality, `ringAffineSubgroup_card`):**
For every `x ∈ R`, `H_x` has exact cardinality `|Rˣ|`. -/
theorem ringAffineSubgroup_card {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ] (x : R) :
    (ringAffineSubgroupFinset x).card = Fintype.card Rˣ ∧
      Fintype.card (ringAffineSubgroup x) = Fintype.card Rˣ := by
  have hfin : (ringAffineSubgroupFinset x).card = Fintype.card Rˣ := by
    rw [ringAffineSubgroupFinset, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro u₁ u₂ h
      exact congrArg RingAffine.u h
  refine ⟨hfin, ?_⟩
  let e : ringAffineSubgroup x ≃ Rˣ :=
    { toFun := fun g ↦ g.1.u
      invFun := fun u ↦ ⟨⟨u, (1 - (u : R)) * x⟩, rfl⟩
      left_inv := fun g ↦ Subtype.ext (RingAffine.ext rfl g.2.symm)
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e

/-- **Lemma 1.3(1) (Trivial intersection, `ringAffineSubgroup_inter_eq_bot`):**
Whenever `x - y` is a unit in `R`, `H_x ∩ H_y = {1}`. -/
theorem ringAffineSubgroup_inter_eq_bot {R : Type*} [Ring R] {x y : R} (hxy : IsUnit (x - y)) :
    ringAffineSubgroup x ⊓ ringAffineSubgroup y = ⊥ := by
  rcases hxy with ⟨d, hd⟩
  rw [eq_bot_iff]
  intro g hg
  rcases hg with ⟨hx, hy⟩
  change g.b = (1 - (g.u : R)) * x at hx
  change g.b = (1 - (g.u : R)) * y at hy
  have hsub : (1 - (g.u : R)) * (x - y) = 0 := by
    rw [mul_sub, ← hx, ← hy, sub_self]
  have hzero : 1 - (g.u : R) = 0 := by
    have hmul := congrArg (· * ((d⁻¹ : Rˣ) : R)) hsub
    rw [zero_mul, mul_assoc, ← hd, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
    exact hmul
  have hu : g.u = 1 := Units.ext (sub_eq_zero.mp hzero).symm
  have hb : g.b = 0 := by rw [hx, hu, Units.val_one, sub_self, zero_mul]
  exact Subgroup.mem_bot.mpr (RingAffine.ext hu hb)

/-- **Lemma 1.3(1) (Exact pairwise product size, `ringAffineSubgroup_mul_card`):**
Whenever `x - y` is a unit in `R`, `|H_x * H_y| = |Rˣ| ^ 2` (and `|H_x * H_y⁻¹| = |Rˣ| ^ 2`). -/
theorem ringAffineSubgroup_mul_card {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ]
    {x y : R} (hxy : IsUnit (x - y)) :
    (ringAffineSubgroupFinset x * ringAffineSubgroupFinset y).card = Fintype.card Rˣ ^ 2 ∧
      (ringAffineSubgroupFinset x * (ringAffineSubgroupFinset y)⁻¹).card = Fintype.card Rˣ ^ 2 := by
  have hinv_eq : (ringAffineSubgroupFinset y)⁻¹ = ringAffineSubgroupFinset y := by
    ext g
    simp only [Finset.mem_inv, mem_ringAffineSubgroupFinset_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact (ringAffineSubgroup y).inv_mem hh
    · intro hg; exact ⟨g⁻¹, (ringAffineSubgroup y).inv_mem hg, inv_inv g⟩
  have hmul_card :
      (ringAffineSubgroupFinset x * ringAffineSubgroupFinset y).card = Fintype.card Rˣ ^ 2 := by
    have himg : ringAffineSubgroupFinset x * ringAffineSubgroupFinset y =
        Finset.univ.image fun p : Rˣ × Rˣ ↦
          (⟨p.1, (1 - (p.1 : R)) * x⟩ : RingAffine R) * ⟨p.2, (1 - (p.2 : R)) * y⟩ := by
      ext g
      simp only [Finset.mem_mul, mem_ringAffineSubgroupFinset_iff, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
        exact ⟨h₁.u, h₂.u, by
          congr 1
          · exact RingAffine.ext rfl hh₁.symm
          · exact RingAffine.ext rfl hh₂.symm⟩
      · rintro ⟨u₁, u₂, rfl⟩
        exact ⟨⟨u₁, (1 - (u₁ : R)) * x⟩, rfl, ⟨u₂, (1 - (u₂ : R)) * y⟩, rfl, rfl⟩
    rw [himg, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_prod, sq]
    · intro p₁ p₂ h
      let a₁ : RingAffine R := ⟨p₁.1, (1 - (p₁.1 : R)) * x⟩
      let b₁ : RingAffine R := ⟨p₁.2, (1 - (p₁.2 : R)) * y⟩
      let a₂ : RingAffine R := ⟨p₂.1, (1 - (p₂.1 : R)) * x⟩
      let b₂ : RingAffine R := ⟨p₂.2, (1 - (p₂.2 : R)) * y⟩
      have hab : a₁ * b₁ = a₂ * b₂ := h
      have hcomm : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
        calc
          a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
          _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [hab]
          _ = b₂ * b₁⁻¹ := by group
      have hmem_x : a₂⁻¹ * a₁ ∈ ringAffineSubgroup x :=
        (ringAffineSubgroup x).mul_mem ((ringAffineSubgroup x).inv_mem rfl) rfl
      have hmem_y : a₂⁻¹ * a₁ ∈ ringAffineSubgroup y := by
        rw [hcomm]
        exact (ringAffineSubgroup y).mul_mem rfl ((ringAffineSubgroup y).inv_mem rfl)
      have hbot : a₂⁻¹ * a₁ = 1 := by
        have hmem : a₂⁻¹ * a₁ ∈ ringAffineSubgroup x ⊓ ringAffineSubgroup y := ⟨hmem_x, hmem_y⟩
        rw [ringAffineSubgroup_inter_eq_bot hxy, Subgroup.mem_bot] at hmem
        exact hmem
      have ha : a₁ = a₂ := (eq_of_inv_mul_eq_one hbot).symm
      have hb : b₁ = b₂ := by
        rw [ha] at hab
        exact mul_left_cancel hab
      exact Prod.ext (congrArg RingAffine.u ha) (congrArg RingAffine.u hb)
  exact ⟨hmul_card, by rw [hinv_eq]; exact hmul_card⟩

/-- **Lemma 1.3(1) (Exact Non-Abelian Triple Overlap Theorem, `ringAffine_triple_overlap_card`):**
Over EVERY finite associative unital ring `R` (commutative or non-commutative), whenever
`x - y`, `y - z`, and `z - x` are units in `R`,
`#{h ∈ H_y | h ∈ H_x * H_z} = #{u : Rˣ | IsUnit ((u : R) + 1)}`. -/
theorem ringAffine_triple_overlap_card {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ]
    [DecidablePred (IsUnit : R → Prop)] {x y z : R}
    (hxy : IsUnit (x - y)) (hyz : IsUnit (y - z)) (hzx : IsUnit (z - x)) :
    ((ringAffineSubgroupFinset y).filter fun h ↦
        h ∈ ringAffineSubgroupFinset x * ringAffineSubgroupFinset z).card =
      (Finset.univ.filter fun u : Rˣ ↦ IsUnit ((u : R) + 1)).card := by
  rcases hxy.neg with ⟨uyx, huyx⟩
  have huyx' : (uyx : R) = y - x := by simpa [neg_sub] using huyx
  rcases hyz.neg with ⟨uzy, huzy⟩
  have huzy' : (uzy : R) = z - y := by simpa [neg_sub] using huzy
  rcases hzx with ⟨uzx, huzx⟩
  let α : Rˣ := uyx * uzx⁻¹
  let β : Rˣ := uzy * uzx⁻¹
  have hα_val : (α : R) = (y - x) * (uzx⁻¹ : Rˣ) := by
    simp [α, Units.val_mul, huyx']
  have hβ_val : (β : R) = (z - y) * (uzx⁻¹ : Rˣ) := by
    simp [β, Units.val_mul, huzy']
  -- Explicit membership characterization in `H_x * H_z` for any `w : Rˣ`
  have hmem_iff : ∀ w : Rˣ,
      (⟨w, (1 - (w : R)) * y⟩ : RingAffine R) ∈
          ringAffineSubgroupFinset x * ringAffineSubgroupFinset z ↔
        IsUnit (((α⁻¹ * w * β : Rˣ) : R) + 1) := by
    intro w
    simp only [Finset.mem_mul, mem_ringAffineSubgroupFinset_iff]
    constructor
    · rintro ⟨h₁, hh₁, h₃, hh₃, heq⟩
      have hu_eq : h₁.u * h₃.u = w := congrArg RingAffine.u heq
      have hb_eq : h₁.b + (h₁.u : R) * h₃.b = (1 - (w : R)) * y := congrArg RingAffine.b heq
      change h₁.b = (1 - (h₁.u : R)) * x at hh₁
      change h₃.b = (1 - (h₃.u : R)) * z at hh₃
      have hlin : (h₁.u : R) * (z - x) = (y - x) + (w : R) * (z - y) := by
        rw [hh₁, hh₃] at hb_eq
        have hstep : (1 - (h₁.u : R)) * x + (h₁.u : R) * ((1 - (h₃.u : R)) * z) =
            x - (h₁.u : R) * x + (h₁.u : R) * z - (w : R) * z := by
          rw [sub_mul, one_mul, sub_mul, one_mul, mul_sub, ← mul_assoc, ← Units.val_mul, hu_eq]
          abel
        rw [hstep, sub_mul, one_mul] at hb_eq
        rw [mul_sub, mul_sub]
        have hmove := congrArg (· + (h₁.u : R) * x - x + (w : R) * z) hb_eq
        -- Rearrange purely additively in the ring `R`
        have h1 : (h₁.u : R) * z - (h₁.u : R) * x = y - (w : R) * y - x + (w : R) * z := by
          calc
            (h₁.u : R) * z - (h₁.u : R) * x =
                (x - (h₁.u : R) * x + (h₁.u : R) * z - (w : R) * z) - x + (w : R) * z := by abel
            _ = (y - (w : R) * y) - x + (w : R) * z := by rw [hb_eq]
            _ = y - (w : R) * y - x + (w : R) * z := by abel
        rw [h1]
        abel
      have hu1 : (h₁.u : R) = (α : R) * (((α⁻¹ * w * β : Rˣ) : R) + 1) := by
        have hmul := congrArg (· * ((uzx⁻¹ : Rˣ) : R)) hlin
        rw [mul_assoc, ← huzx, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
          add_mul, mul_assoc, ← hα_val, ← hβ_val] at hmul
        have hcancel : (α : R) * ((α⁻¹ * w * β : Rˣ) : R) = (w : R) * (β : R) := by
          rw [← Units.val_mul, ← Units.val_mul]
          congr 1
          group
        rw [hmul, mul_add, mul_one, hcancel, add_comm]
      have hunit_prod : IsUnit ((α : R) * (((α⁻¹ * w * β : Rˣ) : R) + 1)) := by
        rw [← hu1]
        exact h₁.u.isUnit
      have hcancel : ((α⁻¹ : Rˣ) : R) * ((α : R) * (((α⁻¹ * w * β : Rˣ) : R) + 1)) =
          ((α⁻¹ * w * β : Rˣ) : R) + 1 := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [← hcancel]
      exact α⁻¹.isUnit.mul hunit_prod
    · intro hunit
      rcases hunit with ⟨v, hv⟩
      let u₁ : Rˣ := α * v
      let u₃ : Rˣ := u₁⁻¹ * w
      refine ⟨⟨u₁, (1 - (u₁ : R)) * x⟩, rfl, ⟨u₃, (1 - (u₃ : R)) * z⟩, rfl, ?_⟩
      refine RingAffine.ext (by simp [u₃]) ?_
      change (1 - (u₁ : R)) * x + (u₁ : R) * ((1 - (u₃ : R)) * z) = (1 - (w : R)) * y
      have hu13 : (u₁ : R) * (u₃ : R) = (w : R) := by
        rw [← Units.val_mul]
        simp [u₃]
      have hu1_val : (u₁ : R) = (α : R) + (w : R) * (β : R) := by
        change ((α * v : Rˣ) : R) = _
        have hcancel : (α : R) * ((α⁻¹ * w * β : Rˣ) : R) = (w : R) * (β : R) := by
          rw [← Units.val_mul, ← Units.val_mul]
          congr 1
          group
        rw [Units.val_mul, hv, mul_add, mul_one, hcancel, add_comm]
      have hlin : (u₁ : R) * (z - x) = (y - x) + (w : R) * (z - y) := by
        have hcancel_z : ((uzx⁻¹ : Rˣ) : R) * (uzx : R) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hu1_val, hα_val, hβ_val, add_mul, mul_assoc, mul_assoc, mul_assoc, ← huzx,
          hcancel_z, mul_one, mul_one]
      have hstep : (1 - (u₁ : R)) * x + (u₁ : R) * ((1 - (u₃ : R)) * z) =
          x + (u₁ : R) * (z - x) - (w : R) * z := by
        rw [sub_mul, one_mul, sub_mul, one_mul, mul_sub, ← mul_assoc, hu13, mul_sub]
        abel
      rw [hstep, hlin, mul_sub, sub_mul, one_mul]
      abel
  refine Finset.card_bij
    (fun h _ ↦ α⁻¹ * h.u * β) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, mem_ringAffineSubgroupFinset_iff] at hh
    have heq : h = ⟨h.u, (1 - (h.u : R)) * y⟩ := RingAffine.ext rfl hh.1
    rw [heq] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff h.u).mp hh.2⟩
  · intro h₁ hh₁ h₂ hh₂ hconj
    simp only [Finset.mem_filter, mem_ringAffineSubgroupFinset_iff] at hh₁ hh₂
    have hu : h₁.u = h₂.u := mul_left_cancel (mul_right_cancel hconj)
    have hb₁ : h₁.b = (1 - (h₁.u : R)) * y := hh₁.1
    have hb₂ : h₂.b = (1 - (h₂.u : R)) * y := hh₂.1
    exact RingAffine.ext hu (by rw [hb₁, hb₂, hu])
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let w : Rˣ := α * v * β⁻¹
    have hw_conj : α⁻¹ * w * β = v := by simp [w, mul_assoc]
    refine ⟨⟨w, (1 - (w : R)) * y⟩, ?_, hw_conj⟩
    simp only [Finset.mem_filter, mem_ringAffineSubgroupFinset_iff]
    refine ⟨rfl, (hmem_iff w).mpr ?_⟩
    rw [hw_conj]
    exact hv

/-! ### Alternating Matrix-Derangement Bounds, `φ_m(q) > 1/4`, and Odd-`n` Ceiling Separation -/

/-- The `q`-Pochhammer denominator `∏_{j=1}^k (q^j - 1)` in `ℚ`. -/
def qPoch (q : ℚ) (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)

/-- The `k`-th alternating matrix-derangement term `1 / ∏_{j=1}^k (q^j - 1)`. -/
def derTerm (q : ℚ) (k : ℕ) : ℚ :=
  1 / qPoch q k

/-- The matrix derangement density `η(M_m(F_q)) = ∑_{k=0}^m (-1)^k / ∏_{j=1}^k (q^j - 1)`. -/
def derSum (m : ℕ) (q : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * derTerm q k

/-- The `GL_m(F_q)` density factor `φ_m(q) = ∏_{j=1}^m (1 - q^{-j})`. -/
def phi (m : ℕ) (q : ℚ) : ℚ :=
  ∏ j ∈ Finset.range m, (1 - 1 / q ^ (j + 1))

lemma qPoch_pos {q : ℚ} (hq : 2 ≤ q) (k : ℕ) : 0 < qPoch q k := by
  unfold qPoch
  refine Finset.prod_pos fun j _ ↦ ?_
  have h1 : (2 : ℚ) ≤ q ^ (j + 1) := by
    calc
      (2 : ℚ) ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  linarith

lemma derTerm_succ_le {q : ℚ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k ∨ 3 ≤ q) :
    0 ≤ derTerm q (k + 1) ∧ derTerm q (k + 1) ≤ derTerm q k := by
  have hp : 0 < qPoch q k := qPoch_pos hq k
  have hfac : 1 ≤ q ^ (k + 1) - 1 := by
    rcases hk with hk | hq3
    · have h2 : (4 : ℚ) ≤ q ^ (k + 1) := by
        calc
          (4 : ℚ) = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
          _ ≤ q ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    · have h3 : (3 : ℚ) ≤ q ^ (k + 1) := by
        calc
          (3 : ℚ) ≤ q := hq3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
  have hp' : 0 < qPoch q (k + 1) := qPoch_pos hq (k + 1)
  refine ⟨by unfold derTerm; positivity, ?_⟩
  unfold derTerm qPoch
  rw [Finset.prod_range_succ]
  have hle : (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) ≤
      (∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)) * (q ^ (k + 1) - 1) :=
    le_mul_of_one_le_right hp.le hfac
  exact one_div_le_one_div_of_le hp hle

/-- General lower bound for an alternating partial sum starting from an odd index `k₀`. -/
lemma alternating_sum_ge_odd {a : ℕ → ℚ} {k₀ : ℕ} (hodd : Odd k₀)
    (hdec : ∀ k, k₀ ≤ k → 0 ≤ a (k + 1) ∧ a (k + 1) ≤ a k) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (k₀ + 1), (-1 : ℚ) ^ k * a k ≤
      ∑ k ∈ Finset.range (k₀ + n + 1), (-1 : ℚ) ^ k * a k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [show k₀ + 1 + 1 = (k₀ + 1) + 1 by omega]
      conv_rhs => rw [Finset.sum_range_succ]
      have heven : Even (k₀ + 1) := hodd.add_one
      rw [heven.neg_one_pow, one_mul]
      linarith [(hdec k₀ le_rfl).1]
    | d + 2 =>
      have hprev := ih d (by omega)
      rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · -- `d = 2 * r`, so `k₀ + d + 1` is even and `k₀ + d + 2` is odd
        have hev : Even (k₀ + (r + r) + 1) := by
          rcases hodd with ⟨j, rfl⟩
          exact ⟨j + r + 1, by omega⟩
        have hod : Odd (k₀ + (r + r) + 2) := by
          rcases hodd with ⟨j, rfl⟩
          exact ⟨j + r + 1, by omega⟩
        rw [show k₀ + (r + r + 2) + 1 = (k₀ + (r + r) + 2) + 1 by omega]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [hev.neg_one_pow, hod.neg_one_pow]
        have hstep := (hdec (k₀ + (r + r) + 1) (by omega)).2
        linarith
      · -- `d = 2 * r + 1`, so `k₀ + (d + 2) = k₀ + 2 * (r + 1) + 1`
        have hprev2 := ih (2 * r + 2) (by omega)
        have hev : Even (k₀ + (2 * r + 1 + 2)) := by
          rcases hodd with ⟨j, rfl⟩
          exact ⟨j + r + 2, by omega⟩
        rw [show k₀ + (2 * r + 1 + 2) + 1 = (k₀ + (2 * r + 2) + 1) + 1 by omega]
        conv_rhs => rw [Finset.sum_range_succ]
        rw [show k₀ + (2 * r + 2) + 1 = k₀ + (2 * r + 1 + 2) by omega,
          hev.neg_one_pow, one_mul]
        have hnn := (hdec (k₀ + 2 * r + 2) (by omega)).1
        rw [show k₀ + 2 * r + 2 + 1 = k₀ + (2 * r + 1 + 2) by omega] at hnn
        rw [show k₀ + (2 * r + 2) + 1 = k₀ + (2 * r + 1 + 2) by omega] at hprev2
        linarith

/-- **Lemma 1.3(2) (Matrix derangement bound at `q = 2`, `derSum_ge_two_sevenths`):**
For all `m ≥ 2`, `derSum m 2 ≥ 2 / 7`, with exact equality `derSum 3 2 = 2 / 7`. -/
theorem derSum_ge_two_sevenths :
    derSum 3 2 = 2 / 7 ∧ ∀ m : ℕ, 2 ≤ m → (2 / 7 : ℚ) ≤ derSum m 2 := by
  have h3 : derSum 3 2 = 2 / 7 := by
    norm_num [derSum, derTerm, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]
  refine ⟨h3, fun m hm ↦ ?_⟩
  by_cases hm2 : m = 2
  · subst hm2
    norm_num [derSum, derTerm, qPoch, Finset.sum_range_succ, Finset.prod_range_succ]
  · have hm3 : 3 ≤ m := by omega
    have hbound := alternating_sum_ge_odd (a := derTerm 2) (k₀ := 3) ⟨1, rfl⟩
      (fun k hk ↦ derTerm_succ_le (by norm_num) (Or.inl (by omega))) (m - 3)
    rw [show 3 + (m - 3) + 1 = m + 1 by omega] at hbound
    change derSum 3 2 ≤ derSum m 2 at hbound
    linarith

/-- **Lemma 1.3(2) (Matrix derangement bound for `q ≥ 3`, `derSum_ge_of_ge_three`):**
For all `m ≥ 1` and `q ≥ 3`, `derSum m q ≥ (q - 2) / (q - 1) ≥ 1 / 2`. -/
theorem derSum_ge_of_ge_three (m : ℕ) (hm : 1 ≤ m) {q : ℚ} (hq : 3 ≤ q) :
    (1 / 2 : ℚ) ≤ (q - 2) / (q - 1) ∧ (q - 2) / (q - 1) ≤ derSum m q := by
  have hq1 : (0 : ℚ) < q - 1 := by linarith
  have hhalf : (1 / 2 : ℚ) ≤ (q - 2) / (q - 1) := by
    rw [div_le_div_iff₀ (by norm_num) hq1]
    linarith
  have h1 : derSum 1 q = (q - 2) / (q - 1) := by
    simp only [derSum, derTerm, qPoch, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul, div_one,
      zero_add, neg_one_mul]
    have hne : q - 1 ≠ 0 := ne_of_gt hq1
    field_simp
    ring
  have hbound := alternating_sum_ge_odd (a := derTerm q) (k₀ := 1) ⟨0, rfl⟩
    (fun k _ ↦ derTerm_succ_le (by linarith) (Or.inr hq)) (m - 1)
  rw [show 1 + (m - 1) + 1 = m + 1 by omega] at hbound
  change derSum 1 q ≤ derSum m q at hbound
  exact ⟨hhalf, by linarith⟩

/-- Helper telescoping product bound for `∏_{j=0}^{k-1} (1 - 1 / 2^(j + 3)) ≥ 3/4 + 1 / 2^(k + 2)`. -/
lemma tail_phi2_ge (k : ℕ) :
    (3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 2) ≤ ∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 3)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hfac : (0 : ℚ) ≤ 1 - 1 / (2 : ℚ) ^ (k + 3) := by
      have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ (k + 3) := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hpow
    have hmul : ((3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 2)) * (1 - 1 / (2 : ℚ) ^ (k + 3)) ≤
        (∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 3))) * (1 - 1 / (2 : ℚ) ^ (k + 3)) :=
      mul_le_mul_of_nonneg_right ih hfac
    have hpow_le : (1 / 2 : ℚ) ^ (k + 2) ≤ 1 / 4 := by
      calc
        (1 / 2 : ℚ) ^ (k + 2) ≤ (1 / 2 : ℚ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hrew : (1 / (2 : ℚ) ^ (k + 3)) = (1 / 2 : ℚ) ^ (k + 3) := by
      rw [one_div, one_div, inv_pow]
    have hstep : (3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 3) ≤
        ((3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 2)) * (1 - 1 / (2 : ℚ) ^ (k + 3)) := by
      rw [hrew]
      have hpow_split : (1 / 2 : ℚ) ^ (k + 2) = 2 * (1 / 2 : ℚ) ^ (k + 3) := by
        rw [pow_succ]; ring
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + 3) := by positivity
      have hdiff : ((3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 2)) * (1 - (1 / 2 : ℚ) ^ (k + 3)) -
          ((3 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 3)) =
          ((1 / 4 : ℚ) - (1 / 2 : ℚ) ^ (k + 2)) * (1 / 2 : ℚ) ^ (k + 3) := by
        rw [hpow_split]; ring
      nlinarith
    linarith

/-- **Lemma 1.3(2) (`phi_gt_quarter`):** For all `m ≥ 1` and `q ≥ 2`, `φ_m(q) > 9 / 32 > 1 / 4`. -/
theorem phi_gt_quarter (m : ℕ) (hm : 1 ≤ m) {q : ℚ} (hq : 2 ≤ q) :
    (9 / 32 : ℚ) < phi m q ∧ (1 / 4 : ℚ) < phi m q := by
  have hmono : phi m 2 ≤ phi m q := by
    have hstep : ∀ n : ℕ, 0 ≤ phi n 2 ∧ phi n 2 ≤ phi n q := by
      intro n
      induction n with
      | zero => simp [phi]
      | succ n ih =>
        unfold phi at ih ⊢
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have h1 : (0 : ℚ) ≤ 1 - 1 / (2 : ℚ) ^ (n + 1) := by
          have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          rw [sub_nonneg, div_le_one (by positivity)]
          exact hpow
        have h2 : 1 - 1 / (2 : ℚ) ^ (n + 1) ≤ 1 - 1 / q ^ (n + 1) := by
          have hpow : (2 : ℚ) ^ (n + 1) ≤ q ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hq (n + 1)
          linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n + 1)) hpow]
        exact ⟨mul_nonneg ih.1 h1, mul_le_mul ih.2 h2 h1 (ih.1.trans ih.2)⟩
    exact (hstep m).2
  have hphi2 : (9 / 32 : ℚ) < phi m 2 := by
    match m with
    | 0 => omega
    | 1 => norm_num [phi]
    | k + 2 =>
      unfold phi
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have hhead : (1 - 1 / (2 : ℚ) ^ (0 + 1)) * (1 - 1 / (2 : ℚ) ^ (0 + 1 + 1)) = 3 / 8 := by
        norm_num
      have hshift : (∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 1 + 1 + 1))) =
          ∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 3)) := rfl
      rw [hshift]
      have htail := tail_phi2_ge k
      have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (k + 2) := by positivity
      have hprod_eq : (∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 3))) *
          (1 - 1 / (2 : ℚ) ^ (0 + 1 + 1)) * (1 - 1 / (2 : ℚ) ^ (0 + 1)) =
          (3 / 8 : ℚ) * (∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (j + 3))) := by ring
      rw [hprod_eq]
      linarith
  exact ⟨lt_of_lt_of_le hphi2 hmono, by linarith⟩

/-- **Theorem 1(3) (Odd-`n` Abelian-Ceiling Separation, `odd_n_ceiling_separation`):**
For every `m ≥ 2` and `q ≥ 2` with `(m, q) ≠ (2, 2)`, `φ_m(q)^2 * q^(m^2 - m - 1) > 1`,
whereas at `(m, q) = (2, 2)` it equals `9 / 32 < 1`. -/
theorem odd_n_ceiling_separation :
    (∀ m q : ℕ, 2 ≤ m → 2 ≤ q → ¬(m = 2 ∧ q = 2) →
      (1 : ℚ) < phi m q ^ 2 * (q : ℚ) ^ (m ^ 2 - m - 1)) ∧
    phi 2 2 ^ 2 * (2 : ℚ) ^ (2 ^ 2 - 2 - 1) = 9 / 32 ∧
    phi 2 2 ^ 2 * (2 : ℚ) ^ (2 ^ 2 - 2 - 1) < 1 := by
  have h22 : phi 2 2 ^ 2 * (2 : ℚ) ^ (2 ^ 2 - 2 - 1) = 9 / 32 := by
    norm_num [phi, Finset.prod_range_succ]
  refine ⟨fun m q hm hq hne ↦ ?_, h22, by rw [h22]; norm_num⟩
  by_cases hm2 : m = 2
  · subst hm2
    have hq3 : 3 ≤ q := by omega
    have hq3' : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
    have hphi2 : phi 2 (q : ℚ) = (1 - 1 / (q : ℚ)) * (1 - 1 / (q : ℚ) ^ 2) := by
      simp [phi, Finset.prod_range_succ]
    have h1 : (2 / 3 : ℚ) ≤ 1 - 1 / (q : ℚ) := by
      have : 1 / (q : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3'
      linarith
    have h2 : (8 / 9 : ℚ) ≤ 1 - 1 / (q : ℚ) ^ 2 := by
      have hsq : (9 : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith
      have : 1 / (q : ℚ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    have hprod : (16 / 27 : ℚ) ≤ phi 2 (q : ℚ) := by
      rw [hphi2]
      nlinarith
    have hexp : 2 ^ 2 - 2 - 1 = 1 := by norm_num
    rw [hexp, pow_one]
    nlinarith
  · have hm3 : 3 ≤ m := by omega
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hphi : (1 / 4 : ℚ) < phi m (q : ℚ) := (phi_gt_quarter m (by omega) hq2).2
    have hexp : 5 ≤ m ^ 2 - m - 1 := by
      have hm_sq : m + 6 ≤ m ^ 2 := by nlinarith
      omega
    have hqpow : (32 : ℚ) ≤ (q : ℚ) ^ (m ^ 2 - m - 1) := by
      calc
        (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
        _ ≤ (2 : ℚ) ^ (m ^ 2 - m - 1) := pow_le_pow_right₀ (by norm_num) hexp
        _ ≤ (q : ℚ) ^ (m ^ 2 - m - 1) := pow_le_pow_left₀ (by norm_num) hq2 _
    have hsq : (1 / 16 : ℚ) < phi m (q : ℚ) ^ 2 := by nlinarith
    nlinarith

/-! ### Exact Affine-Line Rook's-Graph Formula for `K(F_q)` (Section 7 / Theorem 1 Certificates) -/

/-- Affine action of `K(R) = RingAffine R` on `R`: `(u, b) · x = u * x + b`. -/
def ringAffineAct {R : Type*} [Ring R] (g : RingAffine R) (x : R) : R :=
  (g.u : R) * x + g.b

lemma mem_leftCoset_ringAffineSubgroup_iff {R : Type*} [Ring R] [DecidableEq R] [Fintype Rˣ]
    (κ : RingAffine R) (x : R) (g : RingAffine R) :
    g ∈ Finset.image (κ * ·) (ringAffineSubgroupFinset x) ↔
      ringAffineAct g x = ringAffineAct κ x := by
  simp only [Finset.mem_image, mem_ringAffineSubgroupFinset_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    change ((κ.u * h.u : Rˣ) : R) * x + (κ.b + (κ.u : R) * h.b) = (κ.u : R) * x + κ.b
    change h.b = (1 - (h.u : R)) * x at hh
    rw [hh, Units.val_mul, sub_mul, one_mul, mul_sub, ← mul_assoc]
    abel
  · intro hact
    refine ⟨κ⁻¹ * g, ?_, by group⟩
    change -((κ.u⁻¹ : Rˣ) : R) * κ.b + ((κ.u⁻¹ : Rˣ) : R) * g.b =
      (1 - ((κ.u⁻¹ * g.u : Rˣ) : R)) * x
    have hdiff : g.b - κ.b = ((κ.u : R) - (g.u : R)) * x := by
      unfold ringAffineAct at hact
      rw [sub_mul]
      calc
        g.b - κ.b = ((g.u : R) * x + g.b) - (g.u : R) * x - κ.b := by abel
        _ = ((κ.u : R) * x + κ.b) - (g.u : R) * x - κ.b := by rw [hact]
        _ = (κ.u : R) * x - (g.u : R) * x := by abel
    calc
      -((κ.u⁻¹ : Rˣ) : R) * κ.b + ((κ.u⁻¹ : Rˣ) : R) * g.b =
          ((κ.u⁻¹ : Rˣ) : R) * (g.b - κ.b) := by rw [mul_sub, neg_mul]; abel
      _ = ((κ.u⁻¹ : Rˣ) : R) * (((κ.u : R) - (g.u : R)) * x) := by rw [hdiff]
      _ = (((κ.u⁻¹ : Rˣ) : R) * (κ.u : R) - ((κ.u⁻¹ : Rˣ) : R) * (g.u : R)) * x := by
        rw [← mul_assoc, mul_sub]
      _ = (1 - ((κ.u⁻¹ * g.u : Rˣ) : R)) * x := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, ← Units.val_mul]

/-- **Rook's-graph disjointness characterization (`ringAffine_cosets_disjoint_iff`):**
Over any finite field `F`, two translates `κ₁ H_{x₁}` and `κ₂ H_{x₂}` in `K(F)` are disjoint if
and only if `(x₁, κ₁·x₁)` and `(x₂, κ₂·x₂)` lie on the same vertical or horizontal line in `F × F`
and are distinct. -/
theorem ringAffine_cosets_disjoint_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (κ₁ κ₂ : RingAffine F) (x₁ x₂ : F) :
    Disjoint (Finset.image (κ₁ * ·) (ringAffineSubgroupFinset x₁))
        (Finset.image (κ₂ * ·) (ringAffineSubgroupFinset x₂)) ↔
      (x₁ = x₂ ∧ ringAffineAct κ₁ x₁ ≠ ringAffineAct κ₂ x₂) ∨
        (x₁ ≠ x₂ ∧ ringAffineAct κ₁ x₁ = ringAffineAct κ₂ x₂) := by
  rw [Finset.disjoint_left]
  simp only [mem_leftCoset_ringAffineSubgroup_iff]
  set y₁ := ringAffineAct κ₁ x₁
  set y₂ := ringAffineAct κ₂ x₂
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro hdisj hy
      exact hdisj (a := κ₁) rfl hy
    · intro hne g hg₁ hg₂
      exact hne (hg₁.symm.trans hg₂)
  · simp only [hx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro hdisj
      by_contra hne
      have hsub_x : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hsub_y : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
      let u : Fˣ := Units.mk0 ((y₁ - y₂) / (x₁ - x₂)) (div_ne_zero hsub_y hsub_x)
      let g : RingAffine F := ⟨u, y₁ - (u : F) * x₁⟩
      have hg₁ : ringAffineAct g x₁ = y₁ := by simp [ringAffineAct, g]
      have hg₂ : ringAffineAct g x₂ = y₂ := by
        simp only [ringAffineAct, g, u, Units.val_mk0]
        field_simp [hsub_x]
        ring
      exact hdisj hg₁ hg₂
    · intro hy g hg₁ hg₂
      have hsub : (g.u : F) * (x₁ - x₂) = 0 := by
        unfold ringAffineAct at hg₁ hg₂
        rw [mul_sub]
        linear_combination hg₁ - hg₂ + hy
      rcases mul_eq_zero.mp hsub with hu | hdx
      · exact g.u.ne_zero hu
      · exact hx (sub_eq_zero.mp hdx)

/-- Exact fiber size of `κ ↦ ringAffineAct κ x` in `K(F)`: `|Fˣ| = q - 1` for every `(x, y)`. -/
lemma ringAffine_act_fiber_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    (Finset.univ.filter fun κ : RingAffine F ↦ ringAffineAct κ x = y).card = Fintype.card Fˣ := by
  have himg : (Finset.univ.filter fun κ : RingAffine F ↦ ringAffineAct κ x = y) =
      Finset.univ.image fun u : Fˣ ↦ ⟨u, y - (u : F) * x⟩ := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨κ.u, RingAffine.ext rfl ?_⟩
      unfold ringAffineAct at h
      linear_combination -h
    · rintro ⟨u, rfl⟩
      simp [ringAffineAct]
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg RingAffine.u h), Finset.card_univ]

/-- Number of injective functions `Fin m → α` equals `(Fintype.card α).descFactorial m`. -/
lemma card_fin_injective {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) :
    (Finset.univ.filter fun f : Fin m → α ↦ Function.Injective f).card =
      (Fintype.card α).descFactorial m := by
  rw [← Fintype.card_subtype]
  have heq : Fintype.card {f : Fin m → α // Function.Injective f} = Fintype.card (Fin m ↪ α) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun f ↦ ⟨f.1, f.2⟩
        invFun := fun f ↦ ⟨f.1, f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Exact Rook's-graph pairwise-disjoint tuple count in `F × F` for `m ≥ 2`: `2 * q * (q)_m`. -/
lemma rooks_graph_disjoint_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 2 ≤ m) :
    (Finset.univ.filter fun pts : Fin m → F × F ↦
        Pairwise fun i j ↦
          ((pts i).1 = (pts j).1 ∧ (pts i).2 ≠ (pts j).2) ∨
          ((pts i).1 ≠ (pts j).1 ∧ (pts i).2 = (pts j).2)).card =
      2 * Fintype.card F * (Fintype.card F).descFactorial m := by
  let V : Finset (Fin m → F × F) :=
    Finset.univ.filter fun pts ↦
      (∀ i j, (pts i).1 = (pts j).1) ∧ Function.Injective fun i ↦ (pts i).2
  let H : Finset (Fin m → F × F) :=
    Finset.univ.filter fun pts ↦
      (∀ i j, (pts i).2 = (pts j).2) ∧ Function.Injective fun i ↦ (pts i).1
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  have hunion : (Finset.univ.filter fun pts : Fin m → F × F ↦
      Pairwise fun i j ↦
        ((pts i).1 = (pts j).1 ∧ (pts i).2 ≠ (pts j).2) ∨
        ((pts i).1 ≠ (pts j).1 ∧ (pts i).2 = (pts j).2)) = V ∪ H := by
    ext pts
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, V, H]
    constructor
    · intro hpair
      rcases hpair hi01 with ⟨hx01, hy01⟩ | ⟨hx01, hy01⟩
      · left
        have hall_x : ∀ k : Fin m, (pts k).1 = (pts i0).1 := by
          intro k
          by_cases hk0 : k = i0
          · subst hk0; rfl
          · rcases hpair hk0 with ⟨hx, _⟩ | ⟨_, hy⟩
            · exact hx
            · by_cases hk1 : k = i1
              · subst hk1; exact (hy01 hy.symm).elim
              · rcases hpair hk1 with ⟨hxk1, _⟩ | ⟨_, hyk1⟩
                · exact hxk1.trans hx01.symm
                · exact (hy01 (hy.symm.trans hyk1)).elim
        refine ⟨fun i j ↦ (hall_x i).trans (hall_x j).symm, fun i j hij ↦ ?_⟩
        by_contra hne
        rcases hpair hne with ⟨_, hyne⟩ | ⟨hxne, _⟩
        · exact hyne hij
        · exact hxne ((hall_x i).trans (hall_x j).symm)
      · right
        have hall_y : ∀ k : Fin m, (pts k).2 = (pts i0).2 := by
          intro k
          by_cases hk0 : k = i0
          · subst hk0; rfl
          · rcases hpair hk0 with ⟨hx, _⟩ | ⟨_, hy⟩
            · by_cases hk1 : k = i1
              · subst hk1; exact (hx01 hx.symm).elim
              · rcases hpair hk1 with ⟨hxk1, _⟩ | ⟨_, hyk1⟩
                · exact (hx01 (hx.symm.trans hxk1)).elim
                · exact hyk1.trans hy01.symm
            · exact hy
        refine ⟨fun i j ↦ (hall_y i).trans (hall_y j).symm, fun i j hij ↦ ?_⟩
        by_contra hne
        rcases hpair hne with ⟨_, hyne⟩ | ⟨hxne, _⟩
        · exact hyne ((hall_y i).trans (hall_y j).symm)
        · exact hxne hij
    · rintro (⟨hx, hinj⟩ | ⟨hy, hinj⟩)
      · intro i j hij
        exact Or.inl ⟨hx i j, fun h ↦ hij (hinj h)⟩
      · intro i j hij
        exact Or.inr ⟨fun h ↦ hij (hinj h), hy i j⟩
  have hdisj : Disjoint V H := by
    rw [Finset.disjoint_left]
    intro pts hV hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, H] at hV hH
    exact hi01 (hH.2 (hV.1 i0 i1))
  have hV_card : V.card = Fintype.card F * (Fintype.card F).descFactorial m := by
    rw [← card_fin_injective (α := F) m, ← Finset.card_univ (α := F), ← Finset.card_product]
    refine Finset.card_bij (fun pts _ ↦ ((pts i0).1, fun i ↦ (pts i).2)) ?_ ?_ ?_
    · intro pts hpts
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hpts
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpts.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      ext i
      · exact (hp₁.1 i i0).trans (hfst.trans (hp₂.1 i0 i))
      · exact congrFun hsnd i
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      refine ⟨fun i ↦ (p.1, p.2 i), ?_, Prod.ext rfl rfl⟩
      simp [V, hp]
  have hH_card : H.card = Fintype.card F * (Fintype.card F).descFactorial m := by
    rw [← card_fin_injective (α := F) m, ← Finset.card_univ (α := F), ← Finset.card_product]
    refine Finset.card_bij (fun pts _ ↦ ((pts i0).2, fun i ↦ (pts i).1)) ?_ ?_ ?_
    · intro pts hpts
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hpts
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpts.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      ext i
      · exact congrFun hsnd i
      · exact (hp₁.1 i i0).trans (hfst.trans (hp₂.1 i0 i))
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      refine ⟨fun i ↦ (p.2 i, p.1), ?_, Prod.ext rfl rfl⟩
      simp [H, hp]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hV_card, hH_card]
  ring

/-- **Section 7 / Theorem 1 Exact Affine-Line Rook's-Graph Formula (`ringAffine_rooks_graph_prob`):**
Over any finite field `F` of cardinality `q = Fintype.card F`, the exact probability `p_m` that `m`
independent uniform translates `κ_i H_{x_i}` inside `K(F)` are pairwise disjoint satisfies
`p_0 = 1`, `p_1 = 1`, and `p_m = 2 * (q)_m / q^(2m - 1)` for every `m ≥ 2` (in particular for
`2 ≤ m ≤ q`, and `0` for `m > q`). -/
theorem ringAffine_rooks_graph_prob {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    let q := Fintype.card F
    let good := (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦
      Pairwise fun i j ↦
        Disjoint (Finset.image (p.1 i * ·) (ringAffineSubgroupFinset (p.2 i)))
                 (Finset.image (p.1 j * ·) (ringAffineSubgroupFinset (p.2 j)))).card
    let total := Fintype.card ((Fin m → RingAffine F) × (Fin m → F))
    (m = 0 → (good : ℚ) / (total : ℚ) = 1) ∧
    (m = 1 → (good : ℚ) / (total : ℚ) = 1) ∧
    (2 ≤ m → (good : ℚ) / (total : ℚ) =
      2 * (q.descFactorial m : ℚ) / (q : ℚ) ^ (2 * m - 1)) := by
  intro q good total
  have hq_pos : 0 < q := Fintype.card_pos
  have hu_pos : 0 < Fintype.card Fˣ := Fintype.card_pos
  have htotal : total = (Fintype.card Fˣ * q * q) ^ m := by
    simp only [total, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ringAffine_card, q]
    rw [← mul_pow]
  have htotal_ne : (total : ℚ) ≠ 0 := by
    rw [htotal]
    positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hm0
    subst hm0
    have hgood : good = total := by
      have hfilt : (Finset.univ.filter fun p : (Fin 0 → RingAffine F) × (Fin 0 → F) ↦
          Pairwise fun i j ↦
            Disjoint (Finset.image (p.1 i * ·) (ringAffineSubgroupFinset (p.2 i)))
                     (Finset.image (p.1 j * ·) (ringAffineSubgroupFinset (p.2 j)))) = Finset.univ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i; exact i.elim0
      simp only [good, hfilt, Finset.card_univ, total]
    rw [hgood, div_self htotal_ne]
  · intro hm1
    subst hm1
    have hgood : good = total := by
      have hfilt : (Finset.univ.filter fun p : (Fin 1 → RingAffine F) × (Fin 1 → F) ↦
          Pairwise fun i j ↦
            Disjoint (Finset.image (p.1 i * ·) (ringAffineSubgroupFinset (p.2 i)))
                     (Finset.image (p.1 j * ·) (ringAffineSubgroupFinset (p.2 j)))) = Finset.univ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      simp only [good, hfilt, Finset.card_univ, total]
    rw [hgood, div_self htotal_ne]
  · intro hm2
    let rookGood : Finset (Fin m → F × F) :=
      Finset.univ.filter fun pts ↦
        Pairwise fun i j ↦
          ((pts i).1 = (pts j).1 ∧ (pts i).2 ≠ (pts j).2) ∨
          ((pts i).1 ≠ (pts j).1 ∧ (pts i).2 = (pts j).2)
    let proj : (Fin m → RingAffine F) × (Fin m → F) → (Fin m → F × F) :=
      fun p i ↦ (p.2 i, ringAffineAct (p.1 i) (p.2 i))
    have hgood_eq : good = ∑ pts ∈ rookGood,
        (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦ proj p = pts).card := by
      have hmem : ∀ p : (Fin m → RingAffine F) × (Fin m → F),
          (Pairwise fun i j ↦
            Disjoint (Finset.image (p.1 i * ·) (ringAffineSubgroupFinset (p.2 i)))
                     (Finset.image (p.1 j * ·) (ringAffineSubgroupFinset (p.2 j)))) ↔
          proj p ∈ rookGood := by
        intro p
        simp only [rookGood, Finset.mem_filter, Finset.mem_univ, true_and, proj]
        constructor <;> intro h i j hij
        · exact (ringAffine_cosets_disjoint_iff (p.1 i) (p.1 j) (p.2 i) (p.2 j)).mp (h hij)
        · exact (ringAffine_cosets_disjoint_iff (p.1 i) (p.1 j) (p.2 i) (p.2 j)).mpr (h hij)
      have hpart : (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦
          proj p ∈ rookGood) =
          rookGood.biUnion fun pts ↦
            Finset.univ.filter fun p ↦ proj p = pts := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hp ↦ ⟨proj p, hp, rfl⟩, fun ⟨_, hpts, heq⟩ ↦ heq ▸ hpts⟩
      have hfilt_eq : (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦
          Pairwise fun i j ↦
            Disjoint (Finset.image (p.1 i * ·) (ringAffineSubgroupFinset (p.2 i)))
                     (Finset.image (p.1 j * ·) (ringAffineSubgroupFinset (p.2 j)))) =
          Finset.univ.filter fun p ↦ proj p ∈ rookGood := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
      change (Finset.univ.filter _).card = _
      rw [hfilt_eq, hpart, Finset.card_biUnion]
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
    have hfiber : ∀ pts : Fin m → F × F,
        (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦ proj p = pts).card =
          Fintype.card Fˣ ^ m := by
      intro pts
      have hbij : (Finset.univ.filter fun p : (Fin m → RingAffine F) × (Fin m → F) ↦
            proj p = pts).card =
          (Fintype.piFinset fun i : Fin m ↦
            Finset.univ.filter fun κ : RingAffine F ↦ ringAffineAct κ (pts i).1 = (pts i).2).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Fintype.mem_piFinset]
          intro i
          have hi := congrFun hp i
          have h1 : p.2 i = (pts i).1 := congrArg Prod.fst hi
          have h2 : ringAffineAct (p.1 i) (p.2 i) = (pts i).2 := congrArg Prod.snd hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← h1, h2]
        · intro p₁ hp₁ p₂ hp₂ h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          refine Prod.ext h1 ?_
          ext i
          have h1i := congrArg Prod.fst (congrFun hp₁ i)
          have h2i := congrArg Prod.fst (congrFun hp₂ i)
          exact h1i.trans h2i.symm
        · intro κ hκ
          rw [Fintype.mem_piFinset] at hκ
          refine ⟨(κ, fun i ↦ (pts i).1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          · rfl
          · exact (Finset.mem_filter.mp (hκ i)).2
      rw [hbij, Fintype.card_piFinset]
      simp_rw [ringAffine_act_fiber_card]
      simp
    rw [hgood_eq]
    simp_rw [hfiber]
    rw [Finset.sum_const, smul_eq_mul, rooks_graph_disjoint_card hm2, htotal]
    have hexp : 2 * m = (2 * m - 1) + 1 := by omega
    have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hu_ne : (Fintype.card Fˣ : ℚ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    push_cast
    rw [mul_pow, mul_pow, mul_assoc ((Fintype.card Fˣ : ℚ) ^ m),
      show (q : ℚ) ^ m * (q : ℚ) ^ m = (q : ℚ) ^ (2 * m) by rw [← pow_add, two_mul]]
    conv_lhs => rw [hexp, pow_succ]
    change (2 : ℚ) * (q : ℚ) * (q.descFactorial m : ℚ) * (Fintype.card Fˣ : ℚ) ^ m /
      ((Fintype.card Fˣ : ℚ) ^ m * ((q : ℚ) ^ (2 * m - 1) * (q : ℚ))) =
      2 * (q.descFactorial m : ℚ) / (q : ℚ) ^ (2 * m - 1)
    have hqpow_ne : (q : ℚ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hq_ne
    have hupow_ne : (Fintype.card Fˣ : ℚ) ^ m ≠ 0 := pow_ne_zero _ hu_ne
    rw [div_eq_div_iff (mul_ne_zero hupow_ne (mul_ne_zero hqpow_ne hq_ne)) hqpow_ne]
    ring

/-! ## Suite B: Gowers Spectral Obstruction, `SL_k(F)` Parabolic Orbit Bound & Cyclic/Determinant Quotient Separation -/

/-- Rational inner product `⟨f, g⟩ = ∑_{x ∈ G} f(x) g(x)` on `G → ℚ`. -/
def groupInner {G : Type*} [Fintype G] (f g : G → ℚ) : ℚ :=
  ∑ x : G, f x * g x

/-- Indicator function `1_A : G → ℚ`. -/
def indFn {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℚ :=
  if x ∈ A then 1 else 0

/-- Mean-zero centered indicator `f_A(x) = 1_A(x) - |A| / |G|`. -/
def centeredInd {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) (x : G) : ℚ :=
  indFn A x - (A.card : ℚ) / (Fintype.card G : ℚ)

/-- Standard basis vector `δ_a : G → ℚ`. -/
def basisVec {G : Type*} [DecidableEq G] (a x : G) : ℚ :=
  if x = a then 1 else 0

/-- Left-convolution operator `(T_S f)(x) = ∑_{s ∈ S} f(s⁻¹ * x)` on `G → ℚ`. -/
def leftConv {G : Type*} [Group G] (S : Finset G) (f : G → ℚ) (x : G) : ℚ :=
  ∑ s ∈ S, f (s⁻¹ * x)

/-- Separated relative key set `S = G \ (D₂ * D₁⁻¹)` for two subsets `D₁, D₂ ⊆ G`. -/
def sepKeySet2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (D₁ D₂ : Finset G) : Finset G :=
  Finset.univ \ (D₂ * D₁⁻¹)

/-- Two-way separated key fraction `α₂(D₁, D₂) = |G \ (D₂ * D₁⁻¹)| / |G|`. -/
def alpha2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (D₁ D₂ : Finset G) : ℚ :=
  ((sepKeySet2 D₁ D₂).card : ℚ) / (Fintype.card G : ℚ)

/-- **Theorem 2(1)(a) (Operator orthogonality & trace identity, `leftConv_orthogonal_and_trace`):**
Over every finite group `G` of order `N` and subsets `D₁, D₂ ⊆ G` with `S = G \ (D₂ * D₁⁻¹)`:
1. `⟨T_S 1_{D₁}, 1_{D₂}⟩ = 0`,
2. `⟨T_S f_{D₁}, f_{D₂}⟩ = -(|S| * |D₁| * |D₂|) / N`,
3. `⟨f_{D_a}, f_{D_a}⟩ = |D_a| * (1 - |D_a| / N)`,
4. `∑_{x ∈ G} ‖T_S δ_x‖² - |S|² = |S| * (N - |S|)`. -/
theorem leftConv_orthogonal_and_trace {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D₁ D₂ : Finset G) :
    let S := sepKeySet2 D₁ D₂
    let N : ℚ := Fintype.card G
    groupInner (leftConv S (indFn D₁)) (indFn D₂) = 0 ∧
    groupInner (leftConv S (centeredInd D₁)) (centeredInd D₂) =
      -((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ∧
    groupInner (centeredInd D₁) (centeredInd D₁) = (D₁.card : ℚ) * (1 - (D₁.card : ℚ) / N) ∧
    groupInner (centeredInd D₂) (centeredInd D₂) = (D₂.card : ℚ) * (1 - (D₂.card : ℚ) / N) ∧
    (∑ x : G, groupInner (leftConv S (basisVec x)) (leftConv S (basisVec x))) - (S.card : ℚ) ^ 2 =
      (S.card : ℚ) * (N - (S.card : ℚ)) := by
  intro S N
  have hN_ne : N ≠ 0 := by simp only [N]; exact_mod_cast Fintype.card_ne_zero (α := G)
  have hind_sum : ∀ A : Finset G, ∑ x : G, indFn A x = (A.card : ℚ) := by
    intro A
    simp [indFn]
  have hnorm_centered : ∀ A : Finset G,
      groupInner (centeredInd A) (centeredInd A) = (A.card : ℚ) * (1 - (A.card : ℚ) / N) := by
    intro A
    change ∑ x : G, (indFn A x - (A.card : ℚ) / N) * (indFn A x - (A.card : ℚ) / N) = _
    have hexp : ∀ x : G, (indFn A x - (A.card : ℚ) / N) * (indFn A x - (A.card : ℚ) / N) =
        indFn A x - 2 * ((A.card : ℚ) / N) * indFn A x + ((A.card : ℚ) / N) ^ 2 := by
      intro x
      unfold indFn
      split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hind_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (A.card : ℚ) - 2 * ((A.card : ℚ) / N) * (A.card : ℚ) + N * ((A.card : ℚ) / N) ^ 2 = _
    field_simp
    ring
  have horth : groupInner (leftConv S (indFn D₁)) (indFn D₂) = 0 := by
    unfold groupInner leftConv indFn
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx2 : x ∈ D₂
    · simp only [hx2, ↓reduceIte, mul_one]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hnot : s⁻¹ * x ∉ D₁ := by
        intro hx1
        have hmem : s ∈ D₂ * D₁⁻¹ := by
          rw [Finset.mem_mul]
          refine ⟨x, hx2, (s⁻¹ * x)⁻¹, Finset.mem_inv.mpr ⟨s⁻¹ * x, hx1, rfl⟩, ?_⟩
          group
        exact (Finset.mem_sdiff.mp hs).2 hmem
      simp [hnot]
    · simp [hx2]
  have hshift_sum : ∀ (f : G → ℚ) (s : G), ∑ x : G, f (s⁻¹ * x) = ∑ x : G, f x := by
    intro f s
    exact Equiv.sum_comp (Equiv.mulLeft s⁻¹) f
  have hconv_sum : ∀ f : G → ℚ, ∑ x : G, leftConv S f x = (S.card : ℚ) * ∑ x : G, f x := by
    intro f
    unfold leftConv
    rw [Finset.sum_comm]
    simp_rw [hshift_sum]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcentered_inner : groupInner (leftConv S (centeredInd D₁)) (centeredInd D₂) =
      -((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) := by
    have hT : ∀ x : G, leftConv S (centeredInd D₁) x =
        leftConv S (indFn D₁) x - (S.card : ℚ) * ((D₁.card : ℚ) / N) := by
      intro x
      unfold leftConv centeredInd
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold groupInner
    simp_rw [hT]
    change ∑ x : G, (leftConv S (indFn D₁) x - (S.card : ℚ) * ((D₁.card : ℚ) / N)) *
        (indFn D₂ x - (D₂.card : ℚ) / N) = _
    have hrew : ∀ x : G,
        (leftConv S (indFn D₁) x - (S.card : ℚ) * ((D₁.card : ℚ) / N)) *
          (indFn D₂ x - (D₂.card : ℚ) / N) =
        leftConv S (indFn D₁) x * indFn D₂ x -
        ((D₂.card : ℚ) / N) * leftConv S (indFn D₁) x -
        ((S.card : ℚ) * ((D₁.card : ℚ) / N)) * indFn D₂ x +
        (S.card : ℚ) * ((D₁.card : ℚ) / N) * ((D₂.card : ℚ) / N) := by
      intro x; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change groupInner (leftConv S (indFn D₁)) (indFn D₂) -
      ((D₂.card : ℚ) / N) * (∑ x : G, leftConv S (indFn D₁) x) -
      ((S.card : ℚ) * ((D₁.card : ℚ) / N)) * (∑ x : G, indFn D₂ x) +
      N * ((S.card : ℚ) * ((D₁.card : ℚ) / N) * ((D₂.card : ℚ) / N)) = _
    rw [horth, hconv_sum, hind_sum, hind_sum]
    field_simp
    ring
  have htrace :
      (∑ x : G, groupInner (leftConv S (basisVec x)) (leftConv S (basisVec x))) - (S.card : ℚ) ^ 2 =
        (S.card : ℚ) * (N - (S.card : ℚ)) := by
    have hbasis_eval : ∀ x y : G,
        leftConv S (basisVec x) y = if y * x⁻¹ ∈ S then 1 else 0 := by
      intro x y
      unfold leftConv basisVec
      have hcond : ∀ s : G, (s⁻¹ * y = x) ↔ (s = y * x⁻¹) := by
        intro s
        constructor <;> intro h
        · exact eq_mul_inv_iff_mul_eq.mpr (by rw [← h]; group)
        · rw [h]; group
      simp_rw [hcond]
      simp [Finset.sum_ite_eq']
    have hnorm_x : ∀ x : G,
        groupInner (leftConv S (basisVec x)) (leftConv S (basisVec x)) = (S.card : ℚ) := by
      intro x
      unfold groupInner
      simp_rw [hbasis_eval]
      have hsq : ∀ y : G, ((if y * x⁻¹ ∈ S then (1 : ℚ) else 0) *
          (if y * x⁻¹ ∈ S then (1 : ℚ) else 0)) = if y * x⁻¹ ∈ S then 1 else 0 := by
        intro y; split_ifs <;> norm_num
      simp_rw [hsq]
      change (∑ y : G, (fun z : G ↦ if z ∈ S then (1 : ℚ) else 0) (Equiv.mulRight x⁻¹ y)) = _
      rw [Equiv.sum_comp (Equiv.mulRight x⁻¹) (fun z : G ↦ if z ∈ S then (1 : ℚ) else 0)]
      simp
    simp_rw [hnorm_x]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (S.card : ℚ) - (S.card : ℚ) ^ 2 = _
    ring
  exact ⟨horth, hcentered_inner, hnorm_centered D₁, hnorm_centered D₂, htrace⟩

/-- **Theorem 2(1)(a) (Sharp Unbalanced Gowers Spectral Inequality, `sharp_gowers_spectral_ineq`):**
From the finite-group operator Cauchy-Schwarz bound and trace-multiplicity inequality
`D * λ_max^2 ≤ tr(T_S^* T_S) - λ_triv^2`, every pair of nonempty subsets `D₁, D₂ ⊆ G` satisfies
`α₂ * δ₁ * δ₂ ≤ (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D ≤ 1 / D`. -/
theorem sharp_gowers_spectral_ineq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D₁ D₂ : Finset G) (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty)
    {D lam : ℚ} (hD : 0 < D)
    (hcs : (groupInner (leftConv (sepKeySet2 D₁ D₂) (centeredInd D₁)) (centeredInd D₂)) ^ 2 ≤
      lam ^ 2 * groupInner (centeredInd D₁) (centeredInd D₁) *
        groupInner (centeredInd D₂) (centeredInd D₂))
    (htr : D * lam ^ 2 ≤
      (∑ x : G, groupInner (leftConv (sepKeySet2 D₁ D₂) (basisVec x))
        (leftConv (sepKeySet2 D₁ D₂) (basisVec x))) - ((sepKeySet2 D₁ D₂).card : ℚ) ^ 2) :
    let α₂ := alpha2 D₁ D₂
    let δ₁ := (D₁.card : ℚ) / (Fintype.card G : ℚ)
    let δ₂ := (D₂.card : ℚ) / (Fintype.card G : ℚ)
    α₂ * δ₁ * δ₂ ≤ (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D ∧
      (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D ≤ 1 / D := by
  intro α₂ δ₁ δ₂
  obtain ⟨_, hinner, hn1, hn2, htrace⟩ := leftConv_orthogonal_and_trace D₁ D₂
  set S := sepKeySet2 D₁ D₂
  set N : ℚ := (Fintype.card G : ℚ)
  have hN_pos : 0 < N := by change (0 : ℚ) < (Fintype.card G : ℚ); exact_mod_cast Fintype.card_pos (α := G)
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hD₁_pos : (0 : ℚ) < D₁.card := by exact_mod_cast hD₁.card_pos
  have hD₂_pos : (0 : ℚ) < D₂.card := by exact_mod_cast hD₂.card_pos
  have hδ₁_le : δ₁ ≤ 1 := by
    rw [div_le_one hN_pos]
    change (D₁.card : ℚ) ≤ (Fintype.card G : ℚ)
    exact_mod_cast Finset.card_le_univ D₁
  have hδ₂_le : δ₂ ≤ 1 := by
    rw [div_le_one hN_pos]
    change (D₂.card : ℚ) ≤ (Fintype.card G : ℚ)
    exact_mod_cast Finset.card_le_univ D₂
  have hα₂_le : α₂ ≤ 1 := by
    unfold α₂ alpha2
    rw [div_le_one hN_pos]
    change ((sepKeySet2 D₁ D₂).card : ℚ) ≤ (Fintype.card G : ℚ)
    exact_mod_cast Finset.card_le_univ (sepKeySet2 D₁ D₂)
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have hα₂_nn : 0 ≤ α₂ := by unfold α₂ alpha2; positivity
  have hupper : (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D ≤ 1 / D := by
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h1 : (1 - α₂) * (1 - δ₁) ≤ 1 := by nlinarith
    have h2 : 0 ≤ (1 - α₂) * (1 - δ₁) := by nlinarith
    nlinarith
  refine ⟨?_, hupper⟩
  by_cases hS0 : S.card = 0
  · have hα0 : α₂ = 0 := by simp [α₂, alpha2, S, hS0]
    rw [hα0, zero_mul, zero_mul]
    have h1 : 0 ≤ (1 - (0 : ℚ)) * (1 - δ₁) * (1 - δ₂) := by nlinarith
    exact div_nonneg (by linarith) hD.le
  · have hS_pos : (0 : ℚ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS0
    rw [hinner, hn1, hn2] at hcs
    rw [htrace] at htr
    have hlam_le : lam ^ 2 ≤ (S.card : ℚ) * (N - (S.card : ℚ)) / D := by
      rw [le_div_iff₀ hD]
      linarith
    have hn1_nn : 0 ≤ (D₁.card : ℚ) * (1 - δ₁) := by nlinarith
    have hn2_nn : 0 ≤ (D₂.card : ℚ) * (1 - δ₂) := by nlinarith
    have hcomb : ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ^ 2 ≤
        ((S.card : ℚ) * (N - (S.card : ℚ)) / D) *
          ((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂)) := by
      have hsq : (-((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N)) ^ 2 =
          ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ^ 2 := neg_sq _
      rw [hsq] at hcs
      have hprod_nn : 0 ≤ ((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂)) :=
        mul_nonneg hn1_nn hn2_nn
      calc
        ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ^ 2 ≤
            lam ^ 2 * ((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂)) := hcs
        _ = lam ^ 2 * (((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂))) := by ring
        _ ≤ ((S.card : ℚ) * (N - (S.card : ℚ)) / D) *
              (((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂))) :=
          mul_le_mul_of_nonneg_right hlam_le hprod_nn
        _ = _ := by ring
    have hfac_pos : 0 < (S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) * N := by positivity
    have hdiv : ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ^ 2 /
        ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) * N) ≤
        ((S.card : ℚ) * (N - (S.card : ℚ)) / D *
          ((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂))) /
        ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) * N) :=
      div_le_div_of_nonneg_right hcomb hfac_pos.le
    have hLHS : ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) / N) ^ 2 /
        ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) * N) = α₂ * δ₁ * δ₂ := by
      simp only [α₂, alpha2, δ₁, δ₂, S, N]
      have hS_ne : (S.card : ℚ) ≠ 0 := hS_pos.ne'
      have h1_ne : (D₁.card : ℚ) ≠ 0 := hD₁_pos.ne'
      have h2_ne : (D₂.card : ℚ) ≠ 0 := hD₂_pos.ne'
      field_simp
    have hRHS : ((S.card : ℚ) * (N - (S.card : ℚ)) / D *
          ((D₁.card : ℚ) * (1 - δ₁)) * ((D₂.card : ℚ) * (1 - δ₂))) /
        ((S.card : ℚ) * (D₁.card : ℚ) * (D₂.card : ℚ) * N) =
        (1 - α₂) * (1 - δ₁) * (1 - δ₂) / D := by
      have hS_ne : ((sepKeySet2 D₁ D₂).card : ℚ) ≠ 0 := hS_pos.ne'
      have h1_ne : (D₁.card : ℚ) ≠ 0 := hD₁_pos.ne'
      have h2_ne : (D₂.card : ℚ) ≠ 0 := hD₂_pos.ne'
      have hD_ne : D ≠ 0 := hD.ne'
      have hN_ne' : (Fintype.card G : ℚ) ≠ 0 := hN_ne
      simp only [α₂, alpha2, δ₁, δ₂, S, N]
      field_simp
    rw [hLHS, hRHS] at hdiv
    exact hdiv

/-- `t`-way separated key set `K_{sep, t}(D_1, ..., D_t) ⊆ G^t`. -/
def sepKeySetT {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (D_tup : Fin t → Finset G) : Finset (Fin t → G) :=
  Finset.univ.filter fun K ↦ Pairwise fun i j ↦ Disjoint (K i • D_tup i) (K j • D_tup j)

/-- `t`-way separated key fraction `α_t(D_1, ..., D_t) = |K_{sep, t}| / N^t`. -/
def alphaT {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (D_tup : Fin t → Finset G) : ℚ :=
  ((sepKeySetT D_tup).card : ℚ) / (Fintype.card G : ℚ) ^ t

/-- Algebraic chain-rule step from the unbalanced two-set Gowers spectral bound. -/
lemma gowers_chain_step {β δ D : ℚ} {j : ℕ} (hj : 2 ≤ j) (hD : 0 < D) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hjδ : ((j - 1 : ℕ) : ℚ) * δ ≤ 1) (hβ0 : 0 ≤ β)
    (hspec : β * δ * (((j - 1 : ℕ) : ℚ) * δ) ≤
      (1 - β) * (1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ) / D) :
    β ≤ ((1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ)) /
          ((1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ) + ((j - 1 : ℕ) : ℚ) * D * δ ^ 2) ∧
    β ≤ 1 / (((j - 1 : ℕ) : ℚ) * D * δ ^ 2) := by
  have hj1_pos : (0 : ℚ) < ((j - 1 : ℕ) : ℚ) := by
    have : 0 < j - 1 := by omega
    exact_mod_cast this
  set A : ℚ := (1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ)
  set B : ℚ := ((j - 1 : ℕ) : ℚ) * D * δ ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  have hB_pos : 0 < B := by positivity
  have hAB_pos : 0 < A + B := by linarith
  have hlin : β * (A + B) ≤ A := by
    have hmul := mul_le_mul_of_nonneg_right hspec hD.le
    rw [div_mul_cancel₀ _ hD.ne'] at hmul
    have hLHS : β * δ * (((j - 1 : ℕ) : ℚ) * δ) * D = β * B := by
      simp only [B]; ring
    have hRHS : (1 - β) * (1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ) = (1 - β) * A := by
      simp only [A]; ring
    rw [hLHS, hRHS] at hmul
    linarith
  have hsharp : β ≤ A / (A + B) := (le_div_iff₀ hAB_pos).mpr hlin
  have hsimple : β ≤ 1 / B := by
    have hA_le : A ≤ 1 := by
      have h1 : 1 - δ ≤ 1 := by linarith
      have hpos_jδ : 0 ≤ ((j - 1 : ℕ) : ℚ) * δ := by positivity
      have h2 : 1 - ((j - 1 : ℕ) : ℚ) * δ ≤ 1 := by linarith
      nlinarith
    have hBβ : β * B ≤ A := by nlinarith
    rw [le_div_iff₀ hB_pos]
    linarith
  exact ⟨hsharp, hsimple⟩

/-- **Theorem 2(1)(b) (`tway_chain_rule_bound`):**
Over every finite group `G` of order `N` satisfying the two-set Gowers spectral bound with
parameter `D > 0`, every `t`-way domain tuple `(D_1, ..., D_t)` (`t ≥ 2`) of uniform size `M ≥ 1`
(with `δ = M / N`) obeys BOTH the exact product bound and
`α_t ≤ (1 / (t - 1)!) * (1 / (D * δ^2)) ^ (t - 1)`. -/
theorem tway_chain_rule_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : ℚ} (hD : 0 < D)
    (hspec : ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      alpha2 A B * ((A.card : ℚ) / (Fintype.card G : ℚ)) * ((B.card : ℚ) / (Fintype.card G : ℚ)) ≤
        (1 - alpha2 A B) * (1 - (A.card : ℚ) / (Fintype.card G : ℚ)) *
          (1 - (B.card : ℚ) / (Fintype.card G : ℚ)) / D) :
    ∀ (t : ℕ), 2 ≤ t → ∀ (M : ℕ), 1 ≤ M → ∀ (D_tup : Fin t → Finset G),
      (∀ i, (D_tup i).card = M) →
      let δ := (M : ℚ) / (Fintype.card G : ℚ)
      (t * M ≤ Fintype.card G →
        alphaT D_tup ≤ ∏ j ∈ Finset.Ico 2 (t + 1),
          ((1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ)) /
            ((1 - δ) * (1 - ((j - 1 : ℕ) : ℚ) * δ) + ((j - 1 : ℕ) : ℚ) * D * δ ^ 2)) ∧
      alphaT D_tup ≤ (1 / ((Nat.factorial (t - 1) : ℕ) : ℚ)) * (1 / (D * δ ^ 2)) ^ (t - 1) := by
  set N := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_qpos : (0 : ℚ) < N := by exact_mod_cast hN_pos
  -- First prove the recursive step for `t + 1` in terms of `t`
  have hstep_card : ∀ {t : ℕ} (D_tup : Fin (t + 1) → Finset G),
      (sepKeySetT D_tup).card =
        ∑ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc),
          (sepKeySet2 (D_tup (Fin.last t))
            (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc)).card := by
    intro t D_tup
    let pref : (Fin (t + 1) → G) → (Fin t → G) := fun K i ↦ K i.castSucc
    have hpart : sepKeySetT D_tup =
        (sepKeySetT (D_tup ∘ Fin.castSucc)).biUnion fun K' ↦
          (sepKeySetT D_tup).filter fun K ↦ pref K = K' := by
      ext K
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hK
        refine ⟨pref K, ?_, hK, rfl⟩
        simp only [sepKeySetT, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
        intro i j hij
        exact hK (Fin.castSucc_injective t |>.ne hij)
      · rintro ⟨_, _, hK, _⟩
        exact hK
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun K' hK' ↦ ?_
      let U : Finset G := Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc
      refine Finset.card_bij (fun K _ ↦ K (Fin.last t)) ?_ ?_ ?_
      · intro K hK
        simp only [Finset.mem_filter, sepKeySetT, Finset.mem_univ, true_and] at hK
        simp only [sepKeySet2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_mul,
          Finset.mem_inv]
        rintro ⟨u, hu, d', hd', hmul⟩
        rcases hd' with ⟨d, hd, rfl⟩
        rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩
        have hdisj : Disjoint (K (Fin.last t) • D_tup (Fin.last t)) (K' i • D_tup i.castSucc) := by
          have hki : K i.castSucc = K' i := congrFun hK.2 i
          rw [← hki]
          exact hK.1 (Fin.castSucc_lt_last i).ne'
        have hmem_last : u ∈ K (Fin.last t) • D_tup (Fin.last t) := by
          rw [Finset.mem_smul_finset]
          refine ⟨d, hd, ?_⟩
          change K (Fin.last t) * d = u
          rw [← hmul]
          group
        exact Finset.disjoint_left.mp hdisj hmem_last hi
      · intro K₁ hK₁ K₂ hK₂ hlast
        simp only [Finset.mem_filter] at hK₁ hK₂
        ext i
        refine Fin.lastCases hlast ?_ i
        intro j
        exact (congrFun hK₁.2 j).trans (congrFun hK₂.2 j).symm
      · intro k hk
        simp only [sepKeySet2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_mul,
          Finset.mem_inv] at hk
        let K : Fin (t + 1) → G := Fin.snoc K' k
        have hpref : pref K = K' := by ext i; simp [pref, K]
        have hlast : K (Fin.last t) = k := by simp [K]
        refine ⟨K, ?_, hlast⟩
        simp only [Finset.mem_filter, hpref, and_true, sepKeySetT, Finset.mem_univ, true_and]
        simp only [sepKeySetT, Finset.mem_filter, Finset.mem_univ, true_and] at hK'
        intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _
          rw [hlast]
          have hkj : K j'.castSucc = K' j' := congrFun hpref j'
          rw [hkj, Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_smul_finset.mp hx1 with ⟨d, hd, rfl⟩
          apply hk
          refine ⟨k * d, Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hx2⟩,
            d⁻¹, ⟨d, hd, rfl⟩, by group⟩
        · intro i' _
          rw [hlast]
          have hki : K i'.castSucc = K' i' := congrFun hpref i'
          rw [hki, Finset.disjoint_right]
          intro x hx1 hx2
          rcases Finset.mem_smul_finset.mp hx1 with ⟨d, hd, rfl⟩
          apply hk
          refine ⟨k * d, Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hx2⟩,
            d⁻¹, ⟨d, hd, rfl⟩, by group⟩
        · intro i' j' hij
          have hki : K i'.castSucc = K' i' := congrFun hpref i'
          have hkj : K j'.castSucc = K' j' := congrFun hpref j'
          rw [hki, hkj]
          exact hK' (fun h ↦ hij (congrArg Fin.castSucc h))
    · intro K₁ _ K₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Helper: when `t * M > N`, `sepKeySetT` is empty
  have hempty_of_gt : ∀ {t M : ℕ} (D_tup : Fin t → Finset G),
      (∀ i, (D_tup i).card = M) → N < t * M → (sepKeySetT D_tup).card = 0 := by
    intro t M D_tup hcard hgt
    rw [Finset.card_eq_zero]
    ext K
    simp only [sepKeySetT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro hpair
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) (fun i ↦ K i • D_tup i) := by
      intro i _ j _ hij
      exact hpair hij
    have hbu := Finset.card_biUnion hdisj
    have hle : (Finset.univ.biUnion fun i : Fin t ↦ K i • D_tup i).card ≤ N :=
      Finset.card_le_univ _
    have hsum : (∑ i : Fin t, (K i • D_tup i).card) = t * M := by
      simp_rw [card_left_smul_finset, hcard]
      simp
    omega
  -- Now induct on `t ≥ 2`
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro M hM D_tup hcard δ
    have hδ_pos : 0 < δ := by positivity
    have hM_le_N_or : (t + 1) * M ≤ N ∨ N < (t + 1) * M := le_or_gt _ _
    rcases hM_le_N_or with hleN | hgtN
    · have hδ_le1 : δ ≤ 1 := by
        rw [div_le_one hN_qpos]
        have : M ≤ N := by nlinarith
        exact_mod_cast this
      have htδ_le1 : (t : ℚ) * δ ≤ 1 := by
        have htm : t * M ≤ N := by nlinarith
        have htm' : (t : ℚ) * (M : ℚ) ≤ (N : ℚ) := by exact_mod_cast htm
        calc
          (t : ℚ) * δ = ((t : ℚ) * (M : ℚ)) / (N : ℚ) := by simp [δ, mul_div_assoc]
          _ ≤ 1 := (div_le_one hN_qpos).mpr htm'
      -- Bound every fiber `K'` in `sepKeySetT (D_tup ∘ Fin.castSucc)` via `gowers_chain_step`
      have hfiber_bound : ∀ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc),
          alpha2 (D_tup (Fin.last t))
              (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc) ≤
            ((1 - δ) * (1 - (t : ℚ) * δ)) /
              ((1 - δ) * (1 - (t : ℚ) * δ) + (t : ℚ) * D * δ ^ 2) ∧
          alpha2 (D_tup (Fin.last t))
              (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc) ≤
            1 / ((t : ℚ) * D * δ ^ 2) := by
        intro K' hK'
        simp only [sepKeySetT, Finset.mem_filter, Finset.mem_univ, true_and] at hK'
        set U := Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc
        have hU_card : U.card = t * M := by
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t))
              (fun i ↦ K' i • D_tup i.castSucc) := fun i _ j _ hij ↦ hK' hij
          rw [Finset.card_biUnion hdisj]
          simp_rw [card_left_smul_finset, hcard]
          simp
        have hDlast_ne : (D_tup (Fin.last t)).Nonempty :=
          Finset.card_pos.mp (by rw [hcard]; omega)
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by rw [hU_card]; nlinarith)
        have hsp := hspec (D_tup (Fin.last t)) U hDlast_ne hU_ne
        have hA_eq : ((D_tup (Fin.last t)).card : ℚ) / (N : ℚ) = δ := by rw [hcard]
        have hB_eq : (U.card : ℚ) / (N : ℚ) = (t : ℚ) * δ := by
          rw [hU_card]
          push_cast
          ring
        rw [hA_eq, hB_eq] at hsp
        have hα_nn : 0 ≤ alpha2 (D_tup (Fin.last t)) U := by unfold alpha2; positivity
        have hstep := gowers_chain_step (j := t + 1) (by omega) hD hδ_pos hδ_le1
          (by simpa using htδ_le1) hα_nn (by simpa using hsp)
        simpa using hstep
      -- Translate the fiber bound to `alphaT D_tup ≤ alphaT (D_tup ∘ Fin.castSucc) * factor`
      have hratio_step : ∀ B : ℚ, 0 ≤ B →
          (∀ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc),
            alpha2 (D_tup (Fin.last t))
              (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc) ≤ B) →
          alphaT D_tup ≤ alphaT (D_tup ∘ Fin.castSucc) * B := by
        intro B hB hfb
        unfold alphaT
        rw [hstep_card D_tup, pow_succ]
        have hsum_le : (∑ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc),
            ((sepKeySet2 (D_tup (Fin.last t))
              (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc)).card : ℚ)) ≤
            ((sepKeySetT (D_tup ∘ Fin.castSucc)).card : ℚ) * (B * (N : ℚ)) := by
          calc
            (∑ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc), _) ≤
                ∑ _K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc), B * (N : ℚ) := by
              refine Finset.sum_le_sum fun K' hK' ↦ ?_
              have hle := hfb K' hK'
              unfold alpha2 at hle
              exact (div_le_iff₀ hN_qpos).mp hle
            _ = ((sepKeySetT (D_tup ∘ Fin.castSucc)).card : ℚ) * (B * (N : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        have hNpow_pos : (0 : ℚ) < (N : ℚ) ^ t * (N : ℚ) := by positivity
        rw [div_le_iff₀ hNpow_pos]
        calc
          (∑ K' ∈ sepKeySetT (D_tup ∘ Fin.castSucc),
              ((sepKeySet2 (D_tup (Fin.last t))
                (Finset.univ.biUnion fun i : Fin t ↦ K' i • D_tup i.castSucc)).card : ℚ)) ≤
              ((sepKeySetT (D_tup ∘ Fin.castSucc)).card : ℚ) * (B * (N : ℚ)) := hsum_le
          _ = ((sepKeySetT (D_tup ∘ Fin.castSucc)).card : ℚ) / (N : ℚ) ^ t * B *
                ((N : ℚ) ^ t * (N : ℚ)) := by
              field_simp [hN_qpos.ne']
      by_cases ht2 : t = 1
      · subst ht2
        have hpref1 : alphaT (D_tup ∘ Fin.castSucc) = 1 := by
          unfold alphaT sepKeySetT
          have hall : (Finset.univ.filter fun K : Fin 1 → G ↦
              Pairwise fun i j ↦
                Disjoint (K i • (D_tup ∘ Fin.castSucc) i) (K j • (D_tup ∘ Fin.castSucc) j)) =
              Finset.univ := by
            ext K
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro i j hij
            exact absurd (Subsingleton.elim i j) hij
          rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one, pow_one,
            div_self hN_qpos.ne']
        have hB1_nn : 0 ≤ ((1 - δ) * (1 - (1 : ℚ) * δ)) /
            ((1 - δ) * (1 - (1 : ℚ) * δ) + (1 : ℚ) * D * δ ^ 2) := by
          have hnum : 0 ≤ (1 - δ) * (1 - (1 : ℚ) * δ) := by nlinarith
          have hden : 0 < (1 - δ) * (1 - (1 : ℚ) * δ) + (1 : ℚ) * D * δ ^ 2 := by positivity
          exact div_nonneg hnum hden.le
        have h1 := hratio_step _ hB1_nn (fun K' hK' ↦ (hfiber_bound K' hK').1)
        have h2 := hratio_step (1 / ((1 : ℚ) * D * δ ^ 2)) (by positivity)
          (fun K' hK' ↦ (hfiber_bound K' hK').2)
        rw [hpref1, one_mul] at h1 h2
        refine ⟨fun _ ↦ ?_, ?_⟩
        · simpa [Nat.Ico_succ_singleton] using h1
        · simpa using h2
      · have ht_ge2 : 2 ≤ t := by omega
        obtain ⟨hprev_prod, hprev_fact⟩ := ih ht_ge2 M hM (D_tup ∘ Fin.castSucc) (fun i ↦ hcard _)
        have htm_le : t * M ≤ N := by nlinarith
        have hB1_nn : 0 ≤ ((1 - δ) * (1 - (t : ℚ) * δ)) /
            ((1 - δ) * (1 - (t : ℚ) * δ) + (t : ℚ) * D * δ ^ 2) := by
          have hnum : 0 ≤ (1 - δ) * (1 - (t : ℚ) * δ) := by nlinarith
          have hden : 0 < (1 - δ) * (1 - (t : ℚ) * δ) + (t : ℚ) * D * δ ^ 2 := by positivity
          exact div_nonneg hnum hden.le
        have h1 := hratio_step _ hB1_nn (fun K' hK' ↦ (hfiber_bound K' hK').1)
        have h2 := hratio_step (1 / ((t : ℚ) * D * δ ^ 2)) (by positivity)
          (fun K' hK' ↦ (hfiber_bound K' hK').2)
        refine ⟨fun _ ↦ ?_, ?_⟩
        · rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ t + 1)]
          have := mul_le_mul_of_nonneg_right (hprev_prod htm_le) hB1_nn
          simpa using h1.trans this
        · have hB2_nn : (0 : ℚ) ≤ 1 / ((t : ℚ) * D * δ ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hprev_fact hB2_nn
          have hrew : (1 / ((Nat.factorial (t - 1) : ℕ) : ℚ)) * (1 / (D * δ ^ 2)) ^ (t - 1) *
              (1 / ((t : ℚ) * D * δ ^ 2)) =
              (1 / ((Nat.factorial t : ℕ) : ℚ)) * (1 / (D * δ ^ 2)) ^ t := by
            have hfac_eq : Nat.factorial t = t * Nat.factorial (t - 1) := by
              cases t with
              | zero => omega
              | succ k => simp [Nat.factorial_succ]
            have hexp : t = (t - 1) + 1 := by omega
            have hsplit : 1 / ((t : ℚ) * D * δ ^ 2) = (1 / (t : ℚ)) * (1 / (D * δ ^ 2)) := by
              ring
            have hpow_t : (1 / (D * δ ^ 2)) ^ t =
                (1 / (D * δ ^ 2)) ^ (t - 1) * (1 / (D * δ ^ 2)) := by
              conv_lhs => rw [hexp, pow_succ]
            rw [hsplit, hfac_eq, hpow_t]
            push_cast
            ring
          change alphaT D_tup ≤ (1 / ((Nat.factorial t : ℕ) : ℚ)) * (1 / (D * δ ^ 2)) ^ t
          rw [← hrew]
          exact h2.trans (by simpa [δ] using hmul)
    · -- `N < (t + 1) * M`: `sepKeySetT` is empty so `alphaT = 0`
      have hzero : alphaT D_tup = 0 := by
        unfold alphaT
        rw [hempty_of_gt D_tup hcard hgtN]
        simp
      refine ⟨fun hle ↦ by omega, ?_⟩
      rw [hzero]
      positivity

/-! ### Elementary Parabolic Orbit Bound for `SL_k(F)` (`k ≥ 2`) (Theorem 2(1)(c)) -/

/-- Every nonzero vector `v ∈ F^k` (`k ≥ 2`) is the image of `e_0` under an explicit matrix in
`SL_k(F)`. -/
lemma sl_exists_mulVec_single_zero {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {v : Fin k → F} (hv : v ≠ 0) :
    ∃ A : Matrix.SpecialLinearGroup (Fin k) F,
      A.1.mulVec (Pi.single (⟨0, by omega⟩ : Fin k) 1) = v := by
  let e0 : Fin k := ⟨0, by omega⟩
  let e1 : Fin k := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [e0, e1] at this
    omega
  by_cases hv0 : v e0 ≠ 0
  · let M : Matrix (Fin k) (Fin k) F := fun r c ↦
      if c = e0 then v r
      else if c = e1 then if r = e1 then (v e0)⁻¹ else 0
      else if r = c then 1 else 0
    have hdet : M.det = 1 := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
      · simp only [map_one, one_smul]
        have hdiag : ∀ c : Fin k, M c c = if c = e0 then v e0 else if c = e1 then (v e0)⁻¹ else 1 := by
          intro c
          by_cases hc0 : c = e0
          · simp [M, hc0]
          · by_cases hc1 : c = e1
            · subst hc1; simp [M, he01.symm]
            · simp [M, hc0, hc1]
        simp_rw [Equiv.Perm.coe_one, id_eq, hdiag]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e0)]
        have he1_mem : e1 ∈ (Finset.univ : Finset (Fin k)).erase e0 :=
          Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ he1_mem]
        have hrest : (∏ c ∈ ((Finset.univ : Finset (Fin k)).erase e0).erase e1,
            if c = e0 then v e0 else if c = e1 then (v e0)⁻¹ else 1) = 1 := by
          refine Finset.prod_eq_one fun c hc ↦ ?_
          rcases Finset.mem_erase.mp hc with ⟨hc1, hc'⟩
          rcases Finset.mem_erase.mp hc' with ⟨hc0, _⟩
          simp [hc0, hc1]
        rw [hrest, mul_one]
        simp [he01.symm, hv0]
      · intro σ _ hσ
        have hex : ∃ c : Fin k, c ≠ e0 ∧ σ c ≠ c := by
          by_contra hall
          push Not at hall
          apply hσ
          refine Equiv.ext fun c ↦ ?_
          by_cases hc : c = e0
          · subst hc
            by_contra hne
            have hne' : σ e0 ≠ e0 := hne
            have hfix := hall (σ e0) hne'
            exact hne' (σ.injective hfix)
          · exact hall c hc
        rcases hex with ⟨c, hc0, hσc⟩
        have hzero : M (σ c) c = 0 := by
          by_cases hc1 : c = e1
          · subst hc1
            simp [M, hc0, hσc]
          · simp [M, hc0, hc1, hσc]
        have hprod : (∏ i : Fin k, M (σ i) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c) hzero
        rw [hprod, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨⟨M, hdet⟩, ?_⟩
    ext r
    change (∑ c : Fin k, M r c * Pi.single (M := fun _ : Fin k ↦ F) e0 (1 : F) c) = v r
    rw [Finset.sum_eq_single e0]
    · simp [M]
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hv0
    have hex_i : ∃ i₀ : Fin k, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex_i with ⟨i₀, hvi₀⟩
    have hi0 : i₀ ≠ e0 := fun h ↦ hvi₀ (h ▸ hv0)
    let M : Matrix (Fin k) (Fin k) F := fun r c ↦
      if c = e0 then v r
      else if c = i₀ then if r = e0 then -(v i₀)⁻¹ else 0
      else if r = c then 1 else 0
    let τ : Equiv.Perm (Fin k) := Equiv.swap e0 i₀
    have hdet : M.det = 1 := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single τ]
      · have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hi0.symm
        rw [hsign, Units.neg_smul, one_smul]
        rw [← Finset.mul_prod_erase _ (fun c ↦ M (τ c) c) (Finset.mem_univ e0)]
        have hi0_mem : i₀ ∈ (Finset.univ : Finset (Fin k)).erase e0 :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ (fun c ↦ M (τ c) c) hi0_mem]
        have hrest : (∏ c ∈ ((Finset.univ : Finset (Fin k)).erase e0).erase i₀, M (τ c) c) = 1 := by
          refine Finset.prod_eq_one fun c hc ↦ ?_
          rcases Finset.mem_erase.mp hc with ⟨hci, hc'⟩
          rcases Finset.mem_erase.mp hc' with ⟨hc0, _⟩
          have hτc : τ c = c := Equiv.swap_apply_of_ne_of_ne hc0 hci
          simp [M, hc0, hci, hτc]
        rw [hrest, mul_one]
        have hτ0 : τ e0 = i₀ := Equiv.swap_apply_left e0 i₀
        have hτi : τ i₀ = e0 := Equiv.swap_apply_right e0 i₀
        rw [hτ0, hτi]
        simp [M, hi0, hvi₀]
      · intro σ _ hσ
        have hex : ∃ c : Fin k, M (σ c) c = 0 := by
          by_contra hall
          push Not at hall
          have hσi : σ i₀ = e0 := by
            have hne := hall i₀
            simp only [M, hi0, ↓reduceIte] at hne
            by_contra h
            exact hne (by simp [h])
          have hσother : ∀ c : Fin k, c ≠ e0 → c ≠ i₀ → σ c = c := by
            intro c hc0 hci
            have hne := hall c
            simp only [M, hc0, hci, ↓reduceIte] at hne
            by_contra h
            exact hne (by simp [h])
          have hσ0 : σ e0 = i₀ := by
            by_contra hne
            by_cases h0 : σ e0 = e0
            · exact hi0 (σ.injective (hσi.trans h0.symm))
            · have hfix := hσother (σ e0) h0 hne
              exact h0 (σ.injective hfix)
          apply hσ
          refine Equiv.ext fun c ↦ ?_
          by_cases hc0 : c = e0
          · subst hc0; rw [hσ0, Equiv.swap_apply_left]
          · by_cases hci : c = i₀
            · subst hci; rw [hσi, Equiv.swap_apply_right]
            · rw [hσother c hc0 hci, Equiv.swap_apply_of_ne_of_ne hc0 hci]
        rcases hex with ⟨c, hc⟩
        have hprod : (∏ i : Fin k, M (σ i) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c) hc
        rw [hprod, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨⟨M, hdet⟩, ?_⟩
    ext r
    change (∑ c : Fin k, M r c * Pi.single (M := fun _ : Fin k ↦ F) e0 (1 : F) c) = v r
    rw [Finset.sum_eq_single e0]
    · simp [M]
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 2(1)(c) (Parabolic Levi Transitivity, `sl_transitivity_nonzero`):**
For any field `F` and `k ≥ 2`, `SL_k(F)` acts transitively on nonzero vectors of `Fin k → F`. -/
theorem sl_transitivity_nonzero {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {v w : Fin k → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : Matrix.SpecialLinearGroup (Fin k) F, A.1.mulVec v = w := by
  obtain ⟨Av, hAv⟩ := sl_exists_mulVec_single_zero hk hv
  obtain ⟨Aw, hAw⟩ := sl_exists_mulVec_single_zero hk hw
  refine ⟨Aw * Av⁻¹, ?_⟩
  change (Aw.1 * (Av⁻¹).1).mulVec v = w
  rw [← Matrix.mulVec_mulVec]
  have hinv : (Av⁻¹).1.mulVec v = Pi.single (⟨0, by omega⟩ : Fin k) 1 := by
    rw [← hAv, Matrix.mulVec_mulVec]
    have hmul_inv : (Av⁻¹).1 * Av.1 = 1 := by
      change ((Av⁻¹ * Av : Matrix.SpecialLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) = 1
      simp
    rw [hmul_inv, Matrix.one_mulVec]
  rw [hinv, hAw]

/-- **Theorem 2(1)(c) (Parabolic Orbit Lower Bound, `sl_invariant_nonzero_subset_card`):**
For any finite field `F` and `k ≥ 2`, every nonempty `SL_k(F)`-invariant subset `S` of
`(Fin k → F) \ {0}` equals `(Fin k → F) \ {0}` and has exact cardinality `|F|^k - 1`. -/
theorem sl_invariant_nonzero_subset_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin k → F))
    (hne : S.Nonempty) (hzero : (0 : Fin k → F) ∉ S)
    (hinv : ∀ A : Matrix.SpecialLinearGroup (Fin k) F, ∀ v ∈ S, A.1.mulVec v ∈ S) :
    S = Finset.univ.erase 0 ∧ S.card = Fintype.card F ^ k - 1 := by
  rcases hne with ⟨v₀, hv₀⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hzero (h ▸ hv₀)
  have hEq : S = Finset.univ.erase 0 := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hw h0
      exact hzero (h0 ▸ hw)
    · intro hw
      obtain ⟨A, hA⟩ := sl_transitivity_nonzero hk hv₀_ne hw
      rw [← hA]
      exact hinv A v₀ hv₀
  refine ⟨hEq, ?_⟩
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-! ### Exact Cyclic-Quotient `t`-Way Separated-Domain Bound (Theorem 2(2)(a)) -/

/-- Weierstrass product lower bound: if `0 ≤ a_i ≤ 1` for all `i ∈ s`, then
`1 - ∑_{i ∈ s} a_i ≤ ∏_{i ∈ s} (1 - a_i)`. -/
lemma weierstrass_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Theorem 2(2)(a) (Cyclic-Interval Product Lower Bound, `cyclic_interval_product_lower_bound`):**
For every `t ≥ 2`, `m ≥ 1`, and `r ≥ t * m`,
`∏_{j=1}^{t-1} (1 - (t*m - j)/r) ≥ 1 - C(t, 2) * (2*m - 1) / r`. -/
theorem cyclic_interval_product_lower_bound {t m r : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    (htm : t * m ≤ r) :
    1 - ((t.choose 2 : ℕ) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) / (r : ℚ) ≤
      ∏ j ∈ Finset.Ico 1 t, (1 - ((t * m - j : ℕ) : ℚ) / (r : ℚ)) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by
    have : 0 < r := by nlinarith
    exact_mod_cast this
  have hw := weierstrass_prod_ge (Finset.Ico 1 t)
    (fun j ↦ ((t * m - j : ℕ) : ℚ) / (r : ℚ))
    (fun j _ ↦ by positivity)
    (fun j _ ↦ (div_le_one hr_pos).mpr (by exact_mod_cast Nat.sub_le_of_le_add (by omega)))
  have hsum_nat : 2 * ∑ j ∈ Finset.Ico 1 t, (t * m - j) = t * (t - 1) * (2 * m - 1) := by
    have hj_le : ∀ j ∈ Finset.Ico 1 t, j ≤ t * m := fun j hj ↦ by
      have := (Finset.mem_Ico.mp hj).2
      nlinarith
    have hadd : ∑ j ∈ Finset.Ico 1 t, (t * m - j) + ∑ j ∈ Finset.Ico 1 t, j =
        ∑ _j ∈ Finset.Ico 1 t, (t * m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hj_le j hj)
    have hconst : ∑ _j ∈ Finset.Ico 1 t, (t * m) = (t - 1) * (t * m) := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hsum_j : 2 * ∑ j ∈ Finset.Ico 1 t, j = t * (t - 1) := by
      have hrange : ∑ j ∈ Finset.Ico 1 t, j = ∑ j ∈ Finset.range t, j := by
        have h1 : Finset.range t = insert 0 (Finset.Ico 1 t) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_insert (by simp), zero_add]
      rw [hrange]
      simpa [mul_comm] using Finset.sum_range_id_mul_two t
    zify [hj_le, show 1 ≤ 2 * m by omega, show 1 ≤ t by omega] at hadd hconst hsum_j ⊢
    nlinarith
  have hchoose : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd]
  have hsum_eq : (∑ j ∈ Finset.Ico 1 t, ((t * m - j : ℕ) : ℚ) / (r : ℚ)) =
      ((t.choose 2 : ℕ) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) / (r : ℚ) := by
    rw [← Finset.sum_div]
    congr 1
    have hnat : ∑ j ∈ Finset.Ico 1 t, (t * m - j) = t.choose 2 * (2 * m - 1) := by
      have h2 : 2 * ∑ j ∈ Finset.Ico 1 t, (t * m - j) = 2 * (t.choose 2 * (2 * m - 1)) := by
        rw [hsum_nat, ← mul_assoc, hchoose]
      omega
    exact_mod_cast hnat
  rwa [hsum_eq] at hw

/-- **Theorem 2(2)(a) (`cyclic_quotient_params_half_and_third`):**
For every `t ≥ 2` and `r ≥ t * (t - 1)` (modeling `det : GL_n(F_q) → F_qˣ` with `r = q - 1`),
taking `m = (r + t * (t - 1)) / (2 * t * (t - 1))` yields `1 ≤ m`, `t * m ≤ r`, and
`∏_{j=1}^{t-1} (1 - (t*m - j)/r) ≥ 1 / 2`; moreover, whenever `r ≥ 2 * t * (t - 1)`,
`m / r ≥ 1 / (3 * t * (t - 1))`. -/
theorem cyclic_quotient_params_half_and_third {t r : ℕ} (ht : 2 ≤ t)
    (hr : t * (t - 1) ≤ r) :
    let m := (r + t * (t - 1)) / (2 * t * (t - 1))
    1 ≤ m ∧ t * m ≤ r ∧
    (1 / 2 : ℚ) ≤ ∏ j ∈ Finset.Ico 1 t, (1 - ((t * m - j : ℕ) : ℚ) / (r : ℚ)) ∧
    (2 * t * (t - 1) ≤ r →
      (1 : ℚ) / (3 * (t : ℚ) * ((t - 1 : ℕ) : ℚ)) ≤ (m : ℚ) / (r : ℚ)) := by
  intro m
  set B := t * (t - 1)
  have hm_def : m = (r + B) / (2 * B) := by
    simp only [m, B, mul_assoc]
  have hB_ge2 : 2 ≤ B := Nat.mul_le_mul ht (by omega : 1 ≤ t - 1)
  have hm_ge1 : 1 ≤ m := by
    rw [hm_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2m_le : (2 * m - 1) * B ≤ r := by
    have hmul : m * (2 * B) ≤ r + B := by
      rw [hm_def]
      exact Nat.div_mul_le_self (r + B) (2 * B)
    have hrew : (2 * m - 1) * B + B = m * (2 * B) := by
      have : 2 * m - 1 + 1 = 2 * m := by omega
      calc
        (2 * m - 1) * B + B = (2 * m - 1 + 1) * B := by rw [Nat.add_mul, one_mul]
        _ = (2 * m) * B := by rw [this]
        _ = m * (2 * B) := by ring
    omega
  have htm_le : t * m ≤ r := by
    have h1 : t * m ≤ (2 * m - 1) * B := by
      have htB : t ≤ B := Nat.le_mul_of_pos_right t (by omega : 0 < t - 1)
      have hm2 : m ≤ 2 * m - 1 := by omega
      calc
        t * m ≤ B * (2 * m - 1) := Nat.mul_le_mul htB hm2
        _ = (2 * m - 1) * B := mul_comm _ _
    omega
  have hprod := cyclic_interval_product_lower_bound ht hm_ge1 htm_le
  have hr_pos : (0 : ℚ) < (r : ℚ) := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hchoose : 2 * t.choose 2 = B := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd]
  have hhalf : (1 / 2 : ℚ) ≤ 1 - ((t.choose 2 : ℕ) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) / (r : ℚ) := by
    have hle_q : ((2 * t.choose 2 : ℕ) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) ≤ (r : ℚ) := by
      rw [hchoose]
      have : B * (2 * m - 1) ≤ r := by rwa [mul_comm]
      exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle_q
    have hdiv : ((t.choose 2 : ℕ) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) / (r : ℚ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hr_pos]
      linarith
    linarith
  refine ⟨hm_ge1, htm_le, hhalf.trans hprod, fun hr2 ↦ ?_⟩
  have hr2B : 2 * B ≤ r := by simpa [B, mul_assoc] using hr2
  have h3m : r ≤ 3 * B * m := by
    have hdiv : r = 2 * B * (r / (2 * B)) + r % (2 * B) := (Nat.div_add_mod r (2 * B)).symm
    have hrem_lt : r % (2 * B) < 2 * B := Nat.mod_lt r (by omega)
    have hq_ge1 : 1 ≤ r / (2 * B) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    by_cases hrem : r % (2 * B) < B
    · have hm_eq : m = r / (2 * B) := by
        rw [hm_def]
        have h1 : (r / (2 * B)) * (2 * B) ≤ r + B := by
          rw [mul_comm]; omega
        have h2 : r + B < (r / (2 * B) + 1) * (2 * B) := by
          rw [Nat.add_mul, one_mul, mul_comm (r / (2 * B))]; omega
        have hge := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
        omega
      rw [hm_eq]
      nlinarith
    · have hm_eq : m = r / (2 * B) + 1 := by
        rw [hm_def]
        have h1 : (r / (2 * B) + 1) * (2 * B) ≤ r + B := by
          rw [Nat.add_mul, one_mul, mul_comm (r / (2 * B))]; omega
        have h2 : r + B < (r / (2 * B) + 2) * (2 * B) := by
          rw [Nat.add_mul, mul_comm (r / (2 * B))]; omega
        have hge := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
        omega
      rw [hm_eq]
      nlinarith
  have hB_qpos : (0 : ℚ) < 3 * (t : ℚ) * ((t - 1 : ℕ) : ℚ) := by
    have : 0 < t - 1 := by omega
    positivity
  rw [div_le_div_iff₀ hB_qpos hr_pos, one_mul]
  have h3m_q : (r : ℚ) ≤ ((3 * B * m : ℕ) : ℚ) := by exact_mod_cast h3m
  simpa [B, mul_assoc, mul_comm, mul_left_comm] using h3m_q

/-- Cyclic interval `{a, a + 1, ..., a + m - 1} ⊆ ZMod r`. -/
def cyclicInterval (r m : ℕ) [NeZero r] (a : ZMod r) : Finset (ZMod r) :=
  (Finset.range m).image fun j : ℕ ↦ a + (j : ZMod r)

lemma cyclicInterval_disjoint_iff {r m : ℕ} [NeZero r] (hm : 1 ≤ m) (h2m : 2 * m ≤ r)
    (a b : ZMod r) :
    Disjoint (cyclicInterval r m a) (cyclicInterval r m b) ↔
      m ≤ (b - a).val ∧ (b - a).val ≤ r - m := by
  have hr_pos : 0 < r := NeZero.pos r
  rw [Finset.disjoint_left]
  simp only [cyclicInterval, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hdisj
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hcast : ((b - a).val : ZMod r) = b - a := ZMod.natCast_zmod_val (b - a)
      exact hdisj ⟨(b - a).val, hlt, by rw [hcast, add_sub_cancel]⟩
        ⟨0, hm, by simp⟩
    · by_contra hgt
      push Not at hgt
      have hlt_r : (b - a).val < r := ZMod.val_lt (b - a)
      set d := r - (b - a).val
      have hd_lt : d < m := by omega
      have hcast : ((b - a).val : ZMod r) = b - a := ZMod.natCast_zmod_val (b - a)
      have hbd : b + (d : ZMod r) = a := by
        have hsum : (b - a).val + d = r := by omega
        have hz : ((b - a).val : ZMod r) + (d : ZMod r) = 0 := by
          rw [← Nat.cast_add, hsum, ZMod.natCast_self]
        rw [hcast] at hz
        linear_combination hz
      exact hdisj ⟨0, hm, by simp⟩ ⟨d, hd_lt, hbd⟩
  · rintro ⟨hlo, hhi⟩ x ⟨j₁, hj₁, hx₁⟩ ⟨j₂, hj₂, hx₂⟩
    have hdiff : b - a = (j₁ : ZMod r) - (j₂ : ZMod r) := by
      linear_combination hx₂ - hx₁
    by_cases h12 : j₂ ≤ j₁
    · have hval : (b - a).val = j₁ - j₂ := by
        rw [hdiff, ← Nat.cast_sub h12, ZMod.val_natCast_of_lt (by omega)]
      omega
    · push Not at h12
      have hval : (b - a).val = r - (j₂ - j₁) := by
        have heq : (j₁ : ZMod r) - (j₂ : ZMod r) = ((r - (j₂ - j₁) : ℕ) : ZMod r) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega)]
          ring
        rw [hdiff, heq, ZMod.val_natCast_of_lt (by omega)]
      omega

/-- Exact count of pairwise disjoint `t`-tuples of length-`m` cyclic intervals in `ZMod r`:
`r * (r - t * m + t - 1).descFactorial (t - 1)`. -/
lemma cyclic_interval_sep_card {t m r : ℕ} [NeZero r] (ht : 2 ≤ t) (hm : 1 ≤ m)
    (htm : t * m ≤ r) :
    (Finset.univ.filter fun k : Fin t → ZMod r ↦
        Pairwise fun i j ↦ Disjoint (cyclicInterval r m (k i)) (cyclicInterval r m (k j))).card =
      r * (r - t * m + t - 1).descFactorial (t - 1) := by
  have h2m : 2 * m ≤ r := by nlinarith
  have hr_pos : 0 < r := NeZero.pos r
  let k0 : Fin t := ⟨0, by omega⟩
  -- Step 1: peel `k 0` by translation invariance `k i ↦ k i - k 0`
  let anchored : Finset (Fin (t - 1) → Fin r) :=
    Finset.univ.filter fun c ↦
      (∀ i, m ≤ (c i).1 ∧ (c i).1 ≤ r - m) ∧
      Pairwise fun i j ↦ (c i).1 + m ≤ (c j).1 ∨ (c j).1 + m ≤ (c i).1
  have htrans : (Finset.univ.filter fun k : Fin t → ZMod r ↦
      Pairwise fun i j ↦ Disjoint (cyclicInterval r m (k i)) (cyclicInterval r m (k j))).card =
      r * anchored.card := by
    have hr_prod : (Finset.univ (α := ZMod r) ×ˢ anchored).card = r * anchored.card := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
    rw [← hr_prod]
    let emb : Fin (t - 1) → Fin t := fun i ↦ ⟨i.1 + 1, by omega⟩
    refine Finset.card_bij
      (fun k _ ↦ (k k0, fun i : Fin (t - 1) ↦ ⟨(k (emb i) - k k0).val, ZMod.val_lt _⟩)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro i
        have hne : k0 ≠ emb i := by
          intro h; have := congrArg Fin.val h; dsimp [k0, emb] at this; omega
        exact (cyclicInterval_disjoint_iff hm h2m (k k0) (k (emb i))).mp (hk hne)
      · intro i j hij
        have hne : emb i ≠ emb j := by
          intro h; apply hij; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have hdisj := (cyclicInterval_disjoint_iff hm h2m (k (emb i)) (k (emb j))).mp (hk hne)
        set a := (k (emb i) - k k0).val
        set b := (k (emb j) - k k0).val
        have hba_eq : k (emb j) - k (emb i) = (k (emb j) - k k0) - (k (emb i) - k k0) := by ring
        have ha_lt : a < r := ZMod.val_lt _
        have hb_lt : b < r := ZMod.val_lt _
        by_cases hab : a ≤ b
        · have hval : (k (emb j) - k (emb i)).val = b - a := by
            have heq : k (emb j) - k (emb i) = ((b - a : ℕ) : ZMod r) := by
              rw [hba_eq, Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          left; change a + m ≤ b; omega
        · push Not at hab
          have hval : (k (emb j) - k (emb i)).val = r - (a - b) := by
            have heq : k (emb j) - k (emb i) = ((r - (a - b) : ℕ) : ZMod r) := by
              rw [hba_eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
                Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              ring
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          right; change b + m ≤ a; omega
    · intro k₁ _ k₂ _ heq
      have h0 : k₁ k0 = k₂ k0 := congrArg Prod.fst heq
      have hrest := congrArg Prod.snd heq
      ext i
      by_cases hi : i.1 = 0
      · have : i = k0 := Fin.ext hi
        rw [this, h0]
      · let i' : Fin (t - 1) := ⟨i.1 - 1, by omega⟩
        have hemb : emb i' = i := Fin.ext (by dsimp [emb, i']; omega)
        have hval : (k₁ (emb i') - k₁ k0).val = (k₂ (emb i') - k₂ k0).val :=
          congrArg Fin.val (congrFun hrest i')
        have hsub : k₁ i - k₁ k0 = k₂ i - k₂ k0 := by
          rw [← hemb]
          exact ZMod.val_injective r hval
        linear_combination hsub + h0
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, anchored] at hp
      let k : Fin t → ZMod r := fun i ↦
        if h : i.1 = 0 then p.1 else p.1 + ((p.2 ⟨i.1 - 1, by omega⟩).1 : ZMod r)
      have hk0 : k k0 = p.1 := by simp [k, k0]
      have hk_emb : ∀ i : Fin (t - 1), k (emb i) - k k0 = ((p.2 i).1 : ZMod r) := by
        intro i
        have hne : (emb i).1 ≠ 0 := by dsimp [emb]; omega
        simp only [k, hk0, hne, ↓reduceDIte]
        have hidx : (⟨(emb i).1 - 1, by omega⟩ : Fin (t - 1)) = i := Fin.ext rfl
        rw [hidx]
        ring
      refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij
        rw [cyclicInterval_disjoint_iff hm h2m]
        by_cases hi : i.1 = 0
        · have hi0 : i = k0 := Fin.ext hi
          have hj0 : j.1 ≠ 0 := fun h ↦ hij (hi0.trans (Fin.ext h).symm)
          let j' : Fin (t - 1) := ⟨j.1 - 1, by omega⟩
          have hj_emb : emb j' = j := Fin.ext (by dsimp [emb, j']; omega)
          rw [hi0, ← hj_emb, hk_emb j', ZMod.val_natCast_of_lt (p.2 j').2]
          exact hp.1 j'
        · by_cases hj : j.1 = 0
          · have hj0 : j = k0 := Fin.ext hj
            let i' : Fin (t - 1) := ⟨i.1 - 1, by omega⟩
            have hi_emb : emb i' = i := Fin.ext (by dsimp [emb, i']; omega)
            rw [hj0, ← hi_emb]
            have hneg : k k0 - k (emb i') = -((p.2 i').1 : ZMod r) := by
              linear_combination -(hk_emb i')
            have hpi := hp.1 i'
            have hval : (k k0 - k (emb i')).val = r - (p.2 i').1 := by
              rw [hneg]
              have heq : -((p.2 i').1 : ZMod r) = ((r - (p.2 i').1 : ℕ) : ZMod r) := by
                rw [Nat.cast_sub (p.2 i').2.le, ZMod.natCast_self, zero_sub]
              rw [heq, ZMod.val_natCast_of_lt (by omega)]
            rw [hval]; omega
          · let i' : Fin (t - 1) := ⟨i.1 - 1, by omega⟩
            let j' : Fin (t - 1) := ⟨j.1 - 1, by omega⟩
            have hi_emb : emb i' = i := Fin.ext (by dsimp [emb, i']; omega)
            have hj_emb : emb j' = j := Fin.ext (by dsimp [emb, j']; omega)
            have hij' : i' ≠ j' := fun h ↦ hij (by rw [← hi_emb, ← hj_emb, h])
            rw [← hi_emb, ← hj_emb]
            have hdiff : k (emb j') - k (emb i') = ((p.2 j').1 : ZMod r) - ((p.2 i').1 : ZMod r) := by
              linear_combination hk_emb j' - hk_emb i'
            rcases hp.2 hij' with hle | hge
            · have hval : (k (emb j') - k (emb i')).val = (p.2 j').1 - (p.2 i').1 := by
                rw [hdiff, ← Nat.cast_sub (by omega), ZMod.val_natCast_of_lt (by omega)]
              have hi_bd := hp.1 i'
              have hj_bd := hp.1 j'
              rw [hval]; omega
            · have hval : (k (emb j') - k (emb i')).val = r - ((p.2 i').1 - (p.2 j').1) := by
                have heq : ((p.2 j').1 : ZMod r) - ((p.2 i').1 : ZMod r) =
                    ((r - ((p.2 i').1 - (p.2 j').1) : ℕ) : ZMod r) := by
                  rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
                    Nat.cast_sub (by omega)]
                  ring
                rw [hdiff, heq, ZMod.val_natCast_of_lt (by omega)]
              have hi_bd := hp.1 i'
              have hj_bd := hp.1 j'
              rw [hval]; omega
      · refine Prod.ext hk0 ?_
        ext i
        simp [hk_emb i, ZMod.val_natCast_of_lt (p.2 i).2]
  -- Step 2: stars-and-bars bijection `anchored ≃ Equiv.Perm (Fin (t - 1)) × powersetCard (t - 1) (Fin L)`
  let L := r - t * m + t - 1
  have hanchored : anchored.card = L.descFactorial (t - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    let Pset := (Finset.univ : Finset (Fin L)).powersetCard (t - 1)
    have hPcard : (Finset.univ (α := Equiv.Perm (Fin (t - 1))) ×ˢ Pset).card =
        (t - 1).factorial * L.choose (t - 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hPcard]
    -- Every `c ∈ anchored` is injective, so sorting its image gives a unique `(σ, S)`
    have hc_inj : ∀ c ∈ anchored, Function.Injective c := by
      intro c hc i j hij
      simp only [anchored, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_contra hne
      rcases hc.2 hne with h1 | h2 <;> omega
    -- Forward map: sort the image of `c`, compress by `i ↦ val - (i + 1) * m + i`
    let sortEmb (c : Fin (t - 1) → Fin r) (hc : Function.Injective c) : Fin (t - 1) ↪o Fin r :=
      (Finset.univ.image c).orderEmbOfFin (by rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin])
    -- Helper: strict monotonicity on `Fin n → Fin M` gives `(f a).1 + (b.1 - a.1) ≤ (f b).1`
    have hstrict_gap : ∀ {n M : ℕ} (f : Fin n → Fin M), StrictMono f →
        ∀ a b : Fin n, a.1 ≤ b.1 → (f a).1 + (b.1 - a.1) ≤ (f b).1 := by
      intro n M f hf a b hab
      have hdiff : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < n) →
          (f ⟨k, by omega⟩).1 + d ≤ (f ⟨k + d, hk⟩).1 := by
        intro d
        induction d with
        | zero => intro k hk; simp
        | succ d ih =>
          intro k hk
          have hprev := ih k (by omega)
          have hlt : (f ⟨k + d, by omega⟩).1 < (f ⟨k + (d + 1), hk⟩).1 :=
            hf (Fin.mk_lt_mk.mpr (by omega))
          omega
      have h := hdiff (b.1 - a.1) a.1 (by omega)
      have h1 : (⟨a.1, by omega⟩ : Fin n) = a := Fin.ext rfl
      have h2 : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
      rwa [h1, h2] at h
    have hprod_tm : (t - 1) * m + m = t * m := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    have hbound_val : ∀ (S : Finset (Fin L)) (hcardS : S.card = t - 1) (j : Fin (t - 1)),
        (S.orderEmbOfFin hcardS j).1 + (j.1 + 1) * m - j.1 ≤ r - m ∧
        m ≤ (S.orderEmbOfFin hcardS j).1 + (j.1 + 1) * m - j.1 := by
      intro S hcardS j
      let embS := S.orderEmbOfFin hcardS
      have hlast := hstrict_gap embS embS.strictMono j ⟨t - 2, by omega⟩ (by dsimp; omega)
      have hltL : (embS ⟨t - 2, by omega⟩).1 < L := (embS ⟨t - 2, by omega⟩).2
      have hj_le : j.1 ≤ (j.1 + 1) * m := by nlinarith
      have hjm : (j.1 + 1) * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
      have hj_m : j.1 + m ≤ (j.1 + 1) * m := by nlinarith
      dsimp [embS, L] at hlast hltL ⊢
      exact ⟨by omega, by omega⟩
    -- Build the inverse map `(σ, S) ↦ c` cleanly, then use `Finset.card_bij` in the `(σ, S) → c` direction
    refine (Finset.card_bij
      (fun (p : Equiv.Perm (Fin (t - 1)) × Finset (Fin L)) (hp : p ∈ Finset.univ ×ˢ Pset) ↦
        let hcardS : p.2.card = t - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
        fun i : Fin (t - 1) ↦
          let j := p.1 i
          ⟨(p.2.orderEmbOfFin hcardS j).1 + (j.1 + 1) * m - j.1, by
            have hb := (hbound_val p.2 hcardS j).1
            omega⟩)
      ?_ ?_ ?_).symm
    · intro p hp
      have hcardS : p.2.card = t - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      simp only [anchored, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hb := hbound_val p.2 hcardS (p.1 i)
        exact ⟨hb.2, hb.1⟩
      · set a := p.1 i
        set b := p.1 j
        have hab : a ≠ b := fun h ↦ hij (p.1.injective h)
        rcases lt_or_gt_of_ne (fun h : a.1 = b.1 ↦ hab (Fin.ext h)) with hlt | hgt
        · left
          have hgap := hstrict_gap (p.2.orderEmbOfFin hcardS)
            (p.2.orderEmbOfFin hcardS).strictMono a b hlt.le
          have h1 : a.1 ≤ (a.1 + 1) * m := by nlinarith
          have h2 : b.1 ≤ (b.1 + 1) * m := by nlinarith
          have h3 : (a.1 + 1) * m + (b.1 - a.1) * m = (b.1 + 1) * m := by
            rw [← Nat.add_mul]; congr 1; omega
          have h4 : m ≤ (b.1 - a.1) * m := Nat.le_mul_of_pos_left m (by omega)
          omega
        · right
          have hgap := hstrict_gap (p.2.orderEmbOfFin hcardS)
            (p.2.orderEmbOfFin hcardS).strictMono b a hgt.le
          have h1 : a.1 ≤ (a.1 + 1) * m := by nlinarith
          have h2 : b.1 ≤ (b.1 + 1) * m := by nlinarith
          have h3 : (b.1 + 1) * m + (a.1 - b.1) * m = (a.1 + 1) * m := by
            rw [← Nat.add_mul]; congr 1; omega
          have h4 : m ≤ (a.1 - b.1) * m := Nat.le_mul_of_pos_left m (by omega)
          omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hcard1 : p₁.2.card = t - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).2
      have hcard2 : p₂.2.card = t - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).2
      let e1 : Fin (t - 1) ↪o Fin L := p₁.2.orderEmbOfFin hcard1
      let e2 : Fin (t - 1) ↪o Fin L := p₂.2.orderEmbOfFin hcard2
      let f1 : Fin (t - 1) → ℕ := fun a ↦ (e1 a).1 + (a.1 + 1) * m - a.1
      let f2 : Fin (t - 1) → ℕ := fun a ↦ (e2 a).1 + (a.1 + 1) * m - a.1
      have hf1_strict : StrictMono f1 := by
        intro a b hab
        have hlt : (e1 a).1 < (e1 b).1 := e1.strictMono hab
        have h1 : a.1 < b.1 := hab
        have ha_le : a.1 ≤ (a.1 + 1) * m := by nlinarith
        have hb_le : b.1 ≤ (b.1 + 1) * m := by nlinarith
        have h2 : (a.1 + 1) * m + (b.1 - a.1) * m = (b.1 + 1) * m := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : b.1 - a.1 ≤ (b.1 - a.1) * m := Nat.le_mul_of_pos_right _ (by omega)
        dsimp [f1]
        omega
      have hf2_strict : StrictMono f2 := by
        intro a b hab
        have hlt : (e2 a).1 < (e2 b).1 := e2.strictMono hab
        have h1 : a.1 < b.1 := hab
        have ha_le : a.1 ≤ (a.1 + 1) * m := by nlinarith
        have hb_le : b.1 ≤ (b.1 + 1) * m := by nlinarith
        have h2 : (a.1 + 1) * m + (b.1 - a.1) * m = (b.1 + 1) * m := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : b.1 - a.1 ≤ (b.1 - a.1) * m := Nat.le_mul_of_pos_right _ (by omega)
        dsimp [f2]
        omega
      have hval_eq : ∀ i : Fin (t - 1), f1 (p₁.1 i) = f2 (p₂.1 i) :=
        fun i ↦ congrArg Fin.val (congrFun heq i)
      have hperm_eq : p₁.1 = p₂.1 := by
        let σ : Equiv.Perm (Fin (t - 1)) := p₁.1.symm.trans p₂.1
        have hσ_mono : StrictMono σ := by
          intro a b hab
          have h1 : f1 a < f1 b := hf1_strict hab
          have h2 : f2 (σ a) = f1 a := by
            simpa [σ] using (hval_eq (p₁.1.symm a)).symm
          have h3 : f2 (σ b) = f1 b := by
            simpa [σ] using (hval_eq (p₁.1.symm b)).symm
          exact hf2_strict.lt_iff_lt.mp (by rw [h2, h3]; exact h1)
        have hσ_id : ∀ a : Fin (t - 1), σ a = a := by
          have hge_nat : ∀ k : ℕ, (hk : k < t - 1) → k ≤ (σ ⟨k, hk⟩).1 := by
            intro k
            induction k with
            | zero => intro _; exact Nat.zero_le _
            | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hlt : (σ ⟨k, by omega⟩).1 < (σ ⟨k + 1, hk⟩).1 :=
                hσ_mono (Fin.mk_lt_mk.mpr (by omega))
              omega
          have hge : ∀ a : Fin (t - 1), a.1 ≤ (σ a).1 := fun a ↦ hge_nat a.1 a.2
          have hle : ∀ a : Fin (t - 1), (σ a).1 ≤ a.1 := by
            intro a
            have hsum_eq : ∑ x : Fin (t - 1), (σ x).1 = ∑ x : Fin (t - 1), x.1 :=
              Equiv.sum_comp σ (fun x : Fin (t - 1) ↦ x.1)
            by_contra hgt
            push Not at hgt
            have hstrict : ∑ x : Fin (t - 1), x.1 < ∑ x : Fin (t - 1), (σ x).1 :=
              Finset.sum_lt_sum (fun x _ ↦ hge x) ⟨a, Finset.mem_univ _, hgt⟩
            omega
          intro a
          exact Fin.ext (le_antisymm (hle a) (hge a))
        refine Equiv.ext fun i ↦ ?_
        simpa [σ] using (hσ_id (p₁.1 i)).symm
      have he_eq : ∀ a : Fin (t - 1), e1 a = e2 a := by
        intro a
        have hfa : f1 a = f2 a := by
          have := hval_eq (p₁.1.symm a)
          rw [hperm_eq] at this
          simpa [hperm_eq] using this
        dsimp [f1, f2] at hfa
        have ha_le : a.1 ≤ (a.1 + 1) * m := by nlinarith
        exact Fin.ext (by omega)
      have hS_eq : p₁.2 = p₂.2 := by
        ext x
        rw [← Finset.mem_coe, ← Finset.mem_coe,
          ← Finset.range_orderEmbOfFin p₁.2 hcard1, ← Finset.range_orderEmbOfFin p₂.2 hcard2]
        simp only [Set.mem_range]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨a, (he_eq a).symm⟩
        · rintro ⟨a, rfl⟩; exact ⟨a, he_eq a⟩
      exact Prod.ext hperm_eq hS_eq
    · intro c hc
      have hinj := hc_inj c hc
      simp only [anchored, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      let e : Fin (t - 1) ↪o Fin r := sortEmb c hinj
      have he_mem : ∀ a : Fin (t - 1), ∃ i : Fin (t - 1), c i = e a := by
        intro a
        have hmem : e a ∈ Finset.univ.image c :=
          Finset.orderEmbOfFin_mem (Finset.univ.image c)
            (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]) a
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      have he_bd : ∀ a : Fin (t - 1), m ≤ (e a).1 ∧ (e a).1 ≤ r - m := by
        intro a
        rcases he_mem a with ⟨i, hi⟩
        rw [← hi]
        exact hc.1 i
      have he_step : ∀ a b : Fin (t - 1), a.1 < b.1 → (e a).1 + m ≤ (e b).1 := by
        intro a b hab
        rcases he_mem a with ⟨i, hi⟩
        rcases he_mem b with ⟨j, hj⟩
        have hlt : (e a).1 < (e b).1 := e.strictMono hab
        have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; omega
        rcases hc.2 hij with h1 | h2
        · rw [hi, hj] at h1; exact h1
        · rw [hi, hj] at h2; omega
      have he_gap : ∀ a b : Fin (t - 1), a.1 ≤ b.1 → (e a).1 + (b.1 - a.1) * m ≤ (e b).1 := by
        intro a b hab
        have haux : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < t - 1) →
            (e ⟨k, by omega⟩).1 + d * m ≤ (e ⟨k + d, hk⟩).1 := by
          intro d
          induction d with
          | zero => intro k _; simp
          | succ d ih =>
            intro k hk
            have hprev := ih k (by omega)
            have hst := he_step ⟨k + d, by omega⟩ ⟨k + (d + 1), hk⟩ (Fin.mk_lt_mk.mpr (by omega))
            have : (d + 1) * m = d * m + m := by rw [Nat.add_mul, one_mul]
            omega
        have h := haux (b.1 - a.1) a.1 (by omega)
        have h1 : (⟨a.1, by omega⟩ : Fin (t - 1)) = a := Fin.ext rfl
        have h2 : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (t - 1)) = b := Fin.ext (by dsimp; omega)
        rwa [h1, h2] at h
      have he_cumul : ∀ a : Fin (t - 1), (a.1 + 1) * m ≤ (e a).1 := by
        intro a
        have h0 := (he_bd ⟨0, by omega⟩).1
        have hgap := he_gap ⟨0, by omega⟩ a (Nat.zero_le _)
        have hrew : (a.1 + 1) * m = m + a.1 * m := by rw [Nat.add_mul, one_mul, add_comm]
        dsimp only at hgap
        rw [Nat.sub_zero] at hgap
        omega
      have he_upper : ∀ a : Fin (t - 1), (e a).1 + (t - 1 - a.1) * m ≤ r := by
        intro a
        have hgap := he_gap a ⟨t - 2, by omega⟩ (by dsimp; omega)
        have hlast := (he_bd ⟨t - 2, by omega⟩).2
        have hmul : (t - 1 - a.1) * m = (t - 2 - a.1) * m + m := by
          calc
            (t - 1 - a.1) * m = ((t - 2 - a.1) + 1) * m := by congr 1; omega
            _ = (t - 2 - a.1) * m + m := by rw [Nat.add_mul, one_mul]
        dsimp only at hgap
        omega
      let g : Fin (t - 1) → Fin L := fun a ↦
        ⟨(e a).1 + a.1 - (a.1 + 1) * m, by
          have h1 := he_cumul a
          have h2 := he_upper a
          have h3 : (a.1 + 1) * m + (t - 1 - a.1) * m = t * m := by
            rw [← Nat.add_mul]; congr 1; omega
          omega⟩
      have hg_strict : StrictMono g := by
        intro a b hab
        have h1 := he_cumul a
        have h2 := he_cumul b
        have hgap := he_gap a b hab.le
        have hmul : (a.1 + 1) * m + (b.1 - a.1) * m = (b.1 + 1) * m := by
          rw [← Nat.add_mul]; congr 1; omega
        exact Fin.mk_lt_mk.mpr (by
          have hlt : a.1 < b.1 := hab
          omega)
      let S : Finset (Fin L) := Finset.univ.image g
      have hScard : S.card = t - 1 := by
        rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ, Fintype.card_fin]
      have hex_σ : ∀ i : Fin (t - 1), ∃ a : Fin (t - 1), e a = c i := by
        intro i
        have hmem : c i ∈ Set.range e := by
          have hrange := Finset.range_orderEmbOfFin (Finset.univ.image c)
            (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
          change c i ∈ Set.range ((Finset.univ.image c).orderEmbOfFin _)
          rw [hrange]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_univ i))
        exact hmem
      let f_inv : Fin (t - 1) → Fin (t - 1) := fun i ↦ Classical.choose (hex_σ i)
      have hf_inv_spec : ∀ i, e (f_inv i) = c i := fun i ↦ Classical.choose_spec (hex_σ i)
      have hf_inv_inj : Function.Injective f_inv := by
        intro i j hij
        exact hinj ((hf_inv_spec i).symm.trans (by rw [hij]; exact hf_inv_spec j))
      let σ : Equiv.Perm (Fin (t - 1)) :=
        Equiv.ofBijective f_inv (Finite.injective_iff_bijective.mp hf_inv_inj)
      refine ⟨(σ, S), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩⟩, ?_⟩
      have hembS_eq : g = S.orderEmbOfFin hScard :=
        Finset.orderEmbOfFin_unique hScard
          (fun x ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)) hg_strict
      ext i
      have hga : (S.orderEmbOfFin hScard (σ i)).1 = (g (σ i)).1 :=
        congrArg Fin.val (congrFun hembS_eq.symm (σ i))
      dsimp only
      rw [hga]
      have hcum := he_cumul (σ i)
      have hle_am : (σ i).1 ≤ ((σ i).1 + 1) * m := by nlinarith
      change (e (σ i)).1 + (σ i).1 - ((σ i).1 + 1) * m + ((σ i).1 + 1) * m - (σ i).1 = (c i).1
      have hres : (e (σ i)).1 + (σ i).1 - ((σ i).1 + 1) * m + ((σ i).1 + 1) * m - (σ i).1 =
          (e (σ i)).1 := by omega
      rw [hres]
      exact congrArg Fin.val (hf_inv_spec i)
  rw [htrans, hanchored]

/-- **Theorem 2(2)(a) (Exact Cyclic-Quotient Group Realization, `cyclic_quotient_exact_alphaT`):**
For ANY finite group `G`, any surjective homomorphism `φ : G →* Multiplicative (ZMod r)` (`r ≥ 1`),
any `t ≥ 2`, and any `m ≥ 1` with `t * m ≤ r`, the union of `m` consecutive cosets
`D = {g ∈ G | (toAdd (φ g)).val < m}` has exact density `|D| / |G| = m / r` and exact `t`-way
separated key fraction `α_t(D, ..., D) = ∏_{j=1}^{t-1} (1 - (t*m - j)/r)`. -/
theorem cyclic_quotient_exact_alphaT {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {r t m : ℕ} [NeZero r] (ht : 2 ≤ t) (hm : 1 ≤ m) (htm : t * m ≤ r)
    (φ : G →* Multiplicative (ZMod r)) (hsurj : Function.Surjective φ) :
    let D : Finset G := Finset.univ.filter fun g ↦ (Multiplicative.toAdd (φ g)).val < m
    (D.card : ℚ) / (Fintype.card G : ℚ) = (m : ℚ) / (r : ℚ) ∧
    alphaT (fun _ : Fin t ↦ D) =
      ∏ j ∈ Finset.Ico 1 t, (1 - ((t * m - j : ℕ) : ℚ) / (r : ℚ)) := by
  intro D
  have hr_pos : 0 < r := NeZero.pos r
  have hN_pos : 0 < Fintype.card G := Fintype.card_pos
  -- Every fiber of `φ` has the exact same cardinality `K_card = Fintype.card φ.ker`
  let Kcard := (Finset.univ.filter fun g : G ↦ φ g = 1).card
  have hfiber_card : ∀ z : Multiplicative (ZMod r),
      (Finset.univ.filter fun g : G ↦ φ g = z).card = Kcard := by
    intro z
    rcases hsurj z with ⟨g₀, rfl⟩
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨g₀ * k, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hk, mul_one]
  have hN_eq : Fintype.card G = r * Kcard := by
    have hpart : (Finset.univ : Finset G) =
        (Finset.univ : Finset (Multiplicative (ZMod r))).biUnion fun z ↦
          Finset.univ.filter fun g : G ↦ φ g = z := by
      ext g; simp
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_univ, Finset.card_biUnion] at hcard
    · simp_rw [hfiber_card] at hcard
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr Multiplicative.toAdd,
        ZMod.card, smul_eq_mul] at hcard
      exact hcard
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hK_pos : 0 < Kcard := by
    rcases Nat.eq_zero_or_pos Kcard with h0 | hp
    · rw [h0, mul_zero] at hN_eq; omega
    · exact hp
  -- Cardinality of `D`: `m * Kcard`
  have hD_card : D.card = m * Kcard := by
    let target : Finset (Multiplicative (ZMod r)) :=
      Finset.univ.filter fun z ↦ (Multiplicative.toAdd z).val < m
    have htarget_card : target.card = m := by
      have hm_le_r : m ≤ r := by
        calc
          m ≤ t * m := Nat.le_mul_of_pos_left m (by omega)
          _ ≤ r := htm
      have himg : target = (Finset.range m).image fun j : ℕ ↦ Multiplicative.ofAdd (j : ZMod r) := by
        ext z
        simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · intro hz
          exact ⟨(Multiplicative.toAdd z).val, hz, by simp⟩
        · rintro ⟨j, hj, rfl⟩
          simp [ZMod.val_natCast_of_lt (by omega : j < r), hj]
      rw [himg, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have hval := congrArg (fun z ↦ (Multiplicative.toAdd z).val) hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      simpa [ZMod.val_natCast_of_lt (by omega : a < r),
        ZMod.val_natCast_of_lt (by omega : b < r)] using hval
    have hpart : D = target.biUnion fun z ↦ Finset.univ.filter fun g : G ↦ φ g = z := by
      ext g
      simp only [D, target, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hg ↦ ⟨φ g, hg, rfl⟩, fun ⟨_, hz, heq⟩ ↦ heq ▸ hz⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hfiber_card]
      rw [Finset.sum_const, htarget_card, smul_eq_mul]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  -- Membership in `K • D` depends only on `toAdd (φ g) ∈ cyclicInterval r m (toAdd (φ K))`
  have hsmul_iff : ∀ (K g : G), g ∈ K • D ↔
      Multiplicative.toAdd (φ g) ∈ cyclicInterval r m (Multiplicative.toAdd (φ K)) := by
    intro K g
    rw [Finset.mem_smul_finset]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, cyclicInterval, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨(Multiplicative.toAdd (φ d)).val, hd, ?_⟩
      change Multiplicative.toAdd (φ K) + ((Multiplicative.toAdd (φ d)).val : ZMod r) =
        Multiplicative.toAdd (φ (K * d))
      rw [map_mul, toAdd_mul, ZMod.natCast_zmod_val]
    · rintro ⟨j, hj, hadd⟩
      refine ⟨K⁻¹ * g, ?_, by change K * (K⁻¹ * g) = g; group⟩
      have hsub : Multiplicative.toAdd (φ (K⁻¹ * g)) = (j : ZMod r) := by
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
        linear_combination -hadd
      have hj_lt_r : j < r := by
        have : m ≤ t * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      rw [hsub, ZMod.val_natCast_of_lt hj_lt_r]
      exact hj
  have hdisj_iff : ∀ (K₁ K₂ : G), Disjoint (K₁ • D) (K₂ • D) ↔
      Disjoint (cyclicInterval r m (Multiplicative.toAdd (φ K₁)))
               (cyclicInterval r m (Multiplicative.toAdd (φ K₂))) := by
    intro K₁ K₂
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h z hz1 hz2
      rcases hsurj (Multiplicative.ofAdd z) with ⟨g, hg⟩
      have hzg : Multiplicative.toAdd (φ g) = z := by rw [hg]; rfl
      exact h ((hsmul_iff K₁ g).mpr (hzg.symm ▸ hz1)) ((hsmul_iff K₂ g).mpr (hzg.symm ▸ hz2))
    · intro h g hg1 hg2
      exact h ((hsmul_iff K₁ g).mp hg1) ((hsmul_iff K₂ g).mp hg2)
  -- Pull back `sepKeySetT` along `φ^t`
  let goodZ : Finset (Fin t → ZMod r) :=
    Finset.univ.filter fun k ↦
      Pairwise fun i j ↦ Disjoint (cyclicInterval r m (k i)) (cyclicInterval r m (k j))
  have hsep_card : (sepKeySetT (fun _ : Fin t ↦ D)).card = goodZ.card * Kcard ^ t := by
    have hpart : sepKeySetT (fun _ : Fin t ↦ D) =
        goodZ.biUnion fun k ↦
          Finset.univ.filter fun K : Fin t → G ↦ (fun i ↦ Multiplicative.toAdd (φ (K i))) = k := by
      ext K
      simp only [sepKeySetT, goodZ, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      constructor
      · intro hK
        refine ⟨fun i ↦ Multiplicative.toAdd (φ (K i)), ?_, rfl⟩
        intro i j hij
        exact (hdisj_iff (K i) (K j)).mp (hK hij)
      · rintro ⟨k, hk, rfl⟩ i j hij
        exact (hdisj_iff (K i) (K j)).mpr (hk hij)
    rw [hpart, Finset.card_biUnion]
    · have hfib : ∀ k : Fin t → ZMod r,
          (Finset.univ.filter fun K : Fin t → G ↦
            (fun i ↦ Multiplicative.toAdd (φ (K i))) = k).card = Kcard ^ t := by
        intro k
        have heq : (Finset.univ.filter fun K : Fin t → G ↦
              (fun i ↦ Multiplicative.toAdd (φ (K i))) = k) =
            Fintype.piFinset fun i : Fin t ↦
              Finset.univ.filter fun g : G ↦ φ g = Multiplicative.ofAdd (k i) := by
          ext K
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          simp only [Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro h i
            have hi := congrFun h i
            rw [← hi]; rfl
          · intro h
            ext i
            rw [h i]; rfl
        rw [heq, Fintype.card_piFinset]
        simp_rw [hfiber_card]
        simp
      simp_rw [hfib]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro K ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  -- Express `descFactorial` as `∏_{j=1}^{t-1} (r - (t * m - j))`
  have hdesc_prod : ((r - t * m + t - 1).descFactorial (t - 1) : ℚ) =
      ∏ j ∈ Finset.Ico 1 t, ((r : ℚ) - ((t * m - j : ℕ) : ℚ)) := by
    have hnat : (r - t * m + t - 1).descFactorial (t - 1) =
        ∏ j ∈ Finset.Ico 1 t, (r - (t * m - j)) := by
      have hrange : ∀ n a : ℕ, n.descFactorial a = ∏ i ∈ Finset.range a, (n - i) := by
        intro n a
        induction a with
        | zero => simp
        | succ a ih =>
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
      rw [hrange]
      refine Finset.prod_bij (fun i _ ↦ t - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨t - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        have ht_le_tm : t ≤ t * m := Nat.le_mul_of_pos_right t (by omega)
        have htm_gt : t - 1 - i ≤ t * m := by omega
        omega
    rw [hnat]
    push_cast
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : t * m - j ≤ r := by omega
    rw [Nat.cast_sub hj_le]
  refine ⟨?_, ?_⟩
  · rw [hD_card, hN_eq]
    push_cast
    have hK_ne : (Kcard : ℚ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    field_simp
  · unfold alphaT
    rw [hsep_card, cyclic_interval_sep_card ht hm htm, hN_eq]
    push_cast
    rw [hdesc_prod, mul_pow]
    have hK_ne : (Kcard : ℚ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hpow_split : (r : ℚ) ^ t = (r : ℚ) * (r : ℚ) ^ (t - 1) := by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiv_prod : (∏ j ∈ Finset.Ico 1 t, ((r : ℚ) - ((t * m - j : ℕ) : ℚ))) / (r : ℚ) ^ (t - 1) =
        ∏ j ∈ Finset.Ico 1 t, (1 - ((t * m - j : ℕ) : ℚ) / (r : ℚ)) := by
      have hcard_ico : (Finset.Ico 1 t).card = t - 1 := Nat.card_Ico 1 t
      rw [← hcard_ico, ← Finset.prod_const (r : ℚ), ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sub_div, div_self hr_ne]
    rw [← hdiv_prod, hpow_split]
    field_simp

/-! ## Suite C: Single-Query `K_out`-Averaging, Exact Non-Abelian Inclusion-Exclusion & Lemma 3.3 Constants -/

/-- **Lemma 3.1 (`kout_averaging_single_query`):**
Over every finite group `G`, for any `z, y ∈ G`, `#{K ∈ G | K * z = y} = 1`; consequently,
for any `t`-call PRF `F_K(x) = K_out * ∏_a π(K_a * x_a)`, each output `y ∈ G` is attained by
exactly one output key `K_out ∈ G`. -/
theorem kout_averaging_single_query {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    (∀ z y : G, (Finset.univ.filter fun K : G ↦ K * z = y).card = 1) ∧
    (∀ (t : ℕ) (π : G ≃ G) (K_in x : Fin t → G) (y : G),
      (Finset.univ.filter fun K_out : G ↦
        K_out * (List.ofFn fun a : Fin t ↦ π (K_in a * x a)).prod = y).card = 1) := by
  have hbase : ∀ z y : G, (Finset.univ.filter fun K : G ↦ K * z = y).card = 1 := by
    intro z y
    have hsing : (Finset.univ.filter fun K : G ↦ K * z = y) = {y * z⁻¹} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact eq_mul_inv_iff_mul_eq.symm
    rw [hsing, Finset.card_singleton]
  exact ⟨hbase, fun t π K_in x y ↦ hbase _ y⟩

/-- Sandwiched ordered product `A_0 * x_0 * A_1 * x_1 * ⋯ * x_{s-1} * A_s` in any group `G`. -/
def sandwichedProd {G : Type*} [Group G] : ∀ {s : ℕ}, (Fin (s + 1) → G) → (Fin s → G) → G
  | 0, A, _ => A 0
  | _ + 1, A, x => A 0 * x 0 * sandwichedProd (A ∘ Fin.succ) (x ∘ Fin.succ)

lemma sandwichedProd_ones {G : Type*} [Group G] :
    ∀ {s : ℕ} (x : Fin s → G),
      sandwichedProd (fun _ : Fin (s + 1) ↦ (1 : G)) x = (List.ofFn x).prod
  | 0, _ => by simp [sandwichedProd]
  | s + 1, x => by
    rw [sandwichedProd, List.ofFn_succ, List.prod_cons, one_mul]
    have hcomp : ((fun _ : Fin (s + 2) ↦ (1 : G)) ∘ Fin.succ) = fun _ : Fin (s + 1) ↦ (1 : G) := rfl
    rw [hcomp, sandwichedProd_ones (x ∘ Fin.succ)]
    rfl

/-- Latin splitting of `sandwichedProd A x` when a single coordinate `k : Fin s` varies. -/
lemma sandwichedProd_update {G : Type*} [Group G] :
    ∀ {s : ℕ} (A : Fin (s + 1) → G) (x : Fin s → G) (k : Fin s),
      ∃ L R : G, ∀ g : G, sandwichedProd A (Function.update x k g) = L * g * R
  | 0, _, _, k => k.elim0
  | s + 1, A, x, k => by
    refine Fin.cases ?_ ?_ k
    · refine ⟨A 0, sandwichedProd (A ∘ Fin.succ) (x ∘ Fin.succ), fun g ↦ ?_⟩
      have htail : (Function.update x 0 g) ∘ Fin.succ = x ∘ Fin.succ := by ext i; simp
      rw [sandwichedProd, Function.update_self, htail]
    · intro k'
      obtain ⟨L', R', h'⟩ := sandwichedProd_update (A ∘ Fin.succ) (x ∘ Fin.succ) k'
      refine ⟨A 0 * x 0 * L', R', fun g ↦ ?_⟩
      have htail : (Function.update x k'.succ g) ∘ Fin.succ =
          Function.update (x ∘ Fin.succ) k' g := by
        ext i
        by_cases hi : i = k'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Function.update_of_ne (Fin.succ_inj.ne.mpr hi)]
      rw [sandwichedProd, Function.update_of_ne (Fin.succ_ne_zero k').symm, htail, h' g]
      group

lemma sandwichedProd_unique_solution {G : Type*} [Group G] {s : ℕ}
    (A : Fin (s + 1) → G) (x : Fin s → G) (k : Fin s) (lam : G) :
    ∃! g : G, sandwichedProd A (Function.update x k g) = lam := by
  obtain ⟨L, R, hLR⟩ := sandwichedProd_update A x k
  refine ⟨L⁻¹ * lam * R⁻¹, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [hLR]
    group
  · dsimp only at hg
    rw [hLR] at hg
    calc
      g = L⁻¹ * (L * g * R) * R⁻¹ := by group
      _ = L⁻¹ * lam * R⁻¹ := by rw [hg]

/-- **Theorem 3(3) & Lemma 3.4(1) (Exact Non-Abelian Multi-Set Sandwiched Inclusion-Exclusion,
`nonabelian_multiset_inclusion_exclusion`):**
Over every finite group `G` of order `N`, every `s ≥ 1`, every tuple of forbidden sets
`V : Fin s → Finset G`, every interleaved constant tuple `A : Fin (s + 1) → G`, and every `λ ∈ G`,
`N * #{x | (∀ i, x i ∉ V i) ∧ sandwichedProd A x = λ} = ∏ i, (N - |V i|) + (-1)^s * (N * #{x | (∀ i, x i ∈ V i) ∧ sandwichedProd A x = λ} - ∏ i, |V i|)`
in `ℤ`. -/
theorem nonabelian_multiset_inclusion_exclusion {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {s : ℕ} (_hs : 1 ≤ s) (V : Fin s → Finset G) (A : Fin (s + 1) → G) (lam : G) :
    (Fintype.card G : ℤ) *
      ((Finset.univ.filter fun x : Fin s → G ↦
        (∀ i, x i ∉ V i) ∧ sandwichedProd A x = lam).card : ℤ) =
      (∏ i : Fin s, ((Fintype.card G : ℤ) - ((V i).card : ℤ))) +
      (-1 : ℤ) ^ s *
        ((Fintype.card G : ℤ) *
          ((Finset.univ.filter fun x : Fin s → G ↦
            (∀ i, x i ∈ V i) ∧ sandwichedProd A x = lam).card : ℤ) -
          ∏ i : Fin s, ((V i).card : ℤ)) := by
  let N : ℕ := Fintype.card G
  let countIn (J : Finset (Fin s)) : ℕ :=
    (Finset.univ.filter fun x : Fin s → G ↦
      (∀ i ∈ J, x i ∈ V i) ∧ sandwichedProd A x = lam).card
  -- Step 1: Inclusion-exclusion over `J : Finset (Fin s)`
  have hie : ((Finset.univ.filter fun x : Fin s → G ↦
      (∀ i, x i ∉ V i) ∧ sandwichedProd A x = lam).card : ℤ) =
      ∑ J : Finset (Fin s), (-1 : ℤ) ^ J.card * (countIn J : ℤ) := by
    have hpoint : ∀ x : Fin s → G,
        (if (∀ i, x i ∉ V i) ∧ sandwichedProd A x = lam then (1 : ℤ) else 0) =
        ∑ J : Finset (Fin s), (-1 : ℤ) ^ J.card *
          (if (∀ i ∈ J, x i ∈ V i) ∧ sandwichedProd A x = lam then (1 : ℤ) else 0) := by
      intro x
      by_cases hprod : sandwichedProd A x = lam
      · simp only [hprod, and_true]
        let B : Finset (Fin s) := Finset.univ.filter fun i ↦ x i ∈ V i
        have hsub : ∀ J : Finset (Fin s), (∀ i ∈ J, x i ∈ V i) ↔ J ∈ B.powerset := by
          intro J
          simp [B, Finset.subset_iff]
        simp_rw [hsub]
        have hrew : (∑ J : Finset (Fin s), (-1 : ℤ) ^ J.card * (if J ∈ B.powerset then 1 else 0)) =
            ∑ J ∈ B.powerset, (-1 : ℤ) ^ J.card := by
          have hfilt : (Finset.univ.filter fun J : Finset (Fin s) ↦ J ∈ B.powerset) = B.powerset := by
            ext J; simp
          simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilt]
        rw [hrew]
        by_cases hB : B = ∅
        · have hall : ∀ i, x i ∉ V i := by
            intro i hi
            have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hB] at this
            exact Finset.notMem_empty i this
          simp [hB, hall]
        · have hnot : ¬ ∀ i, x i ∉ V i := by
            intro hall
            apply hB
            ext i
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            exact hall i
          simp only [hnot, ↓reduceIte]
          have hpow_sum : (∑ J ∈ B.powerset, (-1 : ℤ) ^ J.card) = 0 := by
            have hprod := Finset.prod_add (fun _ : Fin s ↦ (-1 : ℤ)) (fun _ : Fin s ↦ (1 : ℤ)) B
            have hlhs : (∏ _i ∈ B, ((-1 : ℤ) + 1)) = 0 := by
              rcases Finset.ne_empty_iff_nonempty.mp hB with ⟨i₀, hi₀⟩
              exact Finset.prod_eq_zero hi₀ (by ring)
            rw [hlhs] at hprod
            have hrhs : (∑ J ∈ B.powerset, (∏ _i ∈ J, (-1 : ℤ)) * ∏ _i ∈ B \ J, (1 : ℤ)) =
                ∑ J ∈ B.powerset, (-1 : ℤ) ^ J.card := by
              refine Finset.sum_congr rfl fun J _ ↦ by simp
            linarith
          exact hpow_sum.symm
      · simp [hprod]
    have hL : ((Finset.univ.filter fun x : Fin s → G ↦
          (∀ i, x i ∉ V i) ∧ sandwichedProd A x = lam).card : ℤ) =
        ∑ x : Fin s → G, if (∀ i, x i ∉ V i) ∧ sandwichedProd A x = lam then (1 : ℤ) else 0 := by
      simp
    rw [hL]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.mul_sum]
    simp [countIn]
  -- Step 2: For every proper subset `J ≠ Finset.univ`, `N * countIn J = (∏ i ∈ J, |V i|) * N ^ Jᶜ.card`
  have hproper : ∀ J : Finset (Fin s), J ≠ Finset.univ →
      N * countIn J = (∏ i ∈ J, (V i).card) * N ^ Jᶜ.card := by
    intro J hJ
    have hex : ∃ k : Fin s, k ∉ J := by
      by_contra hall
      push Not at hall
      exact hJ (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨k, hk⟩
    -- Biject `{x | (∀ i ∈ J, x i ∈ V i) ∧ prod = lam}` with choices on `{i ≠ k}` constrained on `J`
    let restSet : Finset ({i : Fin s // i ≠ k} → G) :=
      Fintype.piFinset fun i : {i : Fin s // i ≠ k} ↦ if i.1 ∈ J then V i.1 else Finset.univ
    have hcount_eq : countIn J = restSet.card := by
      refine Finset.card_bij (fun x _ i ↦ x i.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Fintype.mem_piFinset]
        intro i
        split_ifs with hi
        · exact hx.1 i.1 hi
        · exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ hrest
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have huniq := sandwichedProd_unique_solution A x₁ k lam
        have hx2_upd : Function.update x₁ k (x₂ k) = x₂ := by
          ext i
          by_cases hi : i = k
          · subst hi; simp
          · rw [Function.update_of_ne hi]
            exact congrFun hrest ⟨i, hi⟩
        have hx1_eq : x₁ k = Classical.choose huniq :=
          (Classical.choose_spec huniq).2 (x₁ k) (by simpa using hx₁.2)
        have hx2_eq : x₂ k = Classical.choose huniq :=
          (Classical.choose_spec huniq).2 (x₂ k) (by dsimp only; rw [hx2_upd]; exact hx₂.2)
        ext i
        by_cases hi : i = k
        · subst hi; exact hx1_eq.trans hx2_eq.symm
        · exact congrFun hrest ⟨i, hi⟩
      · intro y hy
        rw [Fintype.mem_piFinset] at hy
        let x0 : Fin s → G := fun i ↦ if hi : i = k then 1 else y ⟨i, hi⟩
        have huniq := sandwichedProd_unique_solution A x0 k lam
        let x : Fin s → G := Function.update x0 k (Classical.choose huniq)
        refine ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i hi ↦ ?_, (Classical.choose_spec huniq).1⟩
          have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
          have hxi : x i = y ⟨i, hik⟩ := by simp [x, x0, hik]
          rw [hxi]
          have := hy ⟨i, hik⟩
          simpa [hi] using this
        · ext ⟨i, hi⟩
          simp [x, x0, hi]
    rw [hcount_eq, Fintype.card_piFinset]
    -- Rewrite the product over `{i // i ≠ k}` into product over `J` times `N ^ (Jᶜ.card - 1)`
    have hprod_split : (∏ i : {i : Fin s // i ≠ k}, (if i.1 ∈ J then V i.1 else Finset.univ).card) =
        (∏ i ∈ J, (V i).card) * N ^ (Jᶜ.card - 1) := by
      have huniv_eq : (Finset.univ : Finset {i : Fin s // i ≠ k}) =
          (Finset.univ.filter fun i : {i : Fin s // i ≠ k} ↦ i.1 ∈ J) ∪
          (Finset.univ.filter fun i : {i : Fin s // i ≠ k} ↦ i.1 ∉ J) := by
        ext i; simp [em]
      have hdisj_filt : Disjoint
          (Finset.univ.filter fun i : {i : Fin s // i ≠ k} ↦ i.1 ∈ J)
          (Finset.univ.filter fun i : {i : Fin s // i ≠ k} ↦ i.1 ∉ J) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [huniv_eq, Finset.prod_union hdisj_filt]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : {i : Fin s // i ≠ k} ↦ i.1 ∈ J),
          (if i.1 ∈ J then V i.1 else Finset.univ).card) = ∏ i ∈ J, (V i).card := by
        refine Finset.prod_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi
          have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
          exact ⟨⟨i, hik⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · intro i hi; simp [(Finset.mem_filter.mp hi).2]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : {i : Fin s // i ≠ k} ↦ i.1 ∉ J),
          (if i.1 ∈ J then V i.1 else Finset.univ).card) = N ^ (Jᶜ.card - 1) := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : {i : Fin s // i ≠ k} ↦ i.1 ∉ J),
            (if i.1 ∈ J then V i.1 else Finset.univ).card = N := by
          intro i hi
          simp [(Finset.mem_filter.mp hi).2, N]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        congr 1
        have hcard_eq : (Finset.univ.filter (fun i : {i : Fin s // i ≠ k} ↦ i.1 ∉ J)).card =
            (Jᶜ.erase k).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            rcases Finset.mem_erase.mp hi with ⟨hik, hcompl⟩
            exact ⟨⟨i, hik⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hcompl⟩, rfl⟩
        rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_compl.mpr hk)]
      rw [h1, h2]
    rw [hprod_split]
    have hJc_pos : 1 ≤ Jᶜ.card := Finset.one_le_card.mpr ⟨k, Finset.mem_compl.mpr hk⟩
    have hexp : (Jᶜ.card - 1) + 1 = Jᶜ.card := by omega
    calc
      N * ((∏ i ∈ J, (V i).card) * N ^ (Jᶜ.card - 1)) =
          (∏ i ∈ J, (V i).card) * (N ^ (Jᶜ.card - 1) * N) := by ring
      _ = (∏ i ∈ J, (V i).card) * N ^ Jᶜ.card := by rw [← pow_succ, hexp]
  -- Step 3: Substitute into `N * hie` and evaluate the binomial sum via `Fintype.prod_add`
  rw [hie, Finset.mul_sum]
  have hsplit : (∑ J : Finset (Fin s), (N : ℤ) * ((-1 : ℤ) ^ J.card * (countIn J : ℤ))) =
      (-1 : ℤ) ^ s * ((N : ℤ) * (countIn Finset.univ : ℤ)) +
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin s))).erase Finset.univ,
        (-1 : ℤ) ^ J.card * ((∏ i ∈ J, ((V i).card : ℤ)) * (N : ℤ) ^ Jᶜ.card) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
    congr 1
    · rw [Finset.card_univ, Fintype.card_fin]; ring
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hne : J ≠ Finset.univ := (Finset.mem_erase.mp hJ).1
      have hprop_z : (N : ℤ) * (countIn J : ℤ) =
          (∏ i ∈ J, ((V i).card : ℤ)) * (N : ℤ) ^ Jᶜ.card := by
        exact_mod_cast hproper J hne
      calc
        (N : ℤ) * ((-1 : ℤ) ^ J.card * (countIn J : ℤ)) =
            (-1 : ℤ) ^ J.card * ((N : ℤ) * (countIn J : ℤ)) := by ring
        _ = (-1 : ℤ) ^ J.card * ((∏ i ∈ J, ((V i).card : ℤ)) * (N : ℤ) ^ Jᶜ.card) := by
            rw [hprop_z]
  have hbinom : (∏ i : Fin s, ((N : ℤ) - ((V i).card : ℤ))) =
      (-1 : ℤ) ^ s * (∏ i : Fin s, ((V i).card : ℤ)) +
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin s))).erase Finset.univ,
        (-1 : ℤ) ^ J.card * ((∏ i ∈ J, ((V i).card : ℤ)) * (N : ℤ) ^ Jᶜ.card) := by
    have hpa := Fintype.prod_add (fun i : Fin s ↦ -((V i).card : ℤ)) (fun _ : Fin s ↦ (N : ℤ))
    have hsub : (∏ i : Fin s, ((N : ℤ) - ((V i).card : ℤ))) =
        ∏ i : Fin s, (-((V i).card : ℤ) + (N : ℤ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hsub, hpa, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
    congr 1
    · simp [Finset.prod_neg, Fintype.card_fin]
    · refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp [Finset.prod_neg, mul_assoc]
  have hcount_univ : countIn Finset.univ =
      (Finset.univ.filter fun x : Fin s → G ↦ (∀ i, x i ∈ V i) ∧ sandwichedProd A x = lam).card := by
    simp [countIn]
  rw [hsplit, hcount_univ]
  linarith

/-- **Lemma 3.4(1) (`lemma3_4_inclusion_exclusion`):**
Over EVERY finite group `G` of order `N`, EVERY `V : Finset G`, EVERY `s ≥ 1`, and EVERY `λ : G`,
`N * #{x : Fin s → G | (∀ i, x i ∉ V) ∧ (List.ofFn x).prod = λ} = (N - |V|)^s + (-1)^s * (N * #{x : Fin s → G | (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = λ} - |V|^s)`
in `ℤ`. -/
theorem lemma3_4_inclusion_exclusion {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (V : Finset G) {s : ℕ} (hs : 1 ≤ s) (lam : G) :
    (Fintype.card G : ℤ) *
      ((Finset.univ.filter fun x : Fin s → G ↦
        (∀ i, x i ∉ V) ∧ (List.ofFn x).prod = lam).card : ℤ) =
      ((Fintype.card G : ℤ) - (V.card : ℤ)) ^ s +
      (-1 : ℤ) ^ s *
        ((Fintype.card G : ℤ) *
          ((Finset.univ.filter fun x : Fin s → G ↦
            (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = lam).card : ℤ) -
          (V.card : ℤ) ^ s) := by
  have h := nonabelian_multiset_inclusion_exclusion hs (fun _ : Fin s ↦ V)
    (fun _ : Fin (s + 1) ↦ (1 : G)) lam
  simp_rw [sandwichedProd_ones] at h
  simpa using h

/-- **Lemma 3.4(2) (Mean & Variance Bounds for `T_s(V; λ)`, `lemma3_4_mean_and_variance`):**
Over every finite group `G` of order `N`, every `V : Finset G`, and every `s ≥ 1`, letting
`T_s(λ) = #{x : Fin s → G | (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = λ}`:
1. `∑_λ T_s(λ) = |V|^s`,
2. `∑_λ T_s(λ)^2 ≤ |V|^(2*s - 1)`,
3. `(1 / N) * ∑_λ (T_s(λ) - |V|^s / N)^2 ≤ |V|^(2*s - 1) / N`. -/
theorem lemma3_4_mean_and_variance {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (V : Finset G) {s : ℕ} (hs : 1 ≤ s) :
    let Ts : G → ℕ := fun lam ↦
      (Finset.univ.filter fun x : Fin s → G ↦ (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = lam).card
    let N : ℚ := Fintype.card G
    (∑ lam : G, Ts lam = V.card ^ s) ∧
    (∑ lam : G, Ts lam ^ 2 ≤ V.card ^ (2 * s - 1)) ∧
    (1 / N) * (∑ lam : G, ((Ts lam : ℚ) - (V.card : ℚ) ^ s / N) ^ 2) ≤
      (V.card : ℚ) ^ (2 * s - 1) / N := by
  intro Ts N
  let Vpow : Finset (Fin s → G) := Finset.univ.filter fun x ↦ ∀ i, x i ∈ V
  have hVpow_card : Vpow.card = V.card ^ s := by
    have heq : Vpow = Fintype.piFinset fun _ : Fin s ↦ V := by
      ext x; simp [Vpow, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp
  have hmean : ∑ lam : G, Ts lam = V.card ^ s := by
    rw [← hVpow_card]
    have hpart : Vpow = Finset.univ.biUnion fun lam : G ↦
        Finset.univ.filter fun x : Fin s → G ↦ (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = lam := by
      ext x
      simp only [Vpow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hx ↦ ⟨(List.ofFn x).prod, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hpart, Finset.card_biUnion]
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x ha hb
    exact hab ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)
  have hsq : ∑ lam : G, Ts lam ^ 2 ≤ V.card ^ (2 * s - 1) := by
    -- `∑_λ T_s(λ)^2 = #{(x, y) ∈ Vpow × Vpow | prod x = prod y}`
    let pairs := (Vpow ×ˢ Vpow).filter fun p : (Fin s → G) × (Fin s → G) ↦
      (List.ofFn p.1).prod = (List.ofFn p.2).prod
    have hsum_eq : ∑ lam : G, Ts lam ^ 2 = pairs.card := by
      have hpart : pairs = Finset.univ.biUnion fun lam : G ↦
          (Finset.univ.filter fun x : Fin s → G ↦ (∀ i, x i ∈ V) ∧ (List.ofFn x).prod = lam) ×ˢ
          (Finset.univ.filter fun y : Fin s → G ↦ (∀ i, y i ∈ V) ∧ (List.ofFn y).prod = lam) := by
        ext ⟨x, y⟩
        simp only [pairs, Vpow, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hx, hy⟩, hprod⟩
          exact ⟨(List.ofFn x).prod, ⟨hx, rfl⟩, ⟨hy, hprod.symm⟩⟩
        · rintro ⟨lam, ⟨hx, hpx⟩, ⟨hy, hpy⟩⟩
          exact ⟨⟨hx, hy⟩, hpx.trans hpy.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p ha hb
        exact hab ((Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2.2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2.2)
    rw [hsum_eq]
    let k0 : Fin s := ⟨0, by omega⟩
    let target : Finset ((Fin s → G) × ({i : Fin s // i ≠ k0} → G)) :=
      Vpow ×ˢ (Fintype.piFinset fun _ : {i : Fin s // i ≠ k0} ↦ V)
    have hle : pairs.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, fun i ↦ p.2 i.1)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, pairs, Vpow, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hp
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1⟩, ?_⟩)
        rw [Fintype.mem_piFinset]
        intro i
        exact hp.1.2 i.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, pairs, Finset.mem_filter] at hp₁ hp₂
        dsimp only at heq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have hrest : ∀ i : Fin s, i ≠ k0 → p₁.2 i = p₂.2 i :=
          fun i hi ↦ congrFun (Prod.mk.inj heq).2 ⟨i, hi⟩
        have hprod_eq : (List.ofFn p₁.2).prod = (List.ofFn p₂.2).prod := by
          rw [← hp₁.2, h1, hp₂.2]
        have huniq := sandwichedProd_unique_solution (fun _ : Fin (s + 1) ↦ (1 : G)) p₁.2 k0
          (List.ofFn p₁.2).prod
        have hp2_upd : Function.update p₁.2 k0 (p₂.2 k0) = p₂.2 := by
          ext i
          by_cases hi : i = k0
          · subst hi; simp
          · rw [Function.update_of_ne hi, hrest i hi]
        have hk1 : p₁.2 k0 = Classical.choose huniq :=
          (Classical.choose_spec huniq).2 (p₁.2 k0) (by simp [sandwichedProd_ones])
        have hk2 : p₂.2 k0 = Classical.choose huniq :=
          (Classical.choose_spec huniq).2 (p₂.2 k0)
            (by dsimp only; rw [hp2_upd, sandwichedProd_ones, hprod_eq])
        refine Prod.ext h1 ?_
        ext i
        by_cases hi : i = k0
        · subst hi; exact hk1.trans hk2.symm
        · exact hrest i hi
    have htcard : target.card = V.card ^ (2 * s - 1) := by
      have hsing : Fintype.card {i : Fin s // i = k0} = 1 := Fintype.card_unique
      rw [Finset.card_product, hVpow_card, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_subtype_compl, hsing, Fintype.card_fin, ← pow_add]
      congr 1
      omega
    exact htcard ▸ hle
  refine ⟨hmean, hsq, ?_⟩
  have hN_pos : 0 < N := by change (0 : ℚ) < (Fintype.card G : ℚ); exact_mod_cast Fintype.card_pos (α := G)
  have hmean_q : (∑ lam : G, (Ts lam : ℚ)) = (V.card : ℚ) ^ s := by exact_mod_cast hmean
  have hsq_q : (∑ lam : G, (Ts lam : ℚ) ^ 2) ≤ (V.card : ℚ) ^ (2 * s - 1) := by exact_mod_cast hsq
  have hvar_id : (∑ lam : G, ((Ts lam : ℚ) - (V.card : ℚ) ^ s / N) ^ 2) =
      (∑ lam : G, (Ts lam : ℚ) ^ 2) - ((V.card : ℚ) ^ s) ^ 2 / N := by
    have hexp : ∀ lam : G, ((Ts lam : ℚ) - (V.card : ℚ) ^ s / N) ^ 2 =
        (Ts lam : ℚ) ^ 2 - 2 * ((V.card : ℚ) ^ s / N) * (Ts lam : ℚ) +
        ((V.card : ℚ) ^ s / N) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean_q,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ lam : G, (Ts lam : ℚ) ^ 2) -
      2 * ((V.card : ℚ) ^ s / N) * (V.card : ℚ) ^ s + N * ((V.card : ℚ) ^ s / N) ^ 2 = _
    field_simp [hN_pos.ne']
    ring
  rw [hvar_id]
  have hnonneg : (0 : ℚ) ≤ ((V.card : ℚ) ^ s) ^ 2 / N := by positivity
  have hle : (∑ lam : G, (Ts lam : ℚ) ^ 2) - ((V.card : ℚ) ^ s) ^ 2 / N ≤
      (V.card : ℚ) ^ (2 * s - 1) := by linarith
  calc
    (1 / N) * ((∑ lam : G, (Ts lam : ℚ) ^ 2) - ((V.card : ℚ) ^ s) ^ 2 / N) ≤
        (1 / N) * (V.card : ℚ) ^ (2 * s - 1) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (V.card : ℚ) ^ (2 * s - 1) / N := by ring

/-- **Lemma 3.3 & Theorem 3(3) (`lemma3_3_rational_simplification`):**
Exact rational simplification of the adaptive two-sided `G_{bad, 1coll}` coefficient
`(15/7)*(t + (t - 1)/8) + (16/7)*t*(t - 1) + (1/7)*(t - 1)*(t - 2) = (17/7)*t^2 - (17/56)*t + 1/56 ≤ 3*t^2`
for all `t ≥ 3`, together with the exact `t = 3` multi-set constant `(8/7)^3 + 18*(8/7)^3 = 9728/343 < 29`
and the `t = 2` companion constants (`46/7 < 7`, `256/49 < 16/3`, `79/12 < 7`). -/
theorem lemma3_3_rational_simplification :
    (∀ t : ℚ, (15 / 7 : ℚ) * (t + (t - 1) / 8) + (16 / 7) * t * (t - 1) +
        (1 / 7) * (t - 1) * (t - 2) =
      (17 / 7) * t ^ 2 - (17 / 56) * t + 1 / 56) ∧
    (∀ t : ℚ, 3 ≤ t → (17 / 7 : ℚ) * t ^ 2 - (17 / 56) * t + 1 / 56 ≤ 3 * t ^ 2) ∧
    ((8 / 7 : ℚ) ^ 3 + 18 * (8 / 7 : ℚ) ^ 3 = 9728 / 343 ∧ (9728 / 343 : ℚ) < 29) ∧
    (2 * (1 + 8 / 7 + 8 / 7 : ℚ) = 46 / 7 ∧ (46 / 7 : ℚ) < 7 ∧
      (256 / 49 : ℚ) < 16 / 3 ∧ (1 / 4 + 1 + 16 / 3 : ℚ) = 79 / 12 ∧ (79 / 12 : ℚ) < 7) := by
  refine ⟨fun t ↦ by ring, fun t ht ↦ by nlinarith, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ## Suite D: Non-Abelian `q = 2` `k`-Product Law, `D_8`/`Q_8` Separation, Lemma 4.3 & Full-Domain Abelianization -/

/-- Type of ordered pairs of distinct elements `(a, b) ∈ G × G` with `a ≠ b`. -/
abbrev Inj2 (G : Type*) := {p : G × G // p.1 ≠ p.2}

lemma card_inj2 (G : Type*) [Fintype G] [DecidableEq G] :
    Fintype.card (Inj2 G) = Fintype.card G * (Fintype.card G - 1) := by
  have h1 : Fintype.card (Inj2 G) =
      (Finset.univ.filter fun p : G × G ↦ p.1 ≠ p.2).card := Fintype.card_subtype _
  rw [h1]
  have hpart : (Finset.univ.filter fun p : G × G ↦ p.1 ≠ p.2) =
      Finset.univ.biUnion fun a : G ↦ (Finset.univ.erase a).image fun b ↦ (a, b) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · intro hab; exact ⟨a, b, ⟨hab.symm, trivial⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
  rw [hpart, Finset.card_biUnion]
  · have hfib : ∀ a : G, ((Finset.univ.erase a).image fun b : G ↦ (a, b)).card =
        Fintype.card G - 1 := by
      intro a
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

/-- Number of `k`-tuples of distinct pairs `((a_1, b_1), ..., (a_k, b_k))` with
`a_1 ⋯ a_k = y₁` and `b_1 ⋯ b_k = y₂`. -/
def pop2Count (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (y : G × G) : ℕ :=
  (Finset.univ.filter fun P : Fin k → Inj2 G ↦
    (List.ofFn fun r : Fin k ↦ (P r).1.1).prod = y.1 ∧
    (List.ofFn fun r : Fin k ↦ (P r).1.2).prod = y.2).card

/-- Pointwise probability `Pr[PoP_{k, G}^{(2)} = (y₁, y₂)]` in `ℚ`. -/
def pop2Prob (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (y : G × G) : ℚ :=
  (pop2Count G k y : ℚ) / (Fintype.card (Inj2 G) : ℚ) ^ k

/-- Exact collision count `#{P : Fin k → Inj2 G | a_1 ⋯ a_k = b_1 ⋯ b_k}`. -/
def pop2CollisionCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Fin k → Inj2 G ↦
    (List.ofFn fun r : Fin k ↦ (P r).1.1).prod =
    (List.ofFn fun r : Fin k ↦ (P r).1.2).prod).card

/-- **Theorem 4(1) (Exact Universal Non-Abelian `q = 2` Pointwise Law, `pop2_exact_pointwise_law`):**
Over EVERY finite group `G` of order `N ≥ 2` and EVERY `k ≥ 1`, the exact `k`-product probability
on `G × G` equals `(1 / N^2) * (1 + (-1)^k / (N - 1)^(k - 1))` on the diagonal `y₁ = y₂` and
`(1 / N^2) * (1 - (-1)^k / (N - 1)^k)` off the diagonal `y₁ ≠ y₂`. -/
theorem pop2_exact_pointwise_law {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) :
    ∀ (k : ℕ), 1 ≤ k → ∀ y : G × G,
      pop2Prob G k y =
        if y.1 = y.2 then
          (1 / (Fintype.card G : ℚ) ^ 2) *
            (1 + (-1 : ℚ) ^ k / ((Fintype.card G : ℚ) - 1) ^ (k - 1))
        else
          (1 / (Fintype.card G : ℚ) ^ 2) *
            (1 - (-1 : ℚ) ^ k / ((Fintype.card G : ℚ) - 1) ^ k) := by
  set N := Fintype.card G
  have hN_q : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hN_ne : (N : ℚ) ≠ 0 := by linarith
  have hNm1_ne : (N : ℚ) - 1 ≠ 0 := by linarith
  have hcardM : (Fintype.card (Inj2 G) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) := by
    rw [card_inj2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hM_ne : (Fintype.card (Inj2 G) : ℚ) ≠ 0 := by
    rw [hcardM]; positivity
  -- Exact recurrence: `pop2Count G (k + 1) y = ∑ p : Inj2 G, pop2Count G k (p.1.1⁻¹ * y.1, p.1.2⁻¹ * y.2)`
  have hrec : ∀ (k : ℕ) (y : G × G),
      pop2Count G (k + 1) y = ∑ p : Inj2 G, pop2Count G k (p.1.1⁻¹ * y.1, p.1.2⁻¹ * y.2) := by
    intro k y
    unfold pop2Count
    have hpart : (Finset.univ.filter fun P : Fin (k + 1) → Inj2 G ↦
          (List.ofFn fun r : Fin (k + 1) ↦ (P r).1.1).prod = y.1 ∧
          (List.ofFn fun r : Fin (k + 1) ↦ (P r).1.2).prod = y.2) =
        Finset.univ.biUnion fun p : Inj2 G ↦
          Finset.univ.filter fun P : Fin (k + 1) → Inj2 G ↦
            P 0 = p ∧
            (List.ofFn fun r : Fin (k + 1) ↦ (P r).1.1).prod = y.1 ∧
            (List.ofFn fun r : Fin (k + 1) ↦ (P r).1.2).prod = y.2 := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨P 0, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.card_bij (fun P _ r ↦ P r.succ) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        rcases hP with ⟨h0, h1, h2⟩
        rw [List.ofFn_succ, List.prod_cons, h0] at h1 h2
        exact ⟨eq_inv_mul_of_mul_eq h1, eq_inv_mul_of_mul_eq h2⟩
      · intro P₁ hP₁ P₂ hP₂ htail
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
        funext r
        refine Fin.cases (hP₁.1.trans hP₂.1.symm) (fun r' ↦ congrFun htail r') r
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        refine ⟨Fin.cons p Q, ?_, by funext r; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
        refine ⟨?_, ?_⟩
        · rw [List.ofFn_succ, List.prod_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact mul_eq_of_eq_inv_mul hQ.1
        · rw [List.ofFn_succ, List.prod_cons]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact mul_eq_of_eq_inv_mul hQ.2
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro y
    by_cases hk0 : k = 0
    · subst hk0
      unfold pop2Prob pop2Count
      by_cases hy : y.1 = y.2
      · simp only [hy, ↓reduceIte, Nat.sub_self, pow_zero, div_one]
        have hempty : (Finset.univ.filter fun P : Fin 1 → Inj2 G ↦
            (List.ofFn fun r : Fin 1 ↦ (P r).1.1).prod = y.2 ∧
            (List.ofFn fun r : Fin 1 ↦ (P r).1.2).prod = y.2) = ∅ := by
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
          rintro ⟨h1, h2⟩
          exact (P 0).2 (h1.trans h2.symm)
        rw [hempty, Finset.card_empty]
        norm_num
      · simp only [hy, ↓reduceIte]
        let P₀ : Fin 1 → Inj2 G := fun _ ↦ ⟨y, hy⟩
        have hsing : (Finset.univ.filter fun P : Fin 1 → Inj2 G ↦
            (List.ofFn fun r : Fin 1 ↦ (P r).1.1).prod = y.1 ∧
            (List.ofFn fun r : Fin 1 ↦ (P r).1.2).prod = y.2) = {P₀} := by
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
          constructor
          · rintro ⟨h1, h2⟩
            ext r
            · have hr : r = 0 := Subsingleton.elim r 0
              subst hr; exact h1
            · have hr : r = 0 := Subsingleton.elim r 0
              subst hr; exact h2
          · rintro rfl
            exact ⟨rfl, rfl⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one, hcardM]
        field_simp
        ring
    · have hk1 : 1 ≤ k := by omega
      have hprob_rec : pop2Prob G (k + 1) y =
          (∑ p : Inj2 G, pop2Prob G k (p.1.1⁻¹ * y.1, p.1.2⁻¹ * y.2)) /
            (Fintype.card (Inj2 G) : ℚ) := by
        unfold pop2Prob
        rw [hrec k y, Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
      rw [hprob_rec]
      simp_rw [ih hk1]
      -- Count how many `p : Inj2 G` satisfy `p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2`
      by_cases hy : y.1 = y.2
      · simp only [hy, ↓reduceIte]
        have hall_ne : ∀ p : Inj2 G, p.1.1⁻¹ * y.2 ≠ p.1.2⁻¹ * y.2 := by
          intro p h
          have h1 : p.1.1⁻¹ = p.1.2⁻¹ := mul_right_cancel h
          exact p.2 (inv_injective h1)
        have hsum : (∑ p : Inj2 G,
            if p.1.1⁻¹ * y.2 = p.1.2⁻¹ * y.2 then
              (1 / (N : ℚ) ^ 2) * (1 + (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ (k - 1))
            else
              (1 / (N : ℚ) ^ 2) * (1 - (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ k)) =
            (Fintype.card (Inj2 G) : ℚ) *
              ((1 / (N : ℚ) ^ 2) * (1 - (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ k)) := by
          have hite : ∀ p : Inj2 G, (if p.1.1⁻¹ * y.2 = p.1.2⁻¹ * y.2 then
              (1 / (N : ℚ) ^ 2) * (1 + (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ (k - 1))
            else
              (1 / (N : ℚ) ^ 2) * (1 - (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ k)) =
              (1 / (N : ℚ) ^ 2) * (1 - (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ k) :=
            fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall_ne p)
          simp_rw [hite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum, mul_div_cancel_left₀ _ hM_ne, Nat.add_sub_cancel, pow_succ]
        ring
      · simp only [hy, ↓reduceIte]
        -- Exactly `N` elements of `Inj2 G` satisfy `p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2`
        let hit : Finset (Inj2 G) :=
          Finset.univ.filter fun p : Inj2 G ↦ p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2
        have hhit_card : hit.card = N := by
          have hne_g : y.2 * y.1⁻¹ ≠ 1 := by
            intro h
            exact hy (eq_of_mul_inv_eq_one h).symm
          refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ ha
            simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have hb1 : p₁.1.2 = y.2 * y.1⁻¹ * p₁.1.1 := by
              have hinv : p₁.1.2⁻¹ = p₁.1.1⁻¹ * y.1 * y.2⁻¹ := by
                rw [hp₁]; group
              calc
                p₁.1.2 = (p₁.1.2⁻¹)⁻¹ := (inv_inv _).symm
                _ = (p₁.1.1⁻¹ * y.1 * y.2⁻¹)⁻¹ := by rw [hinv]
                _ = y.2 * y.1⁻¹ * p₁.1.1 := by group
            have hb2 : p₂.1.2 = y.2 * y.1⁻¹ * p₂.1.1 := by
              have hinv : p₂.1.2⁻¹ = p₂.1.1⁻¹ * y.1 * y.2⁻¹ := by
                rw [hp₂]; group
              calc
                p₂.1.2 = (p₂.1.2⁻¹)⁻¹ := (inv_inv _).symm
                _ = (p₂.1.1⁻¹ * y.1 * y.2⁻¹)⁻¹ := by rw [hinv]
                _ = y.2 * y.1⁻¹ * p₂.1.1 := by group
            exact Subtype.ext (Prod.ext ha (by rw [hb1, hb2, ha]))
          · intro a _
            have hne_ab : a ≠ y.2 * y.1⁻¹ * a := by
              intro h
              have h1 : (1 : G) * a = y.2 * y.1⁻¹ * a := by simpa using h
              exact hne_g (mul_right_cancel h1).symm
            refine ⟨⟨(a, y.2 * y.1⁻¹ * a), hne_ab⟩, ?_, rfl⟩
            simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
            group
        let a_k : ℚ := (1 / (N : ℚ) ^ 2) * (1 + (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ (k - 1))
        let b_k : ℚ := (1 / (N : ℚ) ^ 2) * (1 - (-1 : ℚ) ^ k / ((N : ℚ) - 1) ^ k)
        have hsum_split : (∑ p : Inj2 G,
            if p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2 then a_k else b_k) =
            (hit.card : ℚ) * a_k + ((Fintype.card (Inj2 G) - hit.card : ℕ) : ℚ) * b_k := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          congr 2
          have hcompl : (Finset.univ.filter fun p : Inj2 G ↦ ¬p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2) =
              Finset.univ \ hit := by
            ext p; simp [hit]
          rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        change (∑ p : Inj2 G, if p.1.1⁻¹ * y.1 = p.1.2⁻¹ * y.2 then a_k else b_k) /
          (Fintype.card (Inj2 G) : ℚ) = _
        have hN_le_M : N ≤ Fintype.card (Inj2 G) := by
          rw [card_inj2]
          exact Nat.le_mul_of_pos_right N (by omega)
        rw [hsum_split, hhit_card, Nat.cast_sub hN_le_M, hcardM]
        have hexp : k = (k - 1) + 1 := by omega
        have hpow_k : ((N : ℚ) - 1) ^ k = ((N : ℚ) - 1) ^ (k - 1) * ((N : ℚ) - 1) := by
          conv_lhs => rw [hexp, pow_succ]
        have hpow_k1 : ((N : ℚ) - 1) ^ (k + 1) = ((N : ℚ) - 1) ^ (k - 1) * ((N : ℚ) - 1) ^ 2 := by
          rw [pow_succ, hpow_k]; ring
        simp only [a_k, b_k]
        rw [pow_succ (-1 : ℚ) k, hpow_k, hpow_k1]
        have hpow_ne : ((N : ℚ) - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hNm1_ne
        field_simp
        ring

/-- **Theorem 4(1) (Exact Universal Non-Abelian `q = 2` Collision Count, Probability, TV & `χ²`,
`pop2_exact_collision_tv_chi2`):**
Over EVERY finite group `G` of order `N ≥ 2` and EVERY `k ≥ 1`:
1. Exact collision count: `(pop2CollisionCount G k : ℚ) = (N * (N - 1))^k / N * (1 + (-1)^k / (N - 1)^(k - 1))`,
2. Exact collision probability: `(pop2CollisionCount G k : ℚ) / (N * (N - 1))^k = 1 / N + (-1)^k / (N * (N - 1)^(k - 1))`,
3. Exact `q = 2` total-variation distance: `(1/2) * ∑_{y ∈ G × G} |pop2Prob G k y - 1/N^2| = 1 / (N * (N - 1)^(k - 1))`,
4. Exact `q = 2` chi-squared divergence: `∑_{y ∈ G × G} (pop2Prob G k y - 1/N^2)^2 / (1/N^2) = 1 / (N - 1)^(2*k - 1)`. -/
theorem pop2_exact_collision_tv_chi2 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {k : ℕ} (hk : 1 ≤ k) :
    let N : ℚ := Fintype.card G
    (pop2CollisionCount G k : ℚ) =
      (N * (N - 1)) ^ k / N * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1)) ∧
    (pop2CollisionCount G k : ℚ) / (N * (N - 1)) ^ k =
      1 / N + (-1 : ℚ) ^ k / (N * (N - 1) ^ (k - 1)) ∧
    (1 / 2 : ℚ) * (∑ y : G × G, |pop2Prob G k y - 1 / N ^ 2|) =
      1 / (N * (N - 1) ^ (k - 1)) ∧
    (∑ y : G × G, (pop2Prob G k y - 1 / N ^ 2) ^ 2 / (1 / N ^ 2)) =
      1 / (N - 1) ^ (2 * k - 1) := by
  intro N
  have hN_q : (2 : ℚ) ≤ N := by change (2 : ℚ) ≤ (Fintype.card G : ℚ); exact_mod_cast hN
  have hN_pos : 0 < N := by linarith
  have hNm1_pos : 0 < N - 1 := by linarith
  have hcardM : (Fintype.card (Inj2 G) : ℚ) = N * (N - 1) := by
    rw [card_inj2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]
  have hM_ne : (Fintype.card (Inj2 G) : ℚ) ≠ 0 := by rw [hcardM]; positivity
  -- Partition `pop2CollisionCount G k` by the common product value `y ∈ G`
  have hcoll_sum : pop2CollisionCount G k = ∑ y : G, pop2Count G k (y, y) := by
    unfold pop2CollisionCount pop2Count
    have hpart : (Finset.univ.filter fun P : Fin k → Inj2 G ↦
          (List.ofFn fun r : Fin k ↦ (P r).1.1).prod =
          (List.ofFn fun r : Fin k ↦ (P r).1.2).prod) =
        Finset.univ.biUnion fun y : G ↦
          Finset.univ.filter fun P : Fin k → Inj2 G ↦
            (List.ofFn fun r : Fin k ↦ (P r).1.1).prod = y ∧
            (List.ofFn fun r : Fin k ↦ (P r).1.2).prod = y := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨_, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
    rw [hpart, Finset.card_biUnion]
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P ha hb
    exact hab ((Finset.mem_filter.mp ha).2.1.symm.trans (Finset.mem_filter.mp hb).2.1)
  have hcoll_prob : (pop2CollisionCount G k : ℚ) / (N * (N - 1)) ^ k =
      1 / N + (-1 : ℚ) ^ k / (N * (N - 1) ^ (k - 1)) := by
    rw [hcoll_sum, Nat.cast_sum, Finset.sum_div]
    have hterm : ∀ y : G, (pop2Count G k (y, y) : ℚ) / (N * (N - 1)) ^ k =
        (1 / N ^ 2) * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1)) := by
      intro y
      have hp := pop2_exact_pointwise_law hN k hk (y, y)
      rw [pop2Prob, hcardM] at hp
      simpa only [↓reduceIte] using hp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * ((1 / N ^ 2) * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1))) = _
    have hpow_ne : (N - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
    field_simp [hN_pos.ne']
  have hcoll_count : (pop2CollisionCount G k : ℚ) =
      (N * (N - 1)) ^ k / N * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1)) := by
    have hpow_ne : (N * (N - 1)) ^ k ≠ 0 := by positivity
    have hmul := congrArg (· * (N * (N - 1)) ^ k) hcoll_prob
    rw [div_mul_cancel₀ _ hpow_ne] at hmul
    rw [hmul]
    have hpow_ne2 : (N - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
    field_simp [hN_pos.ne']
  -- Split sums over `G × G` into diagonal (`N` terms) and off-diagonal (`N * (N - 1)` terms)
  let diag : Finset (G × G) := Finset.univ.filter fun y : G × G ↦ y.1 = y.2
  have hdiag_card : diag.card = Fintype.card G := by
    have himg : diag = Finset.univ.image fun y : G ↦ (y, y) := by
      ext ⟨a, b⟩
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
  have hoff_card : (Finset.univ.filter fun y : G × G ↦ ¬y.1 = y.2).card =
      Fintype.card G * (Fintype.card G - 1) := by
    simpa [Fintype.card_subtype] using card_inj2 G
  have htv : (1 / 2 : ℚ) * (∑ y : G × G, |pop2Prob G k y - 1 / N ^ 2|) =
      1 / (N * (N - 1) ^ (k - 1)) := by
    have hpt : ∀ y : G × G, |pop2Prob G k y - 1 / N ^ 2| =
        if y.1 = y.2 then
          1 / (N ^ 2 * (N - 1) ^ (k - 1))
        else
          1 / (N ^ 2 * (N - 1) ^ k) := by
      intro y
      rw [pop2_exact_pointwise_law hN k hk y]
      split_ifs
      · have hdiff : (1 / N ^ 2) * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1)) - 1 / N ^ 2 =
            (-1 : ℚ) ^ k / (N ^ 2 * (N - 1) ^ (k - 1)) := by ring
        rw [hdiff, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℚ) < N ^ 2 * (N - 1) ^ (k - 1))]
      · have hdiff : (1 / N ^ 2) * (1 - (-1 : ℚ) ^ k / (N - 1) ^ k) - 1 / N ^ 2 =
            -((-1 : ℚ) ^ k) / (N ^ 2 * (N - 1) ^ k) := by ring
        rw [hdiff, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℚ) < N ^ 2 * (N - 1) ^ k)]
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (1 / 2 : ℚ) * ((diag.card : ℚ) * (1 / (N ^ 2 * (N - 1) ^ (k - 1))) +
      ((Finset.univ.filter fun y : G × G ↦ ¬y.1 = y.2).card : ℚ) *
        (1 / (N ^ 2 * (N - 1) ^ k))) = _
    rw [hdiag_card, hoff_card, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G),
      Nat.cast_one]
    change (1 / 2 : ℚ) * (N * (1 / (N ^ 2 * (N - 1) ^ (k - 1))) +
      (N * (N - 1)) * (1 / (N ^ 2 * (N - 1) ^ k))) = _
    have hexp : k = (k - 1) + 1 := by omega
    have hpow_k : (N - 1) ^ k = (N - 1) ^ (k - 1) * (N - 1) := by
      conv_lhs => rw [hexp, pow_succ]
    rw [hpow_k]
    have hpow_ne : (N - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
    field_simp [hN_pos.ne', hNm1_pos.ne']
    ring
  have hchi2 : (∑ y : G × G, (pop2Prob G k y - 1 / N ^ 2) ^ 2 / (1 / N ^ 2)) =
      1 / (N - 1) ^ (2 * k - 1) := by
    have hpt : ∀ y : G × G, (pop2Prob G k y - 1 / N ^ 2) ^ 2 / (1 / N ^ 2) =
        if y.1 = y.2 then
          1 / (N ^ 2 * (N - 1) ^ (2 * (k - 1)))
        else
          1 / (N ^ 2 * (N - 1) ^ (2 * k)) := by
      intro y
      rw [pop2_exact_pointwise_law hN k hk y]
      have hneg_sq : ((-1 : ℚ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      split_ifs
      · have hdiff : (1 / N ^ 2) * (1 + (-1 : ℚ) ^ k / (N - 1) ^ (k - 1)) - 1 / N ^ 2 =
            (-1 : ℚ) ^ k / (N ^ 2 * (N - 1) ^ (k - 1)) := by ring
        rw [hdiff, div_pow, mul_pow, hneg_sq, ← pow_mul, ← pow_mul, mul_comm (k - 1) 2]
        have hpow_ne : (N - 1) ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
        field_simp [hN_pos.ne']
      · have hdiff : (1 / N ^ 2) * (1 - (-1 : ℚ) ^ k / (N - 1) ^ k) - 1 / N ^ 2 =
            -((-1 : ℚ) ^ k) / (N ^ 2 * (N - 1) ^ k) := by ring
        rw [hdiff, div_pow, neg_sq, mul_pow, hneg_sq, ← pow_mul, ← pow_mul, mul_comm k 2]
        have hpow_ne : (N - 1) ^ (2 * k) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
        field_simp [hN_pos.ne']
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (diag.card : ℚ) * (1 / (N ^ 2 * (N - 1) ^ (2 * (k - 1)))) +
      ((Finset.univ.filter fun y : G × G ↦ ¬y.1 = y.2).card : ℚ) *
        (1 / (N ^ 2 * (N - 1) ^ (2 * k))) = _
    rw [hdiag_card, hoff_card, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G),
      Nat.cast_one]
    change N * (1 / (N ^ 2 * (N - 1) ^ (2 * (k - 1)))) +
      (N * (N - 1)) * (1 / (N ^ 2 * (N - 1) ^ (2 * k))) = _
    have he1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have he2 : 2 * k = 2 * (k - 1) + 2 := by omega
    rw [he1, he2, pow_succ, pow_add]
    have hpow_ne : (N - 1) ^ (2 * (k - 1)) ≠ 0 := pow_ne_zero _ hNm1_pos.ne'
    field_simp [hN_pos.ne', hNm1_pos.ne']
    ring
  exact ⟨hcoll_count, hcoll_prob, htv, hchi2⟩

/-! ### `D_8` vs. `Q_8` Weight-4 Frobenius-Schur Separation (Theorem 4(2) & Proposition 4.4) -/

/-- Exact weight-4 Peter-Weyl difference `T_4(D_8, k) - T_4(Q_8, k)` in `ℚ`. -/
def d8Q8Weight4Diff (k : ℕ) : ℚ :=
  (16 : ℚ) / (210 : ℚ) ^ (2 * k) *
    ((10 : ℚ) ^ (2 * k) + 2 * (2 : ℚ) ^ (2 * k) - 3 * (6 : ℚ) ^ (2 * k))

/-- **Theorem 4(2) & Proposition 4.4 (`d8_q8_weight4_separation`):**
1. For ALL `k ≥ 2`, `10^(2*k) + 2 * 2^(2*k) > 3 * 6^(2*k)` in `ℕ`,
2. Exact Gram-matrix eigenvalue trace difference of Proposition 4.4 equals `d8Q8Weight4Diff k`,
3. `d8Q8Weight4Diff 1 = 0`, `0 < d8Q8Weight4Diff k` for ALL `k ≥ 2`, and exact rational values
   `2048 / 40516875` (`k = 2`), `2048 / 12762815625` (`k = 3`), and
   `94208 / 234516737109375` (`k = 4`). -/
theorem d8_q8_weight4_separation :
    (∀ k : ℕ, 2 ≤ k → 3 * 6 ^ (2 * k) < 10 ^ (2 * k) + 2 * 2 ^ (2 * k)) ∧
    (∀ k : ℕ,
      16 * ((10 / 210 : ℚ) ^ (2 * k) + 2 * (-2 / 210 : ℚ) ^ (2 * k) + (-6 / 210 : ℚ) ^ (2 * k) -
        (2 * (6 / 210 : ℚ) ^ (2 * k) + 2 * (-6 / 210 : ℚ) ^ (2 * k))) =
      d8Q8Weight4Diff k) ∧
    d8Q8Weight4Diff 1 = 0 ∧
    (∀ k : ℕ, 2 ≤ k → 0 < d8Q8Weight4Diff k) ∧
    d8Q8Weight4Diff 2 = 2048 / 40516875 ∧
    d8Q8Weight4Diff 3 = 2048 / 12762815625 ∧
    d8Q8Weight4Diff 4 = 94208 / 234516737109375 := by
  have h10gt : ∀ k : ℕ, 2 ≤ k → 3 * 6 ^ (2 * k) < 10 ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1; norm_num
      · have hprev := ih (by omega)
        have h6 : 6 ^ (2 * (k + 1)) = 36 * 6 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        have h10 : 10 ^ (2 * (k + 1)) = 100 * 10 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        rw [h6, h10]
        omega
  have hnat : ∀ k : ℕ, 2 ≤ k → 3 * 6 ^ (2 * k) < 10 ^ (2 * k) + 2 * 2 ^ (2 * k) :=
    fun k hk ↦ lt_of_lt_of_le (h10gt k hk) (Nat.le_add_right _ _)
  have heig : ∀ k : ℕ,
      16 * ((10 / 210 : ℚ) ^ (2 * k) + 2 * (-2 / 210 : ℚ) ^ (2 * k) + (-6 / 210 : ℚ) ^ (2 * k) -
        (2 * (6 / 210 : ℚ) ^ (2 * k) + 2 * (-6 / 210 : ℚ) ^ (2 * k))) =
      d8Q8Weight4Diff k := by
    intro k
    unfold d8Q8Weight4Diff
    have hneg2 : (-2 / 210 : ℚ) ^ (2 * k) = (2 / 210 : ℚ) ^ (2 * k) := by
      have : (-2 / 210 : ℚ) = -(2 / 210 : ℚ) := by ring
      rw [this, Even.neg_pow ⟨k, by omega⟩]
    have hneg6 : (-6 / 210 : ℚ) ^ (2 * k) = (6 / 210 : ℚ) ^ (2 * k) := by
      have : (-6 / 210 : ℚ) = -(6 / 210 : ℚ) := by ring
      rw [this, Even.neg_pow ⟨k, by omega⟩]
    rw [hneg2, hneg6, div_pow, div_pow, div_pow]
    ring
  have hpos : ∀ k : ℕ, 2 ≤ k → 0 < d8Q8Weight4Diff k := by
    intro k hk
    unfold d8Q8Weight4Diff
    have hlt_q : (3 : ℚ) * (6 : ℚ) ^ (2 * k) < (10 : ℚ) ^ (2 * k) + 2 * (2 : ℚ) ^ (2 * k) := by
      exact_mod_cast hnat k hk
    exact mul_pos (by positivity) (by linarith)
  refine ⟨hnat, heig, by norm_num [d8Q8Weight4Diff], hpos,
    by norm_num [d8Q8Weight4Diff], by norm_num [d8Q8Weight4Diff], by norm_num [d8Q8Weight4Diff]⟩

/-! ### Lemma 4.3 Exact Rational Constants & `B_w(N) ≤ B_4(N)` Monotonicity -/

/-- Exact recursive definition of `B_w(N) = a_w(N) / (N)_w` (Lemma 4.2(3)). -/
def BwSeq (N : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | w + 2 =>
      ((w + 1 : ℚ) / (N - (w + 1 : ℚ))) * BwSeq N (w + 1) +
      ((w + 1 : ℚ) * N / ((N - (w + 1 : ℚ)) * (N - (w : ℚ)))) * BwSeq N w

/-- **Lemma 4.3(1) (`lemma4_3_Bw_monotone`):**
For every `N ≥ 16`:
1. `B_4(N) = (3 * N + 6) / ((N - 1) * (N - 2) * (N - 3))`,
2. `0 < B_4(N)` and `B_w(N) ≤ B_4(N)` for ALL `4 ≤ w` with `4 * w ≤ N`. -/
theorem lemma4_3_Bw_monotone {N : ℕ} (hN : 16 ≤ N) :
    let Nq : ℚ := N
    BwSeq Nq 4 = (3 * Nq + 6) / ((Nq - 1) * (Nq - 2) * (Nq - 3)) ∧
    0 < BwSeq Nq 4 ∧
    ∀ w : ℕ, 4 ≤ w → 4 * w ≤ N → BwSeq Nq w ≤ BwSeq Nq 4 := by
  intro Nq
  have hNq : (16 : ℚ) ≤ Nq := by change (16 : ℚ) ≤ (N : ℚ); exact_mod_cast hN
  have h0 : Nq ≠ 0 := by linarith
  have h1 : Nq - 1 ≠ 0 := by linarith
  have h2 : Nq - 2 ≠ 0 := by linarith
  have h3 : Nq - 3 ≠ 0 := by linarith
  have hB2 : BwSeq Nq 2 = 1 / (Nq - 1) := by
    simp only [BwSeq, Nat.cast_zero, zero_add, sub_zero, mul_zero, one_mul]
    field_simp [h0, h1]
  have hB3 : BwSeq Nq 3 = 2 / ((Nq - 1) * (Nq - 2)) := by
    have hstep : BwSeq Nq 3 =
        ((1 + 1 : ℚ) / (Nq - (1 + 1 : ℚ))) * BwSeq Nq 2 +
        ((1 + 1 : ℚ) * Nq / ((Nq - (1 + 1 : ℚ)) * (Nq - 1))) * BwSeq Nq 1 := by
      simp [BwSeq]
    rw [hstep, hB2, BwSeq]
    norm_num
    field_simp [h1, h2]
  have hB4 : BwSeq Nq 4 = (3 * Nq + 6) / ((Nq - 1) * (Nq - 2) * (Nq - 3)) := by
    have hstep : BwSeq Nq 4 =
        ((2 + 1 : ℚ) / (Nq - (2 + 1 : ℚ))) * BwSeq Nq 3 +
        ((2 + 1 : ℚ) * Nq / ((Nq - (2 + 1 : ℚ)) * (Nq - 2))) * BwSeq Nq 2 := by
      simp [BwSeq]
    rw [hstep, hB2, hB3]
    norm_num
    field_simp [h1, h2, h3]
    ring
  have hB4_pos : 0 < BwSeq Nq 4 := by
    rw [hB4]
    have hnum : 0 < 3 * Nq + 6 := by linarith
    have hp1 : 0 < Nq - 1 := by linarith
    have hp2 : 0 < Nq - 2 := by linarith
    have hp3 : 0 < Nq - 3 := by linarith
    have hden : 0 < (Nq - 1) * (Nq - 2) * (Nq - 3) := by positivity
    exact div_pos hnum hden
  refine ⟨hB4, hB4_pos, fun w hw4 h4w ↦ ?_⟩
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw_eq4 : w = 4
    · subst hw_eq4; exact le_rfl
    · by_cases hw_eq5 : w = 5
      · subst hw_eq5
        have hN20 : (20 : ℚ) ≤ Nq := by
          change (20 : ℚ) ≤ (N : ℚ)
          exact_mod_cast (show 20 ≤ N by omega)
        have h4 : Nq - 4 > 0 := by linarith
        have hB5_eq : BwSeq Nq 5 =
            (4 / (Nq - 4)) * BwSeq Nq 4 + (4 * Nq / ((Nq - 4) * (Nq - 3))) * BwSeq Nq 3 := by
          change ((3 + 1 : ℚ) / (Nq - (3 + 1 : ℚ))) * BwSeq Nq 4 +
            ((3 + 1 : ℚ) * Nq / ((Nq - (3 + 1 : ℚ)) * (Nq - 3))) * BwSeq Nq 3 = _
          norm_num
        have hB3_ratio : BwSeq Nq 3 = (2 * (Nq - 3) / (3 * Nq + 6)) * BwSeq Nq 4 := by
          rw [hB3, hB4]
          have h3N : 3 * Nq + 6 ≠ 0 := by linarith
          field_simp
        rw [hB5_eq, hB3_ratio]
        have hcoeff : (4 / (Nq - 4)) + (4 * Nq / ((Nq - 4) * (Nq - 3))) *
            (2 * (Nq - 3) / (3 * Nq + 6)) ≤ 1 := by
          have h3N : 0 < 3 * Nq + 6 := by linarith
          have hN3 : 0 < Nq - 3 := by linarith
          rw [← sub_nonneg]
          have heq : 1 - (4 / (Nq - 4) + 4 * Nq / ((Nq - 4) * (Nq - 3)) *
              (2 * (Nq - 3) / (3 * Nq + 6))) =
              (3 * Nq ^ 2 - 26 * Nq - 48) / ((Nq - 4) * (3 * Nq + 6)) := by
            field_simp [h4.ne', hN3.ne', h3N.ne']
            ring
          rw [heq]
          exact div_nonneg (by nlinarith) (by positivity)
        calc
          4 / (Nq - 4) * BwSeq Nq 4 +
              4 * Nq / ((Nq - 4) * (Nq - 3)) * (2 * (Nq - 3) / (3 * Nq + 6) * BwSeq Nq 4) =
              (4 / (Nq - 4) + 4 * Nq / ((Nq - 4) * (Nq - 3)) * (2 * (Nq - 3) / (3 * Nq + 6))) *
                BwSeq Nq 4 := by ring
          _ ≤ 1 * BwSeq Nq 4 := mul_le_mul_of_nonneg_right hcoeff hB4_pos.le
          _ = BwSeq Nq 4 := one_mul _
      · -- `w ≥ 6`: write `w = k + 2` with `k ≥ 4` and apply strong induction to `k + 1` and `k`
        obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
        have hk4 : 4 ≤ k := by omega
        have hprev1 : BwSeq Nq (k + 1) ≤ BwSeq Nq 4 := ih (k + 1) (by omega) (by omega) (by omega)
        have hprev0 : BwSeq Nq k ≤ BwSeq Nq 4 := ih k (by omega) hk4 (by omega)
        have h4k_q : 4 * ((k + 2 : ℕ) : ℚ) ≤ Nq := by
          have hcast : ((4 * (k + 2) : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast h4w
          simpa [Nq] using hcast
        push_cast at h4k_q
        have hden1 : (3 / 4 : ℚ) * Nq < Nq - ((k : ℚ) + 1) := by linarith
        have hden0 : (3 / 4 : ℚ) * Nq < Nq - (k : ℚ) := by linarith
        have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
        have hk1_le : (k : ℚ) + 1 ≤ Nq / 4 := by linarith
        have hc1 : ((k : ℚ) + 1) / (Nq - ((k : ℚ) + 1)) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hc2 : ((k : ℚ) + 1) * Nq / ((Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ))) ≤ 4 / 9 := by
          have hden_pos : 0 < (Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ)) :=
            mul_pos (by linarith) (by linarith)
          rw [div_le_div_iff₀ hden_pos (by norm_num)]
          have hsq : (9 / 16 : ℚ) * Nq ^ 2 < (Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ)) := by nlinarith
          nlinarith
        have hB_eq : BwSeq Nq (k + 2) =
            (((k : ℚ) + 1) / (Nq - ((k : ℚ) + 1))) * BwSeq Nq (k + 1) +
            (((k : ℚ) + 1) * Nq / ((Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ)))) * BwSeq Nq k := by
          simp [BwSeq]
        rw [hB_eq]
        have hc1_nn : 0 ≤ ((k : ℚ) + 1) / (Nq - ((k : ℚ) + 1)) := by
          exact div_nonneg hk1_pos.le (by linarith)
        have hc2_nn : 0 ≤ ((k : ℚ) + 1) * Nq / ((Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ))) := by
          exact div_nonneg (by positivity) (by nlinarith)
        calc
          (((k : ℚ) + 1) / (Nq - ((k : ℚ) + 1))) * BwSeq Nq (k + 1) +
              (((k : ℚ) + 1) * Nq / ((Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ)))) * BwSeq Nq k ≤
              (((k : ℚ) + 1) / (Nq - ((k : ℚ) + 1))) * BwSeq Nq 4 +
              (((k : ℚ) + 1) * Nq / ((Nq - ((k : ℚ) + 1)) * (Nq - (k : ℚ)))) * BwSeq Nq 4 :=
            add_le_add (mul_le_mul_of_nonneg_left hprev1 hc1_nn)
              (mul_le_mul_of_nonneg_left hprev0 hc2_nn)
          _ ≤ (1 / 3 : ℚ) * BwSeq Nq 4 + (4 / 9 : ℚ) * BwSeq Nq 4 :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 hB4_pos.le)
              (mul_le_mul_of_nonneg_right hc2 hB4_pos.le)
          _ ≤ BwSeq Nq 4 := by linarith

/-- **Lemma 4.3 & Theorem 4(1) (`lemma4_3_rational_constants`):**
Exact closed-form finite partial sum for `∑_{m=0}^{M-1} (m + 5)^3 (1/4)^m < 5744 / 27`,
exact tail constant `9 * (7/4)^5 * (5744/27) = 6033713/192 < 32000`, and Theorem 4(1)
exact rational bounds `3 + 16/1000 = 377/125 < 4` and `2007/4 < (23 - 4/7)^2 = 24649/49`. -/
theorem lemma4_3_rational_constants :
    (∀ M : ℕ,
      ∑ m ∈ Finset.range M, ((m + 5 : ℚ) ^ 3) * (1 / 4 : ℚ) ^ m =
        5744 / 27 - (1 / 4 : ℚ) ^ M *
          ((4 / 3 : ℚ) * (M : ℚ) ^ 3 + (64 / 3 : ℚ) * (M : ℚ) ^ 2 +
            (1040 / 9 : ℚ) * (M : ℚ) + 5744 / 27)) ∧
    (∀ M : ℕ, ∑ m ∈ Finset.range M, ((m + 5 : ℚ) ^ 3) * (1 / 4 : ℚ) ^ m < 5744 / 27) ∧
    (9 * (7 / 4 : ℚ) ^ 5 * (5744 / 27 : ℚ) = 6033713 / 192 ∧ (6033713 / 192 : ℚ) < 32000) ∧
    (3 + 16 / 1000 = (377 / 125 : ℚ) ∧ (377 / 125 : ℚ) < 4) ∧
    ((23 - 4 / 7 : ℚ) ^ 2 = 24649 / 49 ∧ (2007 / 4 : ℚ) < (23 - 4 / 7 : ℚ) ^ 2) := by
  have hsum : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ((m + 5 : ℚ) ^ 3) * (1 / 4 : ℚ) ^ m =
        5744 / 27 - (1 / 4 : ℚ) ^ M *
          ((4 / 3 : ℚ) * (M : ℚ) ^ 3 + (64 / 3 : ℚ) * (M : ℚ) ^ 2 +
            (1040 / 9 : ℚ) * (M : ℚ) + 5744 / 27) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  have hlt : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m + 5 : ℚ) ^ 3) * (1 / 4 : ℚ) ^ m < 5744 / 27 := by
    intro M
    rw [hsum M]
    have hpos : (0 : ℚ) < (1 / 4 : ℚ) ^ M *
        ((4 / 3 : ℚ) * (M : ℚ) ^ 3 + (64 / 3 : ℚ) * (M : ℚ) ^ 2 +
          (1040 / 9 : ℚ) * (M : ℚ) + 5744 / 27) := by positivity
    linarith
  exact ⟨hsum, hlt, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-! ### Exact Full-Domain `q = N` Abelianization & `GL_n(F_q)` Determinant Dichotomy (Theorem 4(3)) -/

/-- **Theorem 4(3)(a) (`full_domain_hom_invariant`):**
For EVERY finite group `G`, ANY commutative group `A`, ANY homomorphism `φ : G →* A`, ANY `k : ℕ`,
and ANY `k` bijections `π : Fin k → (G ≃ G)`:
1. `∏ x : G, φ ((List.ofFn fun r ↦ π r x).prod) = (∏ x : G, φ x) ^ k`,
2. `(∏ x : G, φ x) ^ 2 = 1`. -/
theorem full_domain_hom_invariant {G A : Type*} [Group G] [Fintype G] [CommGroup A]
    (φ : G →* A) (k : ℕ) (π : Fin k → (G ≃ G)) :
    (∏ x : G, φ ((List.ofFn fun r : Fin k ↦ π r x).prod) = (∏ x : G, φ x) ^ k) ∧
      (∏ x : G, φ x) ^ 2 = 1 := by
  refine ⟨?_, ?_⟩
  · have hmap : ∀ x : G, φ ((List.ofFn fun r : Fin k ↦ π r x).prod) =
        ∏ r : Fin k, φ (π r x) := by
      intro x
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
      rfl
    simp_rw [hmap]
    rw [Finset.prod_comm]
    have hbij : ∀ r : Fin k, (∏ x : G, φ (π r x)) = ∏ x : G, φ x :=
      fun r ↦ Equiv.prod_comp (π r) (fun x ↦ φ x)
    simp_rw [hbij]
    simp
  · rw [sq]
    have hinv : (∏ x : G, φ x) = ∏ x : G, φ x⁻¹ :=
      (Equiv.prod_comp (Equiv.inv G) (fun x ↦ φ x)).symm
    conv_rhs => skip
    calc
      (∏ x : G, φ x) * (∏ x : G, φ x) = (∏ x : G, φ x) * (∏ x : G, φ x⁻¹) := by rw [← hinv]
      _ = ∏ x : G, (φ x * φ x⁻¹) := Finset.prod_mul_distrib.symm
      _ = ∏ _x : G, (1 : A) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [← map_mul, mul_inv_cancel, map_one]
      _ = 1 := Finset.prod_const_one

/-- **Theorem 4(3)(a) (`full_domain_surj_distinguisher_adv`):**
Whenever `φ : G →* A` is a surjective homomorphism from a finite group `G` onto a finite abelian
group `A`, the deterministic full-domain event
`E_k = {Y : G → G | ∏ x : G, φ (Y x) = (∏ x : G, φ x) ^ k}`
contains EVERY `k`-product of permutations with probability `1` while having exact uniform measure
`1 / |A|`, yielding exact distinguishing advantage `1 - 1 / |A|`. -/
theorem full_domain_surj_distinguisher_adv {G A : Type*} [Group G] [Fintype G] [DecidableEq G]
    [CommGroup A] [Fintype A] [DecidableEq A]
    (φ : G →* A) (hsurj : Function.Surjective φ) (k : ℕ) :
    let E : Finset (G → G) :=
      Finset.univ.filter fun Y : G → G ↦ (∏ x : G, φ (Y x)) = (∏ x : G, φ x) ^ k
    (∀ π : Fin k → (G ≃ G), (fun x : G ↦ (List.ofFn fun r : Fin k ↦ π r x).prod) ∈ E) ∧
    E.card * Fintype.card A = Fintype.card (G → G) ∧
    1 - (E.card : ℚ) / (Fintype.card (G → G) : ℚ) = 1 - 1 / (Fintype.card A : ℚ) := by
  intro E
  -- Define the product homomorphism `Φ : (G → G) →* A`, `Φ Y = ∏ x, φ (Y x)`
  let Φ : (G → G) →* A :=
    { toFun := fun Y ↦ ∏ x : G, φ (Y x)
      map_one' := by simp
      map_mul' := fun Y₁ Y₂ ↦ by
        simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  have hΦ_surj : Function.Surjective Φ := by
    intro a
    rcases hsurj a with ⟨g, hg⟩
    refine ⟨Function.update (fun _ : G ↦ (1 : G)) 1 g, ?_⟩
    change ∏ x : G, φ (Function.update (fun _ : G ↦ (1 : G)) 1 g x) = a
    rw [Finset.prod_eq_single (1 : G)]
    · simpa using hg
    · intro x _ hx
      simp [Function.update_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Every fiber of `Φ` has the same cardinality as `E`
  have hfiber_eq : ∀ a : A, (Finset.univ.filter fun Y : G → G ↦ Φ Y = a).card = E.card := by
    intro a
    rcases hΦ_surj ((∏ x : G, φ x) ^ k) with ⟨Y₀, hY₀⟩
    rcases hΦ_surj a with ⟨Y₁, hY₁⟩
    refine Finset.card_bij (fun Y _ ↦ Y₀ * Y₁⁻¹ * Y) ?_ ?_ ?_
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      change Φ (Y₀ * Y₁⁻¹ * Y) = (∏ x : G, φ x) ^ k
      rw [map_mul, map_mul, map_inv, hY₀, hY₁, hY, mul_assoc, inv_mul_cancel, mul_one]
    · intro Y₁' _ Y₂' _ h
      exact mul_left_cancel h
    · intro Z hZ
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      refine ⟨Y₁ * Y₀⁻¹ * Z, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, map_mul, map_inv, hY₁, hY₀]
      have hZ' : Φ Z = (∏ x : G, φ x) ^ k := hZ
      rw [hZ', mul_assoc, inv_mul_cancel, mul_one]
  have hcard_mul : E.card * Fintype.card A = Fintype.card (G → G) := by
    have hpart : (Finset.univ : Finset (G → G)) =
        (Finset.univ : Finset A).biUnion fun a : A ↦
          Finset.univ.filter fun Y : G → G ↦ Φ Y = a := by
      ext Y; simp
    have hc := congrArg Finset.card hpart
    rw [Finset.card_univ, Finset.card_biUnion] at hc
    · simp_rw [hfiber_eq] at hc
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hc
      exact hc.symm
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro Y ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  refine ⟨fun π ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (full_domain_hom_invariant φ k π).1⟩,
    hcard_mul, ?_⟩
  have hA_ne : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hGG_ne : (Fintype.card (G → G) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (E.card : ℚ) * (Fintype.card A : ℚ) = (Fintype.card (G → G) : ℚ) := by
    exact_mod_cast hcard_mul
  have hratio : (E.card : ℚ) / (Fintype.card (G → G) : ℚ) = 1 / (Fintype.card A : ℚ) := by
    rw [div_eq_div_iff hGG_ne hA_ne, one_mul, hq]
  rw [hratio]

/-- **Theorem 4(3)(a)-(b) (Abelianization Specialization, `full_domain_abelianization_dichotomy`):**
For EVERY finite group `G` and `k : ℕ`, the canonical abelianization
`Group.Abelianization.of : G →* Group.Abelianization G` yields the exact full-domain deterministic
invariant `∏ x, of (PoP_k(x)) = (∏ x, of x)^k` with exact distinguishing advantage
`1 - 1 / |G^{ab}|`. -/
theorem full_domain_abelianization_dichotomy {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidablePred (· ∈ commutator G)] [DecidableEq (Group.Abelianization G)] (k : ℕ) :
    let φ := Group.Abelianization.of (G := G)
    let E : Finset (G → G) :=
      Finset.univ.filter fun Y : G → G ↦ (∏ x : G, φ (Y x)) = (∏ x : G, φ x) ^ k
    (∀ π : Fin k → (G ≃ G), (fun x : G ↦ (List.ofFn fun r : Fin k ↦ π r x).prod) ∈ E) ∧
    1 - (E.card : ℚ) / (Fintype.card (G → G) : ℚ) =
      1 - 1 / (Fintype.card (Group.Abelianization G) : ℚ) := by
  intro φ E
  have h := full_domain_surj_distinguisher_adv φ (Group.Abelianization.surjective_of G) k
  exact ⟨h.1, h.2.2⟩

/-- Product of all determinants over `GL_n(F)` equals `1` for every finite field `F` and `n ≥ 2`. -/
lemma gln_prod_det_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) :
    (∏ M : Matrix.GeneralLinearGroup (Fin n) F, Matrix.GeneralLinearGroup.det M) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let detHom : Matrix.GeneralLinearGroup (Fin n) F →* Fˣ := Matrix.GeneralLinearGroup.det
  have hsurj : Function.Surjective detHom := Matrix.GeneralLinearGroup.det_surjective
  let SLcard := (Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin n) F ↦ detHom M = 1).card
  have hfiber : ∀ u : Fˣ,
      (Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin n) F ↦ detHom M = u).card =
        SLcard := by
    intro u
    rcases hsurj u with ⟨M₀, rfl⟩
    refine Finset.card_bij (fun M _ ↦ M₀⁻¹ * M) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      rw [map_mul, map_inv, hM, inv_mul_cancel]
    · intro M₁ _ M₂ _ h; exact mul_left_cancel h
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      refine ⟨M₀ * K, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hK, mul_one]
  -- Group the product over `GL_n(F)` by fibers of `detHom`
  have hprod_eq : (∏ M : Matrix.GeneralLinearGroup (Fin n) F, detHom M) =
      (∏ u : Fˣ, u) ^ SLcard := by
    have hpart : (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin n) F)) =
        (Finset.univ : Finset Fˣ).biUnion fun u ↦
          Finset.univ.filter fun M ↦ detHom M = u := by
      ext M; simp
    calc
      (∏ M : Matrix.GeneralLinearGroup (Fin n) F, detHom M) =
          ∏ u : Fˣ, ∏ M ∈ Finset.univ.filter (fun M ↦ detHom M = u), detHom M := by
        conv_lhs => rw [hpart]
        rw [Finset.prod_biUnion]
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro M ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      _ = ∏ u : Fˣ, u ^ SLcard := by
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have hconst : ∀ M ∈ Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F ↦
            detHom M = u), detHom M = u := fun M hM ↦ (Finset.mem_filter.mp hM).2
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfiber u]
      _ = (∏ u : Fˣ, u) ^ SLcard := Finset.prod_pow _ _ _
  rw [hprod_eq]
  have hsq : (∏ u : Fˣ, u) ^ 2 = 1 := by
    have h := (full_domain_hom_invariant (MonoidHom.id Fˣ) 0 Fin.elim0).2
    simpa using h
  by_cases hchar2 : (-1 : F) = 1
  · -- Characteristic 2: every element `u ≠ 1` in `Fˣ` satisfies `u ≠ u⁻¹`, so `∏ u = 1`
    have hprod_one : (∏ u : Fˣ, u) = 1 := by
      have hne_inv : ∀ u : Fˣ, u ≠ 1 → u ≠ u⁻¹ := by
        intro u hu hinv
        have hsq_u : (u : F) ^ 2 = 1 := by
          have : u * u = 1 := by conv_rhs => rw [← mul_inv_cancel u]; rw [← hinv]
          have := congrArg Units.val this
          simpa [sq] using this
        have hfac : ((u : F) - 1) * ((u : F) + 1) = 0 := by linear_combination hsq_u
        have hadd : (u : F) + 1 = (u : F) - 1 := by
          calc
            (u : F) + 1 = (u : F) + (-1) := by rw [hchar2]
            _ = (u : F) - 1 := by ring
        rw [hadd] at hfac
        rcases mul_eq_zero.mp hfac with h0 | h0 <;> exact hu (Units.ext (sub_eq_zero.mp h0))
      -- Pair each `u` with `u⁻¹` using `Finset.prod_involution`
      have hinv := Finset.prod_involution (s := (Finset.univ : Finset Fˣ))
        (f := fun u : Fˣ ↦ u) (g := fun u _ ↦ u⁻¹)
        (fun u _ ↦ mul_inv_cancel u)
        (fun u _ hu ↦ fun h ↦ hne_inv u hu h.symm)
        (fun u _ ↦ Finset.mem_univ _)
        (fun u _ ↦ inv_inv u)
      exact hinv
    rw [hprod_one, one_pow]
  · -- Odd characteristic: `diag(-1, -1, 1, ..., 1) ∈ ker(detHom)` has order 2, so `2 ∣ SLcard`
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    have he01 : e0 ≠ e1 := by
      intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    let dvec : Fin n → F := fun i ↦ if i = e0 ∨ i = e1 then -1 else 1
    let Dmat : Matrix (Fin n) (Fin n) F := Matrix.diagonal dvec
    have hD_sq : Dmat * Dmat = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin n ↦ dvec i * dvec i) = fun _ ↦ (1 : F) := by
        ext i; dsimp [dvec]; split_ifs <;> ring
      rw [h1, Matrix.diagonal_one]
    let g : Matrix.GeneralLinearGroup (Fin n) F := ⟨Dmat, Dmat, hD_sq, hD_sq⟩
    have hg_det : detHom g = 1 := by
      apply Units.ext
      change Dmat.det = 1
      rw [Matrix.det_diagonal]
      rw [← Finset.mul_prod_erase _ dvec (Finset.mem_univ e0)]
      have he1_mem : e1 ∈ (Finset.univ : Finset (Fin n)).erase e0 :=
        Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ dvec he1_mem]
      have hrest : (∏ i ∈ ((Finset.univ : Finset (Fin n)).erase e0).erase e1, dvec i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rcases Finset.mem_erase.mp hi with ⟨hi1, hi'⟩
        rcases Finset.mem_erase.mp hi' with ⟨hi0, _⟩
        simp [dvec, hi0, hi1]
      rw [hrest, mul_one]
      simp [dvec]
    have hg_ne1 : g ≠ 1 := by
      intro h
      have h00 : Dmat e0 e0 = (1 : Matrix (Fin n) (Fin n) F) e0 e0 :=
        congrFun (congrFun (congrArg
          (fun M : Matrix.GeneralLinearGroup (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F)) h) e0) e0
      simp only [Dmat, dvec, Matrix.diagonal_apply_eq, true_or, ↓reduceIte, Matrix.one_apply_eq] at h00
      exact hchar2 h00
    have hg_sq : g * g = 1 := by
      ext i j
      exact congrFun (congrFun hD_sq i) j
    -- Free involution `M ↦ g * M` on `ker(detHom)` shows `2 ∣ SLcard`
    have heven : Even SLcard := by
      let S := Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin n) F ↦ detHom M = 1
      change Even S.card
      -- Use subgroup order / `orderOf g = 2` inside `detHom.ker`
      let g_sub : detHom.ker := ⟨g, hg_det⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hord : orderOf g_sub = 2 := by
        rw [orderOf_eq_prime_iff]
        refine ⟨Subtype.ext (by simpa [sq] using hg_sq), fun h ↦ hg_ne1 (congrArg Subtype.val h)⟩
      have hdvd : 2 ∣ Fintype.card detHom.ker := by
        rw [← hord]
        exact orderOf_dvd_card
      have hcard_eq : Fintype.card detHom.ker = SLcard := by
        simpa [SLcard] using Fintype.card_subtype (fun M : Matrix.GeneralLinearGroup (Fin n) F ↦ detHom M = 1)
      rw [hcard_eq] at hdvd
      exact even_iff_two_dvd.mpr hdvd
    rcases heven with ⟨r, hr⟩
    rw [hr, ← two_mul, pow_mul, hsq, one_pow]

/-- **Theorem 4(3)(c) (`full_domain_gln_det_test`):**
For every finite field `F` of cardinality `q = Fintype.card F` and every `n ≥ 1`:
1. The determinant homomorphism `det : GL_n(F) →* Fˣ` is surjective, yielding exact full-domain
   distinguishing advantage `1 - 1 / (q - 1)` for every `k : ℕ`,
2. For every `n ≥ 2`, `∏ M : GL_n(F), M.det = 1`, so EVERY `k`-product of permutations over
   `GL_n(F)` satisfies the deterministic identity `∏ x : GL_n(F), (PoP_k(x)).det = 1`, whose
   exact uniform measure is `1 / (q - 1)` and exact distinguishing advantage is `1 - 1 / (q - 1)`. -/
theorem full_domain_gln_det_test {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let G := Matrix.GeneralLinearGroup (Fin n) F
    let detHom : G →* Fˣ := Matrix.GeneralLinearGroup.det
    let E : Finset (G → G) :=
      Finset.univ.filter fun Y : G → G ↦ (∏ x : G, detHom (Y x)) = (∏ x : G, detHom x) ^ k
    (∀ π : Fin k → (G ≃ G), (fun x : G ↦ (List.ofFn fun r : Fin k ↦ π r x).prod) ∈ E) ∧
    1 - (E.card : ℚ) / (Fintype.card (G → G) : ℚ) = 1 - 1 / ((Fintype.card F : ℚ) - 1) ∧
    (2 ≤ n →
      (∏ M : G, detHom M) = 1 ∧
      ∀ π : Fin k → (G ≃ G),
        (∏ x : G, detHom ((List.ofFn fun r : Fin k ↦ π r x).prod)) = 1) := by
  intro G detHom E
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := full_domain_surj_distinguisher_adv detHom Matrix.GeneralLinearGroup.det_surjective k
  have hunits : (Fintype.card Fˣ : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub (by have := Fintype.card_pos (α := F); omega), Nat.cast_one]
  refine ⟨h.1, by rw [h.2.2, hunits], fun hn2 ↦ ?_⟩
  have hprod1 := gln_prod_det_eq_one (F := F) hn2
  refine ⟨hprod1, fun π ↦ ?_⟩
  have hinv := (full_domain_hom_invariant detHom k π).1
  rw [hinv, hprod1, one_pow]

/-! ## Axiom Verification Audit (`#print axioms` for every headline interface theorem) -/

-- Suite A (Theorem 1 & Lemma 1.3)
#print axioms ringAffine_card
#print axioms mem_ringAffineSubgroup_iff_conj
#print axioms ringAffineSubgroup_card
#print axioms ringAffineSubgroup_inter_eq_bot
#print axioms ringAffineSubgroup_mul_card
#print axioms ringAffine_triple_overlap_card
#print axioms derSum_ge_two_sevenths
#print axioms derSum_ge_of_ge_three
#print axioms phi_gt_quarter
#print axioms odd_n_ceiling_separation
#print axioms ringAffine_cosets_disjoint_iff
#print axioms ringAffine_rooks_graph_prob

-- Suite B (Theorem 2)
#print axioms leftConv_orthogonal_and_trace
#print axioms sharp_gowers_spectral_ineq
#print axioms tway_chain_rule_bound
#print axioms sl_transitivity_nonzero
#print axioms sl_invariant_nonzero_subset_card
#print axioms cyclic_interval_product_lower_bound
#print axioms cyclic_quotient_params_half_and_third
#print axioms cyclic_quotient_exact_alphaT

-- Suite C (Theorem 3 & Lemmas 3.1, 3.3, 3.4)
#print axioms kout_averaging_single_query
#print axioms nonabelian_multiset_inclusion_exclusion
#print axioms lemma3_4_inclusion_exclusion
#print axioms lemma3_4_mean_and_variance
#print axioms lemma3_3_rational_simplification

-- Suite D (Theorem 4, Lemma 4.3 & Proposition 4.4)
#print axioms pop2_exact_pointwise_law
#print axioms pop2_exact_collision_tv_chi2
#print axioms d8_q8_weight4_separation
#print axioms lemma4_3_Bw_monotone
#print axioms lemma4_3_rational_constants
#print axioms full_domain_hom_invariant
#print axioms full_domain_surj_distinguisher_adv
#print axioms full_domain_abelianization_dichotomy
#print axioms full_domain_gln_det_test

end GLnMirrorQuasirandomCore
