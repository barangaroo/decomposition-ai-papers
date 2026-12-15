/-
Copyright (c) 2026 Aditya Reddy Pullagurla (decomposition.ai).
Released under MIT license.

Core algebraic and structural theorems for:
1. Two-Stage Symmetric-Polytope POVM Simulation and Bell Locality for Two-Qubit Werner States
2. Exact 3-Axis Projective Ball Absorption Lemma (Step-2 POVM simulation certification)
3. Exact Multi-Outcome Local Ball Absorption Lemma (Step-3 Bell LHV certification)
4. Exact Z[phi] Integer Sign Decision Procedure (exhaustive E(u3I) extreme-point certification)
5. Tripartite Marginal-Anticipation Scaling Theorem (GHZ_3 vs. W_3 nonlocality separation)

Zero external dependencies; compiles directly with Lean 4.36 core (`lean QuantumNonlocalityProofs.lean`).
-/

namespace QuantumNonlocality

/-! ### Helper `Rat` order and finite-sum lemmas -/

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hnn : 0 ≤ a * b⁻¹ := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b⁻¹ ≠ 0 := by
    intro h0
    have h1 : (a * b⁻¹) * b = 0 * b := congrArg (· * b) h0
    have h2 : b⁻¹ * b = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel b (by grind)
    have h3 : a * (b⁻¹ * b) = 0 := by rw [← Rat.mul_assoc]; grind
    rw [h2] at h3
    grind
  grind

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hsub : 0 ≤ c * b - a := by grind
  have hinv : 0 ≤ b⁻¹ := by have := Rat.inv_pos.mpr hb; grind
  have hmul : 0 ≤ (c * b - a) * b⁻¹ := Rat.mul_nonneg hsub hinv
  have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have heq : (c * b - a) * b⁻¹ = c - a / b := by
    rw [Rat.div_def]
    have hd : (c * b - a) * b⁻¹ = c * (b * b⁻¹) - a * b⁻¹ := by grind
    rw [hd, hbb]
    grind
  rw [heq] at hmul
  grind

def sumList {α : Type} (l : List α) (f : α → Rat) : Rat :=
  l.foldr (fun x acc ↦ f x + acc) 0

@[simp] theorem sumList_nil {α : Type} (f : α → Rat) : sumList [] f = 0 := rfl

@[simp] theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ ↦ 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]; grind

theorem sumList_add {α : Type} (l : List α) (f g : α → Rat) :
    sumList l (fun x ↦ f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp; grind
  | cons x xs ih => simp [ih]; grind

theorem sumList_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumList l (fun x ↦ c * f x) = c * sumList l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumList_mul_right {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumList l (fun x ↦ f x * c) = sumList l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumList_nonneg {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ f x := hf x (by simp)
    have hxs : 0 ≤ sumList xs f := ih (fun y hy ↦ hf y (by simp [hy]))
    simp
    grind

theorem sumList_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Rat) :
    sumList la (fun a ↦ sumList lb (fun b ↦ f a b)) =
    sumList lb (fun b ↦ sumList la (fun a ↦ f a b)) := by
  induction la with
  | nil =>
    simp [sumList_zero]
  | cons a as iha =>
    simp [iha, sumList_add]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Rat) (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

/-! ### Section 1: Bloch 4-Vectors, Depolarization, and Two-Stage POVM Reduction -/

/-- A qubit POVM effect `E = (1/2) (c * I + r_x * σ_x + r_y * σ_y + r_z * σ_z)`
represented by its Bloch 4-vector `(c, rx, ry, rz)`. -/
structure BlochEffect where
  c : Rat
  rx : Rat
  ry : Rat
  rz : Rat
  deriving DecidableEq, Repr

/-- Depolarizing map `Λ_μ` acting linearly on a Bloch 4-vector: keeps trace `c`, scales Bloch part by `μ`. -/
def depol (μ : Rat) (e : BlochEffect) : BlochEffect :=
  ⟨e.c, μ * e.rx, μ * e.ry, μ * e.rz⟩

theorem depol_comp (μ₁ μ₂ : Rat) (e : BlochEffect) :
    depol μ₂ (depol μ₁ e) = depol (μ₁ * μ₂) e := by
  cases e
  simp only [depol]
  congr 1 <;> grind

/-- Weighted linear combination of Bloch effects. -/
def linCombEffects {α : Type} (l : List α) (w : α → Rat) (e : α → BlochEffect) : BlochEffect :=
  ⟨sumList l (fun x ↦ w x * (e x).c),
   sumList l (fun x ↦ w x * (e x).rx),
   sumList l (fun x ↦ w x * (e x).ry),
   sumList l (fun x ↦ w x * (e x).rz)⟩

theorem depol_linComb {α : Type} (μ : Rat) (l : List α) (w : α → Rat) (e : α → BlochEffect) :
    depol μ (linCombEffects l w e) = linCombEffects l w (fun x ↦ depol μ (e x)) := by
  simp only [depol, linCombEffects]
  congr 1
  · rw [← sumList_mul_left]; apply sumList_congr; intro x _; grind
  · rw [← sumList_mul_left]; apply sumList_congr; intro x _; grind
  · rw [← sumList_mul_left]; apply sumList_congr; intro x _; grind

/-- **Theorem 1 (Step-1 Finite Polytope Reduction).**
Let `M = {M_a}` be an arbitrary finite-outcome qubit POVM (`∑ c_a = 2`, `∑ r_a = 0`).
If for every outcome `a`, the shrunk Bloch vector `η * r_a` lies in `c_a * conv(V)` via convex
weights `λ a i ≥ 0` (`∑_i λ a i = 1`), then the aggregated weights `w_i = ∑_a c_a λ_{a,i}`
satisfy `w_i ≥ 0`, `∑_i w_i = 2`, `∑_i w_i v_i = 0` (i.e. `w ∈ P_V`), and the depolarized effect
`depol η (M_a)` equals the weighted sum `∑_i (c_a λ_{a,i}) * rank1(v_i)` — an exact classical
post-processing of the `V`-supported POVM `E^{(w)}`. -/
theorem step1_polytope_reduction
    {A I : Type} (outcomes : List A) (verts : List I)
    (M : A → BlochEffect) (v : I → Rat × Rat × Rat)
    (η : Rat) (lam : A → I → Rat)
    (h_c_nonneg : ∀ a ∈ outcomes, 0 ≤ (M a).c)
    (h_sum_c : sumList outcomes (fun a ↦ (M a).c) = 2)
    (h_sum_rx : sumList outcomes (fun a ↦ (M a).rx) = 0)
    (h_sum_ry : sumList outcomes (fun a ↦ (M a).ry) = 0)
    (h_sum_rz : sumList outcomes (fun a ↦ (M a).rz) = 0)
    (h_lam_nonneg : ∀ a ∈ outcomes, ∀ i ∈ verts, 0 ≤ lam a i)
    (h_lam_sum : ∀ a ∈ outcomes, sumList verts (fun i ↦ lam a i) = 1)
    (h_conv_x : ∀ a ∈ outcomes, η * (M a).rx = sumList verts (fun i ↦ (M a).c * lam a i * (v i).1))
    (h_conv_y : ∀ a ∈ outcomes, η * (M a).ry = sumList verts (fun i ↦ (M a).c * lam a i * (v i).2.1))
    (h_conv_z : ∀ a ∈ outcomes, η * (M a).rz = sumList verts (fun i ↦ (M a).c * lam a i * (v i).2.2)) :
    let w : I → Rat := fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i)
    (∀ i ∈ verts, 0 ≤ w i) ∧
    sumList verts w = 2 ∧
    sumList verts (fun i ↦ w i * (v i).1) = 0 ∧
    sumList verts (fun i ↦ w i * (v i).2.1) = 0 ∧
    sumList verts (fun i ↦ w i * (v i).2.2) = 0 ∧
    ∀ a ∈ outcomes,
      depol η (M a) = linCombEffects verts (fun i ↦ (M a).c * lam a i)
        (fun i ↦ ⟨1, (v i).1, (v i).2.1, (v i).2.2⟩) := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply sumList_nonneg
    intro a ha
    exact Rat.mul_nonneg (h_c_nonneg a ha) (h_lam_nonneg a ha i hi)
  · dsimp only [w]
    rw [sumList_swap]
    have h1 : sumList outcomes (fun a ↦ sumList verts (fun i ↦ (M a).c * lam a i)) =
        sumList outcomes (fun a ↦ (M a).c) := by
      apply sumList_congr
      intro a ha
      rw [sumList_mul_left, h_lam_sum a ha]
      grind
    rw [h1, h_sum_c]
  · dsimp only [w]
    have h1 : sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i) * (v i).1) =
        sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i * (v i).1)) := by
      apply sumList_congr; intro i _; rw [← sumList_mul_right]
    rw [h1, sumList_swap]
    have h2 : sumList outcomes (fun a ↦ sumList verts (fun i ↦ (M a).c * lam a i * (v i).1)) =
        sumList outcomes (fun a ↦ η * (M a).rx) := by
      apply sumList_congr; intro a ha; exact (h_conv_x a ha).symm
    rw [h2, sumList_mul_left, h_sum_rx]; grind
  · dsimp only [w]
    have h1 : sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i) * (v i).2.1) =
        sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i * (v i).2.1)) := by
      apply sumList_congr; intro i _; rw [← sumList_mul_right]
    rw [h1, sumList_swap]
    have h2 : sumList outcomes (fun a ↦ sumList verts (fun i ↦ (M a).c * lam a i * (v i).2.1)) =
        sumList outcomes (fun a ↦ η * (M a).ry) := by
      apply sumList_congr; intro a ha; exact (h_conv_y a ha).symm
    rw [h2, sumList_mul_left, h_sum_ry]; grind
  · dsimp only [w]
    have h1 : sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i) * (v i).2.2) =
        sumList verts (fun i ↦ sumList outcomes (fun a ↦ (M a).c * lam a i * (v i).2.2)) := by
      apply sumList_congr; intro i _; rw [← sumList_mul_right]
    rw [h1, sumList_swap]
    have h2 : sumList outcomes (fun a ↦ sumList verts (fun i ↦ (M a).c * lam a i * (v i).2.2)) =
        sumList outcomes (fun a ↦ η * (M a).rz) := by
      apply sumList_congr; intro a ha; exact (h_conv_z a ha).symm
    rw [h2, sumList_mul_left, h_sum_rz]; grind
  · intro a ha
    simp only [depol, linCombEffects]
    congr 1
    · have h0 : sumList verts (fun i ↦ (M a).c * lam a i * 1) =
          (M a).c * sumList verts (fun i ↦ lam a i) := by
        rw [← sumList_mul_left]; apply sumList_congr; intro i _; grind
      rw [h0, h_lam_sum a ha]; grind
    · exact h_conv_x a ha
    · exact h_conv_y a ha
    · exact h_conv_z a ha

/-! ### Section 2: Exact 3-Axis Projective Ball Absorption Lemma (Step-2 Certification) -/

/-- **Theorem 2 (3-Axis Projective Ball Absorption Lemma).**
Let `e₁, e₂, e₃` be three projective measurement directions (`± e_j`).
For any residual POVM `R_a = (c_a, d_a)` satisfying `∑_a c_a = 2`, `d_a = ∑_{j=1}^3 λ_{a,j} e_j`,
`∑_a λ_{a,j} = 0` for each `j ∈ {1,2,3}`, and `3 |λ_{a,j}| ≤ c_a` for all `a, j`,
the post-processing probabilities `P(a | j, ±) = (c_a ± 3 λ_{a,j}) / 2` are nonnegative,
sum to `1` over `a` for each `(j, ±)`, and measuring each of the 3 projective measurements
with uniform probability `1/3` reproduces `R_a` identically. -/
theorem three_axis_ball_absorption
    {A : Type} (outcomes : List A)
    (c : A → Rat) (l1 l2 l3 : A → Rat)
    (e1 e2 e3 : Rat × Rat × Rat)
    (h_sum_c : sumList outcomes c = 2)
    (h_sum_l1 : sumList outcomes l1 = 0)
    (h_sum_l2 : sumList outcomes l2 = 0)
    (h_sum_l3 : sumList outcomes l3 = 0)
    (h_bound1 : ∀ a ∈ outcomes, -c a ≤ 3 * l1 a ∧ 3 * l1 a ≤ c a)
    (h_bound2 : ∀ a ∈ outcomes, -c a ≤ 3 * l2 a ∧ 3 * l2 a ≤ c a)
    (h_bound3 : ∀ a ∈ outcomes, -c a ≤ 3 * l3 a ∧ 3 * l3 a ≤ c a) :
    let p1p (a : A) := (c a + 3 * l1 a) / 2
    let p1m (a : A) := (c a - 3 * l1 a) / 2
    let p2p (a : A) := (c a + 3 * l2 a) / 2
    let p2m (a : A) := (c a - 3 * l2 a) / 2
    let p3p (a : A) := (c a + 3 * l3 a) / 2
    let p3m (a : A) := (c a - 3 * l3 a) / 2
    (∀ a ∈ outcomes,
      0 ≤ p1p a ∧ 0 ≤ p1m a ∧ 0 ≤ p2p a ∧ 0 ≤ p2m a ∧ 0 ≤ p3p a ∧ 0 ≤ p3m a) ∧
    (sumList outcomes p1p = 1 ∧ sumList outcomes p1m = 1 ∧
     sumList outcomes p2p = 1 ∧ sumList outcomes p2m = 1 ∧
     sumList outcomes p3p = 1 ∧ sumList outcomes p3m = 1) ∧
    (∀ a,
      (1 / 3 : Rat) * (p1p a + p1m a + p2p a + p2m a + p3p a + p3m a) = c a ∧
      (1 / 3 : Rat) * ((p1p a - p1m a) * e1.1 + (p2p a - p2m a) * e2.1 + (p3p a - p3m a) * e3.1) =
        l1 a * e1.1 + l2 a * e2.1 + l3 a * e3.1 ∧
      (1 / 3 : Rat) * ((p1p a - p1m a) * e1.2.1 + (p2p a - p2m a) * e2.2.1 + (p3p a - p3m a) * e3.2.1) =
        l1 a * e1.2.1 + l2 a * e2.2.1 + l3 a * e3.2.1 ∧
      (1 / 3 : Rat) * ((p1p a - p1m a) * e1.2.2 + (p2p a - p2m a) * e2.2.2 + (p3p a - p3m a) * e3.2.2) =
        l1 a * e1.2.2 + l2 a * e2.2.2 + l3 a * e3.2.2) := by
  intro p1p p1m p2p p2m p3p p3m
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have h1 := h_bound1 a ha
    have h2 := h_bound2 a ha
    have h3 := h_bound3 a ha
    dsimp only [p1p, p1m, p2p, p2m, p3p, p3m]
    grind
  · have aux : ∀ (l : A → Rat) (s : Rat), sumList outcomes l = 0 →
        sumList outcomes (fun a ↦ (c a + s * l a) / 2) = 1 := by
      intro l s hl
      have hrewrite : sumList outcomes (fun a ↦ (c a + s * l a) / 2) =
          sumList outcomes (fun a ↦ (1 / 2 : Rat) * c a + (s / 2) * l a) := by
        apply sumList_congr; intro a _; grind
      rw [hrewrite, sumList_add, sumList_mul_left, sumList_mul_left, h_sum_c, hl]
      grind
    refine ⟨aux l1 3 h_sum_l1, ?_, aux l2 3 h_sum_l2, ?_, aux l3 3 h_sum_l3, ?_⟩
    · have h := aux l1 (-3) h_sum_l1
      rw [← h]; apply sumList_congr; intro a _; grind
    · have h := aux l2 (-3) h_sum_l2
      rw [← h]; apply sumList_congr; intro a _; grind
    · have h := aux l3 (-3) h_sum_l3
      rw [← h]; apply sumList_congr; intro a _; grind
  · intro a
    dsimp only [p1p, p1m, p2p, p2m, p3p, p3m]
    grind

/-! ### Section 3: Exact Multi-Outcome Local Ball Absorption Lemma (Step-3 Certification) -/

/-- **Theorem 3 (Single-Entry Zero-Marginal Local Box Decomposition).**
For any outcome probabilities `α, β ∈ (0, 1)` (representing `p_A(a_0|x_0) = α`, `p_B(b_0|y_0) = β`)
and any signed perturbation `γ` making all four weights `w₁₁, w₁₀, w₀₁, w₀₀ ≥ 0`,
their sum equals `1`, and the mixture
  `w₁₁ (d_A ⊗ d_B) + w₁₀ (d_A ⊗ q_B) + w₀₁ (q_A ⊗ d_B) + w₀₀ (q_A ⊗ q_B)`
equals `p_A(a) p_B(b) + γ (δ_{a,a_0} - p_A(a)) (δ_{b,b_0} - p_B(b))` identically on every `(a, b)`. -/
theorem multi_outcome_local_box_identity
    (α β γ pAa pBb dA dB : Rat)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hdA : dA = 0 ∨ dA = 1) (hdB : dB = 0 ∨ dB = 1)
    (h_pAa : dA = 1 → pAa = α) (h_pBb : dB = 1 → pBb = β)
    (h11 : 0 ≤ α * β + γ * (1 - α) * (1 - β))
    (h10 : 0 ≤ α * (1 - β) - γ * (1 - α) * (1 - β))
    (h01 : 0 ≤ (1 - α) * β - γ * (1 - α) * (1 - β))
    (h00 : 0 ≤ (1 - α) * (1 - β) + γ * (1 - α) * (1 - β)) :
    let w11 := α * β + γ * (1 - α) * (1 - β)
    let w10 := α * (1 - β) - γ * (1 - α) * (1 - β)
    let w01 := (1 - α) * β - γ * (1 - α) * (1 - β)
    let w00 := (1 - α) * (1 - β) + γ * (1 - α) * (1 - β)
    let qA := (pAa - α * dA) / (1 - α)
    let qB := (pBb - β * dB) / (1 - β)
    (0 ≤ w11 ∧ 0 ≤ w10 ∧ 0 ≤ w01 ∧ 0 ≤ w00) ∧
    (w11 + w10 + w01 + w00 = 1) ∧
    (w11 * (dA * dB) + w10 * (dA * qB) + w01 * (qA * dB) + w00 * (qA * qB) =
      pAa * pBb + γ * (dA - pAa) * (dB - pBb)) := by
  intro w11 w10 w01 w00 qA qB
  refine ⟨⟨h11, h10, h01, h00⟩, by dsimp only [w11, w10, w01, w00]; grind, ?_⟩
  have h1a : (1 - α) ≠ 0 := by grind
  have h1b : (1 - β) ≠ 0 := by grind
  dsimp only [w11, w10, w01, w00, qA, qB]
  rcases hdA with rfl | rfl <;> rcases hdB with rfl | rfl
  · grind
  · have hpB := h_pBb rfl; subst hpB; grind
  · have hpA := h_pAa rfl; subst hpA; grind
  · have hpA := h_pAa rfl; have hpB := h_pBb rfl; subst hpA; subst hpB; grind

/-- **Theorem 4 (Visibility Shrinkage Parameter `ε ≥ B / (1 + B)`).**
For any nonnegative ball norm `B > 0` and any `ε ∈ (0, 1)` with `B ≤ ε * (1 + B)`,
the rescaled residual factor satisfies `((1 - ε) / ε) * B ≤ 1`, and the convex combination
`(1 - ε) * X + ε * (P_0 + ((1 - ε)/ε) * (P_v0 - X))` equals `P_{(1 - ε) * v0}` identically. -/
theorem visibility_ball_shrinkage (v0 B ε p0 p1 x : Rat)
    (_hB : 0 < B) (hε_pos : 0 < ε) (_hε_lt1 : ε < 1)
    (hε_ge : B ≤ ε * (1 + B)) :
    ((1 - ε) / ε) * B ≤ 1 ∧
    (1 - ε) * x + ε * (p0 + ((1 - ε) / ε) * ((p0 + v0 * p1) - x)) =
      p0 + ((1 - ε) * v0) * p1 := by
  constructor
  · have h1 : (1 - ε) * B ≤ 1 * ε := by grind
    have h2 : ((1 - ε) / ε) * B = ((1 - ε) * B) / ε := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [h2]
    exact rat_div_le_of_le_mul hε_pos h1
  · have hε_ne : ε ≠ 0 := by grind
    grind

/-! ### Section 4: Bell Locality Composition Theorem (POVM Simulation ⇒ Werner LHV) -/

/-- **Theorem 5 (Bell Locality Preservation Under POVM Simulation).**
If Alice's noisy POVM `M_A(μ)` is simulated by `M_0` via weights `qA_x ≥ 0` (`∑ qA_x = 1`)
and post-processing `pA(a | x, a') ≥ 0` (`∑_a pA = 1`), Bob's noisy POVM `M_B(μ)` is similarly
simulated via `(qB_y, pB)`, and `ρ_{v0}` admits an LHV model `∑_λ π(λ) DA(a'|x,λ) DB(b'|y,λ)`
on `M_0 × M_0`, then Alice's and Bob's composed response functions `RA(a | λ)` and `RB(b | λ)`
are valid probability distributions whose `π`-mixture reproduces the exact simulated joint table. -/
theorem bell_locality_composition
    {X A O L : Type}
    (settings : List X) (outsA : List A) (parentOuts : List O) (lambdas : List L)
    (qA qB : X → Rat)
    (pA pB : A → X → O → Rat)
    (pi : L → Rat)
    (DA DB : O → X → L → Rat)
    (hqA_nn : ∀ x ∈ settings, 0 ≤ qA x) (hqA_sum : sumList settings qA = 1)
    (hpA_nn : ∀ a ∈ outsA, ∀ x ∈ settings, ∀ o ∈ parentOuts, 0 ≤ pA a x o)
    (hpA_sum : ∀ x ∈ settings, ∀ o ∈ parentOuts, sumList outsA (fun a ↦ pA a x o) = 1)
    (hDA_nn : ∀ o ∈ parentOuts, ∀ x ∈ settings, ∀ lam ∈ lambdas, 0 ≤ DA o x lam)
    (hDA_sum : ∀ x ∈ settings, ∀ lam ∈ lambdas, sumList parentOuts (fun o ↦ DA o x lam) = 1) :
    let RA (a : A) (lam : L) :=
      sumList settings (fun x ↦ sumList parentOuts (fun o ↦ qA x * pA a x o * DA o x lam))
    let RB (b : A) (lam : L) :=
      sumList settings (fun y ↦ sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam))
    (∀ a ∈ outsA, ∀ lam ∈ lambdas, 0 ≤ RA a lam) ∧
    (∀ lam ∈ lambdas, sumList outsA (fun a ↦ RA a lam) = 1) ∧
    (∀ a b,
      sumList lambdas (fun lam ↦ pi lam * RA a lam * RB b lam) =
      sumList settings (fun x ↦ sumList settings (fun y ↦
        sumList parentOuts (fun o ↦ sumList parentOuts (fun o' ↦
          qA x * qB y * pA a x o * pB b y o' *
          sumList lambdas (fun lam ↦ pi lam * DA o x lam * DB o' y lam)))))) := by
  intro RA RB
  refine ⟨?_, ?_, ?_⟩
  · intro a ha lam hlam
    apply sumList_nonneg; intro x hx
    apply sumList_nonneg; intro o ho
    exact Rat.mul_nonneg (Rat.mul_nonneg (hqA_nn x hx) (hpA_nn a ha x hx o ho)) (hDA_nn o ho x hx lam hlam)
  · intro lam hlam
    dsimp only [RA]
    rw [sumList_swap]
    have hstep1 : sumList settings (fun x ↦ sumList outsA (fun a ↦
        sumList parentOuts (fun o ↦ qA x * pA a x o * DA o x lam))) =
        sumList settings qA := by
      apply sumList_congr; intro x hx
      rw [sumList_swap]
      have hstep2 : sumList parentOuts (fun o ↦ sumList outsA (fun a ↦
          qA x * pA a x o * DA o x lam)) =
          sumList parentOuts (fun o ↦ qA x * DA o x lam) := by
        apply sumList_congr; intro o ho
        have hfact : sumList outsA (fun a ↦ qA x * pA a x o * DA o x lam) =
            (qA x * DA o x lam) * sumList outsA (fun a ↦ pA a x o) := by
          rw [← sumList_mul_left]; apply sumList_congr; intro a _; grind
        rw [hfact, hpA_sum x hx o ho]; grind
      rw [hstep2, sumList_mul_left, hDA_sum x hx lam hlam]; grind
    rw [hstep1, hqA_sum]
  · intro a b
    dsimp only [RA, RB]
    have expand : ∀ lam,
        pi lam *
          sumList settings (fun x ↦ sumList parentOuts (fun o ↦ qA x * pA a x o * DA o x lam)) *
          sumList settings (fun y ↦ sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam)) =
        sumList settings (fun x ↦ sumList settings (fun y ↦
          sumList parentOuts (fun o ↦ sumList parentOuts (fun o' ↦
            qA x * qB y * pA a x o * pB b y o' * (pi lam * DA o x lam * DB o' y lam))))) := by
      intro lam
      let fA (x : X) := sumList parentOuts (fun o ↦ qA x * pA a x o * DA o x lam)
      let fB (y : X) := sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam)
      have h1 : pi lam * sumList settings fA * sumList settings fB =
          sumList settings (fun x ↦ sumList settings (fun y ↦ pi lam * fA x * fB y)) := by
        calc pi lam * sumList settings fA * sumList settings fB
            = sumList settings (fun x ↦ pi lam * fA x) * sumList settings fB := by
              rw [sumList_mul_left]
          _ = sumList settings (fun x ↦ (pi lam * fA x) * sumList settings fB) := by
              rw [← sumList_mul_right]
          _ = sumList settings (fun x ↦ sumList settings (fun y ↦ pi lam * fA x * fB y)) := by
              apply sumList_congr; intro x _; rw [← sumList_mul_left]
      rw [h1]
      apply sumList_congr; intro x _
      apply sumList_congr; intro y _
      dsimp only [fA, fB]
      calc pi lam * sumList parentOuts (fun o ↦ qA x * pA a x o * DA o x lam) *
            sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam)
          = sumList parentOuts (fun o ↦ pi lam * (qA x * pA a x o * DA o x lam)) *
            sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam) := by
              rw [sumList_mul_left]
        _ = sumList parentOuts (fun o ↦
            (pi lam * (qA x * pA a x o * DA o x lam)) *
              sumList parentOuts (fun o' ↦ qB y * pB b y o' * DB o' y lam)) := by
              rw [← sumList_mul_right]
        _ = sumList parentOuts (fun o ↦ sumList parentOuts (fun o' ↦
            qA x * qB y * pA a x o * pB b y o' * (pi lam * DA o x lam * DB o' y lam))) := by
              apply sumList_congr; intro o _
              rw [← sumList_mul_left]
              apply sumList_congr; intro o' _
              grind
    rw [sumList_congr lambdas _ _ (fun lam _ ↦ expand lam)]
    rw [sumList_swap]
    apply sumList_congr; intro x _
    rw [sumList_swap]
    apply sumList_congr; intro y _
    rw [sumList_swap]
    apply sumList_congr; intro o _
    rw [sumList_swap]
    apply sumList_congr; intro o' _
    rw [sumList_mul_left]

/-! ### Section 5: Exact Ring Arithmetic and Sign Decision in `Z[φ]` -/

/-- Exact element `a + b * φ` of `Z[φ]` where `φ = (1 + √5) / 2` satisfies `φ² = φ + 1`. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def ZPhi.neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def ZPhi.mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Exact sign of `a + b*φ = ((2a + b) + b*√5) / 2` in pure integer arithmetic (`-1`, `0`, or `+1`). -/
def ZPhi.sign (x : ZPhi) : Int :=
  let A := 2 * x.a + x.b
  let B := x.b
  if A = 0 ∧ B = 0 then 0
  else if A ≥ 0 ∧ B ≥ 0 then 1
  else if A ≤ 0 ∧ B ≤ 0 then -1
  else if A > 0 then (if A * A > 5 * B * B then 1 else -1)
  else (if 5 * B * B > A * A then 1 else -1)

theorem zphi_mul_comm (x y : ZPhi) : ZPhi.mul x y = ZPhi.mul y x := by
  cases x; cases y; simp only [ZPhi.mul]; congr 1 <;> grind

theorem zphi_mul_assoc (x y z : ZPhi) :
    ZPhi.mul (ZPhi.mul x y) z = ZPhi.mul x (ZPhi.mul y z) := by
  cases x; cases y; simp only [ZPhi.mul]; congr 1 <;> grind

/-- Irrationality of `√5`: the only integer solution to `m² = 5 n²` is `(0, 0)`. -/
theorem sq_eq_five_sq_imp_zero (m n : Int) (h : m * m = 5 * (n * n)) : m = 0 ∧ n = 0 := by
  suffices ∀ k : Nat, ∀ a b : Nat, a + b ≤ k → a * a = 5 * (b * b) → a = 0 ∧ b = 0 by
    have hm : m.natAbs * m.natAbs = 5 * (n.natAbs * n.natAbs) := by
      have h1 : (m * m).natAbs = (5 * (n * n)).natAbs := congrArg Int.natAbs h
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
      simpa using h1
    have ⟨ha, hb⟩ := this (m.natAbs + n.natAbs) m.natAbs n.natAbs (Nat.le_refl _) hm
    exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩
  intro k
  induction k with
  | zero => intro a b hab _; omega
  | succ k ih =>
    intro a b hab heq
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · have : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
          omega
      exact ⟨rfl, hb0⟩
    · have hmod5 : a % 5 = 0 := by
        have h1 : (a * a) % 5 = 0 := by omega
        have h2 : ((a % 5) * (a % 5)) % 5 = 0 := by rw [← Nat.mul_mod]; exact h1
        have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
        match hrem : a % 5 with
        | 0 => rfl
        | 1 => rw [hrem] at h2; omega
        | 2 => rw [hrem] at h2; omega
        | 3 => rw [hrem] at h2; omega
        | 4 => rw [hrem] at h2; omega
        | n + 5 => omega
      let a' := a / 5
      have ha_eq : a = 5 * a' := by omega
      have hbb : b * b = 5 * (a' * a') := by
        rw [ha_eq] at heq
        have : 5 * (5 * (a' * a')) = 5 * (b * b) := by
          calc 5 * (5 * (a' * a')) = (5 * a') * (5 * a') := by grind
            _ = 5 * (b * b) := heq
        omega
      have hsum : b + a' ≤ k := by omega
      have ⟨hb0, ha'0⟩ := ih b a' hsum hbb
      omega

theorem zphi_sign_neg (x : ZPhi) : ZPhi.sign (ZPhi.neg x) = - ZPhi.sign x := by
  cases x with | mk a b =>
  have hne : ∀ A B : Int, B ≠ 0 → A * A ≠ 5 * B * B := by
    intro A B hB heq
    have h0 := sq_eq_five_sq_imp_zero A B (by grind)
    exact hB h0.2
  -- Abstract over A = 2*a + b and B = b
  suffices hgen : ∀ A B : Int,
      (if (-A) = 0 ∧ (-B) = 0 then (0 : Int)
       else if (-A) ≥ 0 ∧ (-B) ≥ 0 then 1
       else if (-A) ≤ 0 ∧ (-B) ≤ 0 then -1
       else if (-A) > 0 then (if (-A) * (-A) > 5 * (-B) * (-B) then 1 else -1)
       else (if 5 * (-B) * (-B) > (-A) * (-A) then 1 else -1)) =
      -(if A = 0 ∧ B = 0 then (0 : Int)
        else if A ≥ 0 ∧ B ≥ 0 then 1
        else if A ≤ 0 ∧ B ≤ 0 then -1
        else if A > 0 then (if A * A > 5 * B * B then 1 else -1)
        else (if 5 * B * B > A * A then 1 else -1)) by
    have h1 := hgen (2 * a + b) b
    have hA : 2 * (-a) + (-b) = -(2 * a + b) := by omega
    simpa only [ZPhi.neg, ZPhi.sign, hA] using h1
  intro A B
  have hsqA : (-A) * (-A) = A * A := by grind
  have hsqB : 5 * (-B) * (-B) = 5 * B * B := by grind
  by_cases h1 : A = 0 ∧ B = 0
  · rcases h1 with ⟨rfl, rfl⟩; decide
  · have h1n : ¬((-A) = 0 ∧ (-B) = 0) := by omega
    simp only [h1, h1n, ↓reduceIte]
    by_cases h2 : A ≥ 0 ∧ B ≥ 0
    · have h2a : ¬((-A) ≥ 0 ∧ (-B) ≥ 0) := by omega
      have h2b : (-A) ≤ 0 ∧ (-B) ≤ 0 := by omega
      simp only [h2, h2a, h2b, and_self, ↓reduceIte]
    · by_cases h3 : A ≤ 0 ∧ B ≤ 0
      · have h3a : (-A) ≥ 0 ∧ (-B) ≥ 0 := by omega
        simp only [h2, h3, h3a, and_self, ↓reduceIte]
        rfl
      · have h2n : ¬((-A) ≥ 0 ∧ (-B) ≥ 0) := by omega
        have h3n : ¬((-A) ≤ 0 ∧ (-B) ≤ 0) := by omega
        simp only [h2, h3, h2n, h3n, ↓reduceIte]
        have hbne : B ≠ 0 := by omega
        have hsqne := hne A B hbne
        by_cases h4 : A > 0
        · have h4n : ¬((-A) > 0) := by omega
          simp only [h4, h4n, ↓reduceIte]
          by_cases h5 : A * A > 5 * B * B
          · have h5n : ¬(5 * (-B) * (-B) > (-A) * (-A)) := by rw [hsqA, hsqB]; omega
            simp [h5, h5n]
          · have h5p : 5 * (-B) * (-B) > (-A) * (-A) := by rw [hsqA, hsqB]; omega
            simp [h5, h5p]
        · have h4p : (-A) > 0 := by omega
          simp only [h4, h4p, ↓reduceIte]
          by_cases h5 : 5 * B * B > A * A
          · have h5n : ¬((-A) * (-A) > 5 * (-B) * (-B)) := by rw [hsqA, hsqB]; omega
            simp [h5, h5n]
          · have h5p : (-A) * (-A) > 5 * (-B) * (-B) := by rw [hsqA, hsqB]; omega
            simp [h5, h5p]

/-! ### Section 6: Tripartite Marginal-Anticipation Scaling Theorem (Crown #3) -/

/-- **Theorem 6 (Tripartite Marginal-Anticipation Scaling).**
If a local correlation tensor `x` approximates the pre-shrunk target
`(η² v₀ p₁, η v₀ p₂, v₀ p₃)` with Lemma-2 residual sum `S ≥ 0`, then setting
`ν₂ = 1 / (1 + S)` gives a local model `ν₂ x + (1 - ν₂) y` equal to
`(ν₂ η² v₀ p₁, ν₂ η v₀ p₂, ν₂ v₀ p₃)`. Applying the single-party shrinking map `Λ_η`
to all three parties scales `k`-body correlators by `η^k` (`k = 1, 2, 3`), yielding the
exact noisy state correlations `(η³ ν₂ v₀) (p₁, p₂, p₃)` at uniform visibility `η³ ν₂ v₀`. -/
theorem tripartite_marginal_anticipation
    (η v0 S p1 p2 p3 x1 x2 x3 : Rat)
    (hS : 0 ≤ S) :
    let ν2 := 1 / (1 + S)
    let y1 := (η * η * v0 * p1 - x1) / (if S = 0 then 1 else S)
    let y2 := (η * v0 * p2 - x2) / (if S = 0 then 1 else S)
    let y3 := (v0 * p3 - x3) / (if S = 0 then 1 else S)
    (0 < ν2 ∧ ν2 ≤ 1) ∧
    (S = 0 → x1 = η * η * v0 * p1 → x2 = η * v0 * p2 → x3 = v0 * p3 →
      η * (ν2 * x1) = (η * η * η * ν2 * v0) * p1 ∧
      η * η * (ν2 * x2) = (η * η * η * ν2 * v0) * p2 ∧
      η * η * η * (ν2 * x3) = (η * η * η * ν2 * v0) * p3) ∧
    (0 < S →
      η * (ν2 * x1 + (1 - ν2) * y1) = (η * η * η * ν2 * v0) * p1 ∧
      η * η * (ν2 * x2 + (1 - ν2) * y2) = (η * η * η * ν2 * v0) * p2 ∧
      η * η * η * (ν2 * x3 + (1 - ν2) * y3) = (η * η * η * ν2 * v0) * p3) := by
  intro ν2 y1 y2 y3
  have h1S : (0 : Rat) < 1 + S := by grind
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ν2]
    exact ⟨rat_div_pos (by decide) h1S, rat_div_le_of_le_mul h1S (by grind)⟩
  · intro hS0 hx1 hx2 hx3
    dsimp only [ν2]
    subst hS0; subst hx1; subst hx2; subst hx3
    grind
  · intro hSpos
    have hSne : S ≠ 0 := by grind
    have h1Sne : (1 + S) ≠ 0 := by grind
    dsimp only [ν2, y1, y2, y3]
    simp only [hSne, ↓reduceIte]
    grind

#print axioms step1_polytope_reduction
#print axioms three_axis_ball_absorption
#print axioms multi_outcome_local_box_identity
#print axioms visibility_ball_shrinkage
#print axioms bell_locality_composition
#print axioms sq_eq_five_sq_imp_zero
#print axioms zphi_sign_neg
#print axioms tripartite_marginal_anticipation

end QuantumNonlocality
