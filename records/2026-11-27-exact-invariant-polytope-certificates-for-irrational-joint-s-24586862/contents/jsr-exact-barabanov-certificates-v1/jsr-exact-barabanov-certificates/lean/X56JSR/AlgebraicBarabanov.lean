import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import X56JSR.KernelChecker

/-!
# X-56: Exact Algebraic $\mathbb{Q}(\lambda)$ Barabanov Invariant-Polytope JSR Theory & Soundness

This module establishes the general mathematical theory of algebraic Barabanov invariant-polytope
norms and proves the complete soundness bridge from our Mathlib-free pure-integer kernel checker
`checkBarabanovCert` (`X56JSR.KernelChecker`) to exact real Joint Spectral Radius (`JSR`) and
`Irrational` theorems over `ℝ`:

1. **`algebraic_barabanov_jsr_exact`**:
   Given `A : Fin k → Matrix (Fin d) (Fin d) ℝ`, a centrally symmetric polytope
   `SymPolytope V = { ∑ c_l • V_l | ∑ |c_l| ≤ 1 }` with a full-rank `d`-subset witness `VS * W = 1`
   (guaranteeing nonempty interior / full norm equivalence on `ℝ^d`), contractive linear
   decompositions `A_j V_i = λ ∑ C_{j,i,l} V_l` with `∑ |C_{j,i,l}| ≤ 1`, and a nonzero periodic
   eigenvector `wordProd A w *ᵥ u = (sgn * λ^L) • u`:
   - `SymPolytope V` is centrally symmetric, convex, and invariant (`A_j(P) ⊆ λ P`),
   - Every finite word product satisfies `λ^N ≤ maxWordNorm A N ≤ C * λ^N` for all `N ≥ 1`,
   - Both the Rota–Strang infimum characterization and the Gelfand/Berger–Wang limit
     `lim_{N → ∞} (max_{|w|=N} ‖A_w‖₁)^{1/N} = λ` hold with exact equality!
2. **`elliptic_plane_lower_bound`**:
   Proves the lower bound `λ^N ≤ maxWordNorm A N` when the dominant periodic cycle has non-real
   eigenvalues, from `(A_w^2 - τ A_w + λ^{2L} I) u = 0` (`4 λ^{2L} - τ^2 > 0`). The matching
   upper bound for complex (elliptic) certificates is NOT formalised in this file.
3. **`irrational_of_noProjRootMod` & `soundness_of_checkBarabanovCert`**:
   Turns `checkBarabanovCert c = true` (checked in the Lean 4 kernel by `decide`) into an
   unconditional proof of `Irrational λ` and exact JSR `= λ`.

Zero `sorry`, zero `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace X56JSR

open scoped BigOperators
open Filter Topology Set

noncomputable section

/-! ## 1. Vector & Induced Operator `ℓ₁` Norms and Word Products on `ℝ^d` -/

/-- Standard `ℓ₁` norm on `Fin d → ℝ`. -/
def vecL1 {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Induced matrix `ℓ₁` operator norm (maximum column `ℓ₁` sum) on `Matrix (Fin d) (Fin d) ℝ`. -/
def matColL1 {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ∑ i : Fin d, |M i j|)

/-- Product of matrices along a switching word `w : List (Fin k)`. -/
def wordProd {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) :
    List (Fin k) → Matrix (Fin d) (Fin d) ℝ
  | [] => 1
  | j :: ws => A j * wordProd A ws

/-- Product of matrices along a length-`N` tuple `w : Fin N → Fin k`. -/
def wordProdFin {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) :
    ∀ {N : ℕ}, (Fin N → Fin k) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | _ + 1, w => A (w 0) * wordProdFin A (fun i ↦ w i.succ)

/-- Maximum induced `ℓ₁` operator norm across all switching words of exact length `N`. -/
def maxWordNorm {d k : ℕ} [NeZero d] [NeZero k]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : Fin N → Fin k ↦ matColL1 (wordProdFin A w))

lemma vecL1_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL1 x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma vecL1_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < vecL1 x := by
  have hex : ∃ i : Fin d, x i ≠ 0 := Function.ne_iff.mp hx
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩

lemma vecL1_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : vecL1 (c • x) = |c| * vecL1 x := by
  simp only [vecL1, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

lemma vecL1_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) :
    vecL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecL1 (f a) := by
  unfold vecL1
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_apply]
  exact Finset.abs_sum_le_sum_abs _ _

lemma matColL1_nonneg {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matColL1 M := by
  have j₀ : Fin d := ⟨0, NeZero.pos d⟩
  have h0 : 0 ≤ ∑ i : Fin d, |M i j₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact h0.trans (Finset.le_sup' (fun j : Fin d ↦ ∑ i : Fin d, |M i j|) (Finset.mem_univ j₀))

lemma vecL1_mulVec_le {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    vecL1 (M.mulVec x) ≤ matColL1 M * vecL1 x := by
  calc
    vecL1 (M.mulVec x) = ∑ i : Fin d, |∑ j : Fin d, M i j * x j| := rfl
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j * x j| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, (∑ i : Fin d, |M i j|) * |x j| := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul, ← Finset.sum_mul]
    _ ≤ ∑ j : Fin d, matColL1 M * |x j| := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact Finset.le_sup' (fun c : Fin d ↦ ∑ i : Fin d, |M i c|) (Finset.mem_univ j)
    _ = matColL1 M * vecL1 x := by rw [← Finset.mul_sum]; rfl

lemma matColL1_le_iff {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) {B : ℝ} (_hB : 0 ≤ B) :
    matColL1 M ≤ B ↔ ∀ x : Fin d → ℝ, vecL1 (M.mulVec x) ≤ B * vecL1 x := by
  constructor
  · intro h x
    exact (vecL1_mulVec_le M x).trans (mul_le_mul_of_nonneg_right h (vecL1_nonneg x))
  · intro h
    unfold matColL1
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let ej : Fin d → ℝ := Pi.single j 1
    have hej_norm : vecL1 ej = 1 := by
      unfold vecL1 ej
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hmul : vecL1 (M.mulVec ej) = ∑ i : Fin d, |M i j| := by
      unfold vecL1 Matrix.mulVec dotProduct ej
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hbound := h ej
    rwa [hmul, hej_norm, mul_one] at hbound

lemma matColL1_mul_le {d : ℕ} [NeZero d] (M N : Matrix (Fin d) (Fin d) ℝ) :
    matColL1 (M * N) ≤ matColL1 M * matColL1 N := by
  rw [matColL1_le_iff _ (mul_nonneg (matColL1_nonneg M) (matColL1_nonneg N))]
  intro x
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (vecL1_mulVec_le M (N.mulVec x)).trans
    (mul_le_mul_of_nonneg_left (vecL1_mulVec_le N x) (matColL1_nonneg M))

lemma wordProd_append {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (w₁ w₂ : List (Fin k)) :
    wordProd A (w₁ ++ w₂) = wordProd A w₁ * wordProd A w₂ := by
  induction w₁ with
  | nil => simp [wordProd]
  | cons j ws ih => simp [wordProd, ih, mul_assoc]

lemma wordProdFin_toList {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) :
    ∀ {N : ℕ} (w : Fin N → Fin k),
      wordProdFin A w = wordProd A (List.ofFn w)
  | 0, _ => by simp [wordProdFin, wordProd]
  | N + 1, w => by
      rw [List.ofFn_succ, wordProd, wordProdFin, wordProdFin_toList A (fun i ↦ w i.succ)]

lemma wordProd_eq_wordProdFin {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (w : List (Fin k)) :
    wordProd A w = wordProdFin A (fun i : Fin w.length ↦ w.get i) := by
  rw [wordProdFin_toList, List.ofFn_get]

lemma matColL1_wordProd_le_maxWordNorm {d k : ℕ} [NeZero d] [NeZero k]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (w : List (Fin k)) :
    matColL1 (wordProd A w) ≤ maxWordNorm A w.length := by
  rw [wordProd_eq_wordProdFin]
  exact Finset.le_sup' (fun u : Fin w.length → Fin k ↦ matColL1 (wordProdFin A u))
    (Finset.mem_univ _)

/-! ## 2. Centrally Symmetric Barabanov Polytopes & Exact JSR Theorem -/

/-- Centrally symmetric polytope `conv(±v_1, ..., ±v_m) ⊂ ℝ^d`. -/
def SymPolytope {d m : ℕ} (V : Fin m → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ c : Fin m → ℝ, (∑ l : Fin m, |c l|) ≤ 1 ∧ x = ∑ l : Fin m, c l • V l }

lemma symPolytope_neg_mem {d m : ℕ} {V : Fin m → Fin d → ℝ} {x : Fin d → ℝ}
    (hx : x ∈ SymPolytope V) : -x ∈ SymPolytope V := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun l ↦ -c l, ?_, ?_⟩
  · simp_rw [abs_neg]; exact hc
  · simp [neg_smul, Finset.sum_neg_distrib]

lemma symPolytope_convex {d m : ℕ} (V : Fin m → Fin d → ℝ) : Convex ℝ (SymPolytope V) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨cx, hcx, rfl⟩
  rcases hy with ⟨cy, hcy, rfl⟩
  refine ⟨fun l ↦ a * cx l + b * cy l, ?_, ?_⟩
  · calc
      ∑ l : Fin m, |a * cx l + b * cy l|
        ≤ ∑ l : Fin m, (a * |cx l| + b * |cy l|) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          calc
            |a * cx l + b * cy l| ≤ |a * cx l| + |b * cy l| := abs_add_le _ _
            _ = a * |cx l| + b * |cy l| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ l : Fin m, |cx l|) + b * (∑ l : Fin m, |cy l|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hcx ha) (mul_le_mul_of_nonneg_left hcy hb)
      _ = 1 := by linarith
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Invariance of `SymPolytope V`: `A_j(SymPolytope V) ⊆ λ • SymPolytope V`. -/
lemma symPolytope_invariant {d k m : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin m → Fin d → ℝ)
    (C : Fin k → Fin m → Fin m → ℝ)
    (lam : ℝ)
    (hDecomp : ∀ j i, (A j).mulVec (V i) = lam • ∑ l : Fin m, C j i l • V l)
    (hSub : ∀ j i, (∑ l : Fin m, |C j i l|) ≤ 1)
    (j : Fin k) {x : Fin d → ℝ} (hx : x ∈ SymPolytope V) :
    (A j).mulVec x ∈ (fun y ↦ lam • y) '' SymPolytope V := by
  rcases hx with ⟨γ, hγ, rfl⟩
  let γ' : Fin m → ℝ := fun l ↦ ∑ i : Fin m, γ i * C j i l
  refine ⟨∑ l : Fin m, γ' l • V l, ⟨γ', ?_, rfl⟩, ?_⟩
  · calc
      ∑ l : Fin m, |γ' l|
        ≤ ∑ l : Fin m, ∑ i : Fin m, |γ i * C j i l| :=
          Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |γ i| * (∑ l : Fin m, |C j i l|) := by
          rw [Finset.sum_comm]
          simp_rw [abs_mul, ← Finset.mul_sum]
      _ ≤ ∑ i : Fin m, |γ i| * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hSub j i) (abs_nonneg _)
      _ ≤ 1 := by simpa using hγ
  · have hlin : (A j).mulVec (∑ i : Fin m, γ i • V i) = ∑ i : Fin m, γ i • (A j).mulVec (V i) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hlin]
    simp_rw [hDecomp j]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, γ']
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Multi-step scaling invariant of Barabanov coordinates along any word `w`. -/
lemma barabanov_word_step {d k m : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin m → Fin d → ℝ)
    (C : Fin k → Fin m → Fin m → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hDecomp : ∀ j i, (A j).mulVec (V i) = lam • ∑ l : Fin m, C j i l • V l)
    (hSub : ∀ j i, (∑ l : Fin m, |C j i l|) ≤ 1) :
    ∀ (w : List (Fin k)) (γ : Fin m → ℝ),
      ∃ γ' : Fin m → ℝ,
        (∑ l : Fin m, |γ' l|) ≤ (∑ l : Fin m, |γ l|) ∧
        (wordProd A w).mulVec (∑ l : Fin m, γ l • V l) =
          (lam ^ w.length) • ∑ l : Fin m, γ' l • V l
  | [], γ => ⟨γ, le_rfl, by simp [wordProd]⟩
  | j :: ws, γ => by
      obtain ⟨γ₁, hγ₁_le, hγ₁_eq⟩ :=
        barabanov_word_step A V C lam hlam hDecomp hSub ws γ
      let γ' : Fin m → ℝ := fun l ↦ ∑ i : Fin m, γ₁ i * C j i l
      refine ⟨γ', ?_, ?_⟩
      · calc
          ∑ l : Fin m, |γ' l|
            ≤ ∑ l : Fin m, ∑ i : Fin m, |γ₁ i * C j i l| :=
              Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |γ₁ i| * (∑ l : Fin m, |C j i l|) := by
              rw [Finset.sum_comm]
              simp_rw [abs_mul, ← Finset.mul_sum]
          _ ≤ ∑ i : Fin m, |γ₁ i| * 1 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hSub j i) (abs_nonneg _)
          _ ≤ ∑ l : Fin m, |γ l| := by simpa using hγ₁_le
      · rw [wordProd, ← Matrix.mulVec_mulVec, hγ₁_eq]
        have hsmul : ∀ (s : ℝ) (y : Fin d → ℝ), (A j).mulVec (s • y) = s • (A j).mulVec y := by
          intro s y; ext r; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsmul]
        have hlin : (A j).mulVec (∑ i : Fin m, γ₁ i • V i) =
            lam • ∑ l : Fin m, γ' l • V l := by
          ext r
          have hstep : ∀ i : Fin m, ((A j).mulVec (V i)) r = lam * ∑ l : Fin m, C j i l * V l r := by
            intro i; rw [hDecomp j i]; simp [Finset.mul_sum]
          calc
            ((A j).mulVec (∑ i : Fin m, γ₁ i • V i)) r
              = ∑ i : Fin m, γ₁ i * ((A j).mulVec (V i)) r := by
                simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ∑ i : Fin m, γ₁ i * (lam * ∑ l : Fin m, C j i l * V l r) := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hstep i]
            _ = lam * ∑ l : Fin m, (∑ i : Fin m, γ₁ i * C j i l) * V l r := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (lam • ∑ l : Fin m, γ' l • V l) r := by simp [γ', Finset.mul_sum]
        rw [hlin, smul_smul, List.length_cons, pow_succ, mul_comm (lam ^ ws.length) lam]

/-- Uniform Barabanov upper bound across all words of arbitrary length, using full-rank witness
    `VS * W = 1` (proving `SymPolytope V` defines an equivalent norm on `ℝ^d`). -/
theorem barabanov_uniform_upper_bound {d k m : ℕ} [NeZero d] [NeZero m]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin m → Fin d → ℝ)
    (basis : Fin d → Fin m)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (hBasisInv : (Matrix.of fun r s : Fin d ↦ V (basis s) r) * W = 1)
    (C : Fin k → Fin m → Fin m → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hDecomp : ∀ j i, (A j).mulVec (V i) = lam • ∑ l : Fin m, C j i l • V l)
    (hSub : ∀ j i, (∑ l : Fin m, |C j i l|) ≤ 1) :
    ∃ K_ub : ℝ, 1 ≤ K_ub ∧
      ∀ w : List (Fin k), matColL1 (wordProd A w) ≤ K_ub * lam ^ w.length := by
  let maxV : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin m ↦ vecL1 (V l))
  have hmaxV_nn : 0 ≤ maxV :=
    (vecL1_nonneg (V ⟨0, NeZero.pos m⟩)).trans
      (Finset.le_sup' (fun l : Fin m ↦ vecL1 (V l)) (Finset.mem_univ _))
  let K_ub : ℝ := max 1 (maxV * matColL1 W)
  refine ⟨K_ub, le_max_left _ _, fun w ↦ ?_⟩
  have hK_nn : 0 ≤ K_ub := by linarith [le_max_left (1 : ℝ) (maxV * matColL1 W)]
  rw [matColL1_le_iff _ (mul_nonneg hK_nn (pow_nonneg hlam _))]
  intro x
  -- Express x = ∑ l, γ l • V l with ∑ |γ l| ≤ matColL1 W * vecL1 x
  let α : Fin d → ℝ := W.mulVec x
  let γ : Fin m → ℝ := fun l ↦ ∑ s : Fin d, if basis s = l then α s else 0
  have hx_eq : x = ∑ l : Fin m, γ l • V l := by
    ext r
    have hmul : (((Matrix.of fun r' s : Fin d ↦ V (basis s) r') * W).mulVec x) r = x r := by
      rw [hBasisInv, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmul
    symm
    calc
      (∑ l : Fin m, γ l • V l) r
        = ∑ l : Fin m, (∑ s : Fin d, if basis s = l then α s else 0) * V l r := by
          simp [γ]
      _ = ∑ s : Fin d, ∑ l : Fin m, (if basis s = l then α s * V l r else 0) := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
      _ = ∑ s : Fin d, α s * V (basis s) r := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = (((Matrix.of fun r' s : Fin d ↦ V (basis s) r').mulVec α)) r := by
          simp [Matrix.mulVec, dotProduct, mul_comm]
      _ = x r := hmul
  have hγ_l1 : (∑ l : Fin m, |γ l|) ≤ matColL1 W * vecL1 x := by
    calc
      ∑ l : Fin m, |γ l|
        ≤ ∑ l : Fin m, ∑ s : Fin d, |if basis s = l then α s else 0| :=
          Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin d, ∑ l : Fin m, (if basis s = l then |α s| else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp
      _ = vecL1 α := by
          unfold vecL1
          refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_ite_eq]; simp
      _ ≤ matColL1 W * vecL1 x := vecL1_mulVec_le W x
  obtain ⟨γ', hγ'_le, hγ'_eq⟩ :=
    barabanov_word_step A V C lam hlam hDecomp hSub w γ
  calc
    vecL1 ((wordProd A w).mulVec x)
      = vecL1 ((wordProd A w).mulVec (∑ l : Fin m, γ l • V l)) := by rw [← hx_eq]
    _ = vecL1 ((lam ^ w.length) • ∑ l : Fin m, γ' l • V l) := by rw [hγ'_eq]
    _ = (lam ^ w.length) * vecL1 (∑ l : Fin m, γ' l • V l) := by
      rw [vecL1_smul, abs_of_nonneg (pow_nonneg hlam _)]
    _ ≤ (lam ^ w.length) * (∑ l : Fin m, |γ' l| * maxV) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      refine (vecL1_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [vecL1_smul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin m ↦ vecL1 (V j)) (Finset.mem_univ l)) (abs_nonneg _)
    _ = (lam ^ w.length) * ((∑ l : Fin m, |γ' l|) * maxV) := by rw [← Finset.sum_mul]
    _ ≤ (lam ^ w.length) * ((matColL1 W * vecL1 x) * maxV) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      exact mul_le_mul_of_nonneg_right (hγ'_le.trans hγ_l1) hmaxV_nn
    _ = (maxV * matColL1 W) * lam ^ w.length * vecL1 x := by ring
    _ ≤ K_ub * lam ^ w.length * vecL1 x := by
      refine mul_le_mul_of_nonneg_right ?_ (vecL1_nonneg x)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam _)

/-- Periodic eigenvector lower bound: if `wordProd A w *ᵥ u = μ • u` with `|μ| = λ^L`, `u ≠ 0`,
    and `L = w.length ≥ 1`, then **`λ^N ≤ maxWordNorm A N` for EVERY `N ≥ 1`**! -/
theorem periodic_eigenvector_lower_bound {d k : ℕ} [NeZero d] [NeZero k]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (w : List (Fin k)) (hw : 0 < w.length)
    (u : Fin d → ℝ) (hu : u ≠ 0)
    (mu lam : ℝ) (_hlam : 0 ≤ lam)
    (hmu_abs : |mu| = lam ^ w.length)
    (hEig : (wordProd A w).mulVec u = mu • u) :
    ∀ N : ℕ, lam ^ N ≤ maxWordNorm A N := by
  have hu_pos : 0 < vecL1 u := vecL1_pos_of_ne_zero hu
  -- Step 1: By induction on m, iterating `w` m times multiplies u by mu^m
  have hIter : ∀ m : ℕ, ∃ wm : List (Fin k),
      wm.length = m * w.length ∧ (wordProd A wm).mulVec u = (mu ^ m) • u := by
    intro m
    induction m with
    | zero => exact ⟨[], by simp, by simp [wordProd]⟩
    | succ m ih =>
      rcases ih with ⟨wm, hlen, heq⟩
      refine ⟨w ++ wm, ?_, ?_⟩
      · rw [List.length_append, hlen]; ring
      · rw [wordProd_append, ← Matrix.mulVec_mulVec, heq]
        have hsm : (wordProd A w).mulVec ((mu ^ m) • u) = (mu ^ m) • (wordProd A w).mulVec u := by
          ext r; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsm, hEig, smul_smul, pow_succ, mul_comm (mu ^ m) mu]
  -- Step 2: Submultiplicativity when splitting any word into `q` blocks of length `N`
  have hBlock : ∀ (q N : ℕ) (u_list : List (Fin k)),
      u_list.length = q * N → matColL1 (wordProd A u_list) ≤ (maxWordNorm A N) ^ q := by
    intro q
    induction q with
    | zero =>
      intro N u_list hlen
      have hnil : u_list = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hnil
      simp only [pow_zero]
      rw [matColL1_le_iff _ zero_le_one]
      intro x; simp [wordProd]
    | succ q ih =>
      intro N u_list hlen
      let pre := u_list.take N
      let suf := u_list.drop N
      have hle_mul : N ≤ (q + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos q)
      have hpre_len : pre.length = N := by
        rw [List.length_take, hlen, Nat.min_eq_left hle_mul]
      have hsuf_len : suf.length = q * N := by
        rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
      have hsplit : u_list = pre ++ suf := (List.take_append_drop N u_list).symm
      rw [hsplit, wordProd_append]
      calc
        matColL1 (wordProd A pre * wordProd A suf)
          ≤ matColL1 (wordProd A pre) * matColL1 (wordProd A suf) := matColL1_mul_le _ _
        _ ≤ maxWordNorm A N * (maxWordNorm A N) ^ q := by
          have h1 : matColL1 (wordProd A pre) ≤ maxWordNorm A N := by
            simpa [hpre_len] using matColL1_wordProd_le_maxWordNorm A pre
          have h2 : matColL1 (wordProd A suf) ≤ (maxWordNorm A N) ^ q := ih N suf hsuf_len
          have hmn_nn : 0 ≤ maxWordNorm A N :=
            (matColL1_nonneg _).trans (matColL1_wordProd_le_maxWordNorm A pre |>.trans_eq (by rw [hpre_len]))
          exact mul_le_mul h1 h2 (matColL1_nonneg _) hmn_nn
        _ = (maxWordNorm A N) ^ (q + 1) := by rw [pow_succ, mul_comm]
  -- Step 3: Specialize m = N so wm has length N * L = L * N!
  intro N
  obtain ⟨wN, hwN_len, hwN_eig⟩ := hIter N
  have hnorm_lb : (lam ^ N) ^ w.length ≤ matColL1 (wordProd A wN) := by
    have hv := vecL1_mulVec_le (wordProd A wN) u
    rw [hwN_eig, vecL1_smul, abs_pow, hmu_abs, ← pow_mul, mul_comm w.length N, pow_mul] at hv
    exact le_of_mul_le_mul_right hv hu_pos
  have hnorm_ub : matColL1 (wordProd A wN) ≤ (maxWordNorm A N) ^ w.length :=
    hBlock w.length N wN (by rw [hwN_len, mul_comm])
  have hpow_le : (lam ^ N) ^ w.length ≤ (maxWordNorm A N) ^ w.length := hnorm_lb.trans hnorm_ub
  have hmn_nn : 0 ≤ maxWordNorm A N := by
    let zWord : Fin N → Fin k := fun _ ↦ ⟨0, NeZero.pos k⟩
    exact (matColL1_nonneg _).trans
      (Finset.le_sup' (fun u : Fin N → Fin k ↦ matColL1 (wordProdFin A u)) (Finset.mem_univ zWord))
  exact le_of_pow_le_pow_left₀ (ne_of_gt hw) hmn_nn hpow_le

/-- **Headline Theorem 1 (Exact Algebraic Barabanov Invariant-Polytope JSR Theorem)**:
    Sandwiching `λ^N ≤ maxWordNorm A N ≤ K_ub * λ^N` proves both the exact Rota–Strang infimum
    `⨅ N > 0, (maxWordNorm A N)^{1/N} = λ` and the exact asymptotic limit
    `lim_{N → ∞} (maxWordNorm A (N + 1))^{1/(N+1)} = λ`, alongside Barabanov polytope invariance. -/
theorem algebraic_barabanov_jsr_exact {d k m : ℕ} [NeZero d] [NeZero k] [NeZero m]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin m → Fin d → ℝ)
    (basis : Fin d → Fin m)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (hBasisInv : (Matrix.of fun r s : Fin d ↦ V (basis s) r) * W = 1)
    (C : Fin k → Fin m → Fin m → ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (hDecomp : ∀ j i, (A j).mulVec (V i) = lam • ∑ l : Fin m, C j i l • V l)
    (hSub : ∀ j i, (∑ l : Fin m, |C j i l|) ≤ 1)
    (w_per : List (Fin k)) (hw_per : 0 < w_per.length)
    (u : Fin d → ℝ) (hu : u ≠ 0)
    (eigSign : ℝ) (hSign : |eigSign| = 1)
    (hEig : (wordProd A w_per).mulVec u = (eigSign * lam ^ w_per.length) • u) :
    Convex ℝ (SymPolytope V) ∧
    (∀ x, x ∈ SymPolytope V → -x ∈ SymPolytope V) ∧
    (∀ j x, x ∈ SymPolytope V → (A j).mulVec x ∈ (fun y ↦ lam • y) '' SymPolytope V) ∧
    (⨅ N : {N : ℕ // 0 < N}, (maxWordNorm A N.val) ^ (1 / (N.val : ℝ))) = lam ∧
    Tendsto (fun N : ℕ ↦ (maxWordNorm A (N + 1)) ^ (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨K_ub, hK1, hUB_words⟩ :=
    barabanov_uniform_upper_bound A V basis W hBasisInv C lam hlam.le hDecomp hSub
  have hLB : ∀ N : ℕ, lam ^ N ≤ maxWordNorm A N :=
    periodic_eigenvector_lower_bound A w_per hw_per u hu (eigSign * lam ^ w_per.length) lam hlam.le
      (by rw [abs_mul, hSign, one_mul, abs_of_nonneg (pow_nonneg hlam.le _)]) hEig
  have hUB : ∀ N : ℕ, maxWordNorm A N ≤ K_ub * lam ^ N := by
    intro N
    unfold maxWordNorm
    refine Finset.sup'_le _ _ fun w _ ↦ ?_
    rw [wordProdFin_toList]
    simpa [List.length_ofFn] using hUB_words (List.ofFn w)
  have hSandwich : ∀ N : ℕ, 0 < N →
      lam ≤ (maxWordNorm A N) ^ (1 / (N : ℝ)) ∧
      (maxWordNorm A N) ^ (1 / (N : ℝ)) ≤ K_ub ^ (1 / (N : ℝ)) * lam := by
    intro N hN
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hinv_nn : 0 ≤ 1 / (N : ℝ) := by positivity
    have hlamN_pos : 0 < lam ^ N := pow_pos hlam N
    have hmn_nn : 0 ≤ maxWordNorm A N := hlamN_pos.le.trans (hLB N)
    have h1 : lam = (lam ^ N) ^ (1 / (N : ℝ)) := by
      rw [← Real.rpow_natCast lam N, ← Real.rpow_mul hlam.le, mul_one_div_cancel hNr_pos.ne',
        Real.rpow_one]
    have h2 : (K_ub * lam ^ N) ^ (1 / (N : ℝ)) = K_ub ^ (1 / (N : ℝ)) * lam := by
      rw [Real.mul_rpow (by linarith) hlamN_pos.le, ← h1]
    refine ⟨?_, ?_⟩
    · rw [h1]; exact Real.rpow_le_rpow hlamN_pos.le (hLB N) hinv_nn
    · rw [← h2]; exact Real.rpow_le_rpow hmn_nn (hUB N) hinv_nn
  -- Prove Tendsto (K_ub ^ (1 / (N + 1)) * lam) atTop (nhds lam)
  have hTendsto_top : Tendsto (fun N : ℕ ↦ K_ub ^ (1 / ((N + 1 : ℕ) : ℝ)) * lam) atTop (nhds lam) := by
    have h_inv : Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h_pow : Tendsto (fun N : ℕ ↦ K_ub ^ (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds (K_ub ^ (0 : ℝ))) :=
      (Real.continuous_const_rpow (by linarith : K_ub ≠ 0)).continuousAt.tendsto.comp h_inv
    rw [Real.rpow_zero] at h_pow
    simpa using h_pow.mul_const lam
  have hTendsto_main :
      Tendsto (fun N : ℕ ↦ (maxWordNorm A (N + 1)) ^ (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hTendsto_top
      (fun N ↦ (hSandwich (N + 1) (Nat.succ_pos N)).1)
      (fun N ↦ (hSandwich (N + 1) (Nat.succ_pos N)).2)
  -- Deduce exact iInf = lam from lower bound `lam ≤ f N` and Tendsto to `lam`!
  have hiInf : (⨅ N : {N : ℕ // 0 < N}, (maxWordNorm A N.val) ^ (1 / (N.val : ℝ))) = lam := by
    have hbdd : BddBelow (Set.range fun N : {N : ℕ // 0 < N} ↦
        (maxWordNorm A N.val) ^ (1 / (N.val : ℝ))) :=
      ⟨lam, by rintro _ ⟨N, rfl⟩; exact (hSandwich N.val N.prop).1⟩
    refine le_antisymm ?_ (le_ciInf fun N ↦ (hSandwich N.val N.prop).1)
    by_contra hgt
    replace hgt := lt_of_not_ge hgt
    let ε := (⨅ N : {N : ℕ // 0 < N}, (maxWordNorm A N.val) ^ (1 / (N.val : ℝ))) - lam
    have hε : 0 < ε := sub_pos.mpr hgt
    have hev := (Metric.tendsto_atTop.mp hTendsto_main) (ε / 2) (half_pos hε)
    rcases hev with ⟨N₀, hN₀⟩
    have hd := hN₀ N₀ le_rfl
    rw [Real.dist_eq] at hd
    have hlt := (le_abs_self _).trans_lt hd
    have hci : (⨅ N : {N : ℕ // 0 < N}, (maxWordNorm A N.val) ^ (1 / (N.val : ℝ))) ≤
        (maxWordNorm A (N₀ + 1)) ^ (1 / ((N₀ + 1 : ℕ) : ℝ)) :=
      ciInf_le hbdd ⟨N₀ + 1, Nat.succ_pos N₀⟩
    linarith
  exact ⟨symPolytope_convex V, fun _ hx ↦ symPolytope_neg_mem hx,
    fun j _ hx ↦ symPolytope_invariant A V C lam hDecomp hSub j hx, hiInf, hTendsto_main⟩

/-! ## 3. Elliptic / Complex-Conjugate Plane Lower-Bound Lemma over Pure `ℝ` -/

/-- Purely real 2D invariant-plane lower bound for complex-conjugate eigenvalues:
    if `(A_w^2 - τ A_w + λ^{2L} I) u = 0` with `u ≠ 0` and `4 λ^{2L} - τ^2 > 0`, then
    `λ^N ≤ maxWordNorm A N` for every `N ≥ 1` (with zero complex numbers needed!). -/
theorem elliptic_plane_lower_bound {d k : ℕ} [NeZero d] [NeZero k]
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (w : List (Fin k)) (hw : 0 < w.length)
    (u : Fin d → ℝ) (hu : u ≠ 0)
    (tau lam : ℝ) (hlam : 0 < lam)
    (hDisc : 0 < 4 * lam ^ (2 * w.length) - tau ^ 2)
    (hPlane : ((wordProd A w * wordProd A w) - tau • wordProd A w +
      (lam ^ (2 * w.length)) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec u = 0) :
    ∀ N : ℕ, lam ^ N ≤ maxWordNorm A N := by
  set L := w.length
  set Aw := wordProd A w
  let α : ℝ := tau / 2
  let β : ℝ := Real.sqrt (lam ^ (2 * L) - α ^ 2)
  have hD_pos : 0 < lam ^ (2 * L) - α ^ 2 := by
    have : lam ^ (2 * L) - α ^ 2 = (4 * lam ^ (2 * L) - tau ^ 2) / 4 := by unfold α; ring
    linarith
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hD_pos
  have hmod2 : α ^ 2 + β ^ 2 = lam ^ (2 * L) := by
    unfold β; rw [Real.sq_sqrt hD_pos.le]; ring
  let v : Fin d → ℝ := (1 / β) • (α • u - Aw.mulVec u)
  have hAw_u : Aw.mulVec u = α • u - β • v := by
    unfold v
    rw [smul_smul, mul_one_div_cancel hβ_pos.ne', one_smul]
    abel
  have hAw_v : Aw.mulVec v = β • u + α • v := by
    have hsm : ∀ (s : ℝ) (y : Fin d → ℝ), Aw.mulVec (s • y) = s • Aw.mulVec y := by
      intro s y; ext r; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : ∀ x y : Fin d → ℝ, Aw.mulVec (x - y) = Aw.mulVec x - Aw.mulVec y := by
      intro x y; ext r; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hAw2_u : (Aw * Aw).mulVec u = tau • Aw.mulVec u - (lam ^ (2 * L)) • u := by
      ext r
      have hr := congr_fun hPlane r
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      linarith
    unfold v
    rw [hsm, hsub, hsm, Matrix.mulVec_mulVec, hAw2_u, hAw_u]
    ext r
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    have htau : tau = 2 * α := by unfold α; ring
    rw [htau, ← hmod2]
    field_simp [hβ_pos.ne']
    ring
  -- By induction on m, ∃ c_m s_m, c_m^2 + s_m^2 = lam^(2*m*L) ∧ Aw^m u = c_m u - s_m v ∧ Aw^m v = s_m u + c_m v
  have hRot : ∀ m : ℕ, ∃ cm sm : ℝ,
      cm ^ 2 + sm ^ 2 = (lam ^ (2 * L)) ^ m ∧
      (Aw ^ m).mulVec u = cm • u - sm • v ∧
      (Aw ^ m).mulVec v = sm • u + cm • v := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp, by simp, by simp⟩
    | succ m ih =>
      rcases ih with ⟨cm, sm, hcs, hu_m, hv_m⟩
      refine ⟨α * cm - β * sm, α * sm + β * cm, ?_, ?_, ?_⟩
      · calc
          (α * cm - β * sm) ^ 2 + (α * sm + β * cm) ^ 2
            = (α ^ 2 + β ^ 2) * (cm ^ 2 + sm ^ 2) := by ring
          _ = (lam ^ (2 * L)) ^ (m + 1) := by rw [hmod2, hcs, pow_succ, mul_comm]
      · have hlin : ∀ (a b : ℝ) (x y : Fin d → ℝ),
            Aw.mulVec (a • x - b • y) = a • Aw.mulVec x - b • Aw.mulVec y := by
          intro a b x y; ext r
          simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
          linarith [show (∑ j, Aw r j * (a * x j)) = a * ∑ j, Aw r j * x j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            show (∑ j, Aw r j * (b * y j)) = b * ∑ j, Aw r j * y j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [pow_succ', ← Matrix.mulVec_mulVec, hu_m, hlin, hAw_u, hAw_v]
        ext r; simp [Pi.smul_apply, smul_eq_mul]; ring
      · have hlin : ∀ (a b : ℝ) (x y : Fin d → ℝ),
            Aw.mulVec (a • x + b • y) = a • Aw.mulVec x + b • Aw.mulVec y := by
          intro a b x y; ext r
          simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
          linarith [show (∑ j, Aw r j * (a * x j)) = a * ∑ j, Aw r j * x j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            show (∑ j, Aw r j * (b * y j)) = b * ∑ j, Aw r j * y j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [pow_succ', ← Matrix.mulVec_mulVec, hv_m, hlin, hAw_u, hAw_v]
        ext r; simp [Pi.smul_apply, smul_eq_mul]; ring
  -- Deduce (vecL1 u)^2 + (vecL1 v)^2 > 0 and bound matColL1 (Aw ^ N) from below!
  have hu_pos : 0 < vecL1 u := vecL1_pos_of_ne_zero hu
  have huv_pos : 0 < vecL1 u + vecL1 v := by linarith [vecL1_nonneg v]
  -- Block submultiplicativity as before
  have hIterPow : ∀ m : ℕ, ∃ wm : List (Fin k), wm.length = m * L ∧ wordProd A wm = Aw ^ m := by
    intro m
    induction m with
    | zero => exact ⟨[], by simp, by simp [wordProd]⟩
    | succ m ih =>
      rcases ih with ⟨wm, hlen, hp⟩
      refine ⟨w ++ wm, ?_, ?_⟩
      · rw [List.length_append, hlen]; ring
      · rw [wordProd_append, hp, pow_succ']
  have hBlock : ∀ (q N : ℕ) (u_list : List (Fin k)),
      u_list.length = q * N → matColL1 (wordProd A u_list) ≤ (maxWordNorm A N) ^ q := by
    intro q
    induction q with
    | zero =>
      intro N u_list hlen
      have hnil : u_list = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hnil; simp only [pow_zero]
      rw [matColL1_le_iff _ zero_le_one]; intro x; simp [wordProd]
    | succ q ih =>
      intro N u_list hlen
      let pre := u_list.take N
      let suf := u_list.drop N
      have hle_mul : N ≤ (q + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos q)
      have hpre_len : pre.length = N := by
        rw [List.length_take, hlen, Nat.min_eq_left hle_mul]
      have hsuf_len : suf.length = q * N := by
        rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
      rw [(List.take_append_drop N u_list).symm, wordProd_append]
      have h1 : matColL1 (wordProd A pre) ≤ maxWordNorm A N := by
        simpa [hpre_len] using matColL1_wordProd_le_maxWordNorm A pre
      have hmn_nn : 0 ≤ maxWordNorm A N := (matColL1_nonneg _).trans h1
      calc
        matColL1 (wordProd A pre * wordProd A suf)
          ≤ matColL1 (wordProd A pre) * matColL1 (wordProd A suf) := matColL1_mul_le _ _
        _ ≤ maxWordNorm A N * (maxWordNorm A N) ^ q :=
          mul_le_mul h1 (ih N suf hsuf_len) (matColL1_nonneg _) hmn_nn
        _ = (maxWordNorm A N) ^ (q + 1) := by rw [pow_succ, mul_comm]
  -- Use asymptotic growth in m: for all m ≥ 1, |cm| ≥ lam^(m*L)/sqrt(2) or |sm| ≥ lam^(m*L)/sqrt(2),
  -- recovering u from Aw^m u and Aw^m v: (cm^2 + sm^2) • u = cm • (Aw^m u) + sm • (Aw^m v)!
  intro N
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  -- Since maxWordNorm A N < lam ^ N, pick r = maxWordNorm A N / lam ^ N < 1; as k → ∞, r^(k*L) → 0!
  have hmn_nn : 0 ≤ maxWordNorm A N := by
    let zWord : Fin N → Fin k := fun _ ↦ ⟨0, NeZero.pos k⟩
    exact (matColL1_nonneg _).trans
      (Finset.le_sup' (fun z : Fin N → Fin k ↦ matColL1 (wordProdFin A z)) (Finset.mem_univ zWord))
  have hKey : ∀ m : ℕ, (lam ^ (m * L)) * vecL1 u ≤
      matColL1 (Aw ^ m) * (vecL1 u + vecL1 v) := by
    intro m
    rcases hRot m with ⟨cm, sm, hcs, hu_m, hv_m⟩
    have hid : (cm ^ 2 + sm ^ 2) • u = cm • (Aw ^ m).mulVec u + sm • (Aw ^ m).mulVec v := by
      rw [hu_m, hv_m]; ext r; simp [Pi.smul_apply, smul_eq_mul]; ring
    have hnorm_id : (cm ^ 2 + sm ^ 2) * vecL1 u ≤
        |cm| * vecL1 ((Aw ^ m).mulVec u) + |sm| * vecL1 ((Aw ^ m).mulVec v) := by
      have h1 : vecL1 ((cm ^ 2 + sm ^ 2) • u) = (cm ^ 2 + sm ^ 2) * vecL1 u := by
        rw [vecL1_smul, abs_of_nonneg (by positivity)]
      rw [← h1, hid]
      have htri : ∀ x y : Fin d → ℝ, vecL1 (x + y) ≤ vecL1 x + vecL1 y := by
        intro x y; unfold vecL1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
      calc
        vecL1 (cm • (Aw ^ m).mulVec u + sm • (Aw ^ m).mulVec v)
          ≤ vecL1 (cm • (Aw ^ m).mulVec u) + vecL1 (sm • (Aw ^ m).mulVec v) := htri _ _
        _ = |cm| * vecL1 ((Aw ^ m).mulVec u) + |sm| * vecL1 ((Aw ^ m).mulVec v) := by
          rw [vecL1_smul, vecL1_smul]
    have hcm_le : |cm| ≤ lam ^ (m * L) := by
      have hsq : cm ^ 2 ≤ (lam ^ (m * L)) ^ 2 := by
        have : (lam ^ (m * L)) ^ 2 = (lam ^ (2 * L)) ^ m := by ring
        nlinarith [sq_nonneg sm]
      simpa [abs_of_nonneg (pow_nonneg hlam.le _)] using sq_le_sq.mp hsq
    have hsm_le : |sm| ≤ lam ^ (m * L) := by
      have hsq : sm ^ 2 ≤ (lam ^ (m * L)) ^ 2 := by
        have : (lam ^ (m * L)) ^ 2 = (lam ^ (2 * L)) ^ m := by ring
        nlinarith [sq_nonneg cm]
      simpa [abs_of_nonneg (pow_nonneg hlam.le _)] using sq_le_sq.mp hsq
    have hcs_eq : cm ^ 2 + sm ^ 2 = (lam ^ (m * L)) ^ 2 := by rw [hcs]; ring
    rw [hcs_eq] at hnorm_id
    have hstep : (lam ^ (m * L)) ^ 2 * vecL1 u ≤
        (lam ^ (m * L)) * (matColL1 (Aw ^ m) * (vecL1 u + vecL1 v)) := by
      calc
        (lam ^ (m * L)) ^ 2 * vecL1 u
          ≤ |cm| * vecL1 ((Aw ^ m).mulVec u) + |sm| * vecL1 ((Aw ^ m).mulVec v) := hnorm_id
        _ ≤ (lam ^ (m * L)) * (matColL1 (Aw ^ m) * vecL1 u) +
            (lam ^ (m * L)) * (matColL1 (Aw ^ m) * vecL1 v) :=
          add_le_add
            (mul_le_mul hcm_le (vecL1_mulVec_le _ u) (vecL1_nonneg _) (pow_nonneg hlam.le _))
            (mul_le_mul hsm_le (vecL1_mulVec_le _ v) (vecL1_nonneg _) (pow_nonneg hlam.le _))
        _ = (lam ^ (m * L)) * (matColL1 (Aw ^ m) * (vecL1 u + vecL1 v)) := by ring
    rw [sq, mul_assoc] at hstep
    exact le_of_mul_le_mul_left hstep (pow_pos hlam (m * L))
  -- Now set m = p * N: (maxWordNorm A N / lam^N)^(p * L) ≥ vecL1 u / (vecL1 u + vecL1 v) > 0 for ALL p!
  let q_rat := maxWordNorm A N / lam ^ N
  have hq_nn : 0 ≤ q_rat := div_nonneg hmn_nn (pow_pos hlam N).le
  have hq_lt1 : q_rat < 1 := (div_lt_one (pow_pos hlam N)).mpr hlt
  have hTend0 : Tendsto (fun p : ℕ ↦ q_rat ^ (p * L)) atTop (nhds 0) := by
    have hpowL_lt1 : q_rat ^ L < 1 := pow_lt_one₀ hq_nn hq_lt1 hw.ne'
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq_nn L) hpowL_lt1
    refine hbase.congr fun p ↦ ?_
    rw [← pow_mul, mul_comm]
  have c_pos : 0 < vecL1 u / (vecL1 u + vecL1 v) := div_pos hu_pos huv_pos
  rcases (Metric.tendsto_atTop.mp hTend0) (vecL1 u / (vecL1 u + vecL1 v)) c_pos with ⟨p₀, hp₀⟩
  have hd := hp₀ p₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn _)] at hd
  obtain ⟨wp, hwp_len, hwp_eq⟩ := hIterPow (p₀ * N)
  have h1 := hKey (p₀ * N)
  have h2 : matColL1 (Aw ^ (p₀ * N)) ≤ (maxWordNorm A N) ^ (p₀ * L) := by
    rw [← hwp_eq]
    exact hBlock (p₀ * L) N wp (by rw [hwp_len]; ring)
  have h3 : vecL1 u / (vecL1 u + vecL1 v) ≤ q_rat ^ (p₀ * L) := by
    rw [div_le_iff₀ huv_pos]
    have hpow_eq : q_rat ^ (p₀ * L) = (maxWordNorm A N) ^ (p₀ * L) / lam ^ (p₀ * N * L) := by
      unfold q_rat
      rw [div_pow, ← pow_mul, show N * (p₀ * L) = p₀ * N * L by ring]
    rw [hpow_eq, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlam _)]
    calc
      vecL1 u * lam ^ (p₀ * N * L) = lam ^ (p₀ * N * L) * vecL1 u := mul_comm _ _
      _ ≤ matColL1 (Aw ^ (p₀ * N)) * (vecL1 u + vecL1 v) := h1
      _ ≤ (maxWordNorm A N) ^ (p₀ * L) * (vecL1 u + vecL1 v) :=
        mul_le_mul_of_nonneg_right h2 huv_pos.le
  linarith

/-! ## 4. Soundness Bridge from `KernelChecker` (`IntBarabanovCert`) to `ℝ` & `Irrational` -/

/-- Evaluates a little-endian integer polynomial `xs : List Int` at `t : ℝ`. -/
def polyEvalR : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * polyEvalR cs t

lemma polyEvalR_add (xs ys : List Int) (t : ℝ) :
    polyEvalR (polyAddZ xs ys) t = polyEvalR xs t + polyEvalR ys t := by
  induction xs generalizing ys with
  | nil => simp [polyAddZ, polyEvalR]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAddZ, polyEvalR]
    | cons y ys => simp only [polyAddZ, polyEvalR, ih]; push_cast; ring

lemma polyEvalR_scale (s : Int) (xs : List Int) (t : ℝ) :
    polyEvalR (polyScaleZ s xs) t = (s : ℝ) * polyEvalR xs t := by
  induction xs with
  | nil => simp [polyScaleZ, polyEvalR]
  | cons x xs ih =>
    rw [polyScaleZ, List.map_cons, ← polyScaleZ, polyEvalR, polyEvalR, ih]
    push_cast; ring

lemma polyEvalR_neg (xs : List Int) (t : ℝ) :
    polyEvalR (polyNegZ xs) t = -polyEvalR xs t := by
  induction xs with
  | nil => simp [polyNegZ, polyEvalR]
  | cons x xs ih =>
    rw [polyNegZ, List.map_cons, ← polyNegZ, polyEvalR, polyEvalR, ih]
    push_cast; ring

lemma polyEvalR_sub (xs ys : List Int) (t : ℝ) :
    polyEvalR (polySubZ xs ys) t = polyEvalR xs t - polyEvalR ys t := by
  rw [polySubZ, polyEvalR_add, polyEvalR_neg]; ring

lemma polyEvalR_mul (xs ys : List Int) (t : ℝ) :
    polyEvalR (polyMulZ xs ys) t = polyEvalR xs t * polyEvalR ys t := by
  induction xs with
  | nil => simp [polyMulZ, polyEvalR]
  | cons x xs ih =>
    simp only [polyMulZ, polyEvalR_add, polyEvalR_scale, polyEvalR, ih]
    push_cast; ring

lemma polyEvalR_pow (xs : List Int) (n : Nat) (t : ℝ) :
    polyEvalR (polyPowZ xs n) t = (polyEvalR xs t) ^ n := by
  induction n with
  | zero => simp [polyPowZ, polyEvalR]
  | succ n ih => rw [polyPowZ, polyEvalR_mul, ih, pow_succ']

lemma polyEvalR_eq_zero_of_isZero {xs : List Int} (h : polyIsZeroZ xs = true) (t : ℝ) :
    polyEvalR xs t = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyIsZeroZ, Bool.and_eq_true, beq_iff_eq] at h
    simp [polyEvalR, h.1, ih h.2]

lemma polyEvalR_eq_zero_of_checkMod {diff pZ : List Int} {quo : Int × List Int} {α : ℝ}
    (hα : polyEvalR pZ α = 0) (hc : checkModPolyZ diff pZ quo = true) :
    polyEvalR diff α = 0 := by
  unfold checkModPolyZ at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hz := polyEvalR_eq_zero_of_isZero hc.2 α
  rw [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul, hα, mul_zero, sub_zero] at hz
  have hs : (quo.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hc.1)
  exact (mul_eq_zero.mp hz).resolve_left hs

lemma polyEvalHomog_spec :
    ∀ (xs : List Int) (num den : Int), (den : ℝ) ≠ 0 →
      (polyEvalHomog xs num den : ℝ) =
        (den : ℝ) ^ (xs.length - 1) * polyEvalR xs ((num : ℝ) / (den : ℝ))
  | [], _, _, _ => by simp [polyEvalHomog, polyEvalR]
  | [c], num, den, _ => by
    simp [polyEvalHomog, polyEvalR]
  | c :: b :: cs, num, den, hden => by
    have ih := polyEvalHomog_spec (b :: cs) num den hden
    rw [polyEvalHomog]
    push_cast
    rw [ih]
    simp only [List.length_cons, Nat.add_sub_cancel, polyEvalR]
    field_simp [hden]
    ring

lemma polyEvalR_pos_neg_split (xs : List Int) (t : ℝ) :
    polyEvalR xs t = polyEvalR (polyPosZ xs) t - polyEvalR (polyNegPartZ xs) t := by
  induction xs with
  | nil => simp [polyPosZ, polyNegPartZ, polyEvalR]
  | cons c cs ih =>
    simp only [polyPosZ, polyNegPartZ, List.map_cons, polyEvalR, ih]
    by_cases hc : 0 ≤ c
    · have hnc : ¬ c < 0 := not_lt.mpr hc
      simp [hc, hnc]; ring
    · have hlt : c < 0 := lt_of_not_ge hc
      simp [hc, hlt]; ring

lemma polyEvalR_mono_nonneg {xs : List Int} (hxs : ∀ c ∈ xs, 0 ≤ c)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ polyEvalR xs a ∧ polyEvalR xs a ≤ polyEvalR xs b := by
  induction xs with
  | nil => simp [polyEvalR]
  | cons c cs ih =>
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hxs c List.mem_cons_self)
    obtain ⟨h0, hle⟩ := ih (fun x hx ↦ hxs x (List.mem_cons_of_mem c hx))
    simp only [polyEvalR]
    refine ⟨add_nonneg hc (mul_nonneg ha h0), add_le_add le_rfl (mul_le_mul hab hle h0 (ha.trans hab))⟩

lemma polyEvalR_pos_of_checkStrictPos {xs : List Int} {lo hi den : Int} {t : ℝ}
    (hlo : 0 ≤ lo) (hden : 0 < den)
    (ht : (lo : ℝ) / (den : ℝ) ≤ t ∧ t ≤ (hi : ℝ) / (den : ℝ))
    (hc : checkStrictPosOnIv xs lo hi den = true) :
    0 < polyEvalR xs t := by
  unfold checkStrictPosOnIv at hc
  rw [decide_eq_true_eq] at hc
  have hcast : (polyEvalHomog (polyNegPartZ xs) hi den : ℝ) <
      (polyEvalHomog (polyPosZ xs) lo den : ℝ) := Int.cast_lt.mpr hc
  have hd_pos : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  rw [polyEvalHomog_spec _ _ _ hd_pos.ne', polyEvalHomog_spec _ _ _ hd_pos.ne'] at hcast
  simp only [polyPosZ, polyNegPartZ, List.length_map] at hcast
  have hlt_val : polyEvalR (polyNegPartZ xs) ((hi : ℝ) / (den : ℝ)) <
      polyEvalR (polyPosZ xs) ((lo : ℝ) / (den : ℝ)) :=
    lt_of_mul_lt_mul_left hcast (pow_nonneg hd_pos.le _)
  have ha_nn : 0 ≤ (lo : ℝ) / (den : ℝ) := div_nonneg (by exact_mod_cast hlo) hd_pos.le
  have h1 := (polyEvalR_mono_nonneg (xs := polyPosZ xs)
    (by intro x hx; simp only [polyPosZ, List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; split_ifs <;> omega)
    ha_nn ht.1).2
  have h2 := (polyEvalR_mono_nonneg (xs := polyNegPartZ xs)
    (by intro x hx; simp only [polyNegPartZ, List.mem_map] at hx; rcases hx with ⟨c, _, rfl⟩; split_ifs <;> omega)
    (ha_nn.trans ht.1) ht.2).2
  rw [polyEvalR_pos_neg_split]
  linarith

lemma polyEvalHomog_mod_eq (xs : List Int) (u v u' v' q : Int)
    (hu : u % q = u' % q) (hv : v % q = v' % q) :
    (polyEvalHomog xs u v) % q = (polyEvalHomog xs u' v') % q := by
  have hmod_pow : ∀ (a b : Int) (n : Nat), a % q = b % q → (a ^ n) % q = (b ^ n) % q := by
    intro a b n hab
    exact Int.ModEq.pow n hab
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyEvalHomog]
    have h1 : Int.ModEq q (c * v ^ cs.length) (c * v' ^ cs.length) :=
      Int.ModEq.mul_left c (hmod_pow v v' cs.length hv)
    have h2 : Int.ModEq q (u * polyEvalHomog cs u v) (u' * polyEvalHomog cs u' v') :=
      Int.ModEq.mul hu ih
    exact Int.ModEq.add h1 h2

/-- **Homogeneous Mod-`q` Projective-Root Exclusion Lemma**:
    If `checkNoProjRootMod pZ q = true`, then **every** real root `λ` of `polyEvalR pZ λ = 0`
    satisfies `Irrational λ` (`¬ ∃ r : ℚ, (r : ℝ) = λ`)! -/
theorem irrational_of_noProjRootMod {pZ : List Int} {q : Nat} {lam : ℝ}
    (hroot : polyEvalR pZ lam = 0)
    (hmod : checkNoProjRootMod pZ q = true) :
    Irrational lam := by
  rw [irrational_iff_ne_rational]
  intro a b hb h_eq
  -- Reduce a / b to canonical coprime rational r = (a : ℚ) / (b : ℚ)
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hr_eq : (r : ℝ) = lam := by
    simp only [r, Rat.cast_div, Rat.cast_intCast]
    exact h_eq.symm
  have hd_pos : 0 < r.den := r.den_pos
  have hd_real_ne : ((r.den : Int) : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hr_cast : (r : ℝ) = (r.num : ℝ) / ((r.den : Int) : ℝ) := by
    simpa using Rat.cast_def r
  have hhomog_zero : polyEvalHomog pZ r.num (r.den : Int) = 0 := by
    have hreal := polyEvalHomog_spec pZ r.num (r.den : Int) hd_real_ne
    rw [← hr_cast, hr_eq, hroot, mul_zero] at hreal
    exact_mod_cast hreal
  unfold checkNoProjRootMod at hmod
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hmod
  rcases hmod with ⟨hq2, hall⟩
  have hq_pos : (0 : Int) < (q : Int) := by omega
  have hq_ne : (q : Int) ≠ 0 := by omega
  let uNat : Nat := (r.num % (q : Int)).toNat
  let vNat : Nat := ((r.den : Int) % (q : Int)).toNat
  have hu_nn : 0 ≤ r.num % (q : Int) := Int.emod_nonneg _ hq_ne
  have hv_nn : 0 ≤ (r.den : Int) % (q : Int) := Int.emod_nonneg _ hq_ne
  have hu_lt_i : r.num % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hq_pos
  have hv_lt_i : (r.den : Int) % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hq_pos
  have hu_eq : (uNat : Int) = r.num % (q : Int) := Int.toNat_of_nonneg hu_nn
  have hv_eq : (vNat : Int) = (r.den : Int) % (q : Int) := Int.toNat_of_nonneg hv_nn
  have hu_lt : uNat < q := by omega
  have hv_lt : vNat < q := by omega
  have hnot_both_zero : ¬ (uNat = 0 ∧ vNat = 0) := by
    rintro ⟨hu0, hv0⟩
    have hdiv_num_i : (q : Int) ∣ r.num := by
      refine Int.dvd_of_emod_eq_zero ?_
      omega
    have hdiv_den_i : (q : Int) ∣ (r.den : Int) := by
      refine Int.dvd_of_emod_eq_zero ?_
      omega
    have hdiv_num : q ∣ r.num.natAbs := Int.ofNat_dvd_left.mp hdiv_num_i
    have hdiv_den : q ∣ r.den := Int.ofNat_dvd.mp hdiv_den_i
    have hdiv_gcd : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdiv_num hdiv_den
    rw [r.reduced] at hdiv_gcd
    have hq1 : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hdiv_gcd
    omega
  have hspec := hall uNat hu_lt vNat hv_lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
  have hrem_ne : (polyEvalHomog pZ (Int.ofNat uNat) (Int.ofNat vNat)) % (Int.ofNat q) ≠ 0 :=
    hspec.resolve_left hnot_both_zero
  have hcong : (polyEvalHomog pZ r.num (r.den : Int)) % (q : Int) =
      (polyEvalHomog pZ (uNat : Int) (vNat : Int)) % (q : Int) := by
    refine polyEvalHomog_mod_eq pZ r.num (r.den : Int) (uNat : Int) (vNat : Int) (q : Int) ?_ ?_
    · rw [hu_eq, Int.emod_emod_of_dvd _ (dvd_refl _)]
    · rw [hv_eq, Int.emod_emod_of_dvd _ (dvd_refl _)]
  rw [hhomog_zero, Int.zero_emod] at hcong
  exact hrem_ne hcong.symm

lemma continuous_polyEvalR (xs : List Int) : Continuous (polyEvalR xs) := by
  induction xs with
  | nil =>
    change Continuous (fun _ : ℝ ↦ (0 : ℝ))
    exact continuous_const
  | cons c cs ih =>
    change Continuous (fun t : ℝ ↦ (c : ℝ) + t * polyEvalR cs t)
    exact continuous_const.add (continuous_id.mul ih)

/-- Intermediate Value Theorem root existence from `checkRootIsolationIv`. -/
theorem exists_root_of_checkRootIsolationIv {pZ : List Int} {lo hi den : Int}
    (hc : checkRootIsolationIv pZ lo hi den = true) :
    ∃ α : ℝ, (lo : ℝ) / (den : ℝ) < α ∧ α < (hi : ℝ) / (den : ℝ) ∧ polyEvalR pZ α = 0 := by
  unfold checkRootIsolationIv at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hlo_pos, hlt⟩, hden_pos⟩, hsign⟩, _⟩
  have hd_pos : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden_pos
  let a := (lo : ℝ) / (den : ℝ)
  let b := (hi : ℝ) / (den : ℝ)
  have hab : a < b := div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) hd_pos
  have hprod : polyEvalR pZ a * polyEvalR pZ b < 0 := by
    have hcast : ((polyEvalHomog pZ lo den * polyEvalHomog pZ hi den : Int) : ℝ) < 0 :=
      Int.cast_lt_zero.mpr hsign
    rw [Int.cast_mul, polyEvalHomog_spec _ _ _ hd_pos.ne',
      polyEvalHomog_spec _ _ _ hd_pos.ne'] at hcast
    have hscale : 0 < ((den : ℝ) ^ (pZ.length - 1)) * ((den : ℝ) ^ (pZ.length - 1)) := by positivity
    nlinarith
  have hcont : ContinuousOn (polyEvalR pZ) (Icc a b) := (continuous_polyEvalR pZ).continuousOn
  by_cases ha : polyEvalR pZ a < 0
  · have hb_pos : 0 < polyEvalR pZ b := by nlinarith
    have hmem : (0 : ℝ) ∈ Ioo (polyEvalR pZ a) (polyEvalR pZ b) := ⟨ha, hb_pos⟩
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Ioo hab.le hcont hmem
    exact ⟨α, hα_mem.1, hα_mem.2, hα_eq⟩
  · have ha_pos : 0 < polyEvalR pZ a := by
      rcases lt_trichotomy (polyEvalR pZ a) 0 with h1 | h0 | h2
      · exact absurd h1 ha
      · exfalso; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
      · exact h2
    have hb_neg : polyEvalR pZ b < 0 := by nlinarith
    have hmem : (0 : ℝ) ∈ Ioo (polyEvalR pZ b) (polyEvalR pZ a) := ⟨hb_neg, ha_pos⟩
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Ioo' hab.le hcont hmem
    exact ⟨α, hα_mem.1, hα_mem.2, hα_eq⟩

lemma evalIntPolyAtRatPolyAux_spec (lamNum : List Int) (lamDen : Int) (hDen : (lamDen : ℝ) ≠ 0)
    (α : ℝ) :
    ∀ (as : List Int) (r : Nat),
      polyEvalR (evalIntPolyAtRatPolyAux lamNum lamDen as r) α =
        ((lamDen : ℝ) ^ (as.length - 1)) * (polyEvalR lamNum α) ^ r *
          polyEvalR as (polyEvalR lamNum α / (lamDen : ℝ))
  | [], _ => by simp [evalIntPolyAtRatPolyAux, polyEvalR]
  | [a], r => by
    rw [evalIntPolyAtRatPolyAux, evalIntPolyAtRatPolyAux]
    simp only [List.length_cons, List.length_nil, Nat.sub_self, pow_zero, mul_one,
      polyEvalR_add, polyEvalR_scale, polyEvalR_pow, polyEvalR]
    ring
  | a :: b :: cs, r => by
    have ih := evalIntPolyAtRatPolyAux_spec lamNum lamDen hDen α (b :: cs) (r + 1)
    rw [evalIntPolyAtRatPolyAux, polyEvalR_add, polyEvalR_scale, polyEvalR_pow, ih]
    simp only [List.length_cons, Nat.add_sub_cancel, polyEvalR]
    push_cast
    field_simp [hDen]
    ring

/-- Converts an `IntBarabanovCert`'s rational-polynomial matrix `j` at root `α` to a real matrix. -/
def realMatOfCert (c : IntBarabanovCert) (α : ℝ) (j : Fin c.k) : Matrix (Fin c.d) (Fin c.d) ℝ :=
  Matrix.of fun r col ↦
    polyEvalR (((getMatPoly c.aNum j.val).getD r.val []).getD col.val []) α / (c.aDen : ℝ)

/-- Converts vertex `i` of an `IntBarabanovCert` at root `α` to a real vector. -/
def realVertOfCert (c : IntBarabanovCert) (α : ℝ) (i : Fin c.mVerts) : Fin c.d → ℝ :=
  fun r ↦ polyEvalR ((getVecPoly c.vNum i.val).getD r.val []) α / (c.vDen : ℝ)

/-! ## 5. Complete `IntBarabanovCert` Soundness Theorem (`checkBarabanovCert c = true` ⇒ Exact Irrational JSR) -/

private lemma list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

private lemma list_getD_of_getElem?_eq_some {α : Type*} {xs : List α} {i : Nat} {d e : α}
    (h : xs[i]? = some e) : xs.getD i d = e := by
  have hi : i < xs.length := by
    by_contra hge
    have hnone : xs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at h
    cases h
  rw [list_getD_eq_getElem xs d hi]
  have hsome' : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
  rw [hsome'] at h
  exact Option.some.inj h

lemma polyEvalR_foldl_list {β : Type*} (xs : List β) (f : β → List Int) (init : List Int) (α : ℝ) :
    polyEvalR (xs.foldl (fun acc x ↦ polyAddZ acc (f x)) init) α =
      polyEvalR init α + (xs.map (fun x ↦ polyEvalR (f x) α)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyEvalR_add]
    ring

lemma polyEvalR_foldl_range (n : Nat) (f : Nat → List Int) (α : ℝ) :
    polyEvalR ((List.range n).foldl (fun acc s ↦ polyAddZ acc (f s)) []) α =
      ∑ s : Fin n, polyEvalR (f s.val) α := by
  rw [polyEvalR_foldl_list]
  simp only [polyEvalR, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

lemma matVecPolyZ_eval {d : Nat} (M : List (List (List Int))) (u : List (List Int))
    (α : ℝ) (r : Fin d) :
    polyEvalR ((matVecPolyZ M u d).getD r.val []) α =
      ∑ col : Fin d, polyEvalR ((M.getD r.val []).getD col.val []) α *
        polyEvalR (u.getD col.val []) α := by
  unfold matVecPolyZ
  have hlen : ((List.range d).map fun r' ↦
      (List.range d).foldl
        (fun acc c ↦ polyAddZ acc (polyMulZ ((M.getD r' []).getD c []) (u.getD c []))) []).length = d := by
    simp
  rw [list_getD_eq_getElem _ _ (by rw [hlen]; exact r.isLt)]
  simp only [List.getElem_map, List.getElem_range]
  rw [polyEvalR_foldl_range]
  refine Finset.sum_congr rfl fun col _ ↦ polyEvalR_mul _ _ α

lemma list_sum_partition_fin {β : Type*} {m : Nat} (xs : List β) (idx : β → Nat)
    (hidx : ∀ x ∈ xs, idx x < m) (val : β → ℝ) :
    ∑ l : Fin m, ((xs.filter (fun x ↦ idx x == l.val)).map val).sum = (xs.map val).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx_lt : idx x < m := hidx x List.mem_cons_self
    have ih' := ih (fun y hy ↦ hidx y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ l : Fin m,
        (((x :: xs).filter (fun y ↦ idx y == l.val)).map val).sum =
          (if l = ⟨idx x, hx_lt⟩ then val x else 0) +
          ((xs.filter (fun y ↦ idx y == l.val)).map val).sum := by
      intro l
      rw [List.filter_cons]
      by_cases hl : idx x = l.val
      · have hfeq : l = ⟨idx x, hx_lt⟩ := Fin.ext hl.symm
        subst hfeq
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      · have hfne : (l = ⟨idx x, hx_lt⟩) = False := eq_false fun h ↦ hl (congr_arg Fin.val h).symm
        have hb : (idx x == l.val) = false := beq_false_of_ne hl
        simp only [hb, Bool.false_eq_true, hfne, ↓reduceIte, zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih']
    simp

/-- **Master Soundness Bridge (`soundness_of_checkBarabanovCert`)**:
    Whenever `checkBarabanovCert c = true` (proved in the Lean 4 kernel by `decide`), there exists
    an irrational algebraic real root `α ∈ (ivLo / ivDen, ivHi / ivDen)` and an irrational positive
    `lam = polyEvalR c.lamNum α / c.lamDen ∈ ℝ` such that `lam` is the **exact Joint Spectral
    Radius** of `realMatOfCert c α` certified by the invariant Barabanov polytope
    `SymPolytope (realVertOfCert c α)`. -/
theorem soundness_of_checkBarabanovCert (c : IntBarabanovCert)
    (hc : checkBarabanovCert c = true) :
    ∃ (hd : NeZero c.d) (hk : NeZero c.k) (_ : NeZero c.mVerts) (α lam : ℝ),
      (c.ivLo : ℝ) / (c.ivDen : ℝ) < α ∧ α < (c.ivHi : ℝ) / (c.ivDen : ℝ) ∧
      polyEvalR c.pZ α = 0 ∧ Irrational α ∧
      lam = polyEvalR c.lamNum α / (c.lamDen : ℝ) ∧ 0 < lam ∧
      polyEvalR c.lamPZ lam = 0 ∧ Irrational lam ∧
      Convex ℝ (SymPolytope (realVertOfCert c α)) ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert c α) →
        (realMatOfCert c α j).mulVec x ∈ (fun y ↦ lam • y) '' SymPolytope (realVertOfCert c α)) ∧
      (⨅ N : {N : ℕ // 0 < N},
        (@maxWordNorm c.d c.k hd hk (realMatOfCert c α) N.val) ^ (1 / (N.val : ℝ))) = lam ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm c.d c.k hd hk (realMatOfCert c α) (N + 1)) ^ (1 / ((N + 1 : ℕ) : ℝ)))
        atTop (nhds lam) := by
  unfold checkBarabanovCert at hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨hd1, hk1, hdm, hp_len, hlp_len, hlamDen, haDen, hwDen, hvDen,
    hIso, hInertP, hLamPos, hLamInertP, hLamRel,
    haLen, _haRows, _hvLen, _hvAll, hbasLen, hbasLt, _hwLen, _hwAll, _hwQuosLen, _hwQuosAll,
    hBasisInvZ, hL1, hWordLt, hEigSgn, _huLen, _huAll, huNz, _hStepQuosLen, _hCloseQuosLen,
    hStepZ, hCloseZ, hDecLen, hDecAll⟩
  rw [decide_eq_true_eq] at hd1 hk1 hdm hp_len hlp_len hlamDen haDen hwDen hvDen hL1
  let hd : NeZero c.d := ⟨by omega⟩
  let hk : NeZero c.k := ⟨by omega⟩
  let hm : NeZero c.mVerts := ⟨by omega⟩
  obtain ⟨α, hα_lo, hα_hi, hα_root⟩ := exists_root_of_checkRootIsolationIv hIso
  have hα_irr : Irrational α := irrational_of_noProjRootMod hα_root hInertP
  have hIvLo_pos : 0 < c.ivLo := by
    unfold checkRootIsolationIv at hIso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIso
    exact hIso.1.1.1.1
  have hIvDen_pos : 0 < c.ivDen := by
    unfold checkRootIsolationIv at hIso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIso
    exact hIso.1.1.2
  have hα_iv : (c.ivLo : ℝ) / (c.ivDen : ℝ) ≤ α ∧ α ≤ (c.ivHi : ℝ) / (c.ivDen : ℝ) :=
    ⟨hα_lo.le, hα_hi.le⟩
  let lam : ℝ := polyEvalR c.lamNum α / (c.lamDen : ℝ)
  have hlamDen_r : (0 : ℝ) < (c.lamDen : ℝ) := Int.cast_pos.mpr hlamDen
  have haDen_r : (0 : ℝ) < (c.aDen : ℝ) := Int.cast_pos.mpr haDen
  have hwDen_r : (0 : ℝ) < (c.wDen : ℝ) := Int.cast_pos.mpr hwDen
  have hvDen_r : (0 : ℝ) < (c.vDen : ℝ) := Int.cast_pos.mpr hvDen
  have hlamNum_pos : 0 < polyEvalR c.lamNum α :=
    polyEvalR_pos_of_checkStrictPos hIvLo_pos.le hIvDen_pos hα_iv hLamPos
  have hlam_pos : 0 < lam := div_pos hlamNum_pos hlamDen_r
  have hlam_root : polyEvalR c.lamPZ lam = 0 := by
    have hz := polyEvalR_eq_zero_of_checkMod hα_root hLamRel
    rw [evalIntPolyAtRatPolyAux_spec c.lamNum c.lamDen hlamDen_r.ne' α c.lamPZ 0] at hz
    simp only [pow_zero, mul_one] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hlamDen_r.ne')
  have hlam_irr : Irrational lam := irrational_of_noProjRootMod hlam_root hLamInertP

  -- Set up A, V, basis, W
  let A := realMatOfCert c α
  let V := realVertOfCert c α
  rw [List.all_eq_true] at hbasLt
  rw [beq_iff_eq] at hbasLen
  have hbas_bound : ∀ s : Fin c.d, c.basis.getD s.val 0 < c.mVerts := by
    intro s
    have hm_in : c.basis.getD s.val 0 ∈ c.basis := by
      rw [list_getD_eq_getElem _ _ (by rw [hbasLen]; exact s.isLt)]
      exact List.getElem_mem _
    exact decide_eq_true_eq.mp (hbasLt _ hm_in)
  let basis : Fin c.d → Fin c.mVerts := fun s ↦ ⟨c.basis.getD s.val 0, hbas_bound s⟩
  let W : Matrix (Fin c.d) (Fin c.d) ℝ :=
    Matrix.of fun s col ↦ polyEvalR ((c.wNum.getD s.val []).getD col.val []) α / (c.wDen : ℝ)

  -- Prove VS * W = 1
  have hBasisInv : (Matrix.of fun r s : Fin c.d ↦ V (basis s) r) * W = 1 := by
    rw [List.all_eq_true] at hBasisInvZ
    ext r col
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, V, realVertOfCert, W, basis]
    have hrc := hBasisInvZ r.val (List.mem_range.mpr r.isLt)
    rw [List.all_eq_true] at hrc
    have hchk := hrc col.val (List.mem_range.mpr col.isLt)
    have hz := polyEvalR_eq_zero_of_checkMod hα_root hchk
    rw [polyEvalR_sub, polyEvalR_foldl_range] at hz
    simp_rw [polyEvalR_mul] at hz
    have hsum_eq : (∑ s : Fin c.d,
        polyEvalR ((getVecPoly c.vNum (c.basis.getD s.val 0)).getD r.val []) α / (c.vDen : ℝ) *
        (polyEvalR ((c.wNum.getD s.val []).getD col.val []) α / (c.wDen : ℝ))) =
        (∑ s : Fin c.d,
          polyEvalR ((getVecPoly c.vNum (c.basis.getD s.val 0)).getD r.val []) α *
          polyEvalR ((c.wNum.getD s.val []).getD col.val []) α) /
          ((c.vDen : ℝ) * (c.wDen : ℝ)) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, sub_eq_zero.mp hz]
    by_cases h : r = col
    · subst h; simp [polyEvalR, mul_ne_zero hvDen_r.ne' hwDen_r.ne']
    · have hb : (r.val == col.val) = false := beq_false_of_ne (Fin.val_ne_of_ne h)
      simp [h, hb, polyEvalR]

  -- Construct C j i l from decomps[i * c.k + j] and prove hDecomp & hSub
  rw [beq_iff_eq] at hDecLen
  rw [List.all_eq_true] at hDecAll
  have hEntryOk : ∀ (i : Fin c.mVerts) (j : Fin c.k),
      ∃ e : IntDecompEntry, c.decomps[i.val * c.k + j.val]? = some e ∧
        checkDecompEntry c i.val j.val e = true := by
    intro i j
    have hi := hDecAll i.val (List.mem_range.mpr i.isLt)
    rw [List.all_eq_true] at hi
    have hij := hi j.val (List.mem_range.mpr j.isLt)
    cases hget : c.decomps[i.val * c.k + j.val]? with
    | none => simp [hget] at hij
    | some e => exact ⟨e, rfl, by simpa [hget] using hij⟩

  let getEntry (i : Fin c.mVerts) (j : Fin c.k) : IntDecompEntry :=
    c.decomps.getD (i.val * c.k + j.val) ⟨0, 0, 1, [], [], none⟩
  let C : Fin c.k → Fin c.mVerts → Fin c.mVerts → ℝ := fun j i l ↦
    let e := getEntry i j
    ((e.terms.filter (fun t ↦ t.1 == l.val)).map
      (fun t ↦ polyEvalR t.2.1 α / (e.cDen : ℝ))).sum

  have hDecompAndSub : (∀ j i, (A j).mulVec (V i) = lam • ∑ l : Fin c.mVerts, C j i l • V l) ∧
      (∀ j i, (∑ l : Fin c.mVerts, |C j i l|) ≤ 1) := by
    have hBoth : ∀ (j : Fin c.k) (i : Fin c.mVerts),
        ((A j).mulVec (V i) = lam • ∑ l : Fin c.mVerts, C j i l • V l) ∧
        ((∑ l : Fin c.mVerts, |C j i l|) ≤ 1) := by
      intro j i
      obtain ⟨e, hsome, he_ok⟩ := hEntryOk i j
      have he_eq : getEntry i j = e :=
        list_getD_of_getElem?_eq_some hsome
      unfold checkDecompEntry at he_ok
      simp only [Bool.and_eq_true, and_assoc] at he_ok
      rcases he_ok with ⟨_, _, hcDen, _, hTermsOk, hLinOk, hSlackOk⟩
      rw [decide_eq_true_eq] at hcDen
      have hcDen_r : (0 : ℝ) < (e.cDen : ℝ) := Int.cast_pos.mpr hcDen
      rw [List.all_eq_true] at hTermsOk hLinOk
      have hTermIdx : ∀ t ∈ e.terms, t.1 < c.mVerts := by
        intro t ht
        have h := hTermsOk t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1
      have hTermAbs : ∀ t ∈ e.terms,
          |polyEvalR t.2.1 α / (e.cDen : ℝ)| =
            polyEvalR (if t.2.2 == 1 then t.2.1 else polyNegZ t.2.1) α / (e.cDen : ℝ) := by
        intro t ht
        have h := hTermsOk t ht
        rw [Bool.and_eq_true] at h
        have hpos := polyEvalR_pos_of_checkStrictPos hIvLo_pos.le hIvDen_pos hα_iv h.2
        have hsign := h.1
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsign
        rcases hsign.2 with hs1 | hs_neg1
        · have hb : (t.2.2 == 1) = true := beq_iff_eq.mpr hs1
          simp only [hb, ↓reduceIte] at hpos ⊢
          rw [abs_of_pos (div_pos hpos hcDen_r)]
        · have hb : (t.2.2 == 1) = false := by rw [hs_neg1]; decide
          simp only [hb, Bool.false_eq_true, ↓reduceIte, polyEvalR_neg] at hpos ⊢
          have hneg : polyEvalR t.2.1 α / (e.cDen : ℝ) < 0 :=
            div_neg_of_neg_of_pos (by linarith) hcDen_r
          rw [abs_of_neg hneg]; ring
      constructor
      · -- Linear identity
        ext r
        have hlin_r := hLinOk r.val (List.mem_range.mpr r.isLt)
        have hz := polyEvalR_eq_zero_of_checkMod hα_root hlin_r
        rw [polyEvalR_sub, polyEvalR_scale, polyEvalR_scale, polyEvalR_mul,
          matVecPolyZ_eval (d := c.d) _ _ α r, polyEvalR_foldl_list] at hz
        simp only [polyEvalR, zero_add] at hz
        simp_rw [polyEvalR_mul] at hz
        -- Rewrite ∑ l, C j i l * V l r using list_sum_partition_fin
        have hpart : ∑ l : Fin c.mVerts, C j i l * V l r =
            (e.terms.map (fun t ↦ (polyEvalR t.2.1 α / (e.cDen : ℝ)) *
              (polyEvalR ((getVecPoly c.vNum t.1).getD r.val []) α / (c.vDen : ℝ)))).sum := by
          simp only [C, he_eq, V, realVertOfCert]
          have hmul_map : ∀ l : Fin c.mVerts,
              ((e.terms.filter (fun t ↦ t.1 == l.val)).map
                (fun t ↦ polyEvalR t.2.1 α / (e.cDen : ℝ))).sum *
                (polyEvalR ((getVecPoly c.vNum l.val).getD r.val []) α / (c.vDen : ℝ)) =
              ((e.terms.filter (fun t ↦ t.1 == l.val)).map
                (fun t ↦ (polyEvalR t.2.1 α / (e.cDen : ℝ)) *
                  (polyEvalR ((getVecPoly c.vNum t.1).getD r.val []) α / (c.vDen : ℝ)))).sum := by
            intro l
            rw [← List.sum_map_mul_right]
            congr 1
            refine List.map_congr_left fun t ht ↦ ?_
            have heq_l : t.1 = l.val := beq_iff_eq.mp (List.mem_filter.mp ht).2
            simp [heq_l]
          simp_rw [hmul_map]
          exact list_sum_partition_fin e.terms (fun t ↦ t.1) hTermIdx _
        have hpull_div : ∀ (xs : List (Nat × List Int × Int)),
            (xs.map (fun t ↦ (polyEvalR t.2.1 α / (e.cDen : ℝ)) *
              (polyEvalR ((getVecPoly c.vNum t.1).getD r.val []) α / (c.vDen : ℝ)))).sum =
            (xs.map (fun t ↦ polyEvalR t.2.1 α *
              polyEvalR ((getVecPoly c.vNum t.1).getD r.val []) α)).sum /
              ((e.cDen : ℝ) * (c.vDen : ℝ)) := by
          intro xs; induction xs with
          | nil => simp
          | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hpart, hpull_div]
        simp only [A, realMatOfCert, Matrix.of_apply, V, realVertOfCert, lam]
        have hlhs_div : (∑ x : Fin c.d,
            polyEvalR (((getMatPoly c.aNum j.val).getD r.val []).getD x.val []) α / (c.aDen : ℝ) *
            (polyEvalR ((getVecPoly c.vNum i.val).getD x.val []) α / (c.vDen : ℝ))) =
            (∑ x : Fin c.d,
              polyEvalR (((getMatPoly c.aNum j.val).getD r.val []).getD x.val []) α *
              polyEvalR ((getVecPoly c.vNum i.val).getD x.val []) α) /
              ((c.aDen : ℝ) * (c.vDen : ℝ)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hlhs_div]
        push_cast at hz
        have hsub_eq := sub_eq_zero.mp hz
        field_simp [haDen_r.ne', hvDen_r.ne', hcDen_r.ne', hlamDen_r.ne']
        linarith
      · -- L1 sub-unity bound
        have hlist_abs_le : ∀ xs : List ℝ, |xs.sum| ≤ (xs.map (fun x ↦ |x|)).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.sum_cons, List.map_cons]
            exact (abs_add_le x xs.sum).trans (add_le_add le_rfl ih)
        calc
          ∑ l : Fin c.mVerts, |C j i l|
            ≤ ∑ l : Fin c.mVerts,
                ((e.terms.filter (fun t ↦ t.1 == l.val)).map
                  (fun t ↦ |polyEvalR t.2.1 α / (e.cDen : ℝ)|)).sum := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              simp only [C, he_eq]
              have habs := hlist_abs_le ((e.terms.filter (fun t ↦ t.1 == l.val)).map
                (fun t ↦ polyEvalR t.2.1 α / (e.cDen : ℝ)))
              rw [List.map_map] at habs
              exact habs
          _ = (e.terms.map (fun t ↦ |polyEvalR t.2.1 α / (e.cDen : ℝ)|)).sum :=
              list_sum_partition_fin e.terms (fun t ↦ t.1) hTermIdx _
          _ = (e.terms.map (fun t ↦
                polyEvalR (if t.2.2 == 1 then t.2.1 else polyNegZ t.2.1) α / (e.cDen : ℝ))).sum := by
              congr 1; exact List.map_congr_left hTermAbs
          _ = (e.terms.map (fun t ↦
                polyEvalR (if t.2.2 == 1 then t.2.1 else polyNegZ t.2.1) α)).sum / (e.cDen : ℝ) := by
              have hdiv_sum : ∀ (f : (Nat × List Int × Int) → ℝ) (ys : List (Nat × List Int × Int)),
                  (ys.map (fun t ↦ f t / (e.cDen : ℝ))).sum = (ys.map f).sum / (e.cDen : ℝ) := by
                intro f ys; induction ys with
                | nil => simp
                | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; ring
              exact hdiv_sum _ e.terms
          _ ≤ 1 := by
              rw [div_le_one hcDen_r]
              cases htie : e.tieQuo with
              | some qTie =>
                rw [htie] at hSlackOk
                have hz := polyEvalR_eq_zero_of_checkMod hα_root hSlackOk
                rw [polyEvalR_sub, polyEvalR_foldl_list] at hz
                simp only [polyEvalR, mul_zero, add_zero, zero_add] at hz
                linarith
              | none =>
                rw [htie] at hSlackOk
                have hp := polyEvalR_pos_of_checkStrictPos hIvLo_pos.le hIvDen_pos hα_iv hSlackOk
                rw [polyEvalR_sub, polyEvalR_foldl_list] at hp
                simp only [polyEvalR, mul_zero, add_zero, zero_add] at hp
                linarith
    exact ⟨fun j i ↦ (hBoth j i).1, fun j i ↦ (hBoth j i).2⟩

  -- Periodic eigenvector lower-bound chain uSteps[0..L-1]
  rw [List.all_eq_true] at hWordLt
  have hw_bound : ∀ idx : Fin c.word.length, c.word[idx] < c.k :=
    fun idx ↦ decide_eq_true_eq.mp (hWordLt _ (List.getElem_mem _))
  let w_per : List (Fin c.k) := c.word.attach.map fun ⟨w, hw⟩ ↦
    ⟨w, decide_eq_true_eq.mp (hWordLt w hw)⟩
  have hw_len : w_per.length = c.word.length := by simp [w_per]
  have hw_pos : 0 < w_per.length := by rw [hw_len]; exact hL1
  let uStepVec (step : Nat) : Fin c.d → ℝ :=
    fun r ↦ polyEvalR ((getVecPoly c.uSteps step).getD r.val []) α
  have hu0_ne : uStepVec 0 ≠ 0 := by
    rw [List.any_eq_true] at huNz
    rcases huNz with ⟨r, hr_mem, hr_nz⟩
    rw [List.mem_range] at hr_mem
    intro hzero
    have hr0 : uStepVec 0 ⟨r, hr_mem⟩ = 0 := congr_fun hzero ⟨r, hr_mem⟩
    simp only [Bool.or_eq_true] at hr_nz
    rcases hr_nz with hp | hn
    · have := polyEvalR_pos_of_checkStrictPos hIvLo_pos.le hIvDen_pos hα_iv hp
      linarith [show uStepVec 0 ⟨r, hr_mem⟩ = polyEvalR ((getVecPoly c.uSteps 0).getD r []) α from rfl]
    · unfold checkStrictNegOnIv at hn
      have := polyEvalR_pos_of_checkStrictPos hIvLo_pos.le hIvDen_pos hα_iv hn
      rw [polyEvalR_neg] at this
      linarith [show uStepVec 0 ⟨r, hr_mem⟩ = polyEvalR ((getVecPoly c.uSteps 0).getD r []) α from rfl]

  -- Check intermediate step transitions: for r < L - 1, A(word[L - 1 - r]) *ᵥ uStepVec r = uStepVec (r + 1)
  rw [List.all_eq_true] at hStepZ hCloseZ
  have hStepEq : ∀ r : Nat, r < c.word.length - 1 →
      ∃ hr_lt : c.word.getD (c.word.length - 1 - r) 0 < c.k,
        (A ⟨c.word.getD (c.word.length - 1 - r) 0, hr_lt⟩).mulVec (uStepVec r) = uStepVec (r + 1) := by
    intro r hr
    have hidx_lt : c.word.length - 1 - r < c.word.length := by omega
    have hmem : c.word.getD (c.word.length - 1 - r) 0 ∈ c.word := by
      rw [list_getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem _
    have hk_lt : c.word.getD (c.word.length - 1 - r) 0 < c.k :=
      decide_eq_true_eq.mp (hWordLt _ hmem)
    refine ⟨hk_lt, ?_⟩
    ext row
    have hst_both := hStepZ r (List.mem_range.mpr hr)
    rw [Bool.and_eq_true] at hst_both
    have hst := hst_both.2
    rw [List.all_eq_true] at hst
    have hz := polyEvalR_eq_zero_of_checkMod hα_root (hst row.val (List.mem_range.mpr row.isLt))
    rw [polyEvalR_sub, polyEvalR_scale, matVecPolyZ_eval (d := c.d) _ _ α row] at hz
    simp only [Matrix.mulVec, dotProduct, A, realMatOfCert, Matrix.of_apply, uStepVec]
    have hdiv : (∑ x : Fin c.d,
        polyEvalR (((getMatPoly c.aNum (c.word.getD (c.word.length - 1 - r) 0)).getD row.val []).getD x.val []) α /
          (c.aDen : ℝ) * polyEvalR ((getVecPoly c.uSteps r).getD x.val []) α) =
        (∑ x : Fin c.d,
          polyEvalR (((getMatPoly c.aNum (c.word.getD (c.word.length - 1 - r) 0)).getD row.val []).getD x.val []) α *
          polyEvalR ((getVecPoly c.uSteps r).getD x.val []) α) / (c.aDen : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiv, sub_eq_zero.mp hz, mul_comm, mul_div_cancel_right₀ _ haDen_r.ne']

  -- Induct on suffix length `m` (1 ≤ m ≤ L): wordProd A (w_per.drop (L - m)) *ᵥ uStepVec 0 = uStepVec m (for m < L)
  have hSuffix : ∀ m : Nat, m < c.word.length →
      (wordProd A (w_per.drop (c.word.length - m))).mulVec (uStepVec 0) = uStepVec m := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero]
      have hdrop : w_per.drop c.word.length = [] := by simp [hw_len]
      rw [hdrop]; simp [wordProd]
    | succ m ih =>
      have hm_lt : m < c.word.length := by omega
      have hpos_idx : c.word.length - (m + 1) < w_per.length := by rw [hw_len]; omega
      have hdrop_split : w_per.drop (c.word.length - (m + 1)) =
          w_per[c.word.length - (m + 1)] :: w_per.drop (c.word.length - m) := by
        have h1 : c.word.length - m = (c.word.length - (m + 1)) + 1 := by omega
        rw [h1, ← List.cons_getElem_drop_succ (h := hpos_idx)]
      rw [hdrop_split, wordProd, ← Matrix.mulVec_mulVec, ih hm_lt]
      obtain ⟨hk_lt, hstep_m⟩ := hStepEq m (by omega)
      have hget_eq : w_per[c.word.length - (m + 1)] =
          ⟨c.word.getD (c.word.length - 1 - m) 0, hk_lt⟩ := by
        ext
        simp only [w_per, List.getElem_map, List.getElem_attach]
        rw [list_getD_eq_getElem _ _ (by omega)]
        congr 1; omega
      rw [hget_eq, hstep_m]

  -- Final closure step at m = L - 1 gives (wordProd A w_per).mulVec (uStepVec 0) = (eigSign * lam^L) • uStepVec 0
  have hEigFull : (wordProd A w_per).mulVec (uStepVec 0) =
      ((c.eigSign : ℝ) * lam ^ w_per.length) • (uStepVec 0) := by
    have h0_lt : 0 < w_per.length := hw_pos
    have hsplit0 : w_per = w_per[0] :: w_per.drop 1 := (List.cons_getElem_drop_succ (h := h0_lt)).symm
    have hdrop1 : w_per.drop 1 = w_per.drop (c.word.length - (c.word.length - 1)) := by
      congr 1; omega
    have hw0_mem : c.word.getD 0 0 ∈ c.word := by
      rw [list_getD_eq_getElem _ _ hL1]; exact List.getElem_mem _
    have hw0_lt : c.word.getD 0 0 < c.k := decide_eq_true_eq.mp (hWordLt _ hw0_mem)
    have hw0_eq : w_per[0] = ⟨c.word.getD 0 0, hw0_lt⟩ := by
      ext
      simp only [w_per, List.getElem_map, List.getElem_attach]
      exact (list_getD_eq_getElem c.word 0 hL1).symm
    rw [hw_len]
    conv_lhs =>
      rw [hsplit0, wordProd, ← Matrix.mulVec_mulVec, hdrop1,
        hSuffix (c.word.length - 1) (by omega), hw0_eq]
    ext row
    have hz := polyEvalR_eq_zero_of_checkMod hα_root (hCloseZ row.val (List.mem_range.mpr row.isLt))
    rw [polyEvalR_sub, polyEvalR_scale, polyEvalR_scale, polyEvalR_mul, polyEvalR_pow,
      matVecPolyZ_eval (d := c.d) _ _ α row] at hz
    push_cast at hz
    simp only [Matrix.mulVec, dotProduct, A, realMatOfCert, Matrix.of_apply, uStepVec,
      Pi.smul_apply, smul_eq_mul, lam]
    have hdiv : (∑ x : Fin c.d,
        polyEvalR (((getMatPoly c.aNum (c.word.getD 0 0)).getD row.val []).getD x.val []) α /
          (c.aDen : ℝ) * polyEvalR ((getVecPoly c.uSteps (c.word.length - 1)).getD x.val []) α) =
        (∑ x : Fin c.d,
          polyEvalR (((getMatPoly c.aNum (c.word.getD 0 0)).getD row.val []).getD x.val []) α *
          polyEvalR ((getVecPoly c.uSteps (c.word.length - 1)).getD x.val []) α) / (c.aDen : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiv, div_pow]
    have hsub0 := sub_eq_zero.mp hz
    field_simp [haDen_r.ne', pow_ne_zero c.word.length hlamDen_r.ne']
    linarith

  have hSignAbs : |(c.eigSign : ℝ)| = 1 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hEigSgn
    rcases hEigSgn with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

  obtain ⟨hConv, _, hInv, hiInf, hTend⟩ :=
    @algebraic_barabanov_jsr_exact c.d c.k c.mVerts hd hk hm
      A V basis W hBasisInv C lam hlam_pos hDecompAndSub.1 hDecompAndSub.2
      w_per hw_pos (uStepVec 0) hu0_ne (c.eigSign : ℝ) hSignAbs hEigFull

  exact ⟨hd, hk, hm, α, lam, hα_lo, hα_hi, hα_root, hα_irr, rfl, hlam_pos, hlam_root, hlam_irr,
    hConv, hInv, hiInf, hTend⟩

end

end X56JSR
