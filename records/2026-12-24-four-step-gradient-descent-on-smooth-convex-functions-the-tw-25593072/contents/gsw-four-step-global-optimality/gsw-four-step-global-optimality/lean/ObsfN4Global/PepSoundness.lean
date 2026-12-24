import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# PEP Dual & 1D Soundness Foundations for 4-Step Variable-Stepsize Gradient Descent

Over any `LinearOrderedField K` (including `ℝ` and `ℚ`) and any finite dimension `d : Nat`:
1. `IsOneSmoothConvex`: smooth convex cocoercivity (`L = 1`) on `Fin d → K`.
2. `gdIter`: variable-stepsize gradient descent trajectory `x_{k+1} = x_k - h_k • g(x_k)`.
3. `pep_rank1_upper_bound`: exact rank-1 PEP dual Gram soundness theorem for arbitrary `d`.
4. `oneSmooth_1d_adjacent_bounds` & `oneSmooth_reflect_1d`: elementary 1D monotonicity,
   1-Lipschitzness, adjacent function-value bounds, and reflection symmetry for `Fin 1 → K`.
-/

namespace ObsfN4Global

open scoped BigOperators

/-- Euclidean inner product on `Fin d → K`. -/
def dot {K : Type*} [Semiring K] {d : Nat} (u v : Fin d → K) : K :=
  ∑ r : Fin d, u r * v r

/-- Squared Euclidean norm `‖u‖² = ⟪u, u⟫` on `Fin d → K`. -/
def normSq {K : Type*} [Semiring K] {d : Nat} (u : Fin d → K) : K :=
  dot u u

/-- Linear combination `∑_a c_a • b_a` of `m` vectors in `Fin d → K`. -/
def linComb {K : Type*} [Semiring K] {m d : Nat}
    (c : Fin m → K) (b : Fin m → Fin d → K) : Fin d → K :=
  fun r => ∑ a : Fin m, c a * b a r

lemma normSq_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : Nat}
    (u : Fin d → K) : (0 : K) ≤ normSq u := by
  unfold normSq dot
  apply Finset.sum_nonneg
  intro r _
  exact mul_self_nonneg (u r)

lemma dot_linComb {K : Type*} [CommRing K] {m d : Nat}
    (u v : Fin m → K) (b : Fin m → Fin d → K) :
    dot (linComb u b) (linComb v b) =
      ∑ a : Fin m, ∑ c : Fin m, (u a * v c) * dot (b a) (b c) := by
  unfold dot linComb
  calc
    (∑ r : Fin d, (∑ a : Fin m, u a * b a r) * (∑ c : Fin m, v c * b c r))
      = ∑ r : Fin d, ∑ a : Fin m, ∑ c : Fin m, (u a * v c) * (b a r * b c r) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
    _ = ∑ a : Fin m, ∑ r : Fin d, ∑ c : Fin m, (u a * v c) * (b a r * b c r) :=
          Finset.sum_comm
    _ = ∑ a : Fin m, ∑ c : Fin m, ∑ r : Fin d, (u a * v c) * (b a r * b c r) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
    _ = ∑ a : Fin m, ∑ c : Fin m, (u a * v c) * ∑ r : Fin d, b a r * b c r := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum]

lemma normSq_linComb {K : Type*} [CommRing K] {m d : Nat}
    (w : Fin m → K) (b : Fin m → Fin d → K) :
    normSq (linComb w b) =
      ∑ a : Fin m, ∑ c : Fin m, (w a * w c) * dot (b a) (b c) :=
  dot_linComb w w b

/-- Smooth convex cocoercivity (`L = 1`): `f(x) ≥ f(y) + ⟪g(y), x - y⟫ + (1/2) ‖g(x) - g(y)‖²`. -/
def IsOneSmoothConvex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : Nat}
    (f : (Fin d → K) → K) (g : (Fin d → K) → (Fin d → K)) : Prop :=
  ∀ x y : Fin d → K,
    (0 : K) ≤ f x - f y - dot (g y) (fun r => x r - y r) -
      (1 / 2 : K) * normSq (fun r => g x r - g y r)

/-- Auxiliary `Nat`-indexed variable-stepsize gradient descent recursion. -/
def gdIterAux {K : Type*} [Ring K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (x0 : Fin d → K) (h : Fin N → K) :
    (k : Nat) → k ≤ N → (Fin d → K)
  | 0, _ => x0
  | k + 1, hk =>
      let xPrev := gdIterAux g x0 h k (Nat.le_of_succ_le hk)
      fun r => xPrev r - h ⟨k, hk⟩ * g xPrev r

/-- Variable-stepsize gradient descent iterates `x_{k+1} = x_k - h_k • g(x_k)`. -/
def gdIter {K : Type*} [Ring K] {d : Nat}
    (g : (Fin d → K) → (Fin d → K)) (x0 : Fin d → K)
    {N : Nat} (h : Fin N → K) (k : Fin (N + 1)) : Fin d → K :=
  gdIterAux g x0 h k.val (Nat.le_of_lt_succ k.isLt)

@[simp]
lemma gdIter_zero {K : Type*} [Ring K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (x0 : Fin d → K) (h : Fin N → K) :
    gdIter g x0 h 0 = x0 := rfl

lemma gdIter_succ {K : Type*} [Ring K] {d n : Nat}
    (g : (Fin d → K) → (Fin d → K)) (x0 : Fin d → K)
    (h : Fin n → K) (m : Fin n) :
    gdIter g x0 h m.succ =
      fun r => gdIter g x0 h m.castSucc r - h m * g (gdIter g x0 h m.castSucc) r := by
  cases m
  rfl

/-- Basis vectors `b_0 = x_0 - x_*` and `b_{k+1} = g(x_k)` (`k = 0..N`). -/
def pepBasis {K : Type*} [Ring K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K) :
    Fin (N + 2) → Fin d → K :=
  Fin.cases (fun r => x0 r - xStar r)
    (fun k : Fin (N + 1) => g (gdIter g x0 h k))

/-- Coordinate matrix `X` of `z_i - x_*` in `pepBasis`. -/
def pepX {K : Type*} [Ring K] {N : Nat} (h : Fin N → K) :
    Fin (N + 2) → Fin (N + 2) → K :=
  Fin.cases (fun _ => 0)
    (fun k : Fin (N + 1) =>
      Fin.cases 1
        (fun m : Fin (N + 1) =>
          if hm : m.val < k.val then -h ⟨m.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ k.isLt)⟩
          else 0))

/-- Coordinate matrix `G` of `g(z_i)` in `pepBasis` (assuming `g(x_*) = 0`). -/
def pepG {K : Type*} [Ring K] {N : Nat} :
    Fin (N + 2) → Fin (N + 2) → K :=
  Fin.cases (fun _ => 0)
    (fun k : Fin (N + 1) =>
      Fin.cases 0 (fun m : Fin (N + 1) => if m = k then 1 else 0))

/-- Twice the symmetric PEP interpolation matrix `2 * M_{i,j}(h)`. -/
def pepTwoM {K : Type*} [Ring K] {N : Nat} (h : Fin N → K)
    (i j : Fin (N + 2)) (a c : Fin (N + 2)) : K :=
  let dx_a := pepX h i a - pepX h j a
  let dx_c := pepX h i c - pepX h j c
  let dg_a := pepG (K := K) (N := N) i a - pepG j a
  let dg_c := pepG (K := K) (N := N) i c - pepG j c
  pepG j a * dx_c + dx_a * pepG j c + dg_a * dg_c

/-- Node points `z_0 = x_*` and `z_{k+1} = x_k`. -/
def pepNode {K : Type*} [Ring K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K) :
    Fin (N + 2) → Fin d → K :=
  Fin.cases xStar (fun k : Fin (N + 1) => gdIter g x0 h k)

lemma linComb_pepX_succ {K : Type*} [CommRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (k : Fin (N + 1)) (r : Fin d) :
    linComb (pepX h k.succ) (pepBasis g xStar x0 h) r =
      (x0 r - xStar r) + ∑ x : Fin (N + 1),
        (if hm : x.val < k.val then
          -h ⟨x.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ k.isLt)⟩ else 0) *
          g (gdIter g x0 h x) r := by
  unfold linComb
  rw [Fin.sum_univ_succ]
  have hz : pepX h k.succ 0 = 1 := rfl
  have hb0 : pepBasis g xStar x0 h 0 r = x0 r - xStar r := rfl
  rw [hz, hb0, one_mul]
  rfl

lemma gdIter_sub_xStar_eq_linComb {K : Type*} [CommRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (k : Fin (N + 1)) (r : Fin d) :
    gdIter g x0 h k r - xStar r =
      linComb (pepX h k.succ) (pepBasis g xStar x0 h) r := by
  induction k using Fin.induction with
  | zero =>
      rw [gdIter_zero, linComb_pepX_succ]
      have h0 : ∑ x : Fin (N + 1),
          (if hm : x.val < (0 : Fin (N + 1)).val then
            -h ⟨x.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ (0 : Fin (N + 1)).isLt)⟩ else 0) *
            g (gdIter g x0 h x) r = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hnot : ¬ x.val < (0 : Fin (N + 1)).val := Nat.not_lt_zero x.val
        simp only [hnot, ↓reduceDIte, zero_mul]
      rw [h0, add_zero]
  | succ m ih =>
      rw [gdIter_succ, sub_right_comm, ih, linComb_pepX_succ, linComb_pepX_succ]
      rw [sub_eq_add_neg, add_assoc]
      congr 1
      have hsplit : -(h m * g (gdIter g x0 h m.castSucc) r) =
          ∑ x : Fin (N + 1), (if x = m.castSucc then -h m * g (gdIter g x0 h x) r else 0) := by
        simp
      rw [hsplit, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.val < m.val
      · have hx1 : x.val < m.castSucc.val := hx
        have hx2 : x.val < m.succ.val := Nat.lt_succ_of_lt hx
        have hne : x ≠ m.castSucc := by
          intro heq; subst heq; exact Nat.lt_irrefl _ hx
        simp only [hx1, hx2, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      · by_cases hxeq : x = m.castSucc
        · subst hxeq
          have hx1 : ¬ m.castSucc.val < m.castSucc.val := Nat.lt_irrefl _
          have hx2 : m.castSucc.val < m.succ.val := Nat.lt_succ_self m.val
          simp only [hx1, hx2, ↓reduceDIte, ↓reduceIte, zero_mul, zero_add]
          have hm_eq : (⟨m.castSucc.val, Nat.lt_of_lt_of_le hx2 (Nat.le_of_lt_succ m.succ.isLt)⟩ : Fin N) = m := by
            ext; rfl
          rw [hm_eq]
        · have hx1 : ¬ x.val < m.castSucc.val := hx
          have hx2 : ¬ x.val < m.succ.val := by
            intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
            · exact hx hlt'
            · apply hxeq; ext; exact heq'
          simp only [hx1, hx2, hxeq, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero]

lemma pepNode_diff_eq_linComb {K : Type*} [CommRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (i j : Fin (N + 2)) :
    (fun r => pepNode g xStar x0 h i r - pepNode g xStar x0 h j r) =
      linComb (fun a => pepX h i a - pepX h j a) (pepBasis g xStar x0 h) := by
  ext r
  have hi : pepNode g xStar x0 h i r - xStar r = linComb (pepX h i) (pepBasis g xStar x0 h) r := by
    cases i using Fin.cases with
    | zero => unfold pepNode linComb pepX; simp
    | succ k => exact gdIter_sub_xStar_eq_linComb g xStar x0 h k r
  have hj : pepNode g xStar x0 h j r - xStar r = linComb (pepX h j) (pepBasis g xStar x0 h) r := by
    cases j using Fin.cases with
    | zero => unfold pepNode linComb pepX; simp
    | succ k => exact gdIter_sub_xStar_eq_linComb g xStar x0 h k r
  have hsub : pepNode g xStar x0 h i r - pepNode g xStar x0 h j r =
      (pepNode g xStar x0 h i r - xStar r) - (pepNode g xStar x0 h j r - xStar r) := by ring
  rw [hsub, hi, hj]
  unfold linComb
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma pepNode_grad_eq_linComb {K : Type*} [CommRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (hgStar : g xStar = 0) (i : Fin (N + 2)) :
    g (pepNode g xStar x0 h i) = linComb (pepG i) (pepBasis g xStar x0 h) := by
  ext r
  cases i using Fin.cases with
  | zero =>
      unfold pepNode pepG linComb
      rw [Fin.cases_zero, hgStar]
      simp
  | succ k =>
      unfold pepNode pepG linComb pepBasis
      rw [Fin.cases_succ, Fin.sum_univ_succ]
      simp [Fin.cases_zero, Fin.cases_succ]

lemma pepNode_grad_diff_eq_linComb {K : Type*} [CommRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (hgStar : g xStar = 0) (i j : Fin (N + 2)) :
    (fun r => g (pepNode g xStar x0 h i) r - g (pepNode g xStar x0 h j) r) =
      linComb (fun a => pepG i a - pepG j a) (pepBasis g xStar x0 h) := by
  ext r
  have hi := congr_fun (pepNode_grad_eq_linComb g xStar x0 h hgStar i) r
  have hj := congr_fun (pepNode_grad_eq_linComb g xStar x0 h hgStar j) r
  rw [hi, hj]
  unfold linComb
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma pep_pair_quadForm {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar x0 : Fin d → K) (h : Fin N → K)
    (hgStar : g xStar = 0) (i j : Fin (N + 2)) :
    dot (g (pepNode g xStar x0 h j))
        (fun r => pepNode g xStar x0 h i r - pepNode g xStar x0 h j r) +
      (1 / 2 : K) * normSq (fun r => g (pepNode g xStar x0 h i) r - g (pepNode g xStar x0 h j) r) =
    (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
      pepTwoM h i j a c * dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c) := by
  rw [pepNode_grad_diff_eq_linComb g xStar x0 h hgStar i j,
      pepNode_grad_eq_linComb g xStar x0 h hgStar j,
      pepNode_diff_eq_linComb g xStar x0 h i j,
      dot_linComb, normSq_linComb]
  have hsym :
      ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
        (pepG (K := K) j a * (pepX h i c - pepX h j c)) *
          dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c) =
      ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
        ((pepX h i a - pepX h j a) * pepG (K := K) j c) *
          dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    have hdot : dot (pepBasis g xStar x0 h c) (pepBasis g xStar x0 h a) =
        dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c) := by
      unfold dot
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hdot]
    ring
  have hhalf :
      dot (linComb (pepG j) (pepBasis g xStar x0 h))
        (linComb (fun a => pepX h i a - pepX h j a) (pepBasis g xStar x0 h)) =
      (1 / 2 : K) * (
        (∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          (pepG (K := K) j a * (pepX h i c - pepX h j c)) *
            dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c)) +
        (∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          ((pepX h i a - pepX h j a) * pepG (K := K) j c) *
            dot (pepBasis g xStar x0 h a) (pepBasis g xStar x0 h c))) := by
    rw [dot_linComb, ← hsym]
    ring
  rw [← dot_linComb, hhalf]
  rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold pepTwoM
  ring

/-- **PEP Dual Rank-1 Soundness Theorem**:
If `λ_p ≥ 0` and `w` satisfy flow conservation and `2 C^* E_{00} + ∑ λ_p (2 M_p) = w w^T`,
then `f(x_N) - f(x_*) ≤ C^* ‖x_0 - x_*‖²` for every `1`-smooth convex `(f, g)` in every `d`. -/
theorem pep_rank1_upper_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N m d : Nat}
    (h : Fin N → K) (Cstar : K)
    (pairs : Fin m → Fin (N + 2) × Fin (N + 2))
    (lam : Fin m → K) (w : Fin (N + 2) → K)
    (hlam_nonneg : ∀ p : Fin m, 0 ≤ lam p)
    (hflow : ∀ v : Fin (N + 2),
      (∑ p : Fin m, ((if (pairs p).1 = v then (1 : K) else 0) -
                     (if (pairs p).2 = v then (1 : K) else 0)) * lam p) =
        (if v = 0 then 1 else 0) - (if v = Fin.last (N + 1) then 1 else 0))
    (hgram : ∀ a c : Fin (N + 2),
      2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0) +
        (∑ p : Fin m, lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) =
      w a * w c)
    (f : (Fin d → K) → K) (g : (Fin d → K) → (Fin d → K))
    (hsmooth : IsOneSmoothConvex f g)
    (xStar x0 : Fin d → K) (hgStar : g xStar = 0) :
    f (gdIter g x0 h (Fin.last N)) - f xStar ≤
      Cstar * normSq (fun r => x0 r - xStar r) := by
  let z := pepNode g xStar x0 h
  let b := pepBasis g xStar x0 h
  have hQ_nonneg :
      (0 : K) ≤ ∑ p : Fin m, lam p * (
        f (z (pairs p).1) - f (z (pairs p).2) -
        dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) -
        (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r)) := by
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (hlam_nonneg p) (hsmooth (z (pairs p).1) (z (pairs p).2))
  have hf_sum :
      (∑ p : Fin m, lam p * (f (z (pairs p).1) - f (z (pairs p).2))) =
        f xStar - f (gdIter g x0 h (Fin.last N)) := by
    have hrewrite :
        (∑ p : Fin m, lam p * (f (z (pairs p).1) - f (z (pairs p).2))) =
        ∑ v : Fin (N + 2), f (z v) *
          (∑ p : Fin m, ((if (pairs p).1 = v then (1 : K) else 0) -
                         (if (pairs p).2 = v then (1 : K) else 0)) * lam p) := by
      calc
        (∑ p : Fin m, lam p * (f (z (pairs p).1) - f (z (pairs p).2)))
          = ∑ p : Fin m, ∑ v : Fin (N + 2),
              f (z v) * (((if (pairs p).1 = v then (1 : K) else 0) -
                          (if (pairs p).2 = v then (1 : K) else 0)) * lam p) := by
              apply Finset.sum_congr rfl
              intro p _
              have h1 : ∑ v : Fin (N + 2), f (z v) * ((if (pairs p).1 = v then (1 : K) else 0) * lam p) =
                  lam p * f (z (pairs p).1) := by
                have : (fun v : Fin (N + 2) => f (z v) * ((if (pairs p).1 = v then (1 : K) else 0) * lam p)) =
                    (fun v : Fin (N + 2) => if v = (pairs p).1 then lam p * f (z v) else 0) := by
                  ext v
                  by_cases hv : v = (pairs p).1
                  · subst hv; simp; ring
                  · have hv' : (pairs p).1 ≠ v := fun h => hv h.symm
                    simp [hv, hv']
                rw [this]; simp
              have h2 : ∑ v : Fin (N + 2), f (z v) * ((if (pairs p).2 = v then (1 : K) else 0) * lam p) =
                  lam p * f (z (pairs p).2) := by
                have : (fun v : Fin (N + 2) => f (z v) * ((if (pairs p).2 = v then (1 : K) else 0) * lam p)) =
                    (fun v : Fin (N + 2) => if v = (pairs p).2 then lam p * f (z v) else 0) := by
                  ext v
                  by_cases hv : v = (pairs p).2
                  · subst hv; simp; ring
                  · have hv' : (pairs p).2 ≠ v := fun h => hv h.symm
                    simp [hv, hv']
                rw [this]; simp
              have hdiff :
                  (∑ v : Fin (N + 2),
                    f (z v) * (((if (pairs p).1 = v then (1 : K) else 0) -
                                (if (pairs p).2 = v then (1 : K) else 0)) * lam p)) =
                  (∑ v : Fin (N + 2), f (z v) * ((if (pairs p).1 = v then (1 : K) else 0) * lam p)) -
                  (∑ v : Fin (N + 2), f (z v) * ((if (pairs p).2 = v then (1 : K) else 0) * lam p)) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro v _; ring
              rw [hdiff, h1, h2]; ring
        _ = ∑ v : Fin (N + 2), ∑ p : Fin m,
              f (z v) * (((if (pairs p).1 = v then (1 : K) else 0) -
                          (if (pairs p).2 = v then (1 : K) else 0)) * lam p) :=
              Finset.sum_comm
        _ = ∑ v : Fin (N + 2), f (z v) *
              (∑ p : Fin m, ((if (pairs p).1 = v then (1 : K) else 0) -
                             (if (pairs p).2 = v then (1 : K) else 0)) * lam p) := by
              apply Finset.sum_congr rfl; intro v _; rw [Finset.mul_sum]
    rw [hrewrite]
    have hflow_sub :
        (∑ v : Fin (N + 2), f (z v) *
          (∑ p : Fin m, ((if (pairs p).1 = v then (1 : K) else 0) -
                         (if (pairs p).2 = v then (1 : K) else 0)) * lam p)) =
        (∑ v : Fin (N + 2), if v = 0 then f (z v) else 0) -
        (∑ v : Fin (N + 2), if v = Fin.last (N + 1) then f (z v) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [hflow v]
      by_cases hv0 : v = 0 <;> by_cases hvl : v = Fin.last (N + 1) <;> simp [hv0, hvl]
    rw [hflow_sub]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hz0 : z 0 = xStar := rfl
    have hzN : z (Fin.last (N + 1)) = gdIter g x0 h (Fin.last N) := by
      unfold z pepNode
      have hlast : Fin.last (N + 1) = (Fin.last N).succ := by ext; rfl
      rw [hlast, Fin.cases_succ]
    rw [hz0, hzN]
  have hM_sum :
      (∑ p : Fin m, lam p * (
        dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) +
        (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r))) =
      (1 / 2 : K) * normSq (linComb w b) - Cstar * normSq (fun r => x0 r - xStar r) := by
    have hp :
        (∑ p : Fin m, lam p * (
          dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) +
          (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r))) =
        (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          (∑ p : Fin m, lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
      calc
        (∑ p : Fin m, lam p * (
          dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) +
          (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r)))
          = ∑ p : Fin m, (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
              (lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [pep_pair_quadForm g xStar x0 h hgStar (pairs p).1 (pairs p).2]
              rw [← mul_assoc, mul_comm (lam p) (1 / 2 : K), mul_assoc]
              congr 1
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
        _ = (1 / 2 : K) * ∑ p : Fin m, ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
              (lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
              rw [Finset.mul_sum]
        _ = (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ p : Fin m, ∑ c : Fin (N + 2),
              (lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
              rw [Finset.sum_comm]
        _ = (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ c : Fin (N + 2), ∑ p : Fin m,
              (lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
              congr 1; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = (1 / 2 : K) * ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
              (∑ p : Fin m, lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) := by
              congr 1; apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
    rw [hp]
    have hsub_gram :
        ∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          (∑ p : Fin m, lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) * dot (b a) (b c) =
        (∑ a : Fin (N + 2), ∑ c : Fin (N + 2), (w a * w c) * dot (b a) (b c)) -
        (∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          (2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0)) * dot (b a) (b c)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro c _
      have hg_ac := hgram a c
      have hdiff_ac : (∑ p : Fin m, lam p * pepTwoM h (pairs p).1 (pairs p).2 a c) =
          w a * w c - 2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0) := by linarith
      rw [hdiff_ac]; ring
    rw [hsub_gram, ← normSq_linComb]
    have hb00 :
        (∑ a : Fin (N + 2), ∑ c : Fin (N + 2),
          (2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0)) * dot (b a) (b c)) =
        2 * Cstar * normSq (fun r => x0 r - xStar r) := by
      have h1 :
          (fun a : Fin (N + 2) => ∑ c : Fin (N + 2),
            (2 * Cstar * (if a = 0 ∧ c = 0 then (1 : K) else 0)) * dot (b a) (b c)) =
          (fun a : Fin (N + 2) => if a = 0 then 2 * Cstar * dot (b 0) (b 0) else 0) := by
        ext a
        by_cases ha : a = 0
        · subst ha
          have hc :
              (fun c : Fin (N + 2) => (2 * Cstar * (if (0 : Fin (N + 2)) = 0 ∧ c = 0 then (1 : K) else 0)) * dot (b 0) (b c)) =
              (fun c : Fin (N + 2) => if c = 0 then 2 * Cstar * dot (b 0) (b 0) else 0) := by
            ext c; by_cases hc0 : c = 0 <;> simp [hc0]
          rw [hc]; simp
        · simp [ha]
      rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    rw [hb00]; ring
  have hcomb :
      (∑ p : Fin m, lam p * (
        f (z (pairs p).1) - f (z (pairs p).2) -
        dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) -
        (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r))) =
      (∑ p : Fin m, lam p * (f (z (pairs p).1) - f (z (pairs p).2))) -
      (∑ p : Fin m, lam p * (
        dot (g (z (pairs p).2)) (fun r => z (pairs p).1 r - z (pairs p).2 r) +
        (1 / 2 : K) * normSq (fun r => g (z (pairs p).1) r - g (z (pairs p).2) r))) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro p _; ring
  rw [hcomb, hf_sum, hM_sum] at hQ_nonneg
  have hw_nonneg : (0 : K) ≤ normSq (linComb w b) := normSq_nonneg (linComb w b)
  linarith

/-! ## Elementary 1D Cocoercivity Consequences & Reflection Symmetry -/

/-- For any 1D `IsOneSmoothConvex` pair `(f, g)` and points `a, b` with `a 0 ≤ b 0`:
    `0 ≤ g b 0 - g a 0 ≤ b 0 - a 0`, plus both directional function-value bounds. -/
theorem oneSmooth_1d_adjacent_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) (a b : Fin 1 → K) (hab : a 0 ≤ b 0) :
    0 ≤ g b 0 - g a 0 ∧
    0 ≤ (b 0 - a 0) - (g b 0 - g a 0) ∧
    f b - f a ≤ g b 0 * (b 0 - a 0) - (1 / 2 : K) * (g b 0 - g a 0) ^ 2 ∧
    f a - f b ≤ -g a 0 * (b 0 - a 0) - (1 / 2 : K) * (g b 0 - g a 0) ^ 2 := by
  have h1 := hsmooth b a
  have h2 := hsmooth a b
  unfold normSq dot at h1 h2
  simp only [Fin.sum_univ_one] at h1 h2
  have hprod : 0 ≤ (g b 0 - g a 0) * ((b 0 - a 0) - (g b 0 - g a 0)) := by nlinarith
  have hdg_nonneg : 0 ≤ g b 0 - g a 0 := by
    by_contra hlt
    have hlt' : g b 0 - g a 0 < 0 := not_le.mp hlt
    have hpos : 0 < (b 0 - a 0) - (g b 0 - g a 0) := by linarith
    have hneg : (g b 0 - g a 0) * ((b 0 - a 0) - (g b 0 - g a 0)) < 0 :=
      mul_neg_of_neg_of_pos hlt' hpos
    linarith
  have hdg_le_dx : 0 ≤ (b 0 - a 0) - (g b 0 - g a 0) := by
    by_contra hlt
    have hlt' : (b 0 - a 0) - (g b 0 - g a 0) < 0 := not_le.mp hlt
    have hpos : 0 < g b 0 - g a 0 := by linarith
    have hneg : (g b 0 - g a 0) * ((b 0 - a 0) - (g b 0 - g a 0)) < 0 :=
      mul_neg_of_pos_of_neg hpos hlt'
    linarith
  refine ⟨hdg_nonneg, hdg_le_dx, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Reflection `x ↦ -x` preserves `IsOneSmoothConvex` on `Fin 1 → K`. -/
theorem oneSmooth_reflect_1d {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : (Fin 1 → K) → K) (g : (Fin 1 → K) → (Fin 1 → K))
    (hsmooth : IsOneSmoothConvex f g) :
    IsOneSmoothConvex (fun x => f (fun r => -x r)) (fun x r => -g (fun s => -x s) r) := by
  intro x y
  have h := hsmooth (fun r => -x r) (fun r => -y r)
  unfold normSq dot at h ⊢
  simp only [Fin.sum_univ_one] at h ⊢
  nlinarith

lemma gdIter_reflect_1d {K : Type*} [CommRing K] {N : Nat}
    (g : (Fin 1 → K) → (Fin 1 → K)) (x0 : Fin 1 → K) (h : Fin N → K) (k : Fin (N + 1)) :
    gdIter (fun x r => -g (fun s => -x s) r) (fun r => -x0 r) h k =
      fun r => -(gdIter g x0 h k r) := by
  induction k using Fin.induction with
  | zero => rfl
  | succ m ih =>
      ext r
      rw [gdIter_succ, gdIter_succ, ih]
      have hneg : (fun s => - -(gdIter g x0 h m.castSucc s)) = gdIter g x0 h m.castSucc := by
        ext s; exact neg_neg _
      rw [hneg]
      ring

/-- If `x0 = xStar` and `g xStar = 0`, gradient descent stays at `xStar`. -/
lemma gdIter_const_of_eq_xStar {K : Type*} [Ring K] {d N : Nat}
    (g : (Fin d → K) → (Fin d → K)) (xStar : Fin d → K) (hgStar : g xStar = 0)
    (h : Fin N → K) (k : Fin (N + 1)) :
    gdIter g xStar h k = xStar := by
  induction k using Fin.induction with
  | zero => rfl
  | succ m ih =>
      ext r
      rw [gdIter_succ, ih, hgStar]
      simp

end ObsfN4Global
