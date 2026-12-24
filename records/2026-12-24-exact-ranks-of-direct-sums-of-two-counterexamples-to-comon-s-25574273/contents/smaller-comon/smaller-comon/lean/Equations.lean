import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial obstruction for two grids meeting in a plane

The main assertion concerns an explicit system of field equations. Its translation
from cubic tensors and its application to their rank are separate arguments.
-/

namespace TwoGrids

variable {K : Type*} [Field K]

/-- Value of the test for the common coordinate on a cube. -/
def center (A B D W S X Y : K) : K :=
  4 * D * (D ^ 2 + 3 * A ^ 2 + 3 * B ^ 2) - 2 * W * (D ^ 2 + A ^ 2 + B ^ 2) +
    (W - 2 * D) * S - 2 * A * X - 2 * B * Y

/-- Value of the test for one private coordinate on a cube. -/
def axis (A B D W S X : K) : K :=
  4 * A * (A ^ 2 + 3 * B ^ 2 + 3 * D ^ 2 - D * W) - 2 * A * S + (W - 2 * D) * X

/-- The two mixed conditions for one pair of lateral coordinates. -/
def side (A B D W G H Y : K) : Prop :=
  G * (2 * B * (W - 2 * D - 2 * A) - Y) = 0 ∧
    H * (2 * B * (W - 2 * D + 2 * A) - Y) = 0

private lemma four_ne (h₂ : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero h₂ h₂

private lemma nonzero {A B D W G H S Y : K}
    (h₁ : axis A B D W S (G ^ 2 - H ^ 2) ≠ 0) (h₂ : axis B A D W S Y ≠ 0)
    (e : 4 * A * B * D = B * (G ^ 2 - H ^ 2) + A * Y)
    (g : side A B D W G H Y) : A ≠ 0 := by
  rintro rfl
  have x : G ^ 2 - H ^ 2 ≠ 0 := by
    intro h
    exact h₁ (by simp [axis, h])
  have b : B = 0 := (mul_eq_zero_iff_right x).mp (by simpa using e.symm)
  subst B
  have y : Y ≠ 0 := by
    intro h
    exact h₂ (by simp [axis, h])
  have ng := neg_ne_zero.mpr y
  have g₀ : G = 0 := (mul_eq_zero_iff_right ng).mp (by simpa using g.1)
  have h₀ : H = 0 := (mul_eq_zero_iff_right ng).mp (by simpa using g.2)
  exact x (by simp [g₀, h₀])

private lemma activate {A B D G H Y : K} (h₂ : (2 : K) ≠ 0)
    (a : A ≠ 0) (b : B ≠ 0) (h : side A B D (4 * D) G H Y) :
    (G = 0 ∧ H = 0) ∨ ∃ s : K, s ^ 2 = 1 ∧
      Y = 4 * B * (D - s * A) ∧ G ^ 2 + H ^ 2 = s * (G ^ 2 - H ^ 2) := by
  by_cases g : G = 0
  · by_cases t : H = 0
    · exact Or.inl ⟨g, t⟩
    have e := (mul_eq_zero_iff_left t).mp h.2
    exact Or.inr ⟨-1, by ring, by linear_combination -e, by rw [g]; ring⟩
  have e := (mul_eq_zero_iff_left g).mp h.1
  have t : H = 0 := by
    by_contra hn
    have f := (mul_eq_zero_iff_left hn).mp h.2
    have z := mul_ne_zero (mul_ne_zero h₂ (four_ne h₂)) (mul_ne_zero a b)
    exact z (by linear_combination f - e)
  exact Or.inr ⟨1, by ring, by linear_combination -e, by rw [t]; ring⟩

private lemma one_active {A B D S X s : K} (h₂ : (2 : K) ≠ 0) (b : B ≠ 0)
    (e : 4 * A * B * D = B * X) (s₂ : s ^ 2 = 1)
    (y : 0 = 4 * B * (D - s * A)) (t : S = s * X) :
    axis A B D (4 * D) S X ^ 2 = 9 * center A B D (4 * D) S X 0 ^ 2 := by
  have d := sub_eq_zero.mp ((mul_eq_zero_iff_left (mul_ne_zero (four_ne h₂) b)).mp y.symm)
  have x : X = 4 * A * D := mul_left_cancel₀ b (by linear_combination -e)
  have ax : axis A B D (4 * D) S X = 12 * A * B ^ 2 := by
    rw [axis, t, x, d]
    linear_combination -4 * A ^ 3 * s₂
  have ct : center A B D (4 * D) S X 0 = 4 * s * A * B ^ 2 := by
    rw [center, t, x, d]
    linear_combination 4 * s * A ^ 3 * s₂
  rw [ax, ct]
  linear_combination -144 * A ^ 2 * B ^ 4 * s₂

private lemma both_active {A B D S X Y s t : K} (h₂ : (2 : K) ≠ 0) (a : A ≠ 0)
    (b : B ≠ 0) (e : 4 * A * B * D = B * X + A * Y)
    (s₂ : s ^ 2 = 1) (t₂ : t ^ 2 = 1) (y : Y = 4 * B * (D - s * A))
    (x : X = 4 * A * (D - t * B)) (h : S = s * X + t * Y) :
    axis A B D (4 * D) S X = 0 := by
  have d : D = s * A + t * B := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (four_ne h₂) a) b)
    linear_combination -e - B * x - A * y
  rw [axis, h, x, y, d]
  linear_combination -4 * A ^ 3 * s₂ - 12 * A * B ^ 2 * t₂


/-- If the six mixed equations vanish and all three pure values are nonzero,
one private value is three times the common one, up to sign. -/
theorem cube_obstruction (h₂ : (2 : K) ≠ 0) (A B D W G H P Q : K)
    (C₀ C₁ C₂ : K) (c₀ : C₀ ≠ 0) (c₁ : C₁ ≠ 0) (c₂ : C₂ ≠ 0)
    (e₀ : center A B D W (G ^ 2 + H ^ 2 + (P ^ 2 + Q ^ 2))
      (G ^ 2 - H ^ 2) (P ^ 2 - Q ^ 2) = C₀)
    (e₁ : axis A B D W (G ^ 2 + H ^ 2 + (P ^ 2 + Q ^ 2)) (G ^ 2 - H ^ 2) = C₁)
    (e₂ : axis B A D W (G ^ 2 + H ^ 2 + (P ^ 2 + Q ^ 2)) (P ^ 2 - Q ^ 2) = C₂)
    (m : 4 * A * B * D = B * (G ^ 2 - H ^ 2) + A * (P ^ 2 - Q ^ 2))
    (n : W * A * B = B * (G ^ 2 - H ^ 2) + A * (P ^ 2 - Q ^ 2))
    (u : side A B D W G H (P ^ 2 - Q ^ 2)) (v : side B A D W P Q (G ^ 2 - H ^ 2)) :
    C₁ ^ 2 = 9 * C₀ ^ 2 ∨ C₂ ^ 2 = 9 * C₀ ^ 2 := by
  have mr : 4 * B * A * D = A * (P ^ 2 - Q ^ 2) + B * (G ^ 2 - H ^ 2) := by
    linear_combination m
  subst C₀ C₁ C₂
  have a := nonzero c₁ c₂ m u
  have b := nonzero c₂ c₁ mr v
  have w : W = 4 * D := mul_left_cancel₀ (mul_ne_zero a b) (by linear_combination n - m)
  subst W
  rcases activate h₂ a b u with ⟨g, h⟩ | ⟨s, s₂, y, sh⟩
  · rcases activate h₂ b a v with ⟨p, q⟩ | ⟨t, t₂, x, th⟩
    · have d : D = 0 := by
        apply (mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero (four_ne h₂) a) b)).mp
        simpa [g, h, p, q] using m
      exact (c₀ (by simp [center, g, h, p, q, d])).elim
    · right
      have z : G ^ 2 - H ^ 2 = 0 := by simp [g, h]
      rw [z, mul_zero, add_zero] at mr
      rw [z] at x
      have k := one_active h₂ a mr t₂ x th
      have e : center A B D (4 * D) (G ^ 2 + H ^ 2 + (P ^ 2 + Q ^ 2))
          (G ^ 2 - H ^ 2) (P ^ 2 - Q ^ 2) =
          center B A D (4 * D) (P ^ 2 + Q ^ 2) (P ^ 2 - Q ^ 2) 0 := by
        rw [center, center, g, h]
        ring
      rw [e]
      simpa [g, h] using k
  · rcases activate h₂ b a v with ⟨p, q⟩ | ⟨t, t₂, x, th⟩
    · left
      have z : P ^ 2 - Q ^ 2 = 0 := by simp [p, q]
      rw [z, mul_zero, add_zero] at m
      rw [z] at y
      simpa [p, q] using one_active h₂ b m s₂ y sh
    · exact (c₁ (both_active h₂ a b m s₂ t₂ y x (congrArg₂ (· + ·) sh th))).elim

#print axioms cube_obstruction

end TwoGrids
