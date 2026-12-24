import Grids

/-!
# Excluding a grid direction times a square

Each proof uses a polynomial identity in the entries of the tensor. The two
private tests have product zero if all mixed tests vanish.
-/

namespace TwoGrids

variable {K : Type*} [Field K]

set_option maxHeartbeats 2200000 in
private lemma vanish (j : Label) (x : Vec K) (c₀ c₁ c₂ : K)
    (e : ∀ i : Test, probe (adjoin (grid j) x) i = values c₀ c₁ c₂ i) :
    (4 * c₁) * (4 * c₂) = 0 := by
  rw [← show probe (adjoin (grid j) x) .left = 4 * c₁ from e .left,
    ← show probe (adjoin (grid j) x) .right = 4 * c₂ from e .right]
  cases j with
  | a11 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d - x .g - x .h - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | a12 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d - x .g + x .h - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | a13 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixG
    have t := e .left
    rw [show probe (adjoin (grid .a13) x) .left = 4 * c₁ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₁) * (-2 * d + 4 * w - 2 * v)
  | a21 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d + x .g - x .h - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | a22 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d + x .g + x .h - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | a23 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixG
    have t := e .left
    rw [show probe (adjoin (grid .a23) x) .left = 4 * c₁ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₁) * (-2 * d + 4 * w + 2 * v)
  | a31 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixH
    have t := e .left
    rw [show probe (adjoin (grid .a31) x) .left = 4 * c₁ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₁) * (2 * d - 4 * w - 2 * v)
  | a32 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixH
    have t := e .left
    rw [show probe (adjoin (grid .a32) x) .left = 4 * c₁ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₁) * (2 * d - 4 * w + 2 * v)
  | corner =>
    have w := e .mixW
    have g := e .mixG
    have h := e .mixH
    have p := e .mixP
    have q := e .mixQ
    have gp := e .gp
    have gq := e .gq
    have hp := e .hp
    have hq := e .hq
    simp only [probe, adjoin, grid, vec, values] at w g h p q gp gq hp hq ⊢
    linear_combination 64 * x .d ^ 2 * w -
      8 * x .d * (x .g * g - x .h * h + x .p * p - x .q * q) +
      4 * (x .g * x .p * gp - x .g * x .q * gq - x .h * x .p * hp + x .h * x .q * hq)
  | b11 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d - x .p - x .q - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | b12 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d - x .p + x .q - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | b13 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixP
    have t := e .right
    rw [show probe (adjoin (grid .b13) x) .right = 4 * c₂ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₂) * (-2 * d + 4 * w - 2 * v)
  | b21 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d + x .p - x .q - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | b22 =>
    have d := e .mixD
    have w := e .mixW
    let t := 4 * x .d + x .p + x .q - x .w
    simp only [probe, adjoin, grid, vec, values] at d w ⊢
    linear_combination (norm := (dsimp only [t]; ring)) 16 * t ^ 2 * (d - w) +
      8 * (x .w - 2 * x .d) * t * (d - 2 * w)
  | b23 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixP
    have t := e .right
    rw [show probe (adjoin (grid .b23) x) .right = 4 * c₂ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₂) * (-2 * d + 4 * w + 2 * v)
  | b31 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixQ
    have t := e .right
    rw [show probe (adjoin (grid .b31) x) .right = 4 * c₂ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₂) * (2 * d - 4 * w - 2 * v)
  | b32 =>
    have d := e .mixD
    have w := e .mixW
    have v := e .mixQ
    have t := e .right
    rw [show probe (adjoin (grid .b32) x) .right = 4 * c₂ from t]
    simp only [probe, adjoin, grid, vec, values] at d w v ⊢
    linear_combination (4 * c₂) * (2 * d - 4 * w + 2 * v)

/-- No product of a specified grid direction and a square, with the three
placements summed, represents a class with both private coefficients nonzero. -/
theorem no_grid_square_product (two : (2 : K) ≠ 0) {c₀ c₁ c₂ : K}
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (j : Label) (x : Vec K) (l : List (Label × Vec K × K)) :
    adjoin (grid j) x ≠ purePart c₀ c₁ c₂ + correction l := by
  intro e
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero two two
  exact mul_ne_zero (mul_ne_zero four h₁) (mul_ne_zero four h₂)
    (vanish j x c₀ c₁ c₂ (probe_class e))

#print axioms no_grid_square_product

end TwoGrids
