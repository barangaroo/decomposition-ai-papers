import Grids

/-!
# The obstruction in tensor coordinates

This file deals with the local tests in the paper. In particular, the correction
may include any number of terms on any of the seventeen grid lines.
-/

namespace TwoGrids

variable {K : Type*} [Field K]

private lemma four_ne_zero (two : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero two two

/-- A congruent cube forces one of the two exceptional coefficient ratios. -/
theorem ratios_of_cube (two : (2 : K) ≠ 0) {c₀ c₁ c₂ : K}
    (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (x : Vec K) (l : List (Label × Vec K × K))
    (e : cube x = purePart c₀ c₁ c₂ + correction l) :
    c₁ ^ 2 = 9 * c₀ ^ 2 ∨ c₂ ^ 2 = 9 * c₀ ^ 2 := by
  have four := four_ne_zero two
  have obs := cube_obstruction two (x .a) (x .b) (x .d) (x .w) (x .g) (x .h) (x .p) (x .q)
    (4 * c₀) (4 * c₁) (4 * c₂) (mul_ne_zero four h₀) (mul_ne_zero four h₁)
    (mul_ne_zero four h₂)
  have test := probe_class e
  suffices (4 * c₁) ^ 2 = 9 * (4 * c₀) ^ 2 ∨ (4 * c₂) ^ 2 = 9 * (4 * c₀) ^ 2 by
    rcases this with h | h
    · left
      apply mul_left_cancel₀ (mul_ne_zero four four)
      linear_combination h
    · right
      apply mul_left_cancel₀ (mul_ne_zero four four)
      linear_combination h
  apply obs
  · rw [← show probe (cube x) .central = 4 * c₀ from test .central]
    simp only [probe, cube, center]
    ring
  · rw [← show probe (cube x) .left = 4 * c₁ from test .left]
    simp only [probe, cube, axis]
    ring
  · rw [← show probe (cube x) .right = 4 * c₂ from test .right]
    simp only [probe, cube, axis]
    ring
  · have g := test .mixD
    simp only [probe, cube, values] at g
    linear_combination g
  · have g := test .mixW
    simp only [probe, cube, values] at g
    linear_combination g
  · constructor
    · have g := test .mixG
      simp only [probe, cube, values] at g
      linear_combination g
    · have g := test .mixH
      simp only [probe, cube, values] at g
      linear_combination g
  · constructor
    · have g := test .mixP
      simp only [probe, cube, values] at g
      linear_combination g
    · have g := test .mixQ
      simp only [probe, cube, values] at g
      linear_combination g

/-- The sum d³+a³+b³ cannot become a cube by adding grid corrections. -/
theorem no_cube (two : (2 : K) ≠ 0) (x : Vec K) (l : List (Label × Vec K × K)) :
    cube x ≠ purePart 1 1 1 + correction l := by
  intro e
  have ne : (1 : K) ^ 2 ≠ 9 * 1 ^ 2 := by
    intro h
    exact mul_ne_zero two (four_ne_zero two) (by linear_combination -h)
  exact (ratios_of_cube two one_ne_zero one_ne_zero one_ne_zero x l e).elim ne ne

#print axioms ratios_of_cube
#print axioms no_cube

end TwoGrids
