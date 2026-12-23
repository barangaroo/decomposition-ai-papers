import TensorFit.TwoRoots

/-!
# The three almost-sure exact lengths

For every fixed countable field K, over the original entry field K(T)
the length is 2r-1. Allowing all real radicals changes this only at
r=2, where the length becomes two. Over ℝ it is r.
-/

noncomputable section
namespace TensorFit
open Matrix Four Lower MeasureTheory Symmetry

namespace Radical

variable {n r : ℕ}

def minimum (r : ℕ) := if r = 2 then 2 else 2 * r - 1

theorem pair (K : Subfield ℝ) (hn : max 2 2 ≤ n) (base : Draw (Fin n) (Fin 2))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, IsLeast (lengths (closure (generated K (Start.tensor w)))
      (Start.tensor w)) 2 := by
  obtain ⟨S⟩ := exists_start hn
  have minors := (smoothed_ac base hv).ae_le (ae_all_iff.mpr (ae_trim S))
  have ht (j) : 0 < (standard (by decide : 0 < 2)).t j := by simp only [standard]; positivity
  filter_upwards [minors, S.regular _ ht base hv, real_lower (by decide) hn base hv]
    with w h g low
  refine ⟨Two.two (g := S.g) (h := S.h) S.idx (h 0) (h 1) g.2.2.hu g.2.2.hd
    (over_generated (Start.tensor w) K), ?_⟩
  rintro k ⟨X, Y, Z, _, _, _, he⟩
  exact low k X Y Z he

theorem rank (K : Subfield ℝ) [Countable K] (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, IsLeast (lengths (closure (generated K (Start.tensor w)))
      (Start.tensor w)) (minimum r) := by
  by_cases h₂ : r = 2
  · subst r
    exact pair K hn base hv
  rw [minimum, ite_eq_right h₂]
  by_cases h₁ : r = 1
  · subst r
    filter_upwards [optimum K hr hn base hv, real_lower hr hn base hv] with w h low
    refine ⟨lift_length (subset _) h.1.1, ?_⟩
    rintro k ⟨X, Y, Z, _, _, _, he⟩
    exact low k X Y Z he
  exact sharp K (by omega) hn base hv

end Radical

variable {n r : ℕ}

/-- Simultaneous classification of three coefficient conventions. -/
theorem classification (K : Subfield ℝ) [Countable K] (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v,
      let T := Start.tensor w
      let L := generated K T
      IsLeast (lengths L T) (2 * r - 1) ∧
      IsLeast (lengths (Radical.closure L) T) (if r = 2 then 2 else 2 * r - 1) ∧
      IsLeast (lengths ⊤ T) r := by
  filter_upwards [optimum K hr hn base hv, Radical.rank K hr hn base hv,
    real_rank hr hn base hv] with w f g h
  exact ⟨f.1, g, h⟩

end TensorFit
