import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Field

/-!
# Complex sequences along a fixed free ultrafilter

The field of germs lets us distinguish exact cancellation from a cancellation in the
limit. Only the normalization lemma uses compactness. No boundedness of a tensor
decomposition's coefficients will be required.
-/

noncomputable section
open Filter Topology
namespace RankOneAddition

abbrev U : Ultrafilter ℕ := hyperfilter ℕ
abbrev K := Germ (U : Filter ℕ) ℂ

def seq : (ℕ → ℂ) →+* K := Germ.coeRingHom (U : Filter ℕ)

def lift : ℂ →+* K := seq.comp (Pi.constRingHom ℕ ℂ)

/-- Finite limit along the ultrafilter. Germs with no finite limit are allowed. -/
def Red (x : K) (z : ℂ) := x.Tendsto (𝓝 z)

namespace Red

variable {x y : K} {z w : ℂ}

theorem unique (h : Red x z) (g : Red x w) : z = w := by
  induction x using Germ.inductionOn with
  | h f => exact tendsto_nhds_unique (Germ.coe_tendsto.mp h) (Germ.coe_tendsto.mp g)

theorem const (z : ℂ) : Red (lift z) z := Germ.coe_tendsto.mpr tendsto_const_nhds

theorem zero : Red 0 0 := by simpa using const 0

theorem one : Red 1 1 := by simpa using const 1

theorem ne (h : Red x z) (hz : z ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hz (h.unique zero)

theorem add (h : Red x z) (g : Red y w) : Red (x+y) (z+w) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g' => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp h).add (Germ.coe_tendsto.mp g))

theorem sub (h : Red x z) (g : Red y w) : Red (x-y) (z-w) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g' => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp h).sub (Germ.coe_tendsto.mp g))

theorem mul (h : Red x z) (g : Red y w) : Red (x*y) (z*w) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g' => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp h).mul (Germ.coe_tendsto.mp g))

theorem div (h : Red x z) (g : Red y w) (hw : w ≠ 0) : Red (x/y) (z/w) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g' => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp h).div (Germ.coe_tendsto.mp g) hw)

theorem sum {ι : Type*} {a : ι → K} {b : ι → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Red (a i) (b i)) : Red (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem total {ι : Type*} [Fintype ι] {a : ι → K} {b : ι → ℂ}
    (h : ∀ i, Red (a i) (b i)) : Red (∑ i, a i) (∑ i, b i) :=
  sum _ fun i _ => h i

theorem has_rep (x : K) : ∃ f, seq f = x := by
  induction x using Germ.inductionOn with
  | h f => exact ⟨f, rfl⟩

theorem bounded_ratio {f g : ℕ → ℂ}
    (h : ∀ᶠ n in (U : Filter ℕ), ‖f n‖ ≤ ‖g n‖) : ∃ z, Red (seq f / seq g) z := by
  have he : Metric.closedBall (0:ℂ) 1 ∈ Ultrafilter.map (f / g) U := by
    change ∀ᶠ n in (U : Filter ℕ), (f / g) n ∈ Metric.closedBall (0:ℂ) 1
    filter_upwards [h] with n hn
    simp only [Metric.mem_closedBall, dist_zero_right, Pi.div_apply, norm_div]
    by_cases hg : g n = 0
    · simp [hg]
    exact (div_le_one (norm_pos_iff.mpr hg)).mpr hn
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds' _ he
  exact ⟨z, Germ.coe_tendsto.mpr (show Tendsto (f / g) U (𝓝 z) from hz)⟩

/-- Divide a nonzero finite family by one of its entries so it has a nonzero limit. -/
theorem normalize {ι : Type*} [Fintype ι] (x : ι → K) (hx : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∃ y : ι → ℂ, y i = 1 ∧ ∀ j, Red (x j / x i) (y j) := by
  classical
  obtain ⟨a, ha⟩ := hx
  let : Nonempty ι := ⟨a⟩
  choose f hf using fun i => has_rep (x i)
  have hm : ∀ᶠ n in (U : Filter ℕ), ∃ i, ∀ j, ‖f j n‖ ≤ ‖f i n‖ := by
    apply Eventually.of_forall
    intro n
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => ‖f i n‖) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hm
  have hxi : x i ≠ 0 := by
    intro h
    apply ha
    rw [← hf a]
    have h0 : ∀ᶠ n in (U : Filter ℕ), f i n = 0 := Germ.coe_eq.mp ((hf i).trans h)
    apply (Germ.coe_eq (l := U) (f := f a) (g := fun _ => 0)).mpr
    filter_upwards [hi, h0] with n hn hz
    simpa [hz] using hn a
  have hfinite (j : ι) : ∃ z, Red (x j / x i) z := by
    rw [← hf j, ← hf i]
    exact bounded_ratio (hi.mono fun n h => h j)
  choose y hy using hfinite
  refine ⟨i, hxi, y, ?_, hy⟩
  have := hy i
  rw [div_self hxi] at this
  exact this.unique one

end Red
end RankOneAddition
