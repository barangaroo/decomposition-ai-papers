import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A generic nonvanishing test

Use a line through a single successful input. A rational expression
nonzero there has only finitely many exceptional parameters on each line.
Fubini and a nonsingular dilation give simultaneous almost-everywhere tests.
-/

namespace TensorFit
open MeasureTheory Filter Polynomial

/-- A measurable expression rational on lines through z with denominators valid at z. -/
structure OnLines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (z : E) (f : E → ℝ) : Prop where
  meas : Measurable f
  line : ∀ y : E, ∃ p q : ℝ[X], eval 0 q ≠ 0 ∧
    ∀ t : ℝ, eval t q ≠ 0 → f (z + t • y) = eval t p / eval t q

namespace OnLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {z : E} {f g : E → ℝ}

lemma const (c : ℝ) : OnLines z (fun _ ↦ c) := by
  refine ⟨measurable_const, fun _ ↦ ⟨C c, 1, ?_, ?_⟩⟩ <;> simp

lemma add (hf : OnLines z f) (hg : OnLines z g) :
    OnLines z (fun x ↦ f x + g x) := by
  refine ⟨hf.meas.add hg.meas, fun y ↦ ?_⟩
  obtain ⟨p, q, hq, hp⟩ := hf.line y
  obtain ⟨r, s, hs, hr⟩ := hg.line y
  refine ⟨p * s + r * q, q * s, by rw [eval_mul]; exact mul_ne_zero hq hs, fun t ht ↦ ?_⟩
  rw [eval_mul] at ht
  obtain ⟨hq', hs'⟩ := mul_ne_zero_iff.mp ht
  rw [hp t hq', hr t hs', eval_add, eval_mul, eval_mul, eval_mul]
  field_simp

lemma mul (hf : OnLines z f) (hg : OnLines z g) :
    OnLines z (fun x ↦ f x * g x) := by
  refine ⟨hf.meas.mul hg.meas, fun y ↦ ?_⟩
  obtain ⟨p, q, hq, hp⟩ := hf.line y
  obtain ⟨r, s, hs, hr⟩ := hg.line y
  refine ⟨p * r, q * s, by rw [eval_mul]; exact mul_ne_zero hq hs, fun t ht ↦ ?_⟩
  rw [eval_mul] at ht
  obtain ⟨hq', hs'⟩ := mul_ne_zero_iff.mp ht
  rw [hp t hq', hr t hs', eval_mul, eval_mul, div_mul_div_comm]

lemma sub (hf : OnLines z f) (hg : OnLines z g) :
    OnLines z (fun x ↦ f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma inv (hf : OnLines z f) (hz : f z ≠ 0) : OnLines z (fun x ↦ (f x)⁻¹) := by
  refine ⟨hf.meas.inv, fun y ↦ ?_⟩
  obtain ⟨p, q, hq, hp⟩ := hf.line y
  have hn : eval 0 p ≠ 0 := by
    intro h
    apply hz
    simpa [h] using hp 0 hq
  refine ⟨q * q, p * q, by rw [eval_mul]; exact mul_ne_zero hn hq, fun t ht ↦ ?_⟩
  rw [eval_mul] at ht
  obtain ⟨hp', hq'⟩ := mul_ne_zero_iff.mp ht
  rw [hp t hq', eval_mul, eval_mul]
  field_simp

lemma sum {ι : Type*} (s : Finset ι) {F : E → ι → ℝ}
    (h : ∀ i, OnLines z (fun x ↦ F x i)) : OnLines z (fun x ↦ ∑ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (z := z) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma prod {ι : Type*} (s : Finset ι) {F : E → ι → ℝ}
    (h : ∀ i, OnLines z (fun x ↦ F x i)) : OnLines z (fun x ↦ ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (z := z) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma along (hf : OnLines z f) (hz : f z ≠ 0) (y : E) :
    ∀ᵐ t : ℝ, f (z + t • y) ≠ 0 := by
  obtain ⟨p, q, hq, hp⟩ := hf.line y
  have hn : p ≠ 0 := by
    intro h
    apply hz
    simpa [h] using hp 0 hq
  have hq' : q ≠ 0 := by
    intro h
    exact hq (by rw [h, eval_zero])
  have good : ∀ᵐ t : ℝ, ¬ (p * q).IsRoot t := by
    rw [ae_iff]
    simp only [not_not]
    exact (finite_setOfPred_isRoot (mul_ne_zero hn hq')).measure_zero _
  filter_upwards [good] with t ht
  change eval t (p * q) ≠ 0 at ht
  rw [eval_mul] at ht
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ht
  rw [hp t h₂]
  exact div_ne_zero h₁ h₂

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- A successful nonvanishing test at one specialization is valid almost everywhere. -/
theorem ae_ne (hf : OnLines z f) (hz : f z ≠ 0)
    (μ : Measure E) [μ.IsAddHaarMeasure] : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have hmeas : MeasurableSet {p : E × ℝ | f (z + p.2 • p.1) ≠ 0} := by
    have h : Measurable fun p : E × ℝ ↦ f (z + p.2 • p.1) :=
      hf.meas.comp (by fun_prop : Measurable fun p : E × ℝ ↦ z + p.2 • p.1)
    exact (h (measurableSet_singleton 0)).compl
  have ha : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, f (z + t • x) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t ↦ f (z + t • x) ≠ 0) hmeas).mp
      (Eventually.of_forall (hf.along hz))
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t, ht, h⟩ := (hn.and ha).exists
  have h₁ := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht)).ae h
  have h₂ := (quasiMeasurePreserving_add_left μ (-z)).ae h₁
  simpa only [smul_inv_smul₀ ht, add_neg_cancel_left] using h₂

lemma coord {ι : Type*} [Fintype ι] (w : ι → ℝ) (i : ι) :
    OnLines w (fun x ↦ x i) := by
  refine ⟨measurable_pi_apply i, fun y ↦ ⟨C (w i) + X * C (y i), 1, ?_, ?_⟩⟩ <;> simp
  exact fun t ↦ mul_comm t (y i)

end OnLines
end TensorFit
