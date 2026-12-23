import TensorFit.MatrixLines

/-!
# From one nonsingular execution to almost every execution
-/

noncomputable section
namespace TensorFit
open Matrix MeasureTheory

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
    {z : E} {H D A : E → Matrix I I ℝ} {v : E → I → ℝ}
    {e : I} {t c b a : ℝ} (μ : Measure E) [μ.IsAddHaarMeasure]

lemma Ready.transfer (h : Ready (H z) (D z) (A z) e t c a (v z))
    (hH : MLines z H) (hD : MLines z D) (hA : MLines z A) (hv : VLines z v) (b : ℝ) :
    (∀ᵐ w ∂μ, Ready (H w) (D w) (A w) e t c a (v w)) ∧
    VLines z (fun w ↦ keep (H w) (D w) (A w) e t c a (v w)) ∧
    MLines z (fun w ↦ mix (H w) (D w) (A w) e c b a (v w)) := by
  have prep := hD.tr.frame c hA h.prior
  have sel := prep.update e hv
  have ext : MLines z (fun w ↦ extra (H w) (D w) (A w) e c a (v w)) :=
    hH.frame a sel h.selected
  have out := (ext.col e).smul t⁻¹
  refine ⟨?_, out, (hD.frame b prep h.prepared).add (ext.update e (VLines.const 0))⟩
  filter_upwards [hA.ae_unit h.prior μ, prep.ae_unit h.prepared μ, sel.ae_unit h.selected μ,
    out.ae_ne h.nonzero μ] with w h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Entries of both slices and frames are rational on the requisite lines. -/
structure SLines (z : E) (S : E → State I ℝ) : Prop where
  g : MLines z (fun w ↦ (S w).G)
  h : MLines z (fun w ↦ (S w).H)
  p : MLines z (fun w ↦ (S w).P)
  q : MLines z (fun w ↦ (S w).Q)

variable {S : E → State I ℝ}

lemma State.Safe.transfer (h : (S z).Safe e t c b a (v z)) (hs : SLines z S) (hv : VLines z v) :
    (∀ᵐ w ∂μ, (S w).Safe e t c b a (v w)) ∧
      SLines z (fun w ↦ (S w).advance e t c b a (v w)) := by
  have d : MLines z (fun w ↦ (S w).D t) := hs.h.sub (hs.g.smul t)
  obtain ⟨h₁, x, p⟩ := h.hL.transfer μ hs.h d hs.p hv b
  obtain ⟨h₂, y, q⟩ := h.hR.transfer μ hs.h.tr d.tr hs.q x b
  have p' := d.tr.frame b p h.p₀
  have q' := d.tr.tr.frame c q h.q₀
  have gx := (hs.g.smul (2 * b * (1 - t) + a)).sub (x.outer hv)
  have gy := (hs.g.tr.smul (2 * b * (1 - t) + a)).sub (y.outer x)
  refine ⟨?_, hs.g.sub ((x.outer y).smul 1), hs.h.sub ((x.outer y).smul t),
    d.frame c p' h.p₁, d.tr.frame c q' h.q₁⟩
  filter_upwards [h₁, h₂, p.ae_unit h.p₀ μ, p'.ae_unit h.p₁ μ,
    q.ae_unit h.q₀ μ, q'.ae_unit h.q₁ μ, hs.g.ae_unit h.base μ,
    gx.ae_unit h.gx μ, gy.ae_unit h.gy μ] with w l r p₀ p₁ q₀ q₁ g x y
  exact ⟨⟨l, r, p₀, p₁, q₀, q₁⟩, g, x, y⟩

/-- A simultaneous conclusion for all rounds, allowing the unused mark vectors to vary. -/
theorem SLines.transfer (hs : SLines z S) {m : ℕ} {t : ℕ → ℝ} {v : E → ℕ → I → ℝ}
    (hv : ∀ i < m, VLines z (fun w ↦ v w i))
    (h : ∀ i < m, ((Plan.mk e c b a t (v z)).run (S z) i).Safe e (t i) c b a (v z i)) :
    ∀ᵐ w ∂μ, ∀ i < m, ((Plan.mk e c b a t (v w)).run (S w) i).Safe e (t i) c b a (v w i) := by
  let R (i : ℕ) (w : E) := (Plan.mk e c b a t (v w)).run (S w) i
  have step (i : ℕ) (hi : i < m) (hR : SLines z (R i)) :
      (∀ᵐ w ∂μ, (R i w).Safe e (t i) c b a (v w i)) ∧ SLines z (R (i + 1)) :=
    (h i hi).transfer μ hR (hv i hi)
  rw [ae_all_iff]
  intro i
  by_cases hi : i < m
  · have hR : SLines z (R i) := by
      induction i with
      | zero => exact hs
      | succ i ih =>
        have lt := Nat.lt_of_succ_lt hi
        exact (step i lt (ih lt)).2
    filter_upwards [(step i hi hR).1] with w hw _
    exact hw
  exact Filter.Eventually.of_forall fun _ h' ↦ (hi h').elim

end TensorFit
