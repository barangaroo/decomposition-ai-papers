import OAI.Combinatorics.Ryser.Construction.GadgetGood
import OAI.Combinatorics.Ryser.Construction.GadgetOriginalDensity
import OAI.Combinatorics.Ryser.LineCover.Main

/-!
# Generalized Power-Map Gadget (`(x, y) ↦ (x^e, y)`)

This module generalizes the cubic coordinate change `(x, y) ↦ (x^3, y)` of
`OAI.Combinatorics.Ryser` to an arbitrary exponent `e ≥ 2` satisfying
`Nat.Coprime e (Fintype.card k - 1)`.

Key consequences:
- Setting `e = 3` recovers a uniform threshold `Q₀(3)` for all odd prime powers `p^a` with
  `p ≢ 1 (mod 3)` (including characteristics `p = 2` and `p = 3`).
- Setting `e = p` (the Frobenius exponent on `GF(p^a)`) satisfies `Nat.Coprime p (p^a - 1)`
  for **every** prime `p ≥ 2` and every `a ≥ 1`, eliminating the congruence restriction
  `p ≢ 1 (mod 3)` completely!
-/

namespace LinearRyser

noncomputable section

open Filter Topology Polynomial
open scoped BigOperators Classical
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.Construction

section Algebra

variable {F : Type*} [Field F]

/-- Generalized power coordinate change `(x, y) ↦ (x^e, y)` on `F²`. -/
def powerMap (e : ℕ) (p : Point F) : Point F := (p.1 ^ e, p.2)

/-- Parametrization `x ↦ (x^e, d * x + z)` of the image of the affine line `y = d * x + z`. -/
def powerPoint (e : ℕ) (d z x : F) : Point F := (x ^ e, d * x + z)

theorem powerPoint_injective (e : ℕ) (d z : F) (hd : d ≠ 0) :
    Function.Injective (powerPoint e d z) := by
  intro x y h
  exact mul_left_cancel₀ hd (add_right_cancel (congrArg Prod.snd h))

variable [instFintypeF : Fintype F]

/-- Raising to the `e`-th power is bijective on a finite field `F` whenever `1 ≤ e` and
`gcd(e, |F| - 1) = 1`. -/
theorem power_bijective {e : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e (Fintype.card F - 1)) :
    Function.Bijective (fun x : F ↦ x ^ e) := by
  classical
  have hU : (Nat.card Fˣ).Coprime e := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    exact hcop.symm
  have hpow : Function.Bijective (fun u : Fˣ ↦ u ^ e) :=
    Nat.Coprime.pow_left_bijective hU
  apply Function.Surjective.bijective_of_finite
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, zero_pow (by omega)⟩
  · obtain ⟨u, hu⟩ := hpow.surjective (Units.mk0 y hy)
    refine ⟨(u : F), ?_⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun v : Fˣ ↦ (v : F)) hu

/-- The coordinate change `powerMap e` is bijective on `F²` whenever `1 ≤ e` and
`gcd(e, |F| - 1) = 1`. -/
theorem powerMap_bijective {e : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e (Fintype.card F - 1)) :
    Function.Bijective (powerMap e : Point F → Point F) := by
  have hc := power_bijective he hcop
  constructor
  · intro p q hpq
    have hx := congrArg (fun r : Point F ↦ r.1) hpq
    have hy := congrArg (fun r : Point F ↦ r.2) hpq
    exact Prod.ext (hc.injective hx) hy
  · rintro ⟨x, y⟩
    obtain ⟨z, hz⟩ := hc.surjective x
    exact ⟨(z, y), Prod.ext hz rfl⟩

variable [instDecidableEqF : DecidableEq F]

/-- Image of the line `y = d * x + z` under `powerMap e`. -/
def powerShape (e : ℕ) (d z : F) : Finset (Point F) :=
  Finset.univ.image (powerPoint e d z)

@[simp] theorem mem_powerShape {e : ℕ} {d z : F} {p : Point F} :
    p ∈ powerShape e d z ↔ ∃ x, powerPoint e d z x = p := by
  simp [powerShape]

theorem powerShape_card (e : ℕ) (d z : F) (hd : d ≠ 0) :
    (powerShape e d z).card = Fintype.card F := by
  rw [powerShape, Finset.card_image_of_injective _ (powerPoint_injective e d z hd),
    Finset.card_univ]

theorem powerShape_eq_image_linePoints (e : ℕ) (d z : F) :
    powerShape e d z = (linePoints (some d, z)).image (powerMap e) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := mem_powerShape.mp hp
    refine Finset.mem_image.mpr ⟨(x, d * x + z), ?_, rfl⟩
    apply (mem_linePoints _ _).mpr
    change d * x + z - d * x = z
    ring
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    refine mem_powerShape.mpr ⟨q.1, ?_⟩
    apply Prod.ext
    · rfl
    · have hq' : q.2 - d * q.1 = z := (mem_linePoints _ _).mp hq
      change d * q.1 + z = q.2
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hq').symm

/-- Polynomial whose roots parametrize the intersection of `powerShape e d z` with `l`. -/
def powerLinePolynomial (e : ℕ) (d z : F) : AffineLine F → F[X]
  | (none, b) => X ^ e - C b
  | (some m, b) => C d * X + C z - C m * X ^ e - C b

omit instFintypeF instDecidableEqF in
theorem eval_powerLinePolynomial_eq_zero_iff (e : ℕ) (d z : F) (l : AffineLine F) (x : F) :
    (powerLinePolynomial e d z l).eval x = 0 ↔ Incidence (powerPoint e d z x) l := by
  obtain ⟨a, b⟩ := l
  cases a <;>
    simp [powerLinePolynomial, powerPoint, Incidence, projection, sub_eq_zero]

omit instFintypeF instDecidableEqF in
theorem powerLinePolynomial_ne_zero {e : ℕ} (he : 2 ≤ e) (d z : F) (hd : d ≠ 0)
    (l : AffineLine F) : powerLinePolynomial e d z l ≠ 0 := by
  obtain ⟨a, b⟩ := l
  cases a with
  | none =>
    intro hp
    have hc := congrArg (fun p : F[X] ↦ p.coeff e) hp
    have he0 : e ≠ 0 := by omega
    simp [powerLinePolynomial, coeff_X_pow, coeff_C, he0] at hc
  | some m =>
    intro hp
    have hc := congrArg (fun p : F[X] ↦ p.coeff 1) hp
    have h1e : (1 : ℕ) ≠ e := by omega
    simp [powerLinePolynomial, coeff_X_pow, coeff_C, h1e, hd] at hc

omit instFintypeF instDecidableEqF in
theorem powerLinePolynomial_natDegree_le {e : ℕ} (he : 2 ≤ e) (d z : F) (l : AffineLine F) :
    (powerLinePolynomial e d z l).natDegree ≤ e := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hne : n ≠ e := by omega
  obtain ⟨a, b⟩ := l
  cases a <;>
    simp [powerLinePolynomial, coeff_X_pow, coeff_C, coeff_X,
      hn0, Ne.symm hn1, hne]

theorem powerShape_filter_incidence_card_le {e : ℕ} (he : 2 ≤ e) (d z : F) (hd : d ≠ 0)
    (l : AffineLine F) :
    ((powerShape e d z).filter (fun p ↦ Incidence p l)).card ≤ e := by
  have hcount :
      (Finset.univ.filter (fun x ↦ Incidence (powerPoint e d z x) l)).card ≤
        (powerLinePolynomial e d z l).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact (Polynomial.mem_roots (powerLinePolynomial_ne_zero he d z hd l)).2
      ((eval_powerLinePolynomial_eq_zero_iff e d z l x).2 (Finset.mem_filter.mp hx).2)
  rw [powerShape, Finset.filter_image]
  exact (Finset.card_image_le.trans hcount).trans (powerLinePolynomial_natDegree_le he d z l)

theorem powerShape_inter_linePoints_card_le {e : ℕ} (he : 2 ≤ e) (d z : F) (hd : d ≠ 0)
    (l : AffineLine F) :
    (powerShape e d z ∩ linePoints l).card ≤ e := by
  have heq : powerShape e d z ∩ linePoints l =
      (powerShape e d z).filter (fun p ↦ Incidence p l) := by
    ext p
    simp
  rw [heq]
  exact powerShape_filter_incidence_card_le he d z hd l

theorem powerShape_ne_linePoints {e : ℕ} (he : 2 ≤ e) (d z : F) (hd : d ≠ 0)
    (hcard : e < Fintype.card F) (l : AffineLine F) :
    powerShape e d z ≠ linePoints l := by
  intro heq
  have hall : (powerShape e d z).filter (fun p ↦ Incidence p l) = powerShape e d z := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact (mem_linePoints _ _).mp (heq ▸ hp)
  have hle := powerShape_filter_incidence_card_le he d z hd l
  rw [hall, powerShape_card e d z hd] at hle
  exact (not_le_of_gt hcard) hle

theorem powerShape_intercept_unique {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card F - 1)) (d : F) (p : Point F) :
    ∃! z, p ∈ powerShape e d z := by
  obtain ⟨x, hx⟩ := (power_bijective he hcop).surjective p.1
  refine ⟨p.2 - d * x, ?_, ?_⟩
  · refine mem_powerShape.mpr ⟨x, ?_⟩
    apply Prod.ext
    · exact hx
    · change d * x + (p.2 - d * x) = p.2
      ring
  · intro z hz
    obtain ⟨y, hy⟩ := mem_powerShape.mp hz
    have hyx : y = x :=
      (power_bijective he hcop).injective ((congrArg Prod.fst hy).trans hx.symm)
    subst y
    apply eq_sub_iff_add_eq.mpr
    simpa [powerPoint, add_comm] using congrArg Prod.snd hy

theorem powerShape_intercept_card {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card F - 1)) (d : F) (p : Point F) :
    (Finset.univ.filter (fun z ↦ p ∈ powerShape e d z)).card = 1 := by
  obtain ⟨z, hz, hu⟩ := powerShape_intercept_unique he hcop d p
  apply Finset.card_eq_one.mpr
  refine ⟨z, ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨hu w, fun hw ↦ hw ▸ hz⟩

end Algebra

section Process

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- The transformed retained set `powerMap e (retainedPoints a)`. -/
def powerTransformedRetained (e : ℕ) (a : GadgetOutcome k) : Finset (Point k) :=
  (retainedPoints a).image (powerMap e)

/-- Union of deleted power curves for outcome `a`. -/
def powerDeletionUnion (e : ℕ) (a : GadgetOutcome k) : Finset (Point k) :=
  Finset.univ.biUnion fun d : NonzeroSlope k ↦ powerShape e d.val (a d)

theorem powerMap_mem_powerShape_iff {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (w : Point k) (d z : k) :
    powerMap e w ∈ powerShape e d z ↔ Incidence w (some d, z) := by
  rw [powerShape_eq_image_linePoints]
  constructor
  · intro hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hw
    have hsame : v = w := (powerMap_bijective he hcop).injective hvw
    subst v
    exact (mem_linePoints _ _).mp hv
  · intro hw
    exact Finset.mem_image.mpr ⟨w, (mem_linePoints _ _).mpr hw, rfl⟩

theorem powerMap_mem_powerTransformedRetained_iff {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (a : GadgetOutcome k) (w : Point k) :
    powerMap e w ∈ powerTransformedRetained e a ↔ w ∈ retainedPoints a := by
  constructor
  · intro hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp hw
    exact (powerMap_bijective he hcop).injective hvw ▸ hv
  · intro hw
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩

theorem powerTransformedRetained_eq_survivors {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (a : GadgetOutcome k) :
    powerTransformedRetained e a = Finset.univ \ powerDeletionUnion e a := by
  ext p
  obtain ⟨w, rfl⟩ := (powerMap_bijective he hcop).surjective p
  rw [powerMap_mem_powerTransformedRetained_iff he hcop]
  simp [mem_retainedPoints, powerDeletionUnion, powerMap_mem_powerShape_iff he hcop, omittedLine]

/-- Shape family of all power curves `powerShape e d z` with `d ≠ 0`. -/
def powerShapes (k : Type*) [Field k] [Fintype k] [DecidableEq k] (e : ℕ) :
    Finset (Finset (Point k)) :=
  Finset.univ.image fun dz : NonzeroSlope k × k ↦ powerShape e dz.1.val dz.2

@[simp] theorem mem_powerShapes {e : ℕ} {S : Finset (Point k)} :
    S ∈ powerShapes k e ↔ ∃ d : NonzeroSlope k, ∃ z : k, powerShape e d.val z = S := by
  simp only [powerShapes, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

theorem powerShape_mem_powerShapes (e : ℕ) (d : NonzeroSlope k) (z : k) :
    powerShape e d.val z ∈ powerShapes k e :=
  Finset.mem_image.mpr ⟨(d, z), Finset.mem_univ _, rfl⟩

theorem powerShapes_card_le {e : ℕ} (he : 2 ≤ e) :
    (powerShapes k e).card ≤ e * Fintype.card k ^ e := by
  have hsq : (powerShapes k e).card ≤ Fintype.card k ^ 2 := by
    calc (powerShapes k e).card
        ≤ (Finset.univ : Finset (NonzeroSlope k × k)).card := Finset.card_image_le
      _ = Fintype.card (NonzeroSlope k) * Fintype.card k := by
          rw [Finset.card_univ, Fintype.card_prod]
      _ ≤ Fintype.card k * Fintype.card k :=
          Nat.mul_le_mul_right _ (Fintype.card_subtype_le (fun d : k ↦ d ≠ 0))
      _ = Fintype.card k ^ 2 := (pow_two _).symm
  have hpow : Fintype.card k ^ 2 ≤ Fintype.card k ^ e :=
    Nat.pow_le_pow_right Fintype.card_pos he
  have h1 : Fintype.card k ^ e ≤ e * Fintype.card k ^ e := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card k ^ e) (by omega : 1 ≤ e)
  exact (hsq.trans hpow).trans h1

theorem powerShapes_member_card_le {e : ℕ} (he : 1 ≤ e) {S : Finset (Point k)}
    (hS : S ∈ powerShapes k e) : S.card ≤ e * Fintype.card k := by
  obtain ⟨d, z, rfl⟩ := mem_powerShapes.mp hS
  rw [powerShape_card e d.val z d.property]
  simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card k) he

theorem powerShapes_sparse {e : ℕ} (he : 2 ≤ e) :
    LineCover.SparseShapes (powerShapes k e) e := by
  intro S hS ell _
  obtain ⟨d, z, rfl⟩ := mem_powerShapes.mp hS
  exact powerShape_inter_linePoints_card_le he d.val z d.property ell

theorem powerShapes_member_ne_linePoints {e : ℕ} (he : 2 ≤ e) (hcard : e < Fintype.card k)
    {S : Finset (Point k)} (hS : S ∈ powerShapes k e) (ell : AffineLine k) :
    S ≠ linePoints ell := by
  obtain ⟨d, z, rfl⟩ := mem_powerShapes.mp hS
  exact powerShape_ne_linePoints he d.val z d.property hcard ell

/-- Single-trial outcome selecting the power curve `powerShape e d z`. -/
def powerTrialOutcome {e : ℕ} (he : 1 ≤ e) (d : NonzeroSlope k) (z : k) :
    LineCover.Outcome (powerShapes k e) e :=
  ⟨{⟨powerShape e d.val z, powerShape_mem_powerShapes e d z⟩}, by simp [he]⟩

@[simp] theorem deleted_empty_powerTrialOutcome {e : ℕ} (he : 1 ≤ e)
    (d : NonzeroSlope k) (z : k) :
    LineCover.deleted ∅ (powerTrialOutcome he d z) = powerShape e d.val z := by
  ext x
  simp [LineCover.mem_deleted, powerTrialOutcome]

theorem powerTrialOutcome_no_line {e : ℕ} (he : 2 ≤ e) (d : NonzeroSlope k) (z : k)
    (hcard : e < Fintype.card k) (ell : AffineLine k) :
    ¬ ∃ S ∈ (powerTrialOutcome (by omega : 1 ≤ e) d z).val, S.val = linePoints ell := by
  rintro ⟨S, _, hline⟩
  exact powerShapes_member_ne_linePoints he hcard S.property ell hline

/-- Uniform single-slope trial law for exponent `e`. -/
def powerTrialLaw {e : ℕ} (he : 1 ≤ e) (d : NonzeroSlope k) :
    FiniteLaw (LineCover.Outcome (powerShapes k e) e) :=
  (FiniteLaw.uniform k).map (powerTrialOutcome he d)

theorem powerTrialLaw_point_probability {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (d : NonzeroSlope k) (x : Point k) :
    (powerTrialLaw he d).prob (fun a ↦ x ∈ LineCover.deleted ∅ a) =
      1 / (Fintype.card k : ℝ) := by
  rw [powerTrialLaw, FiniteLaw.prob_map]
  simp only [deleted_empty_powerTrialOutcome]
  rw [FiniteLaw.uniform_prob]
  have hfilter : @Finset.filter _ (fun z ↦ x ∈ powerShape e d.val z)
      (fun z ↦ Classical.propDecidable (x ∈ powerShape e d.val z)) Finset.univ =
      Finset.univ.filter (fun z ↦ x ∈ powerShape e d.val z) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfilter, powerShape_intercept_card he hcop]
  simp

theorem powerTrialLaw_point_probability_le {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (d : NonzeroSlope k) (x : Point k) :
    (powerTrialLaw he d).prob (fun a ↦ x ∈ LineCover.deleted ∅ a) ≤
      (e : ℝ) / Fintype.card k := by
  rw [powerTrialLaw_point_probability he hcop]
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  exact div_le_div_of_nonneg_right heR (by positivity)

theorem powerTrialLaw_line_probability_zero {e : ℕ} (he : 2 ≤ e)
    (hcard : e < Fintype.card k) (d : NonzeroSlope k) (l : AffineLine k) :
    (powerTrialLaw (by omega : 1 ≤ e) d).prob
      (fun a ↦ ∃ S ∈ a.val, S.val = linePoints l) = 0 := by
  rw [powerTrialLaw, FiniteLaw.prob_map]
  have hevent : (fun z : k ↦ ∃ S ∈ (powerTrialOutcome (by omega : 1 ≤ e) d z).val,
      S.val = linePoints l) = (fun _ : k ↦ False) := by
    funext z
    exact propext (iff_false_intro (powerTrialOutcome_no_line he d z hcard l))
  rw [hevent, FiniteLaw.prob_false]

/-- Independent trial family over all nonzero slopes in `k`. -/
def powerGadgetTrials {e : ℕ} (he : 1 ≤ e) (i : Fin (Fintype.card (NonzeroSlope k))) :
    FiniteLaw (LineCover.Outcome (powerShapes k e) e) :=
  powerTrialLaw he (gadgetSlope i)

theorem powerGadgetTrials_uniformSurvival {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (x : Point k) :
    (FiniteLaw.pi (powerGadgetTrials (k := k) he)).prob
      (fun a ↦ x ∈ LineCover.survivors ∅ a) = gadgetSurvival k := by
  simp only [LineCover.mem_survivors]
  rw [FiniteLaw.prob_pi (powerGadgetTrials (k := k) he)
    (fun _ a ↦ x ∉ LineCover.deleted ∅ a)]
  simp_rw [FiniteLaw.prob_compl]
  simp only [powerGadgetTrials, powerTrialLaw_point_probability he hcop]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    nonzeroSlope_card, gadgetSurvival]

/-- The deletion process induced by `powerMap e` with degree parameter `D = e`. -/
def powerDeletionProcess {e : ℕ} (he : 2 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (hcard : e < Fintype.card k) :
    LineCover.DeletionProcess k e (1 / 4 : ℝ) where
  shapes := powerShapes k e
  shapeCount := powerShapes_card_le he
  shapeSize := fun _ hS ↦ powerShapes_member_card_le (by omega : 1 ≤ e) hS
  sparse := powerShapes_sparse he
  trialsCount := Fintype.card (NonzeroSlope k)
  trials := powerGadgetTrials (by omega : 1 ≤ e)
  trialsCount_le := by
    rw [nonzeroSlope_card]
    have h1 : Fintype.card k - 1 ≤ Fintype.card k := Nat.sub_le _ _
    have h2 : Fintype.card k ≤ e * Fintype.card k := by
      simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card k) (by omega : 1 ≤ e)
    exact h1.trans h2
  pointCap := fun i x ↦
    powerTrialLaw_point_probability_le (by omega : 1 ≤ e) hcop (gadgetSlope i) x
  survival := gadgetSurvival k
  survivalLower := LineCover.one_quarter_le_survival_pow_pred (Fintype.card k) (by omega)
  uniformSurvival := powerGadgetTrials_uniformSurvival (by omega : 1 ≤ e) hcop
  lineCap := by
    intro l
    have hzero : ∀ i : Fin (Fintype.card (NonzeroSlope k)),
        (powerGadgetTrials (by omega : 1 ≤ e) i).prob
          (fun a ↦ ∃ S ∈ a.val, S.val = linePoints l) = 0 :=
      fun i ↦ powerTrialLaw_line_probability_zero he hcard (gadgetSlope i) l
    simp only [hzero, Finset.sum_const_zero]
    positivity

/-- Realization of an outcome `a : GadgetOutcome k` as a tuple of `powerShapes` outcomes. -/
def powerGadgetConfig {e : ℕ} (he : 1 ≤ e) (a : GadgetOutcome k) :
    Fin (Fintype.card (NonzeroSlope k)) → LineCover.Outcome (powerShapes k e) e :=
  fun i ↦ powerTrialOutcome he (gadgetSlope i) (a (gadgetSlope i))

theorem gadgetLaw_map_powerConfig {e : ℕ} (he : 1 ≤ e) :
    (gadgetLaw k).map (powerGadgetConfig he) = FiniteLaw.pi (powerGadgetTrials (k := k) he) := by
  let f : (Fin (Fintype.card (NonzeroSlope k)) → k) →
      (Fin (Fintype.card (NonzeroSlope k)) → LineCover.Outcome (powerShapes k e) e) :=
    fun a i ↦ powerTrialOutcome he (gadgetSlope i) (a i)
  have hconfig : powerGadgetConfig (k := k) he = f ∘ gadgetInterceptEquiv := rfl
  rw [hconfig, ← FiniteLaw.map_map]
  have hreindex : (gadgetLaw k).map gadgetInterceptEquiv =
      FiniteLaw.pi (fun _ : Fin (Fintype.card (NonzeroSlope k)) ↦
        FiniteLaw.uniform k) := by
    rw [gadgetLaw, FiniteLaw.pi_uniform, FiniteLaw.map_uniform_equiv, FiniteLaw.pi_uniform]
  rw [hreindex]
  exact FiniteLaw.map_pi (fun _ ↦ FiniteLaw.uniform k)
    (fun i ↦ powerTrialOutcome he (gadgetSlope i))

theorem powerGadgetConfig_survivors {e : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (a : GadgetOutcome k) :
    LineCover.survivors ∅ (powerGadgetConfig he a) = powerTransformedRetained e a := by
  rw [powerTransformedRetained_eq_survivors he hcop]
  ext x
  have hright : x ∈ Finset.univ \ powerDeletionUnion e a ↔
      ∀ d : NonzeroSlope k, x ∉ powerShape e d.val (a d) := by
    simp [powerDeletionUnion]
  rw [hright, LineCover.mem_survivors]
  simp only [powerGadgetConfig, deleted_empty_powerTrialOutcome]
  constructor
  · intro h d
    simpa only [gadgetSlope, Equiv.symm_apply_apply] using
      h ((Fintype.equivFin (NonzeroSlope k)) d)
  · intro h i
    exact h (gadgetSlope i)

/-- A good gadget for exponent `e`: original line density (`≥ 5` surviving points on every
non-omitted nonzero-slope line), transformed line density (`≥ |k|/8` on every line), and the
weighted mixed-cover rigidity property `GadgetCoverProperty` for `powerTransformedRetained e a`. -/
def GoodPowerGadget (e : ℕ) (a : GadgetOutcome k) : Prop :=
  OriginalLineDensity a ∧
    (∀ ell : AffineLine k,
      Fintype.card k ≤ 8 * (powerTransformedRetained e a ∩ linePoints ell).card) ∧
    GadgetCoverProperty (powerTransformedRetained e a)

theorem GoodPowerGadget.retained_nonempty {e : ℕ} {a : GadgetOutcome k}
    (ha : GoodPowerGadget e a) : (retainedPoints a).Nonempty := by
  by_contra hn
  have hY : retainedPoints a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hT : powerTransformedRetained e a = ∅ := by simp [powerTransformedRetained, hY]
  have hline := ha.2.1 (none, 0)
  rw [hT, Finset.empty_inter, Finset.card_empty, Nat.mul_zero] at hline
  exact (Nat.not_le_of_gt Fintype.card_pos) hline

theorem goodPowerGadget_of_events {e : ℕ} (he : 2 ≤ e)
    (hcop : Nat.Coprime e (Fintype.card k - 1)) (hcard : e < Fintype.card k)
    (hlarge : 200 < 19 * Fintype.card k) (a : GadgetOutcome k)
    (horiginal : OriginalLineDensity a)
    (hgood : LineCover.GoodLineCover (1 / 4) (1 / 100) (powerGadgetConfig (by omega : 1 ≤ e) a)) :
    GoodPowerGadget e a := by
  have he1 : 1 ≤ e := by omega
  have hign : ∀ ell : AffineLine k,
      LineCover.survivors {linePoints ell} (powerGadgetConfig he1 a) =
        powerTransformedRetained e a := by
    intro ell
    have hnot : linePoints ell ∉ LineCover.selected (powerGadgetConfig he1 a) := by
      intro hmem
      obtain ⟨i, T, _, hTeq⟩ := LineCover.mem_selected.mp hmem
      exact powerShapes_member_ne_linePoints he hcard T.property ell hTeq
    calc _ = LineCover.survivors ∅ (powerGadgetConfig he1 a) :=
          LineCover.survivors_insert_eq_of_not_selected hnot
      _ = powerTransformedRetained e a := powerGadgetConfig_survivors he1 hcop a
  have hlines : ∀ ell : AffineLine k,
      Fintype.card k ≤ 8 * (powerTransformedRetained e a ∩ linePoints ell).card := by
    intro ell
    have h := hgood.1 ell
    rw [hign ell] at h
    have hreal : (Fintype.card k : ℝ) ≤
        8 * ((powerTransformedRetained e a ∩ linePoints ell).card : ℝ) := by linarith
    exact_mod_cast hreal
  refine ⟨horiginal, hlines, ?_⟩
  apply gadgetCoverProperty_of_near_pencils (powerTransformedRetained e a) hlarge hlines
  intro B L hcover hbudget
  have hL : L.card ≤ Fintype.card k := by omega
  have hB : B.card ≤ 2 * Fintype.card k := by omega
  have hmiss : (LineCover.survivors ∅ (powerGadgetConfig he1 a) \ L.biUnion linePoints).card ≤
      2 * Fintype.card k := by
    rw [powerGadgetConfig_survivors he1 hcop a]
    exact (Finset.card_le_card (missed_points_subset_of_mixed_cover
      (powerTransformedRetained e a) B L hcover)).trans hB
  obtain ⟨p, hp⟩ := hgood.2 L hL hmiss
  have heq : LineCover.coverPencil L p = L ∩ affinePencil p := by
    ext ell
    simp only [LineCover.mem_coverPencil, Finset.mem_inter, mem_affinePencil]
  rw [heq] at hp
  refine ⟨p, ?_⟩
  have hreal : (99 : ℝ) * Fintype.card k ≤ 100 * ((L ∩ affinePencil p).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- For every fixed exponent `e ≥ 2`, there exists a uniform field-size threshold `Q₀(e)` such
that every finite field `k` of order at least `Q₀(e)` with `gcd(e, |k| - 1) = 1` and
`SmallProperSubfields k` admits a good power gadget `a : GadgetOutcome k`. -/
theorem exists_threshold_goodPowerGadget (e : ℕ) (he : 2 ≤ e) :
    ∃ Q₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k],
      Q₀ ≤ Fintype.card k →
      Nat.Coprime e (Fintype.card k - 1) →
      Incidence.SmallProperSubfields k →
      ∃ a : GadgetOutcome k, GoodPowerGadget e a := by
  classical
  have hepos : 0 < e := by omega
  obtain ⟨Q, hQ⟩ := LineCover.uniform_linecover_probability
    e (1 / 4) (1 / 100) hepos (by norm_num) (by norm_num) (1 / 4) (by norm_num)
  have hsmall : ∀ᶠ q : ℕ in Filter.atTop,
      (q : ℝ) ^ 2 * Real.exp (-(q : ℝ) / 2048) < 1 / 4 :=
    (tendsto_order.mp tendsto_originalDensity_failure_atTop).2 _ (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨Q + N + 2048 + e + 1, ?_⟩
  intro k _ _ _ hbound hcop hsub
  have hcard : e < Fintype.card k := by omega
  have hQle : Q ≤ Fintype.card k := by omega
  have hNle : N ≤ Fintype.card k := by omega
  have h2048 : 2048 ≤ Fintype.card k := by omega
  have he1 : 1 ≤ e := by omega
  have hline : 1 - (1 / 4 : ℝ) ≤
      (FiniteLaw.pi (powerGadgetTrials (k := k) he1)).prob
        (LineCover.GoodLineCover (1 / 4) (1 / 100)) :=
    hQ k hQle hsub (powerDeletionProcess he hcop hcard)
  rw [← gadgetLaw_map_powerConfig he1, FiniteLaw.prob_map] at hline
  have horiginal := prob_originalLineDensity_ge (k := k) h2048
  change 1 - (Fintype.card k : ℝ) ^ 2 *
      Real.exp (-(Fintype.card k : ℝ) / 2048) ≤
    (gadgetLaw k).prob OriginalLineDensity at horiginal
  have hfailure : (Fintype.card k : ℝ) ^ 2 *
      Real.exp (-(Fintype.card k : ℝ) / 2048) < 1 / 4 := hN (Fintype.card k) hNle
  have hex : ∃ a : GadgetOutcome k, OriginalLineDensity a ∧
      LineCover.GoodLineCover (1 / 4) (1 / 100) (powerGadgetConfig he1 a) := by
    by_contra hnot
    have himp : ∀ a : GadgetOutcome k, OriginalLineDensity a →
        ¬ LineCover.GoodLineCover (1 / 4) (1 / 100) (powerGadgetConfig he1 a) :=
      fun a ha hgood ↦ hnot ⟨a, ha, hgood⟩
    have hmono := (gadgetLaw k).prob_mono himp
    rw [FiniteLaw.prob_compl] at hmono
    linarith
  obtain ⟨a, ha, hgood⟩ := hex
  exact ⟨a, goodPowerGadget_of_events he hcop hcard (by omega) a ha hgood⟩

end Process

end

end LinearRyser
