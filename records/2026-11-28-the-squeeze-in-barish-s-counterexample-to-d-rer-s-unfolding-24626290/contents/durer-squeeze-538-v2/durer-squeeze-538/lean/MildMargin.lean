module

public import FlatDurer.Certificate.RobustMain
public import FlatDurer.Analysis.Margins
public import FlatDurer.Analysis.KappaBounds

public section

/-!
# Mild-squeeze fork: an explicit margin from the robust certificate

Upstream takes the margin of a first-order witness from a common-denominator bound
(`mEdge ≥ 2⁻³⁴²³⁶`), which forces the squeeze `s ≤ 2⁻³²⁷⁶⁸`.  The robust certificate
(`cert_template_witness_robust`, tolerance `δR = 2⁻⁷⁴`) gives a real margin: a robust witness beats
zero by `δR · κ_z · ‖e‖₁ ‖d_z‖₁` for at least one non-degenerate term, and
`κ_z ≥ 2⁻²⁹²`, `‖P_i − P_j‖₁ ≥ 2⁻¹¹⁵` (checked in the kernel).  Hence the margin
`mR = 2⁻⁵⁹⁶` (`witM_of_forest`).
-/

namespace FlatDurer
namespace Mild

open Analysis AllAxes Cert

set_option exponentiation.threshold 2000

/-! ## Table facts -/

theorem kappa_lb_0 : ∀ i < 17, (1 / 2 : ℚ) ^ 292 ≤ kappa (i + 3) := by decide +kernel
theorem kappa_lb_1 : ∀ i < 17, (1 / 2 : ℚ) ^ 292 ≤ kappa (i + 20) := by decide +kernel
theorem kappa_lb_2 : ∀ i < 17, (1 / 2 : ℚ) ^ 292 ≤ kappa (i + 37) := by decide +kernel
theorem kappa_lb_3 : ∀ i < 17, (1 / 2 : ℚ) ^ 292 ≤ kappa (i + 54) := by decide +kernel

theorem kappa_lb {z : ℕ} (hz : 3 ≤ z) (hz' : z < 71) : (1 / 2 : ℚ) ^ 292 ≤ kappa z := by
  have hk : (z - 3) / 17 < 4 := by omega
  have hi : (z - 3) % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have e : z = (z - 3) % 17 + (17 * ((z - 3) / 17) + 3) := by omega
  rw [e]
  generalize (z - 3) / 17 = k at hk
  generalize (z - 3) % 17 = i at hi
  interval_cases k
  · exact kappa_lb_0 i hi
  · exact kappa_lb_1 i hi
  · exact kappa_lb_2 i hi
  · exact kappa_lb_3 i hi

theorem l1_tbl : ∀ i < 71, ∀ j < 71, i ≠ j →
    (2 : ℤ) ^ 53 ≤ |tX i - tX j| + |tY i - tY j| := by decide +kernel

theorem l1_nonneg (a : ℚ × ℚ) : 0 ≤ l1 a := by unfold l1; positivity

theorem l1_lb {i j : ℕ} (hi : i < 71) (hj : j < 71) (hne : i ≠ j) :
    (1 / 2 : ℚ) ^ 115 ≤ l1 (sub2 (tP i) (tP j)) := by
  rw [l1_sub]
  have h := l1_tbl i hi j hj hne
  have h2 : (2 : ℚ) ^ 53 ≤ ((|tX i - tX j| + |tY i - tY j| : ℤ) : ℚ) := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  calc (1 / 2 : ℚ) ^ 115 * 2 ^ 168 = 2 ^ 53 := by norm_num
    _ ≤ _ := h2

theorem pow596 : (1 / 2 : ℚ) ^ 596 =
    (1 / 2) ^ 74 * ((1 / 2) ^ 292 * ((1 / 2) ^ 115 * (1 / 2) ^ 115)) := by
  rw [← pow_add, ← pow_add, ← pow_add]

theorem δR_half : δR = (1 / 2 : ℚ) ^ 74 := by rw [δR_eq, div_pow, one_pow]

/-! ## List sums -/

theorem sum_sub_mul (l : List ℕ) (g h : ℕ → ℚ) (δ : ℚ) :
    (l.map fun z => g z - δ * h z).sum = (l.map g).sum - δ * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_add_mul (l : List ℕ) (g h : ℕ → ℚ) (δ : ℚ) :
    (l.map fun z => g z + δ * h z).sum = (l.map g).sum + δ * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_mul_left (l : List ℕ) (f : ℕ → ℚ) (c : ℚ) :
    c * (l.map f).sum = (l.map fun z => c * f z).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

theorem exists_neg (l : List ℕ) (g : ℕ → ℚ) (h : (l.map g).sum < 0) : ∃ z ∈ l, g z < 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : g a < 0
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨z, hz, hg⟩ := ih (by linarith)
      exact ⟨z, List.mem_cons_of_mem _ hz, hg⟩

theorem exists_pos (l : List ℕ) (g : ℕ → ℚ) (h : 0 < (l.map g).sum) : ∃ z ∈ l, 0 < g z := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : 0 < g a
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨z, hz, hg⟩ := ih (by linarith)
      exact ⟨z, List.mem_cons_of_mem _ hz, hg⟩

theorem le_sum (l : List ℕ) (h : ℕ → ℚ) (h0 : ∀ z ∈ l, 0 ≤ h z) {z : ℕ} (hz : z ∈ l) :
    h z ≤ (l.map h).sum := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnn : 0 ≤ (l.map h).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h0 y (List.mem_cons_of_mem _ hy)
    have ha : 0 ≤ h a := h0 a (by simp)
    rcases List.mem_cons.mp hz with rfl | hz'
    · linarith
    · have := ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) hz'
      linarith

/-! ## The edge margin -/

theorem edge_core (l : List ℕ) {x y : ℕ} (hx : x < 71) (hy : y < 71)
    (hmem : ∀ z ∈ l, 3 ≤ z ∧ z < 71)
    (h : (l.map fun z => kappa z * (dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP z)) +
      δR * l1 (sub2 (tP y) (tP x)) * l1 (sub2 (tP x) (tP z)))).sum < 0) :
    (l.map fun z => kappa z * dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP z))).sum ≤
      -(1 / 2 : ℚ) ^ 596 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ, g = fun z => kappa z * (dot2 (sub2 (tP y) (tP x))
      (sub2 (tP x) (tP z)) + δR * l1 (sub2 (tP y) (tP x)) * l1 (sub2 (tP x) (tP z))) := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℕ → ℚ, hh = fun z => kappa z *
      (l1 (sub2 (tP y) (tP x)) * l1 (sub2 (tP x) (tP z))) := ⟨_, rfl⟩
  rw [← hg] at h
  have e : (l.map fun z => kappa z * dot2 (sub2 (tP y) (tP x)) (sub2 (tP x) (tP z))) =
      l.map fun z => g z - δR * hh z := by
    apply List.map_congr_left
    intro z _
    rw [hg, hhh]; ring
  rw [e, sum_sub_mul]
  obtain ⟨z, hz, hgz⟩ := exists_neg l g h
  obtain ⟨hz3, hz71⟩ := hmem z hz
  have hk0 : 0 ≤ kappa z := (kappa_bounds hz3 hz71).1
  have hyx : y ≠ x := by
    rintro rfl
    rw [hg] at hgz
    simp [sub2, dot2, l1] at hgz
  have hxz : x ≠ z := by
    rintro rfl
    rw [hg] at hgz
    simp [sub2, dot2, l1] at hgz
  have h1 := l1_lb hy hx hyx
  have h2 := l1_lb hx hz71 hxz
  have h3 := kappa_lb hz3 hz71
  have hc : (1 / 2 : ℚ) ^ 292 * ((1 / 2) ^ 115 * (1 / 2) ^ 115) ≤ hh z := by
    rw [hhh]
    exact mul_le_mul h3 (mul_le_mul h1 h2 (by positivity) (l1_nonneg _)) (by positivity) hk0
  have hnn : ∀ w ∈ l, 0 ≤ hh w := by
    intro w hw
    obtain ⟨a, b⟩ := hmem w hw
    rw [hhh]
    exact mul_nonneg (kappa_bounds a b).1 (mul_nonneg (l1_nonneg _) (l1_nonneg _))
  have hsum := le_sum l hh hnn hz
  have hδpos : (0 : ℚ) < (1 / 2) ^ 74 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hc.trans hsum) hδpos.le
  rw [pow596, δR_half]
  linarith

theorem edge_margin {par : ℕ → ℕ} (hpar : IsRimForest par) {x : ℕ} (hx : tInterior x)
    (h : edgeScoreR δR par x < 0) : ((edgeScore par x : ℚ) : ℝ) ≤ -mR := by
  obtain ⟨-, hy71⟩ := hpar.1 x hx
  have hmem : ∀ z ∈ (List.range 71).filter (fun z => decide (3 ≤ z) && ancB par x z),
      3 ≤ z ∧ z < 71 := by
    intro z hz
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨hz.2.1, hz.1⟩
  unfold edgeScoreR at h
  have key := edge_core _ hx.2 hy71 hmem h
  have key' : edgeScore par x ≤ -(1 / 2 : ℚ) ^ 596 := by unfold edgeScore; exact key
  have := (Rat.cast_le (K := ℝ)).mpr key'
  push_cast at this
  unfold mR
  exact this

/-! ## The hub margin -/

theorem hub_core (l : List ℕ) (σ : ℚ) (E : ℚ × ℚ) (hE : (1 / 2 : ℚ) ^ 115 ≤ l1 E)
    (hmem : ∀ z ∈ l, 3 ≤ z ∧ z < 71)
    (h : 0 < (l.map fun z => kappa z * (σ * dot2 E (sub2 (tP z) (tP hub)) -
      δR * l1 E * l1 (sub2 (tP z) (tP hub)))).sum) :
    (1 / 2 : ℚ) ^ 596 ≤ (l.map fun z => kappa z * (σ * dot2 E (sub2 (tP z) (tP hub)))).sum := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ, g = fun z => kappa z * (σ * dot2 E (sub2 (tP z) (tP hub)) -
      δR * l1 E * l1 (sub2 (tP z) (tP hub))) := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℕ → ℚ, hh = fun z => kappa z *
      (l1 E * l1 (sub2 (tP z) (tP hub))) := ⟨_, rfl⟩
  rw [← hg] at h
  have e : (l.map fun z => kappa z * (σ * dot2 E (sub2 (tP z) (tP hub)))) =
      l.map fun z => g z + δR * hh z := by
    apply List.map_congr_left
    intro z _
    rw [hg, hhh]; ring
  rw [e, sum_add_mul]
  obtain ⟨z, hz, hgz⟩ := exists_pos l g h
  obtain ⟨hz3, hz71⟩ := hmem z hz
  have hk0 : 0 ≤ kappa z := (kappa_bounds hz3 hz71).1
  have hzh : z ≠ hub := by
    intro hzz
    rw [hg, hzz] at hgz
    simp [sub2, dot2, l1] at hgz
  have h2 := l1_lb hz71 (show hub < 71 by unfold hub; norm_num) hzh
  have h3 := kappa_lb hz3 hz71
  have hc : (1 / 2 : ℚ) ^ 292 * ((1 / 2) ^ 115 * (1 / 2) ^ 115) ≤ hh z := by
    rw [hhh]
    exact mul_le_mul h3 (mul_le_mul hE h2 (by positivity) (l1_nonneg _)) (by positivity) hk0
  have hnn : ∀ w ∈ l, 0 ≤ hh w := by
    intro w hw
    obtain ⟨a, b⟩ := hmem w hw
    rw [hhh]
    exact mul_nonneg (kappa_bounds a b).1 (mul_nonneg (l1_nonneg _) (l1_nonneg _))
  have hsum := le_sum l hh hnn hz
  have hδpos : (0 : ℚ) < (1 / 2) ^ 74 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hc.trans hsum) hδpos.le
  rw [pow596, δR_half]
  linarith

theorem phi0_mom (σ : ℚ) (z : ℕ) :
    σ * Phi 0 (J2 (mom z)) = kappa z * (σ * dot2 hubE1 (sub2 (tP z) (tP hub))) := by
  simp only [Phi, ↓reduceIte, hubU, mom, hubE1, J2, smul2, det2, dot2, sub2]; ring

theorem phi1_mom (σ : ℚ) (z : ℕ) :
    σ * Phi 1 (J2 (mom z)) = kappa z * (-σ * dot2 hubE2 (sub2 (tP z) (tP hub))) := by
  simp only [Phi, one_ne_zero, ↓reduceIte, hubV, mom, hubE2, J2, smul2, det2, dot2, sub2]; ring

theorem phi0_eq (D : ℚ × ℚ) : det2 (sub2 (tP hub) (tP 14)) D = Phi 0 D := by
  simp only [Phi, ↓reduceIte, hubU, smul2, det2, sub2]; ring

theorem phi1_eq (D : ℚ × ℚ) : det2 D (sub2 (tP 4) (tP hub)) = Phi 1 D := by
  simp only [Phi, one_ne_zero, ↓reduceIte, hubV]

theorem hub_margin {par : ℕ → ℕ} (hpar : IsRimForest par) (h : hubWitnessR δR par) :
    mR ≤ ((det2 (sub2 (tP hub) (tP 14)) (hubD par) : ℚ) : ℝ) ∧
      mR ≤ ((det2 (hubD par) (sub2 (tP 4) (tP hub)) : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := h
  have hmem : ∀ z ∈ hubSel par, 3 ≤ z ∧ z < 71 := by
    intro z hz
    simp only [hubSel, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    obtain ⟨v, -, hz⟩ := hz
    exact ⟨hz.2.1, hz.1⟩
  have hE1 : (1 / 2 : ℚ) ^ 115 ≤ l1 hubE1 := by
    unfold hubE1 hub; exact l1_lb (by norm_num) (by norm_num) (by norm_num)
  have hE2 : (1 / 2 : ℚ) ^ 115 ≤ l1 hubE2 := by
    unfold hubE2 hub; exact l1_lb (by norm_num) (by norm_num) (by norm_num)
  have c0 := hub_core (hubSel par) (hubSign par) hubE1 hE1 hmem h0
  have c1 := hub_core (hubSel par) (-(hubSign par)) hubE2 hE2 hmem h1
  obtain ⟨s, hs, hsg⟩ : ∃ s : ℕ, ((s = 1 ∧ par hub ∉ hubArc) ∨ (s = 2 ∧ par hub ∈ hubArc)) ∧
      hubSign par = (if s = 1 then 1 else -1) := by
    by_cases hc : par hub ∈ hubArc
    · exact ⟨2, Or.inr ⟨rfl, hc⟩, by unfold hubSign; rw [if_pos hc]; simp⟩
    · exact ⟨1, Or.inl ⟨rfl, hc⟩, by unfold hubSign; rw [if_neg hc]; simp⟩
  have P0 := Phi_hubD hpar 0 s hs
  have P1 := Phi_hubD hpar 1 s hs
  have Q0 := hubSel_sum hpar s hs (fun z => Phi 0 (J2 (mom z)))
  have Q1 := hubSel_sum hpar s hs (fun z => Phi 1 (J2 (mom z)))
  beta_reduce at Q0 Q1
  rw [← Q0, ← hsg, sum_mul_left] at P0
  rw [← Q1, ← hsg, sum_mul_left] at P1
  have q0 : (1 / 2 : ℚ) ^ 596 ≤ det2 (sub2 (tP hub) (tP 14)) (hubD par) := by
    rw [phi0_eq, P0]
    have e : ((hubSel par).map fun z => hubSign par * Phi 0 (J2 (mom z))) =
        (hubSel par).map fun z => kappa z * (hubSign par * dot2 hubE1 (sub2 (tP z) (tP hub))) := by
      apply List.map_congr_left; intro z _; exact phi0_mom _ z
    rw [e]; exact c0
  have q1 : (1 / 2 : ℚ) ^ 596 ≤ det2 (hubD par) (sub2 (tP 4) (tP hub)) := by
    rw [phi1_eq, P1]
    have e : ((hubSel par).map fun z => hubSign par * Phi 1 (J2 (mom z))) =
        (hubSel par).map fun z => kappa z * (-(hubSign par) * dot2 hubE2 (sub2 (tP z) (tP hub))) := by
      apply List.map_congr_left; intro z _; exact phi1_mom _ z
    rw [e]; exact c1
  have r0 := (Rat.cast_le (K := ℝ)).mpr q0
  have r1 := (Rat.cast_le (K := ℝ)).mpr q1
  push_cast at r0 r1
  unfold mR
  exact ⟨r0, r1⟩

/-- Every rim forest has a first-order witness with the explicit margin `mR = 2⁻⁵⁹⁶`. -/
theorem witM_of_forest (par : ℕ → ℕ) (hpar : IsRimForest par) : WitM par := by
  rcases cert_template_witness_robust par hpar with ⟨x, hx, h⟩ | h
  · exact Or.inl ⟨x, hx, edge_margin hpar hx h⟩
  · exact Or.inr (hub_margin hpar h)

end Mild
end FlatDurer
