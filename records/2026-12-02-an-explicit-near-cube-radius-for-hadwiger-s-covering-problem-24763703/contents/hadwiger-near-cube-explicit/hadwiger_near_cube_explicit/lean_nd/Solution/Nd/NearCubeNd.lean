import Solution.Nd.Basic
import Solution.Nd.Step2Coercivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Metric Filter Finset
open scoped Topology Pointwise

namespace HadwigerNd
namespace NearCube

open Step2

noncomputable section

/-! ### Explicit Linear-in-`1/n` Quantitative Parameters (`ε_n = 1/(8n)`, `r_n = 3/(10n)`, `η = 1/4`) -/

def epsN (n : ℕ) : ℝ := (1 : ℝ) / (8 * (n : ℝ))
def rN (n : ℕ) : ℝ := (3 : ℝ) / (10 * (n : ℝ))
def tauN (n : ℕ) : ℝ := (5 : ℝ) / (80 * (n : ℝ) - 17)

private lemma epsN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < epsN n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [epsN]; positivity

private lemma epsN_lt_fifth {n : ℕ} (hn : 2 ≤ n) : epsN n < 1 / 5 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [epsN]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma epsN_le_sixteenth {n : ℕ} (hn : 2 ≤ n) : epsN n ≤ 1 / 16 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [epsN]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rN n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [rN]; positivity

private lemma rN_lt_one {n : ℕ} (hn : 2 ≤ n) : rN n < 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [rN]
  rw [div_lt_one (by positivity)]
  linarith

private lemma two_epsN_lt_rN {n : ℕ} (hn : 2 ≤ n) : 2 * epsN n < rN n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [epsN, rN]
  have h1 : 2 * (1 / (8 * (n : ℝ))) = 1 / (4 * (n : ℝ)) := by field_simp; ring
  rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma tauN_eq {n : ℕ} (hn : 2 ≤ n) :
    epsN n / (2 - epsN n - rN n) = tauN n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden : 80 * (n : ℝ) - 17 ≠ 0 := by linarith
  have hden2 : 2 - 1 / (8 * (n : ℝ)) - 3 / (10 * (n : ℝ)) ≠ 0 := by
    have : 1 / (8 * (n : ℝ)) + 3 / (10 * (n : ℝ)) < 2 := by
      have h1 : 1 / (8 * (n : ℝ)) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h3 : 3 / (10 * (n : ℝ)) ≤ 3 / 20 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    linarith
  dsimp only [epsN, rN, tauN]
  rw [div_eq_div_iff hden2 hden]
  field_simp [hn0]; ring

private lemma tauN_pos {n : ℕ} (hn : 2 ≤ n) : 0 < tauN n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [tauN]; apply div_pos (by norm_num); linarith

private lemma tauN_le {n : ℕ} (hn : 2 ≤ n) : tauN n ≤ 5 / 143 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [tauN]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma step2_contract_nd {m : ℕ} (hm : 2 ≤ m) :
    0 < 1 - (3 * (m : ℝ) - 1) * rN (m + 1) - ((m : ℝ) - 2) * (rN (m + 1)) ^ 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  dsimp only [rN]
  rw [hcast]
  have hp : (0 : ℝ) < 10 * ((m : ℝ) + 1) := by linarith
  have hnum : 1 - (3 * (m : ℝ) - 1) * (3 / (10 * ((m : ℝ) + 1))) -
      ((m : ℝ) - 2) * (3 / (10 * ((m : ℝ) + 1))) ^ 2 =
      (10 * (m : ℝ) ^ 2 + 131 * (m : ℝ) + 148) / (100 * ((m : ℝ) + 1) ^ 2) := by
    field_simp [hp.ne']; ring
  rw [hnum]
  exact div_pos (by nlinarith) (by positivity)

private lemma step3_budget_nd {n : ℕ} (hn : 2 ≤ n) :
    let ε := epsN n
    let τ := tauN n
    τ / (1 - τ) - 1 / 5 + (11 / 5 + τ / (1 - τ)) * (ε / (1 - ε)) ≤ 0 ∧
    0 < (4 / 5 : ℝ) * (1 - ε / (1 - ε)) - (τ / (1 - τ)) * (1 + ε / (1 - ε)) ∧
    0 ≤ (1 - ε) - τ := by
  intro ε τ
  have hε0 : 0 < ε := epsN_pos hn
  have hε1 : ε ≤ 1 / 16 := epsN_le_sixteenth hn
  have hτ0 : 0 < τ := tauN_pos hn
  have hτ1 : τ ≤ 5 / 143 := tauN_le hn
  have hε_rat : ε / (1 - ε) ≤ 1 / 15 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hτ_rat : τ / (1 - τ) ≤ 5 / 138 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hε_nn : 0 ≤ ε / (1 - ε) := div_nonneg hε0.le (by linarith)
  have hτ_nn : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith

/-! ### Part 1: Unified `D_{2^n - 2}^{(1/4)}(e)`, Localization, and 1-Parameter Separation -/

/-- Polar `ℓ₁`-bound when `(1 - ε) • Q_n ⊆ K`: `(1 - ε) * ∑_i |y_i| ≤ 1`. -/
lemma polar_l1_bound {n : ℕ} {K : Set (Rn n)} {ε : ℝ}
    (h_inner : (fun z : Rn n => (1 - ε) • z) '' unitCube n ⊆ K)
    {y : Rn n} (hy : y ∈ polarBody K) :
    (1 - ε) * (∑ i : Fin n, |y i|) ≤ 1 := by
  let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
  let v : Rn n := ofCoords (fun i => sgn (y i))
  have hv_cube : v ∈ unitCube n := fun i => by
    change |sgn (y i)| ≤ 1; dsimp only [sgn]; split_ifs <;> norm_num
  have hmem : (1 - ε) • v ∈ K := h_inner ⟨v, hv_cube, rfl⟩
  have hle := hy ((1 - ε) • v) hmem
  rw [real_inner_smul_right, inner_eq_sum] at hle
  have hs : ∀ i : Fin n, y i * v i = |y i| := fun i => by
    change y i * sgn (y i) = |y i|
    dsimp only [sgn]; split_ifs with hr
    · rw [mul_one, abs_of_nonneg hr]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hr)]
  simpa [hs] using hle

/-- Unified shrunk corner directions `D_{2^(m+1) - 2}^{(1/4)}(d, σ)` for cube edge `(d, σ)`.
For every `τ ∈ Q_m \ {-σ}` and `τd ∈ {±1}`:
coordinate `d` is `bsign τd`, and coordinate `d.succAbove j` is `(1/4) * bsign (σ j)` if `τ j = σ j`
and `-bsign (σ j)` otherwise. Valid uniformly for ALL `m ≥ 1` (`n = m + 1 ≥ 2`). -/
def dirOf {m : ℕ} (d : Fin (m + 1)) (σ : CubeVert m) (τ : CubeVert m) (τd : Bool) : Rn (m + 1) :=
  ofCoords (d.insertNth (bsign τd) (fun j =>
    if τ j = σ j then (1 / 4 : ℝ) * bsign (σ j) else -bsign (σ j)))

lemma dirOf_apply_same {m : ℕ} (d : Fin (m + 1)) (σ τ : CubeVert m) (τd : Bool) :
    dirOf d σ τ τd d = bsign τd := by
  simp [dirOf]

lemma dirOf_apply_succAbove {m : ℕ} (d : Fin (m + 1)) (σ τ : CubeVert m) (τd : Bool) (j : Fin m) :
    dirOf d σ τ τd (d.succAbove j) =
      if τ j = σ j then (1 / 4 : ℝ) * bsign (σ j) else -bsign (σ j) := by
  simp [dirOf]

lemma dirOf_ne_zero {m : ℕ} (d : Fin (m + 1)) (σ τ : CubeVert m) (τd : Bool) :
    dirOf d σ τ τd ≠ 0 := by
  intro h0
  have hd : dirOf d σ τ τd d = 0 := by rw [h0]; rfl
  rw [dirOf_apply_same] at hd
  cases τd <;> simp at hd

/-- The explicit 1-parameter `(2^(m+1) - 1)`-th direction `d_e(t) = -∑_{j} σ_j e_{d.succAbove j} + t e_d`. -/
def dExtra {m : ℕ} (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ) : Rn (m + 1) :=
  ofCoords (d.insertNth t (fun j => -bsign (σ j)))

lemma dExtra_apply_same {m : ℕ} (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ) :
    dExtra d σ t d = t := by simp [dExtra]

lemma dExtra_apply_succAbove {m : ℕ} (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ) (j : Fin m) :
    dExtra d σ t (d.succAbove j) = -bsign (σ j) := by simp [dExtra]

lemma dExtra_ne_zero {m : ℕ} (hm : 1 ≤ m) (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ) :
    dExtra d σ t ≠ 0 := by
  intro h0
  let j0 : Fin m := ⟨0, by omega⟩
  have hj : dExtra d σ t (d.succAbove j0) = 0 := by rw [h0]; rfl
  rw [dExtra_apply_succAbove] at hj
  cases h : σ j0 <;> simp [h] at hj

/-- The unilluminated residual of `D_{2^(m+1) - 2}^{(1/4)}(d, σ)` on `∂K`. -/
def residualEdge {m : ℕ} (K : Set (Rn (m + 1))) (d : Fin (m + 1)) (σ : CubeVert m) : Set (Rn (m + 1)) :=
  {x ∈ frontier K | ∀ (τ : CubeVert m), τ ≠ (fun j => !(σ j)) → ∀ τd : Bool,
    ¬ Illuminates K (dirOf d σ τ τd) x}

lemma residualEdge_isCompact {m : ℕ} {K : Set (Rn (m + 1))} (hK : IsConvexBody K)
    (d : Fin (m + 1)) (σ : CubeVert m) :
    IsCompact (residualEdge K d σ) := by
  have hfr_comp : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier
      (by rw [convexBody_frontier_eq hK]; exact sdiff_subset)
  refine hfr_comp.of_isClosed_subset ?_ (fun x hx => hx.1)
  have hEq : residualEdge K d σ =
      frontier K ∩ ⋂ (p : {τ : CubeVert m // τ ≠ fun j => !(σ j)} × Bool),
        {x : Rn (m + 1) | ¬ Illuminates K (dirOf d σ p.1.1 p.2) x} := by
    ext x
    simp only [residualEdge, mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.forall, Subtype.forall]
  rw [hEq]
  refine isClosed_frontier.inter (isClosed_iInter fun p => ?_)
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx
  rcases hx with ⟨hd_ne, t, ht, hxt⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxt
  rcases hxt with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_not]
  refine ⟨hd_ne, t, ht, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ - dist y x, sub_pos.mpr hy, fun z hz => hball ?_⟩
  rw [Metric.mem_ball] at hy hz ⊢
  calc dist z (x + t • dirOf d σ p.1.1 p.2)
      ≤ dist z (y + t • dirOf d σ p.1.1 p.2) +
          dist (y + t • dirOf d σ p.1.1 p.2) (x + t • dirOf d σ p.1.1 p.2) := dist_triangle _ _ _
    _ = dist z (y + t • dirOf d σ p.1.1 p.2) + dist y x := by rw [dist_add_right]
    _ < (δ - dist y x) + dist y x := by linarith
    _ = δ := sub_add_cancel δ _

/-- If `dExtra d σ t` illuminates `residualEdge K d σ`, then `2^(m+1) - 1` nonzero directions
illuminate ALL of `frontier K`. -/
lemma illumination_of_edge_t {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))}
    (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ)
    (ht : ∀ x ∈ residualEdge K d σ, Illuminates K (dExtra d σ t) x) :
    ∃ u : Fin (2 ^ (m + 1) - 1) → Rn (m + 1), (∀ i, u i ≠ 0) ∧ IlluminatesBoundary K u := by
  let S := {τ : CubeVert m // τ ≠ fun j => !(σ j)}
  let I := Option (S × Bool)
  have hcardS : Fintype.card S = 2 ^ m - 1 := by
    have hfull : Fintype.card (CubeVert m) = 2 ^ m := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hcompl : Fintype.card S = Fintype.card (CubeVert m) - 1 :=
      Fintype.card_subtype_compl (fun τ : CubeVert m => τ = fun j => !(σ j)) |>.trans (by simp)
    rw [hcompl, hfull]
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hcardI : Fintype.card I = 2 ^ (m + 1) - 1 := by
    simp only [I, Fintype.card_option, Fintype.card_prod, hcardS, Fintype.card_bool]
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
    omega
  let e : Fin (2 ^ (m + 1) - 1) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let uI : I → Rn (m + 1) := fun idx =>
    match idx with
    | none => dExtra d σ t
    | some (⟨τ, _⟩, τd) => dirOf d σ τ τd
  refine ⟨fun i => uI (e i), fun i => ?_, fun x hx => ?_⟩
  · dsimp only
    cases h : e i with
    | none => exact dExtra_ne_zero hm d σ t
    | some p => exact dirOf_ne_zero d σ p.1.1 p.2
  · by_cases hres : x ∈ residualEdge K d σ
    · refine ⟨e.symm none, ?_⟩
      simpa [uI] using ht x hres
    · simp only [residualEdge, mem_ofPred_eq, hx, true_and, not_forall, not_not] at hres
      rcases hres with ⟨τ, hτ, τd, hill⟩
      refine ⟨e.symm (some (⟨τ, hτ⟩, τd)), ?_⟩
      simpa [uI] using hill

/-- **Step 1A (Dimension-Free Localization Lemma)**:
If `(1 - ε_n) • Q_n ⊆ K ⊆ Q_n` (`n = m + 1 ≥ 2`), then every `x ∈ residualEdge K d σ` satisfies
`1 - r_n < bsign (σ j) * x (d.succAbove j)` for ALL `j : Fin m`. -/
lemma residualEdge_loc {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))} (hK : IsConvexBody K)
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1))
    (d : Fin (m + 1)) (σ : CubeVert m) {x : Rn (m + 1)} (hx : x ∈ residualEdge K d σ) :
    ∀ j : Fin m, 1 - rN (m + 1) < bsign (σ j) * x (d.succAbove j) := by
  have hn : 2 ≤ m + 1 := by omega
  let ε := epsN (m + 1)
  let r := rN (m + 1)
  have hε_pos : 0 < ε := epsN_pos hn
  have hε_fifth : ε < 1 / 5 := epsN_lt_fifth hn
  have hr_gt : 2 * ε < r := two_epsN_lt_rN hn
  have h0 : (0 : Rn (m + 1)) ∈ interior K :=
    zero_mem_interior_of_smul_unitCube (by linarith) h_inner
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hx.1).1
  have hx_cube : ∀ i : Fin (m + 1), |x i| ≤ 1 := h_outer hxK
  intro j₀
  by_contra hle
  push Not at hle
  -- Pick ONE direction `u = dirOf d σ τ τd` depending ONLY on `x`!
  let τ : CubeVert m := fun j =>
    if j = j₀ then σ j₀ else if bsign (σ j) * x (d.succAbove j) ≤ 0 then σ j else !(σ j)
  let τd : Bool := decide (x d ≤ 0)
  have hτ_ne : τ ≠ fun j => !(σ j) := by
    intro hEq
    have h0' := congrFun hEq j₀
    simp only [τ, ↓reduceIte] at h0'
    cases σ j₀ <;> simp at h0'
  apply hx.2 τ hτ_ne τd
  rw [illuminates_iff_activeFace hK h0 hx.1 (dirOf_ne_zero d σ τ τd)]
  intro y hy
  have hl1 := polar_l1_bound h_inner hy.1
  have hxy : ∑ i : Fin (m + 1), y i * x i = 1 := by rw [← inner_eq_sum]; exact hy.2
  have hdec : ∀ v : ℝ, |v| = max v 0 + max (-v) 0 ∧ v = max v 0 - max (-v) 0 := fun v => by
    rcases le_total 0 v with hv | hv
    · exact ⟨by rw [abs_of_nonneg hv, max_eq_left hv, max_eq_right (by linarith), add_zero],
             by rw [max_eq_left hv, max_eq_right (by linarith), sub_zero]⟩
    · exact ⟨by rw [abs_of_nonpos hv, max_eq_right hv, max_eq_left (by linarith), zero_add],
             by rw [max_eq_right hv, max_eq_left (by linarith), zero_sub, neg_neg]⟩
  -- Decompose every coordinate into good/bad terms!
  let v0 := bsign (σ j₀) * y (d.succAbove j₀)
  let p0 := max v0 0
  let m0 := max (-v0) 0
  let vd := bsign τd * y d
  let bd := max vd 0
  let gd := max (-vd) 0
  let vj : Fin m → ℝ := fun j => bsign (τ j) * y (d.succAbove j)
  let bj : Fin m → ℝ := fun j => max (vj j) 0
  let gj : Fin m → ℝ := fun j => max (-(vj j)) 0
  let G : ℝ := m0 + gd + ∑ j ∈ Finset.univ.erase j₀, gj j
  let B : ℝ := bd + ∑ j ∈ Finset.univ.erase j₀, bj j
  have hnorm_eq : ∑ i : Fin (m + 1), |y i| = p0 + G + B := by
    rw [Fin.sum_univ_succAbove _ d, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hab_d : |y d| = bd + gd := by
      have h1 := (hdec vd).1
      have h2 : |vd| = |y d| := by dsimp only [vd]; rw [abs_mul, abs_bsign, one_mul]
      linarith
    have hab_0 : |y (d.succAbove j₀)| = p0 + m0 := by
      have h1 := (hdec v0).1
      have h2 : |v0| = |y (d.succAbove j₀)| := by dsimp only [v0]; rw [abs_mul, abs_bsign, one_mul]
      linarith
    have hab_j : ∑ j ∈ Finset.univ.erase j₀, |y (d.succAbove j)| =
        (∑ j ∈ Finset.univ.erase j₀, bj j) + ∑ j ∈ Finset.univ.erase j₀, gj j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := (hdec (vj j)).1
      have h2 : |vj j| = |y (d.succAbove j)| := by dsimp only [vj]; rw [abs_mul, abs_bsign, one_mul]
      linarith
    rw [hab_d, hab_0, hab_j]; dsimp only [G, B]; ring
  have hinner_x_le : ∑ i : Fin (m + 1), y i * x i ≤ (1 - r) * p0 + G := by
    rw [Fin.sum_univ_succAbove _ d, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have htd : y d * x d ≤ gd := by
      have hxd : bsign τd * x d ≤ 0 := by
        dsimp only [τd]; by_cases h : x d ≤ 0
        · simp [h]
        · simp [h]; linarith
      have hxd_lo : -1 ≤ bsign τd * x d := by
        have := abs_le.mp (hx_cube d); cases τd <;> simp <;> linarith
      have hid : y d * x d = vd * (bsign τd * x d) := by
        dsimp only [vd]; rw [mul_comm (bsign τd), mul_assoc, ← mul_assoc (bsign τd),
          bsign_mul_self, one_mul]
      rw [hid, (hdec vd).2]
      have : 0 ≤ bd := le_max_right _ _
      have : 0 ≤ gd := le_max_right _ _
      nlinarith
    have ht0 : y (d.succAbove j₀) * x (d.succAbove j₀) ≤ (1 - r) * p0 + m0 := by
      have hx0_lo : -1 ≤ bsign (σ j₀) * x (d.succAbove j₀) := by
        have := abs_le.mp (hx_cube (d.succAbove j₀)); cases σ j₀ <;> simp <;> linarith
      have hid : y (d.succAbove j₀) * x (d.succAbove j₀) =
          v0 * (bsign (σ j₀) * x (d.succAbove j₀)) := by
        dsimp only [v0]; rw [mul_comm (bsign (σ j₀)), mul_assoc, ← mul_assoc (bsign (σ j₀)),
          bsign_mul_self, one_mul]
      rw [hid, (hdec v0).2]
      have : 0 ≤ p0 := le_max_right _ _
      have : 0 ≤ m0 := le_max_right _ _
      nlinarith
    have htj : ∑ j ∈ Finset.univ.erase j₀, y (d.succAbove j) * x (d.succAbove j) ≤
        ∑ j ∈ Finset.univ.erase j₀, gj j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjj : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hxj : bsign (τ j) * x (d.succAbove j) ≤ 0 := by
        dsimp only [τ]; rw [if_neg hjj]; split_ifs with h
        · exact h
        · rw [bsign_not]; linarith
      have hxj_lo : -1 ≤ bsign (τ j) * x (d.succAbove j) := by
        have := abs_le.mp (hx_cube (d.succAbove j)); cases τ j <;> simp <;> linarith
      have hid : y (d.succAbove j) * x (d.succAbove j) =
          vj j * (bsign (τ j) * x (d.succAbove j)) := by
        dsimp only [vj]; rw [mul_comm (bsign (τ j)), mul_assoc, ← mul_assoc (bsign (τ j)),
          bsign_mul_self, one_mul]
      rw [hid, (hdec (vj j)).2]
      have : 0 ≤ bj j := le_max_right _ _
      have : 0 ≤ gj j := le_max_right _ _
      nlinarith
    dsimp only [G]; linarith
  have hinner_u_le : inner ℝ y (dirOf d σ τ τd) ≤ (1 / 4 : ℝ) * p0 + B - (1 / 4 : ℝ) * G := by
    rw [inner_eq_sum, Fin.sum_univ_succAbove _ d, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hud : y d * dirOf d σ τ τd d ≤ bd - (1 / 4 : ℝ) * gd := by
      rw [dirOf_apply_same, mul_comm, show bsign τd * y d = vd from rfl, (hdec vd).2]
      have : 0 ≤ gd := le_max_right _ _; linarith
    have hu0 : y (d.succAbove j₀) * dirOf d σ τ τd (d.succAbove j₀) =
        (1 / 4 : ℝ) * p0 - (1 / 4 : ℝ) * m0 := by
      rw [dirOf_apply_succAbove]
      have hτ0 : τ j₀ = σ j₀ := by simp [τ]
      rw [if_pos hτ0]
      have hid : y (d.succAbove j₀) * ((1 / 4 : ℝ) * bsign (σ j₀)) = (1 / 4 : ℝ) * v0 := by
        dsimp only [v0]; ring
      rw [hid, (hdec v0).2]; ring
    have huj : ∑ j ∈ Finset.univ.erase j₀, y (d.succAbove j) * dirOf d σ τ τd (d.succAbove j) ≤
        ∑ j ∈ Finset.univ.erase j₀, (bj j - (1 / 4 : ℝ) * gj j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [dirOf_apply_succAbove]
      have hbj_nn : 0 ≤ bj j := le_max_right _ _
      have hgj_nn : 0 ≤ gj j := le_max_right _ _
      split_ifs with hEq
      · have hid : y (d.succAbove j) * ((1 / 4 : ℝ) * bsign (σ j)) = (1 / 4 : ℝ) * vj j := by
          dsimp only [vj]; rw [hEq]; ring
        rw [hid, (hdec (vj j)).2]; linarith
      · have hnot : τ j = !(σ j) := by
          cases h1 : τ j <;> cases h2 : σ j <;> simp [h1, h2] at hEq ⊢
        have hid : y (d.succAbove j) * (-bsign (σ j)) = vj j := by
          dsimp only [vj]; rw [hnot, bsign_not]; ring
        rw [hid, (hdec (vj j)).2]; linarith
    have hsum_sub : ∑ j ∈ Finset.univ.erase j₀, (bj j - (1 / 4 : ℝ) * gj j) =
        (∑ j ∈ Finset.univ.erase j₀, bj j) - (1 / 4 : ℝ) * ∑ j ∈ Finset.univ.erase j₀, gj j := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum_sub] at huj
    dsimp only [G, B]; linarith
  -- Close with the master inequality `(r - ε) * p0 + (1 - ε) * B ≤ ε * G`!
  have hp0_nn : 0 ≤ p0 := le_max_right _ _
  have hB_nn : 0 ≤ B := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hG_nn : 0 ≤ G := add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hmaster : (r - ε) * p0 + (1 - ε) * B ≤ ε * G := by
    rw [hnorm_eq] at hl1; linarith only [hl1, hxy, hinner_x_le]
  have hG_pos : 0 < G := by
    by_contra hG0
    have hGeq : G = 0 := le_antisymm (not_lt.mp hG0) hG_nn
    rw [hGeq, mul_zero] at hmaster
    have hre_pos : 0 < r - ε := by linarith only [hε_pos, hr_gt]
    have h1e_pos : 0 < 1 - ε := by linarith only [hε_fifth]
    have hp0_0 : p0 = 0 := le_antisymm (by nlinarith only [hmaster, hre_pos, h1e_pos, hB_nn]) hp0_nn
    rw [hGeq, hp0_0, mul_zero, add_zero] at hinner_x_le
    linarith only [hxy, hinner_x_le]
  have hcomb : (1 / 4 : ℝ) * p0 + B < (1 / 4 : ℝ) * G := by
    have h4ε : 0 < 4 * ε := by linarith only [hε_pos]
    by_cases hzero : p0 = 0 ∧ B = 0
    · rw [hzero.1, hzero.2]; linarith only [hG_pos]
    · have hstrict : ((1 / 4 : ℝ) * p0 + B) * (4 * ε) < (r - ε) * p0 + (1 - ε) * B := by
        have h_lt1 : ε < r - ε := by linarith only [hr_gt]
        have h_lt2 : 4 * ε < 1 - ε := by linarith only [hε_fifth]
        by_cases hp : p0 = 0
        · have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm fun h => hzero ⟨hp, h⟩)
          have h2 : B * (4 * ε) < (1 - ε) * B := by
            rw [mul_comm B (4 * ε)]; exact mul_lt_mul_of_pos_right h_lt2 hBp
          rw [hp]; linarith only [h2]
        · have hpp : 0 < p0 := lt_of_le_of_ne hp0_nn (Ne.symm hp)
          have h1 : ε * p0 < (r - ε) * p0 := mul_lt_mul_of_pos_right h_lt1 hpp
          have h2 : (4 * ε) * B ≤ (1 - ε) * B := mul_le_mul_of_nonneg_right h_lt2.le hB_nn
          linarith only [h1, h2]
      have hmul_lt : ((1 / 4 : ℝ) * p0 + B) * (4 * ε) < ((1 / 4 : ℝ) * G) * (4 * ε) := by
        linarith only [hstrict, hmaster]
      exact lt_of_mul_lt_mul_right hmul_lt h4ε.le
  linarith only [hinner_u_le, hcomb]

/-- **Step 1B (Explicit Horizontal Lower Bound)**:
For every `x ∈ residualEdge K d σ` and `y ∈ activeFace K x`,
`(1 - 2 * ε_n) / (1 - ε_n) - |y d| ≤ ∑ j : Fin m, bsign (σ j) * y (d.succAbove j)`. -/
lemma edge_horizontal_lower {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))} (hK : IsConvexBody K)
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1))
    (d : Fin (m + 1)) (σ : CubeVert m) {x y : Rn (m + 1)}
    (hx : x ∈ residualEdge K d σ) (hy : y ∈ activeFace K x) :
    (1 - 2 * epsN (m + 1)) / (1 - epsN (m + 1)) - |y d| ≤
      ∑ j : Fin m, bsign (σ j) * y (d.succAbove j) := by
  have hn : 2 ≤ m + 1 := by omega
  let ε := epsN (m + 1)
  have hε1 : ε < 1 / 5 := epsN_lt_fifth hn
  have hloc := residualEdge_loc hm hK h_inner h_outer d σ hx
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hx.1).1
  have hx_cube : ∀ i : Fin (m + 1), |x i| ≤ 1 := h_outer hxK
  have hl1 := polar_l1_bound h_inner hy.1
  have hxy : ∑ i : Fin (m + 1), y i * x i = 1 := by rw [← inner_eq_sum]; exact hy.2
  rw [Fin.sum_univ_succAbove _ d] at hl1 hxy
  have hdec : ∀ v : ℝ, |v| = max v 0 + max (-v) 0 ∧ v = max v 0 - max (-v) 0 := fun v => by
    rcases le_total 0 v with hv | hv
    · exact ⟨by rw [abs_of_nonneg hv, max_eq_left hv, max_eq_right (by linarith), add_zero],
             by rw [max_eq_left hv, max_eq_right (by linarith), sub_zero]⟩
    · exact ⟨by rw [abs_of_nonpos hv, max_eq_right hv, max_eq_left (by linarith), zero_add],
             by rw [max_eq_right hv, max_eq_left (by linarith), zero_sub, neg_neg]⟩
  let P := ∑ j : Fin m, max (bsign (σ j) * y (d.succAbove j)) 0
  let M := ∑ j : Fin m, max (-(bsign (σ j) * y (d.succAbove j))) 0
  have hsum_abs : ∑ j : Fin m, |y (d.succAbove j)| = P + M := by
    dsimp only [P, M]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hdec (bsign (σ j) * y (d.succAbove j))).1
    rw [abs_mul, abs_bsign, one_mul] at h1; exact h1
  have hsum_sgn : ∑ j : Fin m, bsign (σ j) * y (d.succAbove j) = P - M := by
    dsimp only [P, M]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (hdec _).2
  have h1_le : 1 ≤ |y d| + P := by
    have hyd : y d * x d ≤ |y d| := by
      calc y d * x d ≤ |y d * x d| := le_abs_self _
        _ = |y d| * |x d| := abs_mul _ _
        _ ≤ |y d| * 1 := mul_le_mul_of_nonneg_left (hx_cube d) (abs_nonneg _)
        _ = |y d| := mul_one _
    have hj_le : ∑ j : Fin m, y (d.succAbove j) * x (d.succAbove j) ≤ P := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hxj_pos : 0 ≤ bsign (σ j) * x (d.succAbove j) := by
        have := hloc j; have := rN_lt_one hn; linarith
      have hxj_le1 : bsign (σ j) * x (d.succAbove j) ≤ 1 := by
        have := abs_le.mp (hx_cube (d.succAbove j)); cases σ j <;> simp <;> linarith
      have hid : y (d.succAbove j) * x (d.succAbove j) =
          (bsign (σ j) * y (d.succAbove j)) * (bsign (σ j) * x (d.succAbove j)) := by
        rw [mul_comm (bsign (σ j)), mul_assoc, ← mul_assoc (bsign (σ j)), bsign_mul_self, one_mul]
      rw [hid]
      rcases le_total 0 (bsign (σ j) * y (d.succAbove j)) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    linarith
  rw [hsum_abs] at hl1
  rw [hsum_sgn]
  have h1ε : 0 < 1 - ε := by linarith
  have hmul : (1 - ε) * ((1 - 2 * ε) / (1 - ε) - |y d|) = 1 - 2 * ε - (1 - ε) * |y d| := by
    field_simp [h1ε.ne']
  have hineq : (1 - ε) * ((1 - 2 * ε) / (1 - ε) - |y d|) ≤ (1 - ε) * (P - M) := by
    rw [hmul]; nlinarith
  nlinarith

/-- **Step 1C (Single-Edge 1-Parameter Dichotomy — Zero Hahn-Banach / Zero Product Measure!)**:
If no `t ∈ ℝ` makes `dExtra d σ t` illuminate `residualEdge K d σ`, then there exist
`(p⁺, y⁺)` and `(p⁻, y⁻)` in `residualEdge × activeFace` with `y⁺ d > 0`, `y⁻ d < 0`, and
`∑ j, bsign (σ j) * (y⁺ (d.succAbove j) / y⁺ d + y⁻ (d.succAbove j) / (-y⁻ d)) ≤ 0`. -/
lemma single_edge_alternative {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))} (hK : IsConvexBody K)
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1))
    (d : Fin (m + 1)) (σ : CubeVert m)
    (hno : ¬ ∃ t : ℝ, ∀ x ∈ residualEdge K d σ, Illuminates K (dExtra d σ t) x) :
    ∃ (pP yP pM yM : Rn (m + 1)),
      pP ∈ residualEdge K d σ ∧ yP ∈ activeFace K pP ∧ 0 < yP d ∧
      pM ∈ residualEdge K d σ ∧ yM ∈ activeFace K pM ∧ yM d < 0 ∧
      ∑ j : Fin m, bsign (σ j) * (yP (d.succAbove j) / yP d + yM (d.succAbove j) / (-yM d)) ≤ 0 := by
  have hn : 2 ≤ m + 1 := by omega
  let ε := epsN (m + 1)
  have hε1 : ε < 1 / 5 := epsN_lt_fifth hn
  have h0 : (0 : Rn (m + 1)) ∈ interior K :=
    zero_mem_interior_of_smul_unitCube (by linarith) h_inner
  let A : Set (Rn (m + 1) × Rn (m + 1)) :=
    {q | q.1 ∈ residualEdge K d σ ∧ q.2 ∈ activeFace K q.1}
  have hA_comp : IsCompact A := by
    have hsub : A ⊆ residualEdge K d σ ×ˢ polarBody K := fun q hq => ⟨hq.1, hq.2.1⟩
    refine ((residualEdge_isCompact hK d σ).prod (polarBody_isCompact h0)).of_isClosed_subset ?_ hsub
    have hEq : A = (residualEdge K d σ ×ˢ polarBody K) ∩
        {q : Rn (m + 1) × Rn (m + 1) | inner ℝ q.2 q.1 = 1} := by
      ext q; simp only [A, activeFace, mem_ofPred_eq, mem_inter_iff, mem_prod]; tauto
    rw [hEq]
    exact ((residualEdge_isCompact hK d σ).isClosed.prod (polarBody_isClosed K)).inter
      (isClosed_eq (continuous_snd.inner continuous_fst) continuous_const)
  let hsum : Rn (m + 1) → ℝ := fun y => ∑ j : Fin m, bsign (σ j) * y (d.succAbove j)
  have h1ε_pos : 0 < 1 - ε := by linarith
  let δ₀ : ℝ := (1 - 2 * ε) / (2 * (1 - ε))
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by linarith)
  have hhor : ∀ q ∈ A, 2 * δ₀ - |q.2 d| ≤ hsum q.2 := fun q hq => by
    have h := edge_horizontal_lower hm hK h_inner h_outer d σ hq.1 hq.2
    have h2 : 2 * δ₀ = (1 - 2 * ε) / (1 - ε) := by dsimp only [δ₀]; field_simp [h1ε_pos.ne']
    rw [h2]; exact h
  have hfail_t : ∀ t : ℝ, ∃ q ∈ A, hsum q.2 ≤ t * q.2 d ∧ q.2 d ≠ 0 := by
    intro t
    have hnot : ¬ ∀ x ∈ residualEdge K d σ, Illuminates K (dExtra d σ t) x := fun h => hno ⟨t, h⟩
    push Not at hnot
    obtain ⟨x, hxres, hnoti⟩ := hnot
    rw [illuminates_iff_activeFace hK h0 hxres.1 (dExtra_ne_zero hm d σ t)] at hnoti
    push Not at hnoti
    obtain ⟨y, hy, hge⟩ := hnoti
    rw [inner_eq_sum, Fin.sum_univ_succAbove _ d] at hge
    simp only [dExtra_apply_same, dExtra_apply_succAbove] at hge
    have hge' : hsum y ≤ t * y d := by
      have h1 : ∑ j : Fin m, y (d.succAbove j) * (-bsign (σ j)) = -hsum y := by
        dsimp only [hsum]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1] at hge; linarith
    have hyd_ne : y d ≠ 0 := by
      intro h0'
      have hlb := hhor (x, y) ⟨hxres, hy⟩
      simp only [h0', abs_zero, sub_zero, mul_zero] at hlb hge'
      linarith
    exact ⟨(x, y), ⟨hxres, hy⟩, hge', hyd_ne⟩
  -- Both `A⁺ = {q ∈ A | 0 < q.2 d}` and `A⁻ = {q ∈ A | q.2 d < 0}` must be nonempty!
  have hupper_neg : ∀ q ∈ A, q.2 d < 0 → hsum q.2 / q.2 d ≤ 1 / ((1 - ε) * δ₀) := by
    intro q hq hneg
    by_cases hsmall : -δ₀ ≤ q.2 d
    · have h1 : δ₀ ≤ hsum q.2 := by
        have := hhor q hq; rw [abs_of_neg hneg] at this; linarith
      have hdiv : hsum q.2 / q.2 d ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
      exact hdiv.trans (by positivity)
    · push Not at hsmall
      have hl1 := polar_l1_bound h_inner hq.2.1
      have hsum_abs : |hsum q.2| ≤ 1 / (1 - ε) := by
        calc |hsum q.2| ≤ ∑ j : Fin m, |bsign (σ j) * q.2 (d.succAbove j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin m, |q.2 (d.succAbove j)| := Finset.sum_congr rfl fun j _ => by
              rw [abs_mul, abs_bsign, one_mul]
          _ ≤ ∑ i : Fin (m + 1), |q.2 i| := by
              rw [Fin.sum_univ_succAbove _ d]; linarith [abs_nonneg (q.2 d)]
          _ ≤ 1 / (1 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hqd_gt : δ₀ < -q.2 d := by linarith
      have hle : hsum q.2 / q.2 d ≤ |hsum q.2| / (-q.2 d) := by
        have h1 : -(hsum q.2) ≤ |hsum q.2| := neg_le_abs _
        rw [show hsum q.2 / q.2 d = -(hsum q.2) / (-q.2 d) by field_simp [hneg.ne]]
        exact div_le_div_of_nonneg_right h1 (by linarith)
      calc hsum q.2 / q.2 d ≤ |hsum q.2| / (-q.2 d) := hle
        _ ≤ (1 / (1 - ε)) / δ₀ := div_le_div₀ (by positivity) hsum_abs hδ₀_pos hqd_gt.le
        _ = 1 / ((1 - ε) * δ₀) := by rw [div_div]
  have hlower_pos : ∀ q ∈ A, 0 < q.2 d → -(1 / ((1 - ε) * δ₀)) ≤ hsum q.2 / q.2 d := by
    intro q hq hpos
    by_cases hsmall : q.2 d ≤ δ₀
    · have h1 : δ₀ ≤ hsum q.2 := by
        have := hhor q hq; rw [abs_of_pos hpos] at this; linarith
      have hdiv : 0 ≤ hsum q.2 / q.2 d := div_nonneg (by linarith) hpos.le
      linarith [show (0 : ℝ) < 1 / ((1 - ε) * δ₀) by positivity]
    · push Not at hsmall
      have hl1 := polar_l1_bound h_inner hq.2.1
      have hsum_abs : |hsum q.2| ≤ 1 / (1 - ε) := by
        calc |hsum q.2| ≤ ∑ j : Fin m, |bsign (σ j) * q.2 (d.succAbove j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin m, |q.2 (d.succAbove j)| := Finset.sum_congr rfl fun j _ => by
              rw [abs_mul, abs_bsign, one_mul]
          _ ≤ ∑ i : Fin (m + 1), |q.2 i| := by
              rw [Fin.sum_univ_succAbove _ d]; linarith [abs_nonneg (q.2 d)]
          _ ≤ 1 / (1 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hge : -(hsum q.2 / q.2 d) ≤ |hsum q.2| / q.2 d := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_abs _) hpos.le
      have hle : |hsum q.2| / q.2 d ≤ 1 / ((1 - ε) * δ₀) := by
        calc |hsum q.2| / q.2 d ≤ (1 / (1 - ε)) / δ₀ :=
              div_le_div₀ (by positivity) hsum_abs hδ₀_pos hsmall.le
          _ = 1 / ((1 - ε) * δ₀) := by rw [div_div]
      linarith
  -- Witness `q0P ∈ A⁺` (from `t = 1/((1-ε)*δ₀) + 1`) and `q0M ∈ A⁻` (from `t = -(1/((1-ε)*δ₀)) - 1`)!
  let Mbound : ℝ := 1 / ((1 - ε) * δ₀)
  obtain ⟨q0P, hq0P_A, hq0P_le, hq0P_ne⟩ := hfail_t (Mbound + 1)
  have hq0P_pos : 0 < q0P.2 d := by
    rcases lt_or_gt_of_ne hq0P_ne with hneg | hpos
    · exfalso
      have h1 := hupper_neg q0P hq0P_A hneg
      have h2 : Mbound + 1 ≤ hsum q0P.2 / q0P.2 d := by
        rw [le_div_iff_of_neg hneg]; linarith
      linarith
    · exact hpos
  obtain ⟨q0M, hq0M_A, hq0M_le, hq0M_ne⟩ := hfail_t (-Mbound - 1)
  have hq0M_neg : q0M.2 d < 0 := by
    rcases lt_or_gt_of_ne hq0M_ne with hneg | hpos
    · exact hneg
    · exfalso
      have h1 := hlower_pos q0M hq0M_A hpos
      have h2 : hsum q0M.2 / q0M.2 d ≤ -Mbound - 1 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
  -- Attain minimum `mP` on compact cutoff `A ∩ {q | δP ≤ q.2 d}` and maximum `mM` on `A ∩ {q | q.2 d ≤ -δM}`!
  let R0P : ℝ := hsum q0P.2 / q0P.2 d
  let δP : ℝ := min δ₀ (min (q0P.2 d) (δ₀ / (|R0P| + 1)))
  have hδP_pos : 0 < δP := lt_min hδ₀_pos (lt_min hq0P_pos (div_pos hδ₀_pos (by positivity)))
  let KP : Set (Rn (m + 1) × Rn (m + 1)) := A ∩ {q | δP ≤ q.2 d}
  have hKP_comp : IsCompact KP :=
    hA_comp.inter_right (isClosed_le continuous_const
      (((continuous_apply d).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd))
  have hKP_ne : KP.Nonempty := ⟨q0P, hq0P_A, by
    change δP ≤ q0P.2 d; exact (min_le_right _ _).trans (min_le_left _ _)⟩
  have hcont_rat : ContinuousOn (fun q : Rn (m + 1) × Rn (m + 1) => hsum q.2 / q.2 d) KP := by
    have hnum : Continuous (fun q : Rn (m + 1) × Rn (m + 1) => hsum q.2) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul
        (((continuous_apply (d.succAbove j)).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd)
    have hden : Continuous (fun q : Rn (m + 1) × Rn (m + 1) => q.2 d) :=
      ((continuous_apply d).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd
    exact hnum.continuousOn.div hden.continuousOn (fun q hq => by
      have : δP ≤ q.2 d := hq.2; linarith)
  obtain ⟨qP, hqP_KP, hqP_min⟩ := hKP_comp.exists_isMinOn hKP_ne hcont_rat
  have hqP_all : ∀ q ∈ A, 0 < q.2 d → hsum qP.2 / qP.2 d ≤ hsum q.2 / q.2 d := by
    intro q hq hpos
    by_cases hge : δP ≤ q.2 d
    · exact hqP_min ⟨hq, hge⟩
    · push Not at hge
      have h1 : δ₀ ≤ hsum q.2 := by
        have := hhor q hq; rw [abs_of_pos hpos] at this
        have : q.2 d ≤ δ₀ := hge.le.trans (min_le_left _ _)
        linarith
      have h2 : |R0P| + 1 ≤ hsum q.2 / q.2 d := by
        rw [le_div_iff₀ hpos]
        have h3 : q.2 d ≤ δ₀ / (|R0P| + 1) :=
          hge.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h4 : (|R0P| + 1) * q.2 d ≤ δ₀ := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < |R0P| + 1)).mp h3
          linarith
        linarith
      have h3 : hsum qP.2 / qP.2 d ≤ R0P := hqP_min ⟨hq0P_A, by
        change δP ≤ q0P.2 d; exact (min_le_right _ _).trans (min_le_left _ _)⟩
      linarith [le_abs_self R0P]
  -- Symmetrically attain maximum `mM` on `KM = A ∩ {q | q.2 d ≤ -δM}`!
  let R0M : ℝ := hsum q0M.2 / q0M.2 d
  let δM : ℝ := min δ₀ (min (-q0M.2 d) (δ₀ / (|R0M| + 1)))
  have hδM_pos : 0 < δM := lt_min hδ₀_pos (lt_min (by linarith) (div_pos hδ₀_pos (by positivity)))
  let KM : Set (Rn (m + 1) × Rn (m + 1)) := A ∩ {q | q.2 d ≤ -δM}
  have hKM_comp : IsCompact KM :=
    hA_comp.inter_right (isClosed_le
      (((continuous_apply d).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd)
      continuous_const)
  have hKM_ne : KM.Nonempty := ⟨q0M, hq0M_A, by
    change q0M.2 d ≤ -δM
    have : δM ≤ -q0M.2 d := (min_le_right _ _).trans (min_le_left _ _); linarith⟩
  have hcont_ratM : ContinuousOn (fun q : Rn (m + 1) × Rn (m + 1) => hsum q.2 / q.2 d) KM := by
    have hnum : Continuous (fun q : Rn (m + 1) × Rn (m + 1) => hsum q.2) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul
        (((continuous_apply (d.succAbove j)).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd)
    have hden : Continuous (fun q : Rn (m + 1) × Rn (m + 1) => q.2 d) :=
      ((continuous_apply d).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous).comp continuous_snd
    exact hnum.continuousOn.div hden.continuousOn (fun q hq => by
      have : q.2 d ≤ -δM := hq.2; linarith)
  obtain ⟨qM, hqM_KM, hqM_max⟩ := hKM_comp.exists_isMaxOn hKM_ne hcont_ratM
  have hqM_all : ∀ q ∈ A, q.2 d < 0 → hsum q.2 / q.2 d ≤ hsum qM.2 / qM.2 d := by
    intro q hq hneg
    by_cases hle : q.2 d ≤ -δM
    · exact hqM_max ⟨hq, hle⟩
    · push Not at hle
      have h1 : δ₀ ≤ hsum q.2 := by
        have := hhor q hq; rw [abs_of_neg hneg] at this
        have : -q.2 d ≤ δ₀ := (by linarith : -q.2 d ≤ δM).trans (min_le_left _ _)
        linarith
      have h2 : hsum q.2 / q.2 d ≤ -(|R0M| + 1) := by
        rw [div_le_iff_of_neg hneg]
        have h3 : -q.2 d ≤ δ₀ / (|R0M| + 1) :=
          (by linarith : -q.2 d ≤ δM).trans ((min_le_right _ _).trans (min_le_right _ _))
        have h4 : (|R0M| + 1) * (-q.2 d) ≤ δ₀ := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < |R0M| + 1)).mp h3
          linarith
        linarith
      have h3 : R0M ≤ hsum qM.2 / qM.2 d := hqM_max ⟨hq0M_A, by
        change q0M.2 d ≤ -δM
        have : δM ≤ -q0M.2 d := (min_le_right _ _).trans (min_le_left _ _); linarith⟩
      linarith [neg_le_abs R0M]
  -- Conclude `hsum qP.2 / qP.2 d ≤ hsum qM.2 / qM.2 d` (else midpoint `t` illuminates everything)!
  have hrat_le : hsum qP.2 / qP.2 d ≤ hsum qM.2 / qM.2 d := by
    by_contra hgt
    push Not at hgt
    let t_mid : ℝ := (hsum qP.2 / qP.2 d + hsum qM.2 / qM.2 d) / 2
    obtain ⟨q, hqA, hqle, hqne⟩ := hfail_t t_mid
    rcases lt_or_gt_of_ne hqne with hneg | hpos
    · have h1 := hqM_all q hqA hneg
      have h2 : t_mid ≤ hsum q.2 / q.2 d := by rw [le_div_iff_of_neg hneg]; linarith
      dsimp only [t_mid] at h2; linarith
    · have h1 := hqP_all q hqA hpos
      have h2 : hsum q.2 / q.2 d ≤ t_mid := by rw [div_le_iff₀ hpos]; linarith
      dsimp only [t_mid] at h2; linarith
  have hqP_pos : 0 < qP.2 d := lt_of_lt_of_le hδP_pos hqP_KP.2
  have hqM_neg : qM.2 d < 0 := lt_of_le_of_lt hqM_KM.2 (by linarith)
  refine ⟨qP.1, qP.2, qM.1, qM.2, hqP_KP.1.1, hqP_KP.1.2, hqP_pos,
    hqM_KM.1.1, hqM_KM.1.2, hqM_neg, ?_⟩
  have hsum_eq : ∑ j : Fin m, bsign (σ j) * (qP.2 (d.succAbove j) / qP.2 d +
      qM.2 (d.succAbove j) / (-qM.2 d)) =
      hsum qP.2 / qP.2 d - hsum qM.2 / qM.2 d := by
    dsimp only [hsum]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hqP_pos.ne', hqM_neg.ne]; ring
  linarith

/-! ### Part 2: Single-Axis Parallel Slab Rigidity (All Dimensions `n = m + 1 ≥ 2`) -/

/-- **Step 2 (Single-Axis Slab Rigidity)**:
If for axis `d : Fin (m + 1)`, NO edge `(d, σ)` (`σ ∈ Q_m`) has an illuminating `dExtra d σ t`,
then `K` lies in a tight parallel slab `c_lo ≤ ⟨n_d, x⟩ ≤ c_hi` with `n_d d = 1`, slope bound
`∑ j, |n_d (d.succAbove j)| ≤ tauN (m + 1)`, and BOTH slab hyperplanes are attained inside
`residualEdge K d σ` for EVERY one of the `2^m` edges `σ ∈ Q_m`. -/
lemma single_axis_slab_rigidity {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))} (hK : IsConvexBody K)
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1))
    (d : Fin (m + 1))
    (hno : ∀ σ : CubeVert m, ¬ ∃ t : ℝ, ∀ x ∈ residualEdge K d σ, Illuminates K (dExtra d σ t) x) :
    ∃ (n_d : Rn (m + 1)) (c_lo c_hi : ℝ),
      n_d d = 1 ∧
      (∑ j : Fin m, |n_d (d.succAbove j)|) ≤ tauN (m + 1) ∧
      (∀ x ∈ K, c_lo ≤ inner ℝ n_d x ∧ inner ℝ n_d x ≤ c_hi) ∧
      (∀ σ : CubeVert m,
        (∃ p ∈ residualEdge K d σ, inner ℝ n_d p = c_hi) ∧
        (∃ p ∈ residualEdge K d σ, inner ℝ n_d p = c_lo)) := by
  have hn : 2 ≤ m + 1 := by omega
  have hex : ∀ σ : CubeVert m, ∃ (pP yP pM yM : Rn (m + 1)),
      pP ∈ residualEdge K d σ ∧ yP ∈ activeFace K pP ∧ 0 < yP d ∧
      pM ∈ residualEdge K d σ ∧ yM ∈ activeFace K pM ∧ yM d < 0 ∧
      ∑ j : Fin m, bsign (σ j) * (yP (d.succAbove j) / yP d + yM (d.succAbove j) / (-yM d)) ≤ 0 :=
    fun σ => single_edge_alternative hm hK h_inner h_outer d σ (hno σ)
  choose pP yP pM yM hpP hyP hyP_pos hpM hyM hyM_neg hobstr using hex
  let xP : CubeVert m → Fin m → ℝ := fun σ j => pP σ (d.succAbove j)
  let zP : CubeVert m → ℝ := fun σ => pP σ d
  let aP : CubeVert m → Fin m → ℝ := fun σ j => yP σ (d.succAbove j) / yP σ d
  let xM : CubeVert m → Fin m → ℝ := fun σ j => pM σ (d.succAbove j)
  let zM : CubeVert m → ℝ := fun σ => -(pM σ d)
  let aM : CubeVert m → Fin m → ℝ := fun σ j => yM σ (d.succAbove j) / (-yM σ d)
  -- Localization for `xP` and `xM`
  have hlocP : ∀ σ j, 1 - rN (m + 1) ≤ bsign (σ j) * xP σ j ∧ bsign (σ j) * xP σ j ≤ 1 := fun σ j => by
    have h1 := (residualEdge_loc hm hK h_inner h_outer d σ (hpP σ) j).le
    have hK_p : pP σ ∈ K := (convexBody_frontier_eq hK ▸ (hpP σ).1).1
    have h2 : |pP σ (d.succAbove j)| ≤ 1 := h_outer hK_p (d.succAbove j)
    refine ⟨h1, ?_⟩
    have := abs_le.mp h2; cases σ j <;> simp [xP] <;> linarith
  have hlocM : ∀ σ j, 1 - rN (m + 1) ≤ bsign (σ j) * xM σ j ∧ bsign (σ j) * xM σ j ≤ 1 := fun σ j => by
    have h1 := (residualEdge_loc hm hK h_inner h_outer d σ (hpM σ) j).le
    have hK_p : pM σ ∈ K := (convexBody_frontier_eq hK ▸ (hpM σ).1).1
    have h2 : |pM σ (d.succAbove j)| ≤ 1 := h_outer hK_p (d.succAbove j)
    refine ⟨h1, ?_⟩
    have := abs_le.mp h2; cases σ j <;> simp [xM] <;> linarith
  -- Cyclic monotonicity for `(xP, zP, aP)` and `(xM, zM, aM)`!
  have hmonoP : ∀ σ τ, 0 ≤ (∑ j : Fin m, aP σ j * (xP σ j - xP τ j)) + (zP σ - zP τ) := by
    intro σ τ
    have hpτK : pP τ ∈ K := (convexBody_frontier_eq hK ▸ (hpP τ).1).1
    have hle : inner ℝ (yP σ) (pP τ) ≤ inner ℝ (yP σ) (pP σ) := by
      rw [(hyP σ).2]; exact (hyP σ).1 (pP τ) hpτK
    rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_succAbove _ d, Fin.sum_univ_succAbove _ d] at hle
    have hpos := hyP_pos σ
    have hdiff : 0 ≤ (yP σ d * (pP σ d - pP τ d)) +
        ∑ j : Fin m, yP σ (d.succAbove j) * (pP σ (d.succAbove j) - pP τ (d.succAbove j)) := by
      have h1 : ∑ j : Fin m, yP σ (d.succAbove j) * (pP σ (d.succAbove j) - pP τ (d.succAbove j)) =
          (∑ j : Fin m, yP σ (d.succAbove j) * pP σ (d.succAbove j)) -
          ∑ j : Fin m, yP σ (d.succAbove j) * pP τ (d.succAbove j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hdiv : ((∑ j : Fin m, aP σ j * (xP σ j - xP τ j)) + (zP σ - zP τ)) * yP σ d =
        (yP σ d * (pP σ d - pP τ d)) +
        ∑ j : Fin m, yP σ (d.succAbove j) * (pP σ (d.succAbove j) - pP τ (d.succAbove j)) := by
      dsimp only [aP, xP, zP]
      rw [add_mul, Finset.sum_mul]
      have hsum : ∑ j : Fin m, yP σ (d.succAbove j) / yP σ d * (pP σ (d.succAbove j) - pP τ (d.succAbove j)) * yP σ d =
          ∑ j : Fin m, yP σ (d.succAbove j) * (pP σ (d.succAbove j) - pP τ (d.succAbove j)) :=
        Finset.sum_congr rfl fun j _ => by field_simp [hpos.ne']
      rw [hsum]; ring
    nlinarith
  have hmonoM : ∀ σ τ, 0 ≤ (∑ j : Fin m, aM σ j * (xM σ j - xM τ j)) + (zM σ - zM τ) := by
    intro σ τ
    have hpτK : pM τ ∈ K := (convexBody_frontier_eq hK ▸ (hpM τ).1).1
    have hle : inner ℝ (yM σ) (pM τ) ≤ inner ℝ (yM σ) (pM σ) := by
      rw [(hyM σ).2]; exact (hyM σ).1 (pM τ) hpτK
    rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_succAbove _ d, Fin.sum_univ_succAbove _ d] at hle
    have hpos : 0 < -yM σ d := by linarith [hyM_neg σ]
    have hdiff : 0 ≤ ((-yM σ d) * (-(pM σ d) - -(pM τ d))) +
        ∑ j : Fin m, yM σ (d.succAbove j) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) := by
      have h1 : ∑ j : Fin m, yM σ (d.succAbove j) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) =
          (∑ j : Fin m, yM σ (d.succAbove j) * pM σ (d.succAbove j)) -
          ∑ j : Fin m, yM σ (d.succAbove j) * pM τ (d.succAbove j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hdiv : ((∑ j : Fin m, aM σ j * (xM σ j - xM τ j)) + (zM σ - zM τ)) * (-yM σ d) =
        ((-yM σ d) * (-(pM σ d) - -(pM τ d))) +
        ∑ j : Fin m, yM σ (d.succAbove j) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) := by
      dsimp only [aM, xM, zM]
      rw [add_mul, Finset.sum_mul]
      have hsum : ∑ j : Fin m, yM σ (d.succAbove j) / (-yM σ d) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) * (-yM σ d) =
          ∑ j : Fin m, yM σ (d.succAbove j) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) :=
        Finset.sum_congr rfl fun j _ => by
          have h1 : yM σ (d.succAbove j) / (-yM σ d) * (-yM σ d) = yM σ (d.succAbove j) :=
            div_mul_cancel₀ _ hpos.ne'
          calc yM σ (d.succAbove j) / (-yM σ d) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) * (-yM σ d)
              = (yM σ (d.succAbove j) / (-yM σ d) * (-yM σ d)) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) := by ring
            _ = yM σ (d.succAbove j) * (pM σ (d.succAbove j) - pM τ (d.succAbove j)) := by rw [h1]
      rw [hsum]; ring
    nlinarith
  -- Apply Step 2 Coercivity to BOTH `aP` and `aM`!
  have ⟨hSP_nn, hSP_const⟩ := hypercube_cyclic_mono_coercive (rN_pos hn).le (rN_lt_one hn)
    (fun hm2 => step2_contract_nd hm2) hlocP hmonoP
  have ⟨hSM_nn, hSM_const⟩ := hypercube_cyclic_mono_coercive (rN_pos hn).le (rN_lt_one hn)
    (fun hm2 => step2_contract_nd hm2) hlocM hmonoM
  have hsum_obstr : (∑ σ : CubeVert m, ∑ j : Fin m, bsign (σ j) * aP σ j) +
      (∑ σ : CubeVert m, ∑ j : Fin m, bsign (σ j) * aM σ j) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    have hEq : ∑ j : Fin m, (bsign (σ j) * aP σ j + bsign (σ j) * aM σ j) =
        ∑ j : Fin m, bsign (σ j) * (aP σ j + aM σ j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]; exact hobstr σ
  have hSP0 : ∑ σ : CubeVert m, ∑ j : Fin m, bsign (σ j) * aP σ j = 0 := by linarith
  have hSM0 : ∑ σ : CubeVert m, ∑ j : Fin m, bsign (σ j) * aM σ j = 0 := by linarith
  let σ₀ : CubeVert m := fun _ => true
  let aP_c : Fin m → ℝ := aP σ₀
  let aM_c : Fin m → ℝ := aM σ₀
  have haP_eq : ∀ σ j, aP σ j = aP_c j := fun σ j => hSP_const hSP0 σ σ₀ j
  have haM_eq : ∀ σ j, aM σ j = aM_c j := fun σ j => hSM_const hSM0 σ σ₀ j
  -- Deduce `aM_c j = -aP_c j` from `hobstr` at `σ* j = decide (0 ≤ aP_c j + aM_c j)`!
  have haM_neg : ∀ j : Fin m, aM_c j = -aP_c j := by
    let σs : CubeVert m := fun j => decide (0 ≤ aP_c j + aM_c j)
    have hle := hobstr σs
    have hcongr : ∑ j : Fin m, bsign (σs j) * (aP σs j + aM σs j) =
        ∑ j : Fin m, |aP_c j + aM_c j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [haP_eq σs j, haM_eq σs j]
      dsimp only [σs]
      by_cases h : 0 ≤ aP_c j + aM_c j
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    rw [hcongr] at hle
    have hsum0 : ∑ j : Fin m, |aP_c j + aM_c j| = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    intro j
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 j (Finset.mem_univ j)
    linarith [abs_eq_zero.mp hj0]
  -- Define the single slab normal `n_d` and tight slab bounds `c_lo, c_hi`!
  let n_d : Rn (m + 1) := ofCoords (d.insertNth 1 aP_c)
  let c_hi : ℝ := 1 / yP σ₀ d
  let c_lo : ℝ := -(1 / (-yM σ₀ d))
  have hyP_vec : ∀ σ : CubeVert m, yP σ = (yP σ d) • n_d := fun σ => by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hid : i = d
    · subst hid; simp [n_d]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hid
      have hpos := hyP_pos σ
      have hj := haP_eq σ j
      simp only [n_d, ofCoords_apply, Fin.insertNth_apply_succAbove]
      dsimp only [aP] at hj
      rw [← hj]; field_simp [hpos.ne']
  have hyM_vec : ∀ σ : CubeVert m, yM σ = (-yM σ d) • (-n_d) := fun σ => by
    ext i
    rw [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    by_cases hid : i = d
    · subst hid; simp [n_d]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hid
      have hpos : 0 < -yM σ d := by linarith [hyM_neg σ]
      have hj := (haM_eq σ j).trans (haM_neg j)
      simp only [n_d, ofCoords_apply, Fin.insertNth_apply_succAbove]
      dsimp only [aM] at hj
      have : yM σ (d.succAbove j) / (-yM σ d) = -aP_c j := hj
      have h1 : yM σ (d.succAbove j) = (-yM σ d) * (-aP_c j) := by
        rw [← this, mul_comm, div_mul_cancel₀ _ hpos.ne']
      exact h1
  have hK_hi : ∀ x ∈ K, inner ℝ n_d x ≤ c_hi := by
    intro x hx
    have hle := (hyP σ₀).1 x hx
    rw [hyP_vec σ₀, real_inner_smul_left] at hle
    have hpos := hyP_pos σ₀
    dsimp only [c_hi]; rw [le_div_iff₀ hpos]; linarith
  have hK_lo : ∀ x ∈ K, c_lo ≤ inner ℝ n_d x := by
    intro x hx
    have hle := (hyM σ₀).1 x hx
    rw [hyM_vec σ₀, real_inner_smul_left, inner_neg_left] at hle
    have hpos : 0 < -yM σ₀ d := by linarith [hyM_neg σ₀]
    dsimp only [c_lo]; rw [neg_le, le_div_iff₀ hpos]; linarith
  have hhit_hi : ∀ σ : CubeVert m, inner ℝ n_d (pP σ) = c_hi := by
    intro σ
    have h1 : inner ℝ n_d (pP σ) ≤ c_hi := hK_hi _ (convexBody_frontier_eq hK ▸ (hpP σ).1).1
    have h2 : inner ℝ (yP σ) (pP σ₀) ≤ 1 := (hyP σ).1 _ (convexBody_frontier_eq hK ▸ (hpP σ₀).1).1
    have h3 : inner ℝ (yP σ) (pP σ) = 1 := (hyP σ).2
    have h4 : inner ℝ (yP σ₀) (pP σ₀) = 1 := (hyP σ₀).2
    rw [hyP_vec σ, real_inner_smul_left] at h2 h3
    rw [hyP_vec σ₀, real_inner_smul_left] at h4
    have hpos1 := hyP_pos σ; have hpos0 := hyP_pos σ₀
    have hc0 : inner ℝ n_d (pP σ₀) = c_hi := by
      dsimp only [c_hi]; rw [eq_div_iff hpos0.ne']; linarith
    have hc1 : c_hi ≤ inner ℝ n_d (pP σ) := by
      rw [hc0] at h2; nlinarith
    linarith
  have hhit_lo : ∀ σ : CubeVert m, inner ℝ n_d (pM σ) = c_lo := by
    intro σ
    have h1 : c_lo ≤ inner ℝ n_d (pM σ) := hK_lo _ (convexBody_frontier_eq hK ▸ (hpM σ).1).1
    have h2 : inner ℝ (yM σ) (pM σ₀) ≤ 1 := (hyM σ).1 _ (convexBody_frontier_eq hK ▸ (hpM σ₀).1).1
    have h3 : inner ℝ (yM σ) (pM σ) = 1 := (hyM σ).2
    have h4 : inner ℝ (yM σ₀) (pM σ₀) = 1 := (hyM σ₀).2
    rw [hyM_vec σ, real_inner_smul_left, inner_neg_left] at h2 h3
    rw [hyM_vec σ₀, real_inner_smul_left, inner_neg_left] at h4
    have hpos1 : 0 < -yM σ d := by linarith [hyM_neg σ]
    have hpos0 : 0 < -yM σ₀ d := by linarith [hyM_neg σ₀]
    have hc0 : inner ℝ n_d (pM σ₀) = c_lo := by
      dsimp only [c_lo]
      have h1 : (-inner ℝ n_d (pM σ₀)) * (-yM σ₀ d) = 1 := by linarith
      have h2 : -inner ℝ n_d (pM σ₀) = 1 / (-yM σ₀ d) := eq_div_of_mul_eq hpos0.ne' h1
      linarith
    have hc1 : inner ℝ n_d (pM σ) ≤ c_lo := by
      rw [hc0] at h2; nlinarith
    linarith
  -- Slope bound `∑ j, |aP_c j| ≤ tauN (m + 1)`!
  have hslope : ∑ j : Fin m, |n_d (d.succAbove j)| ≤ tauN (m + 1) := by
    let σ_opp : CubeVert m := fun j => decide (aP_c j < 0)
    let q : Rn (m + 1) := (1 - epsN (m + 1)) • ofCoords (d.insertNth 1 (fun j => -bsign (σ_opp j)))
    have hqK : q ∈ K := h_inner ⟨ofCoords (d.insertNth 1 (fun j => -bsign (σ_opp j))), fun i => by
      by_cases hid : i = d
      · subst hid; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hid
        simp [abs_bsign], rfl⟩
    have hle : inner ℝ n_d q ≤ inner ℝ n_d (pP σ_opp) := by
      rw [hhit_hi σ_opp]; exact hK_hi q hqK
    rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_succAbove _ d, Fin.sum_univ_succAbove _ d] at hle
    have hp_cube : |pP σ_opp d| ≤ 1 := h_outer (convexBody_frontier_eq hK ▸ (hpP σ_opp).1).1 d
    have hq_d : n_d d * q d = 1 - epsN (m + 1) := by simp [n_d, q]
    have hp_d : n_d d * pP σ_opp d ≤ 1 := by simp [n_d]; exact (abs_le.mp hp_cube).2
    have hq_j : ∑ j : Fin m, n_d (d.succAbove j) * q (d.succAbove j) =
        (1 - epsN (m + 1)) * ∑ j : Fin m, |aP_c j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [n_d, q, PiLp.smul_apply, smul_eq_mul, ofCoords_apply, Fin.insertNth_apply_succAbove]
      dsimp only [σ_opp]
      by_cases h : aP_c j < 0
      · simp [h, abs_of_neg h]; ring
      · simp [h, abs_of_nonneg (not_lt.mp h)]; ring
    have hp_j : ∑ j : Fin m, n_d (d.succAbove j) * pP σ_opp (d.succAbove j) ≤
        -(1 - rN (m + 1)) * ∑ j : Fin m, |aP_c j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [n_d, ofCoords_apply, Fin.insertNth_apply_succAbove]
      have hlj := (hlocP σ_opp j).1
      dsimp only [xP] at hlj
      dsimp only [σ_opp] at hlj ⊢
      by_cases h : aP_c j < 0
      · simp only [h, decide_true, bsign_true, one_mul] at hlj
        rw [abs_of_neg h]; nlinarith
      · simp only [h, decide_false, bsign_false, neg_one_mul] at hlj
        rw [abs_of_nonneg (not_lt.mp h)]; nlinarith
    have hcongr : ∑ j : Fin m, |n_d (d.succAbove j)| = ∑ j : Fin m, |aP_c j| :=
      Finset.sum_congr rfl fun j _ => by simp [n_d]
    rw [hcongr]
    have hcomb : (2 - epsN (m + 1) - rN (m + 1)) * ∑ j : Fin m, |aP_c j| ≤ epsN (m + 1) := by
      linarith
    have hden_pos : 0 < 2 - epsN (m + 1) - rN (m + 1) := by
      have := epsN_lt_fifth hn; have := rN_lt_one hn; linarith
    rw [← tauN_eq hn, le_div_iff₀ hden_pos]; linarith
  refine ⟨n_d, c_lo, c_hi, by simp [n_d], hslope, fun x hx => ⟨hK_lo x hx, hK_hi x hx⟩,
    fun σ => ⟨⟨pP σ, hpP σ, hhit_hi σ⟩, ⟨pM σ, hpM σ, hhit_lo σ⟩⟩⟩

/-! ### Part 3: All-Dimension Neumann `ℓ₁` Missing-Corner Contraction & Parallelotope Rigidity -/

/-- Sign-flip orthogonal symmetry `x ↦ (ω_i * x_i)` on `ℝⁿ`. -/
def signFlipEquiv {n : ℕ} (ω : Fin n → Bool) : Rn n ≃L[ℝ] Rn n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ofCoords (fun i => bsign (ω i) * x i)
      invFun := fun x => ofCoords (fun i => bsign (ω i) * x i)
      left_inv := fun x => by
        ext i; simp only [ofCoords_apply, ← mul_assoc, bsign_mul_self, one_mul]
      right_inv := fun x => by
        ext i; simp only [ofCoords_apply, ← mul_assoc, bsign_mul_self, one_mul]
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun c u => by ext i; simp; ring }

lemma signFlipEquiv_apply {n : ℕ} (ω : Fin n → Bool) (x : Rn n) (i : Fin n) :
    signFlipEquiv ω x i = bsign (ω i) * x i := rfl

lemma signFlipEquiv_image_unitCube {n : ℕ} (ω : Fin n → Bool) :
    signFlipEquiv ω '' unitCube n = unitCube n := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [signFlipEquiv_apply, abs_mul, abs_bsign, one_mul]; exact hx i
  · intro hy
    refine ⟨signFlipEquiv ω y, fun i => ?_, ?_⟩
    · rw [signFlipEquiv_apply, abs_mul, abs_bsign, one_mul]; exact hy i
    · ext i; simp only [signFlipEquiv_apply, ← mul_assoc, bsign_mul_self, one_mul]

/-- **Neumann `ℓ₁` Basis Expansion (All Dimensions `n`)**:
If `n_vec : Fin n → Rn n` has diagonal `n_vec i i = 1` and off-diagonal row `ℓ₁`-sums `≤ τ < 1`,
then every `y : Rn n` expands as `y = ∑ i, β i • n_vec i` with `∑ i, |β i - y i| ≤ (τ/(1-τ)) ∑ i, |y i|`. -/
lemma near_id_basis_expand {n : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {n_vec : Fin n → Rn n}
    (hdiag : ∀ i : Fin n, n_vec i i = 1)
    (hoff : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |n_vec i j| ≤ τ)
    (y : Rn n) :
    ∃ β : Fin n → ℝ, y = ∑ i : Fin n, β i • n_vec i ∧
      ∑ i : Fin n, |β i - y i| ≤ (τ / (1 - τ)) * ∑ i : Fin n, |y i| := by
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun β k => ∑ i : Fin n, β i * n_vec i k
      map_add' := fun u v => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext k; simp [Finset.mul_sum, mul_assoc] }
  have hnorm_err : ∀ β : Fin n → ℝ,
      ∑ k : Fin n, |T β k - β k| ≤ τ * ∑ i : Fin n, |β i| := by
    intro β
    have hterm : ∀ k : Fin n, |T β k - β k| ≤ ∑ i ∈ Finset.univ.erase k, |β i| * |n_vec i k| := by
      intro k
      have heq : T β k - β k = ∑ i ∈ Finset.univ.erase k, β i * n_vec i k := by
        change (∑ i : Fin n, β i * n_vec i k) - β k = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, mul_one]
        ring
      rw [heq]
      calc |∑ i ∈ Finset.univ.erase k, β i * n_vec i k|
          ≤ ∑ i ∈ Finset.univ.erase k, |β i * n_vec i k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.erase k, |β i| * |n_vec i k| :=
            Finset.sum_congr rfl fun i _ => abs_mul _ _
    have hsum1 : ∑ k : Fin n, |T β k - β k| ≤
        ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, |β i| * |n_vec i k| :=
      Finset.sum_le_sum fun k _ => hterm k
    have hswap : ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, |β i| * |n_vec i k| =
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, |β i| * |n_vec i k| := by
      have h1 : ∀ k : Fin n, ∑ i ∈ Finset.univ.erase k, |β i| * |n_vec i k| =
          ∑ i : Fin n, if i = k then 0 else |β i| * |n_vec i k| := fun k => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun i hi => (if_neg (Finset.mem_erase.mp hi).1).symm
      have h2 : ∀ i : Fin n, ∑ k ∈ Finset.univ.erase i, |β i| * |n_vec i k| =
          ∑ k : Fin n, if i = k then 0 else |β i| * |n_vec i k| := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun k hk => (if_neg (Finset.mem_erase.mp hk).1.symm).symm
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap] at hsum1
    calc ∑ k : Fin n, |T β k - β k|
        ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, |β i| * |n_vec i k| := hsum1
      _ = ∑ i : Fin n, |β i| * ∑ k ∈ Finset.univ.erase i, |n_vec i k| :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin n, |β i| * τ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hoff i) (abs_nonneg _)
      _ = τ * ∑ i : Fin n, |β i| := by rw [← Finset.sum_mul, mul_comm]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro β hβ0
    have h1 := hnorm_err β
    simp only [hβ0, Pi.zero_apply, zero_sub, abs_neg] at h1
    have hsum0 : ∑ i : Fin n, |β i| = 0 := by
      have hnn : 0 ≤ ∑ i : Fin n, |β i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    ext i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    exact abs_eq_zero.mp hi0
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨β, hβ⟩ := hsurj (fun k => y k)
  refine ⟨β, ?_, ?_⟩
  · ext k
    have hk := congrFun hβ k
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hk
    rw [← hk]
    change (∑ i : Fin n, β i * n_vec i k) = (∑ i : Fin n, β i • n_vec i) k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · have herr := hnorm_err β
    have hcongr : ∑ k : Fin n, |β k - y k| = ∑ k : Fin n, |T β k - β k| :=
      Finset.sum_congr rfl fun k _ => by rw [congrFun hβ k, abs_sub_comm]
    have htri : ∑ i : Fin n, |β i| ≤ (∑ i : Fin n, |y i|) + ∑ i : Fin n, |β i - y i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have : β i = y i + (β i - y i) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    rw [hcongr]
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1τ]
    nlinarith

/-- Invertibility of the diagonally dominant slab matrix `x ↦ (⟨n_vec i, x⟩)_i` on `ℝⁿ`. -/
lemma near_id_matrix_equiv {n : ℕ} {τ : ℝ} (_hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {n_vec : Fin n → Rn n}
    (hdiag : ∀ i : Fin n, n_vec i i = 1)
    (hoff : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |n_vec i j| ≤ τ) :
    ∃ N_eq : Rn n ≃L[ℝ] Rn n, ∀ x i, N_eq x i = inner ℝ (n_vec i) x := by
  let L : Rn n →ₗ[ℝ] Rn n :=
    { toFun := fun x => ofCoords (fun i => inner ℝ (n_vec i) x)
      map_add' := fun u v => by ext i; simp [inner_add_right]
      map_smul' := fun c u => by ext i; simp [real_inner_smul_right] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx0
    by_cases h0 : x = 0
    · exact h0
    · exfalso
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        apply h0; ext i; exact (Finset.notMem_empty i (he ▸ Finset.mem_univ i)).elim
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) hne
      have hxi₀_pos : 0 < |x i₀| := by
        by_contra hle; push Not at hle
        apply h0; ext i
        have := (hi₀_max i (Finset.mem_univ i)).trans hle
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have hrow : inner ℝ (n_vec i₀) x = 0 := by
        have := congrArg (fun v : Rn n => v i₀) hx0; simpa [L] using this
      rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hdiag i₀, one_mul] at hrow
      have hbound : |x i₀| ≤ τ * |x i₀| := by
        have h1 : x i₀ = -(∑ j ∈ Finset.univ.erase i₀, n_vec i₀ j * x j) := by linarith
        conv_lhs => rw [h1, abs_neg]
        calc |∑ j ∈ Finset.univ.erase i₀, n_vec i₀ j * x j|
            ≤ ∑ j ∈ Finset.univ.erase i₀, |n_vec i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i₀, |n_vec i₀ j| * |x j| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, |n_vec i₀ j| * |x i₀| :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
          _ = (∑ j ∈ Finset.univ.erase i₀, |n_vec i₀ j|) * |x i₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ τ * |x i₀| := mul_le_mul_of_nonneg_right (hoff i₀) (abs_nonneg _)
      nlinarith
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv, fun _ _ => rfl⟩

/-- **Step 3 (All-Dimension Missing-Corner Contraction)**:
Given `n = m + 1 ≥ 2` near-orthogonal parallel upper facets `⟨n_vec i, x⟩ ≤ d_vec i` attained at
`q i ∈ K ∩ [0, 1]ⁿ` such that for every `i ≠ j`, `q i` has an active normal `y` with
`(1/4) * y j ≥ ∑_{k ≠ j} y k`, all `n` facets are simultaneously attained at `q 0` (so the corner
lies in `K`)! -/
lemma missing_corner_contraction {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))}
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1))
    {n_vec : Fin (m + 1) → Rn (m + 1)} {d_vec : Fin (m + 1) → ℝ}
    (hdiag : ∀ i, n_vec i i = 1)
    (hoff : ∀ i, ∑ k ∈ Finset.univ.erase i, |n_vec i k| ≤ tauN (m + 1))
    (hK_le : ∀ i, ∀ x ∈ K, inner ℝ (n_vec i) x ≤ d_vec i)
    {q : Fin (m + 1) → Rn (m + 1)}
    (hqK : ∀ i, q i ∈ K)
    (hq_pos : ∀ i k, 0 ≤ q i k)
    (hq_hit : ∀ i, inner ℝ (n_vec i) (q i) = d_vec i)
    (hfail : ∀ i j : Fin (m + 1), i ≠ j →
      ∃ y ∈ activeFace K (q i), (1 / 4 : ℝ) * y j ≥ (∑ k : Fin (m + 1), y k) - y j) :
    ∀ j : Fin (m + 1), inner ℝ (n_vec j) (q ⟨0, by omega⟩) = d_vec j := by
  have hn : 2 ≤ m + 1 := by omega
  let ε := epsN (m + 1)
  let τ := tauN (m + 1)
  have hτ0 : 0 < τ := tauN_pos hn
  have hτ1 : τ < 1 := (tauN_le hn).trans_lt (by norm_num)
  have hε0 : 0 < ε := epsN_pos hn
  have hε1 : ε < 1 / 5 := epsN_lt_fifth hn
  have ⟨hbud1, hbud2, _⟩ := step3_budget_nd hn
  -- Slack `s j x = d_vec j - ⟨n_vec j, x⟩ ≥ 0` on `K`.
  let s : Fin (m + 1) → Rn (m + 1) → ℝ := fun j x => d_vec j - inner ℝ (n_vec j) x
  have hs_nn : ∀ j, ∀ x ∈ K, 0 ≤ s j x := fun j x hx => sub_nonneg.mpr (hK_le j x hx)
  have hs_self : ∀ i, s i (q i) = 0 := fun i => sub_eq_zero.mpr (hq_hit i).symm
  -- Let `M = max_{i, j} s j (q i)`.
  have hne_pair : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne_pair (fun p : Fin (m + 1) × Fin (m + 1) => s p.2 (q p.1))
  have hM_ge : ∀ i j : Fin (m + 1), s j (q i) ≤ M := fun i j =>
    Finset.le_sup' (f := fun p : Fin (m + 1) × Fin (m + 1) => s p.2 (q p.1)) (Finset.mem_univ (i, j))
  have hM_nn : 0 ≤ M := (hs_nn ⟨0, by omega⟩ (q ⟨0, by omega⟩) (hqK _)).trans (hM_ge _ _)
  -- Dimension-free cone-to-basis ratio: `0 < β j` and `∑_{k ≠ j} |β k| ≤ (1 / 2) * β j`!
  have hbeta_ratio : ∀ (i j : Fin (m + 1)) (y : Rn (m + 1)),
      y ∈ activeFace K (q i) → (1 / 4 : ℝ) * y j ≥ (∑ k : Fin (m + 1), y k) - y j →
      ∀ β : Fin (m + 1) → ℝ,
        (∑ k : Fin (m + 1), |β k - y k|) ≤ (τ / (1 - τ)) * ∑ k : Fin (m + 1), |y k| →
        0 < β j ∧ ∑ k ∈ Finset.univ.erase j, |β k| ≤ (1 / 2 : ℝ) * β j := by
    intro i j y hy hcone β herr
    have hl1 := polar_l1_bound h_inner hy.1
    have hq_cube := h_outer (hqK i)
    have hxy : ∑ k : Fin (m + 1), y k * q i k = 1 := by rw [← inner_eq_sum]; exact hy.2
    have hdec : ∀ v : ℝ, |v| = max v 0 + max (-v) 0 ∧ v = max v 0 - max (-v) 0 := fun v => by
      rcases le_total 0 v with hv | hv
      · exact ⟨by rw [abs_of_nonneg hv, max_eq_left hv, max_eq_right (by linarith), add_zero],
               by rw [max_eq_left hv, max_eq_right (by linarith), sub_zero]⟩
      · exact ⟨by rw [abs_of_nonpos hv, max_eq_right hv, max_eq_left (by linarith), zero_add],
               by rw [max_eq_right hv, max_eq_left (by linarith), zero_sub, neg_neg]⟩
    let P := ∑ k : Fin (m + 1), max (y k) 0
    let N := ∑ k : Fin (m + 1), max (-(y k)) 0
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hN_nn : 0 ≤ N := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hl1_eq : ∑ k : Fin (m + 1), |y k| = P + N := by
      dsimp only [P, N]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (hdec (y k)).1
    have hsum_eq : ∑ k : Fin (m + 1), y k = P - N := by
      dsimp only [P, N]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => (hdec (y k)).2
    have h1_le_P : 1 ≤ P := by
      rw [← hxy]
      refine Finset.sum_le_sum fun k _ => ?_
      have hqk0 : 0 ≤ q i k := hq_pos i k
      have hqk1 : q i k ≤ 1 := (abs_le.mp (hq_cube k)).2
      rcases le_total 0 (y k) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    have hP_pos : 0 < P := by linarith
    have hN_le : N ≤ (ε / (1 - ε)) * P := by
      rw [hl1_eq] at hl1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    have hyj_lb : (4 / 5 : ℝ) * (P - N) ≤ y j := by rw [hsum_eq] at hcone; linarith
    have hyj_pos : 0 < y j := by
      have hPN : 0 < P - N := by
        have : ε / (1 - ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      linarith
    have hβj_lb : y j - |β j - y j| ≤ β j := by linarith [(abs_le.mp (le_refl |β j - y j|)).1]
    have hsum_off : ∑ k ∈ Finset.univ.erase j, |β k| ≤
        (∑ k ∈ Finset.univ.erase j, |y k|) + ∑ k ∈ Finset.univ.erase j, |β k - y k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have : β k = y k + (β k - y k) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have herase_y : ∑ k ∈ Finset.univ.erase j, |y k| = (P + N) - y j := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun k => |y k|) (Finset.mem_univ j)
      rw [abs_of_pos hyj_pos, hl1_eq] at h1; linarith
    have herase_err : ∑ k ∈ Finset.univ.erase j, |β k - y k| =
        (∑ k : Fin (m + 1), |β k - y k|) - |β j - y j| := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun k => |β k - y k|) (Finset.mem_univ j)
      linarith
    rw [hl1_eq] at herr
    have hdj_nn : 0 ≤ |β j - y j| := abs_nonneg _
    have hdj_le : |β j - y j| ≤ ∑ k : Fin (m + 1), |β k - y k| :=
      Finset.single_le_sum (f := fun k => |β k - y k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hτ_nn : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
    constructor
    · -- `0 < β j`
      have h1 : (4 / 5 : ℝ) * (P - N) - (τ / (1 - τ)) * (P + N) ≤ β j := by
        linarith only [hyj_lb, hβj_lb, hdj_le, herr]
      have h2 : (4 / 5 : ℝ) * (1 - ε / (1 - ε)) * P - (τ / (1 - τ)) * (1 + ε / (1 - ε)) * P ≤
          (4 / 5 : ℝ) * (P - N) - (τ / (1 - τ)) * (P + N) := by
        nlinarith only [hN_le, hτ_nn]
      have h3 : 0 < ((4 / 5 : ℝ) * (1 - ε / (1 - ε)) - (τ / (1 - τ)) * (1 + ε / (1 - ε))) * P :=
        mul_pos hbud2 hP_pos
      linarith only [h1, h2, h3]
    · -- `∑_{k ≠ j} |β k| ≤ (1 / 2) * β j`
      have h1 : (∑ k ∈ Finset.univ.erase j, |β k|) - (1 / 2 : ℝ) * β j ≤
          (1 + τ / (1 - τ)) * (P + N) - (3 / 2 : ℝ) * y j := by
        linarith only [hsum_off, herase_y, herase_err, herr, hβj_lb, hdj_nn]
      have h2 : (1 + τ / (1 - τ)) * (P + N) - (3 / 2 : ℝ) * y j ≤
          (τ / (1 - τ) - 1 / 5) * P + (11 / 5 + τ / (1 - τ)) * N := by
        linarith only [hyj_lb]
      have h3 : (τ / (1 - τ) - 1 / 5) * P + (11 / 5 + τ / (1 - τ)) * N ≤
          (τ / (1 - τ) - 1 / 5 + (11 / 5 + τ / (1 - τ)) * (ε / (1 - ε))) * P := by
        nlinarith only [hN_le, hτ_nn]
      have h4 : (τ / (1 - τ) - 1 / 5 + (11 / 5 + τ / (1 - τ)) * (ε / (1 - ε))) * P ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hbud1 hP_pos.le
      linarith only [h1, h2, h3, h4]
  -- Prove `s j (q i) ≤ (1 / 2) * M` for EVERY pair `(i, j)`!
  have hhalf : ∀ i j : Fin (m + 1), s j (q i) ≤ (1 / 2 : ℝ) * M := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hs_self i]; linarith
    · obtain ⟨y, hy, hcone⟩ := hfail i j hij
      obtain ⟨β, hyeq, herr⟩ := near_id_basis_expand hτ0.le hτ1 hdiag hoff y
      obtain ⟨hβj_pos, hβ_rat⟩ := hbeta_ratio i j y hy hcone β herr
      -- Evaluate `⟨y, q j - q i⟩ ≤ 0` in the `{n_vec k}` basis!
      have hle : inner ℝ y (q j) ≤ inner ℝ y (q i) := by rw [hy.2]; exact hy.1 (q j) (hqK j)
      have heval : 0 ≤ ∑ k : Fin (m + 1), β k * (s k (q j) - s k (q i)) := by
        have h1 : inner ℝ y (q i) - inner ℝ y (q j) =
            ∑ k : Fin (m + 1), β k * (s k (q j) - s k (q i)) := by
          rw [hyeq, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [real_inner_smul_left, real_inner_smul_left]
          dsimp only [s]; ring
        linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hs_self j, zero_sub] at heval
      have hoff_le : ∑ k ∈ Finset.univ.erase j, β k * (s k (q j) - s k (q i)) ≤
          (∑ k ∈ Finset.univ.erase j, |β k|) * M := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        have hdiff : |s k (q j) - s k (q i)| ≤ M := by
          rw [abs_le]; constructor <;>
            linarith [hs_nn k (q j) (hqK j), hs_nn k (q i) (hqK i), hM_ge j k, hM_ge i k]
        calc β k * (s k (q j) - s k (q i))
            ≤ |β k * (s k (q j) - s k (q i))| := le_abs_self _
          _ = |β k| * |s k (q j) - s k (q i)| := abs_mul _ _
          _ ≤ |β k| * M := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      have hmul : β j * s j (q i) ≤ (∑ k ∈ Finset.univ.erase j, |β k|) * M := by linarith
      nlinarith
  have hM_le : M ≤ (1 / 2 : ℝ) * M := Finset.sup'_le _ _ fun p _ => hhalf p.1 p.2
  have hM0 : M = 0 := by linarith
  intro j
  have hs0 : s j (q ⟨0, by omega⟩) = 0 :=
    le_antisymm ((hM_ge ⟨0, by omega⟩ j).trans_eq hM0) (hs_nn j _ (hqK _))
  dsimp only [s] at hs0; linarith

/-- **All-Dimension Near-Cube Rigidity (Standard Position, Illumination Form)**:
For every `m ≥ 1` (`n = m + 1 ≥ 2`), if `(1 - 1/(8n)) • Q_n ⊆ K ⊆ Q_n` and `K` is not a
parallelotope, then `∂K` is illuminated by `2^n - 1` nonzero directions. -/
theorem near_cube_standard_illumination {m : ℕ} (hm : 1 ≤ m) {K : Set (Rn (m + 1))}
    (hK : IsConvexBody K) (h_not_para : ¬ IsParallelotope K)
    (h_inner : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ K)
    (h_outer : K ⊆ unitCube (m + 1)) :
    ∃ u : Fin (2 ^ (m + 1) - 1) → Rn (m + 1), (∀ i, u i ≠ 0) ∧ IlluminatesBoundary K u := by
  have hn : 2 ≤ m + 1 := by omega
  by_cases hgood : ∃ (d : Fin (m + 1)) (σ : CubeVert m) (t : ℝ),
      ∀ x ∈ residualEdge K d σ, Illuminates K (dExtra d σ t) x
  · rcases hgood with ⟨d, σ, t, ht⟩
    exact illumination_of_edge_t hm d σ t ht
  · exfalso
    push Not at hgood
    have hslab : ∀ d : Fin (m + 1), ∃ (n_d : Rn (m + 1)) (c_lo c_hi : ℝ),
        n_d d = 1 ∧
        (∑ j : Fin m, |n_d (d.succAbove j)|) ≤ tauN (m + 1) ∧
        (∀ x ∈ K, c_lo ≤ inner ℝ n_d x ∧ inner ℝ n_d x ≤ c_hi) ∧
        (∀ σ : CubeVert m,
          (∃ p ∈ residualEdge K d σ, inner ℝ n_d p = c_hi) ∧
          (∃ p ∈ residualEdge K d σ, inner ℝ n_d p = c_lo)) :=
      fun d => single_axis_slab_rigidity hm hK h_inner h_outer d (fun σ ⟨t, ht⟩ =>
        let ⟨x, hx, hni⟩ := hgood d σ t; hni (ht x hx))
    choose n_vec c_lo c_hi hdiag hslope_sub hK_slab hhits using hslab
    have hoff : ∀ i : Fin (m + 1), ∑ k ∈ Finset.univ.erase i, |n_vec i k| ≤ tauN (m + 1) := by
      intro i
      have heq : ∑ k ∈ Finset.univ.erase i, |n_vec i k| = ∑ j : Fin m, |n_vec i (i.succAbove j)| := by
        have h1 := Fin.sum_univ_succAbove (fun k => |n_vec i k|) i
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun k => |n_vec i k|) (Finset.mem_univ i)
        linarith
      rw [heq]; exact hslope_sub i
    -- Prove EVERY one of the `2^(m+1)` slab corners `ω : Fin (m+1) → Bool` belongs to `K`!
    have hall_corners : ∀ ω : Fin (m + 1) → Bool, ∃ v ∈ K,
        ∀ i : Fin (m + 1), inner ℝ (n_vec i) v = if ω i then c_hi i else c_lo i := by
      intro ω
      let F := signFlipEquiv ω
      have hF_cube : F '' unitCube (m + 1) = unitCube (m + 1) := signFlipEquiv_image_unitCube ω
      have hFK : IsConvexBody (F '' K) := isConvexBody_image_linearEquiv hK F
      have hF_in : (fun z : Rn (m + 1) => (1 - epsN (m + 1)) • z) '' unitCube (m + 1) ⊆ F '' K := by
        rintro _ ⟨z, hz, rfl⟩
        have hz' : F z ∈ unitCube (m + 1) := hF_cube ▸ mem_image_of_mem F hz
        have hmem : (1 - epsN (m + 1)) • F z ∈ K := h_inner ⟨F z, hz', rfl⟩
        refine ⟨(1 - epsN (m + 1)) • F z, hmem, ?_⟩
        rw [map_smul]
        congr 1
        ext k; simp only [F, signFlipEquiv_apply, ← mul_assoc, bsign_mul_self, one_mul]
      have hF_out : F '' K ⊆ unitCube (m + 1) := by rw [← hF_cube]; exact image_mono h_outer
      have hF0 : (0 : Rn (m + 1)) ∈ interior (F '' K) :=
        zero_mem_interior_of_smul_unitCube (by linarith [epsN_lt_fifth hn]) hF_in
      -- Reflected normals `nF i` and bounds `dF i`
      let nF : Fin (m + 1) → Rn (m + 1) := fun i =>
        ofCoords (fun k => bsign (ω i) * bsign (ω k) * n_vec i k)
      let dF : Fin (m + 1) → ℝ := fun i => if ω i then c_hi i else -c_lo i
      have hnF_diag : ∀ i, nF i i = 1 := fun i => by
        simp only [nF, ofCoords_apply, bsign_mul_self, one_mul, hdiag i]
      have hnF_off : ∀ i, ∑ k ∈ Finset.univ.erase i, |nF i k| ≤ tauN (m + 1) := fun i => by
        have hcongr : ∑ k ∈ Finset.univ.erase i, |nF i k| = ∑ k ∈ Finset.univ.erase i, |n_vec i k| :=
          Finset.sum_congr rfl fun k _ => by
            simp only [nF, ofCoords_apply, abs_mul, abs_bsign, one_mul]
        rw [hcongr]; exact hoff i
      have hinner_F : ∀ i x, inner ℝ (nF i) (F x) = bsign (ω i) * inner ℝ (n_vec i) x := fun i x => by
        rw [inner_eq_sum, inner_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [nF, F, ofCoords_apply, signFlipEquiv_apply]
        have hsq : bsign (ω k) * bsign (ω k) = 1 := bsign_mul_self (ω k)
        calc bsign (ω i) * bsign (ω k) * n_vec i k * (bsign (ω k) * x k)
            = bsign (ω i) * (bsign (ω k) * bsign (ω k)) * (n_vec i k * x k) := by ring
          _ = bsign (ω i) * (n_vec i k * x k) := by rw [hsq]; ring
      have hFK_le : ∀ i, ∀ z ∈ F '' K, inner ℝ (nF i) z ≤ dF i := by
        rintro i _ ⟨x, hx, rfl⟩
        rw [hinner_F i x]
        dsimp only [dF]
        cases h : ω i
        · simp only [bsign_false, neg_one_mul, Bool.false_eq_true, ↓reduceIte]; linarith [(hK_slab i x hx).1]
        · simp only [bsign_true, one_mul, ↓reduceIte]; exact (hK_slab i x hx).2
      -- Extract `x_hit i ∈ residualEdge K i (ω ∘ i.succAbove)` hitting `dF i`!
      have hq_ex : ∀ i : Fin (m + 1),
          ∃ p ∈ residualEdge K i (fun j => ω (i.succAbove j)), inner ℝ (nF i) (F p) = dF i := by
        intro i
        cases h : ω i
        · obtain ⟨p, hp_res, hp_hit⟩ := (hhits i (fun j => ω (i.succAbove j))).2
          refine ⟨p, hp_res, ?_⟩
          rw [hinner_F i p, h]; simp [dF, h, hp_hit]
        · obtain ⟨p, hp_res, hp_hit⟩ := (hhits i (fun j => ω (i.succAbove j))).1
          refine ⟨p, hp_res, ?_⟩
          rw [hinner_F i p, h]; simp [dF, h, hp_hit]
      choose p_hit hp_res hp_hit using hq_ex
      let q : Fin (m + 1) → Rn (m + 1) := fun i => F (p_hit i)
      have hqK : ∀ i, q i ∈ F '' K := fun i =>
        mem_image_of_mem F (convexBody_frontier_eq hK ▸ (hp_res i).1).1
      have hq_fr : ∀ i, q i ∈ frontier (F '' K) := fun i => by
        have hfr := frontier_image_affine (K := K) F 0
        simp only [add_zero] at hfr
        rw [hfr]; exact mem_image_of_mem F (hp_res i).1
      have hdF_lb : ∀ i, 1 - epsN (m + 1) ≤ dF i := fun i => by
        let w : Rn (m + 1) := ofCoords (fun k => if k = i then 1 else if 0 ≤ nF i k then 1 else -1)
        have hw_cube : w ∈ unitCube (m + 1) := fun k => by
          dsimp only [w, ofCoords_apply]; split_ifs <;> norm_num
        have hmem : (1 - epsN (m + 1)) • w ∈ F '' K := hF_in ⟨w, hw_cube, rfl⟩
        have hle := hFK_le i _ hmem
        rw [real_inner_smul_right, inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
        have hdiag_t : nF i i * w i = 1 := by simp [w, hnF_diag i]
        have hoff_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, nF i k * w k :=
          Finset.sum_nonneg fun k hk => by
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp only [w, ofCoords_apply, hki, ↓reduceIte]
            split_ifs with h <;> linarith
        have h1ε : 0 < 1 - epsN (m + 1) := by linarith [epsN_lt_fifth hn]
        nlinarith
      have hq_pos : ∀ i k, 0 ≤ q i k := by
        intro i k
        by_cases hki : k = i
        · subst k
          have hhit := hp_hit i
          rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hnF_diag i, one_mul] at hhit
          have hq_cube := hF_out (hqK i)
          have hoff_abs : ∑ l ∈ Finset.univ.erase i, nF i l * q i l ≤ tauN (m + 1) := by
            calc ∑ l ∈ Finset.univ.erase i, nF i l * q i l
                ≤ ∑ l ∈ Finset.univ.erase i, |nF i l * q i l| := Finset.sum_le_sum fun _ _ => le_abs_self _
              _ = ∑ l ∈ Finset.univ.erase i, |nF i l| * |q i l| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
              _ ≤ ∑ l ∈ Finset.univ.erase i, |nF i l| * 1 :=
                  Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hq_cube l) (abs_nonneg _)
              _ = ∑ l ∈ Finset.univ.erase i, |nF i l| := by simp
              _ ≤ tauN (m + 1) := hnF_off i
          have ⟨_, _, hbud3⟩ := step3_budget_nd hn
          have := hdF_lb i
          linarith
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          have hloc := residualEdge_loc hm hK h_inner h_outer i (fun j' => ω (i.succAbove j')) (hp_res i) j
          have h1r : 0 < 1 - rN (m + 1) := by linarith [rN_lt_one hn]
          change 0 ≤ bsign (ω (i.succAbove j)) * p_hit i (i.succAbove j)
          linarith
      -- Unified shrunk-direction failure for EVERY `i ≠ j` (works identically for ALL `m ≥ 1`!)
      have hfail : ∀ i j : Fin (m + 1), i ≠ j →
          ∃ y ∈ activeFace (F '' K) (q i), (1 / 4 : ℝ) * y j ≥ (∑ k : Fin (m + 1), y k) - y j := by
        intro i j hij
        obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hij.symm
        let σ_i : CubeVert m := fun l => ω (i.succAbove l)
        let τ_j : CubeVert m := fun l => if l = j₀ then σ_i j₀ else !(σ_i l)
        have hτ_ne : τ_j ≠ fun l => !(σ_i l) := by
          intro hEq
          have h0 := congrFun hEq j₀
          simp only [τ_j, ↓reduceIte] at h0
          cases σ_i j₀ <;> simp at h0
        let u_orig : Rn (m + 1) := dirOf i σ_i τ_j (!(ω i))
        have hnot_orig : ¬ Illuminates K u_orig (p_hit i) := (hp_res i).2 τ_j hτ_ne (!(ω i))
        have hnot_F : ¬ Illuminates (F '' K) (F u_orig) (q i) := fun h =>
          hnot_orig (by
            have hiff := illuminates_image_affine_iff (K := K) F 0 u_orig (p_hit i)
            simp only [add_zero] at hiff; exact hiff.mp h)
        have hFu_ne : F u_orig ≠ 0 := fun h =>
          dirOf_ne_zero i σ_i τ_j (!(ω i)) (F.injective (by rwa [map_zero]))
        rw [illuminates_iff_activeFace hFK hF0 (hq_fr i) hFu_ne] at hnot_F
        push Not at hnot_F
        obtain ⟨y, hy, hge⟩ := hnot_F
        -- Compute coordinates of `F u_orig`: `(1/4)` at `i.succAbove j₀`, and `-1` at ALL other coords!
        have hFu_at : ∀ k : Fin (m + 1), F u_orig k = if k = i.succAbove j₀ then (1 / 4 : ℝ) else -1 := by
          intro k
          rw [signFlipEquiv_apply]
          by_cases hki : k = i
          · subst k
            have hne : i ≠ i.succAbove j₀ := (Fin.succAbove_ne i j₀).symm
            rw [if_neg hne, dirOf_apply_same, bsign_not, mul_neg, bsign_mul_self]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
            rw [dirOf_apply_succAbove]
            by_cases hlj : l = j₀
            · subst hlj
              simp only [τ_j, ↓reduceIte, σ_i]
              calc bsign (ω (i.succAbove l)) * ((1 / 4 : ℝ) * bsign (ω (i.succAbove l)))
                  = (1 / 4 : ℝ) * (bsign (ω (i.succAbove l)) * bsign (ω (i.succAbove l))) := by ring
                _ = 1 / 4 := by rw [bsign_mul_self, mul_one]
            · have hne : i.succAbove l ≠ i.succAbove j₀ := fun h => hlj (Fin.succAbove_right_injective h)
              rw [if_neg hne]
              have hnot_eq : τ_j l ≠ σ_i l := by
                simp only [τ_j, hlj, ↓reduceIte]; cases σ_i l <;> simp
              rw [if_neg hnot_eq]
              dsimp only [σ_i]; rw [mul_neg, bsign_mul_self]
        rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i.succAbove j₀))] at hge
        have hdiag_t : y (i.succAbove j₀) * F u_orig (i.succAbove j₀) = (1 / 4 : ℝ) * y (i.succAbove j₀) := by
          rw [hFu_at, if_pos rfl]; ring
        have hoff_t : ∑ k ∈ Finset.univ.erase (i.succAbove j₀), y k * F u_orig k =
            -((∑ k : Fin (m + 1), y k) - y (i.succAbove j₀)) := by
          have h1 : ∑ k ∈ Finset.univ.erase (i.succAbove j₀), y k * F u_orig k =
              ∑ k ∈ Finset.univ.erase (i.succAbove j₀), -y k :=
            Finset.sum_congr rfl fun k hk => by
              rw [hFu_at k, if_neg (Finset.mem_erase.mp hk).1]; ring
          rw [h1, Finset.sum_neg_distrib]
          have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1))) (fun k => y k)
            (Finset.mem_univ (i.succAbove j₀))
          linarith
        rw [hdiag_t, hoff_t] at hge
        exact ⟨y, hy, by linarith⟩
      have hcorner := missing_corner_contraction hm hF_in hF_out hnF_diag hnF_off hFK_le
        hqK hq_pos hp_hit hfail
      refine ⟨p_hit ⟨0, by omega⟩, (convexBody_frontier_eq hK ▸ (hp_res ⟨0, by omega⟩).1).1, fun i => ?_⟩
      have hi := hcorner i
      change inner ℝ (nF i) (F (p_hit ⟨0, by omega⟩)) = dF i at hi
      rw [hinner_F i] at hi
      dsimp only [dF] at hi
      cases h : ω i
      · simp only [h, bsign_false, neg_one_mul, Bool.false_eq_true, ↓reduceIte] at hi ⊢; linarith
      · simp only [h, bsign_true, one_mul, ↓reduceIte] at hi ⊢; exact hi
    -- Show `c_lo i < c_hi i` for all `i`, build the affine map `T_eq x + b_vec`, and prove it maps `K` onto `unitCube (m + 1)`!
    have hwidth : ∀ i : Fin (m + 1), c_lo i < c_hi i := by
      intro i
      let w : Rn (m + 1) := ofCoords (fun k => if k = i then 1 else 0)
      have hw_cube : w ∈ unitCube (m + 1) := fun k => by dsimp only [w, ofCoords_apply]; split_ifs <;> norm_num
      have hnw_cube : -w ∈ unitCube (m + 1) := fun k => by
        simp only [PiLp.neg_apply, abs_neg]; exact hw_cube k
      have hhi := (hK_slab i _ (h_inner ⟨w, hw_cube, rfl⟩)).2
      have hlo := (hK_slab i _ (h_inner ⟨-w, hnw_cube, rfl⟩)).1
      have hw_in : inner ℝ (n_vec i) w = 1 := by
        rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hz : ∑ k ∈ Finset.univ.erase i, n_vec i k * w k = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [w, (Finset.mem_erase.mp hk).1]
        rw [hz, add_zero]; simp [w, hdiag i]
      rw [real_inner_smul_right, hw_in, mul_one] at hhi
      rw [real_inner_smul_right, inner_neg_right, hw_in] at hlo
      have : 0 < 1 - epsN (m + 1) := by linarith [epsN_lt_fifth hn]
      linarith
    obtain ⟨N_eq, hN_eq⟩ := near_id_matrix_equiv (tauN_pos hn).le ((tauN_le hn).trans_lt (by norm_num)) hdiag hoff
    let rad : Fin (m + 1) → ℝ := fun i => (c_hi i - c_lo i) / 2
    let mid : Fin (m + 1) → ℝ := fun i => (c_hi i + c_lo i) / 2
    have hrad_pos : ∀ i, 0 < rad i := fun i => half_pos (sub_pos.mpr (hwidth i))
    let D_eq : Rn (m + 1) ≃L[ℝ] Rn (m + 1) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun z => ofCoords (fun i => rad i * z i)
          invFun := fun z => ofCoords (fun i => (rad i)⁻¹ * z i)
          left_inv := fun z => by ext i; simp [inv_mul_cancel_left₀ (hrad_pos i).ne']
          right_inv := fun z => by ext i; simp [mul_inv_cancel_left₀ (hrad_pos i).ne']
          map_add' := fun u v => by ext i; simp [mul_add]
          map_smul' := fun c u => by ext i; simp; ring }
    let T_eq : Rn (m + 1) ≃L[ℝ] Rn (m + 1) := N_eq.trans D_eq.symm
    let b_vec : Rn (m + 1) := D_eq.symm (-(ofCoords mid))
    have hT_apply : ∀ x i, (T_eq x + b_vec) i = (rad i)⁻¹ * (inner ℝ (n_vec i) x - mid i) := fun x i => by
      change (rad i)⁻¹ * N_eq x i + (rad i)⁻¹ * (-(mid i)) = (rad i)⁻¹ * (inner ℝ (n_vec i) x - mid i)
      rw [hN_eq x i]; ring
    have hTK_eq : (fun x => T_eq x + b_vec) '' K = unitCube (m + 1) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩ i
        rw [hT_apply x i, abs_mul, abs_inv, abs_of_pos (hrad_pos i), inv_mul_le_iff₀ (hrad_pos i),
          mul_one, abs_le]
        have ⟨hlo, hhi⟩ := hK_slab i x hx
        dsimp only [rad, mid]; constructor <;> linarith
      · have hTK_conv : Convex ℝ ((fun x => T_eq x + b_vec) '' K) :=
          (isConvexBody_image_affine hK T_eq b_vec).convex
        have hbox := convex_contains_box_of_corners hTK_conv (c := 1) zero_le_one (fun s hs => by
          let ω : Fin (m + 1) → Bool := fun i => decide (s i = 1)
          obtain ⟨v, hvK, hv_eq⟩ := hall_corners ω
          refine ⟨T_eq v + b_vec, mem_image_of_mem _ hvK, fun i => ?_⟩
          rw [hT_apply v i, hv_eq i]
          have hne : c_hi i - c_lo i ≠ 0 := (sub_pos.mpr (hwidth i)).ne'
          rcases hs i with h1 | h1
          · rw [h1]; simp only [ω, h1, decide_true, ↓reduceIte, one_mul]
            dsimp only [rad, mid]; have : ((c_hi i - c_lo i) / 2)⁻¹ * (c_hi i - (c_hi i + c_lo i) / 2) = 1 := by
              field_simp [hne]; ring
            linarith
          · rw [h1]; simp only [ω, h1, show (-1 : ℝ) ≠ 1 by norm_num, decide_false,
              Bool.false_eq_true, ↓reduceIte, neg_one_mul]
            dsimp only [rad, mid]; have : -(((c_hi i - c_lo i) / 2)⁻¹ * (c_lo i - (c_hi i + c_lo i) / 2)) = 1 := by
              field_simp [hne]; ring
            linarith)
        simpa using hbox
    apply h_not_para
    rw [← isParallelotope_iff_image_affine T_eq b_vec, hTK_eq]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Rn (m + 1)), 0, by ext x; simp⟩

/-! ### Top-Level All-Dimension Theorems (`∀ n : ℕ, 2 ≤ n → ...`) -/

/-- **Theorem I (General Affine Position, Illumination Form, ALL `n ≥ 2`)**:
Every non-parallelotope compact convex body `K ⊂ ℝⁿ` (`n ≥ 2`) satisfying
`(1 - 1/(8n)) • Q_n ⊆ A(K) + b ⊆ Q_n` is illuminated by `2^n - 1` nonzero directions. -/
theorem near_cube_illumination {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (h_not_para : ¬ IsParallelotope K)
    (A : Rn n ≃L[ℝ] Rn n) (b : Rn n)
    (h_inner : (fun z : Rn n => (1 - (1 : ℝ) / (8 * (n : ℝ))) • z) '' unitCube n ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube n) :
    ∃ (d : Fin (2 ^ n - 1) → Rn n), (∀ i, d i ≠ 0) ∧ IlluminatesBoundary K d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  let K' := (fun x => A x + b) '' K
  have hK' : IsConvexBody K' := isConvexBody_image_affine hK A b
  have h_not_para' : ¬ IsParallelotope K' :=
    fun hp => h_not_para ((isParallelotope_iff_image_affine A b).mp hp)
  obtain ⟨d', hd'_ne, hill'⟩ := near_cube_standard_illumination hm hK' h_not_para' h_inner h_outer
  refine ⟨fun i => A.symm (d' i), fun i h0 => hd'_ne i (A.symm.injective (by rwa [map_zero])), ?_⟩
  intro x hx
  have hx' : A x + b ∈ frontier K' := (frontier_image_affine (K := K) A b) ▸ mem_image_of_mem _ hx
  obtain ⟨i, hi⟩ := hill' (A x + b) hx'
  refine ⟨i, ?_⟩
  have hiff := illuminates_image_affine_iff (K := K) A b (A.symm (d' i)) x
  rw [A.apply_symm_apply] at hiff
  exact hiff.mp hi

/-- **Theorem I (General Affine Position, Covering Form `c(K) ≤ 2^n - 1`, ALL `n ≥ 2`)**. -/
theorem near_cube_covering {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (h_not_para : ¬ IsParallelotope K)
    (A : Rn n ≃L[ℝ] Rn n) (b : Rn n)
    (h_inner : (fun z : Rn n => (1 - (1 : ℝ) / (8 * (n : ℝ))) • z) '' unitCube n ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆ unitCube n) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin (2 ^ n - 1) → Rn n),
      K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K := by
  obtain ⟨_, _, hill⟩ := near_cube_illumination hn hK h_not_para A b h_inner h_outer
  have hpos : 0 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  exact covering_of_illuminatesBoundary hK hpos hill

/-- **Theorem II (Difference-Body Near-Cube Illumination Form, `α_n = 1/(16n)`, ALL `n ≥ 2`)**. -/
theorem near_cube_diff_body_illumination {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (h_not_para : ¬ IsParallelotope K)
    (A : Rn n ≃L[ℝ] Rn n)
    (hS_inner : (fun z : Rn n => (1 - (1 : ℝ) / (16 * (n : ℝ))) • z) '' unitCube n ⊆
      A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube n) :
    ∃ (d : Fin (2 ^ n - 1) → Rn n), (∀ i, d i ≠ 0) ∧ IlluminatesBoundary K d := by
  have hAK : IsConvexBody (A '' K) := isConvexBody_image_linearEquiv hK A
  have hS_eq : halvedDiff (A '' K) = A '' halvedDiff K := halvedDiff_image_linearEquiv K A
  rw [← hS_eq] at hS_inner hS_outer
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨t, ht_in, ht_out⟩ :=
    diff_body_cube_stability hAK (α := 1 / (16 * (n : ℝ))) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) hS_inner hS_outer
  have hcomp : (fun x => x + t) '' (A '' K) = (fun x => A x + t) '' K := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨A x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hcomp] at ht_in ht_out
  have h2α : (1 - 2 * ((1 : ℝ) / (16 * (n : ℝ)))) = 1 - 1 / (8 * (n : ℝ)) := by
    field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
  rw [h2α] at ht_in
  exact near_cube_illumination hn hK h_not_para A t ht_in ht_out

/-- **Theorem II (Difference-Body Near-Cube Covering Form `c(K) ≤ 2^n - 1`, `α_n = 1/(16n)`, ALL `n ≥ 2`)**. -/
theorem near_cube_diff_body_covering {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (h_not_para : ¬ IsParallelotope K)
    (A : Rn n ≃L[ℝ] Rn n)
    (hS_inner : (fun z : Rn n => (1 - (1 : ℝ) / (16 * (n : ℝ))) • z) '' unitCube n ⊆
      A '' halvedDiff K)
    (hS_outer : A '' halvedDiff K ⊆ unitCube n) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin (2 ^ n - 1) → Rn n),
      K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K := by
  obtain ⟨_, _, hill⟩ := near_cube_diff_body_illumination hn hK h_not_para A hS_inner hS_outer
  have hpos : 0 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  exact covering_of_illuminatesBoundary hK hpos hill

end

end NearCube
end HadwigerNd
