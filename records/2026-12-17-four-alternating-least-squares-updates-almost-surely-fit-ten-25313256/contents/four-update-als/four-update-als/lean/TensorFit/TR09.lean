import TensorFit.Compiled

/-!
# Subquadratic width from a fixed input-independent random start

The quantifiers put the factor-update programs before the smoothing
exponent, every base triple, the realized tensor and every requested
relative accuracy. All three fair bits are drawn without data.
-/

noncomputable section
namespace TensorFit.TR09
open Arith Four MeasureTheory ProbabilityTheory Filter Asymptotics

abbrev Tape := Bool × Bool × Bool

def width (r : ℕ) := 8 * r - 1

theorem subquadratic :
    (fun r : ℕ ↦ (width r : ℝ)) =o[atTop] (fun r ↦ (r : ℝ) ^ 2) := by
  refine isLittleO_iff.mpr ?_
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / c)
  filter_upwards [eventually_ge_atTop m] with r hr
  have h : 8 ≤ (r : ℝ) * c :=
    (div_le_iff₀ hc).mp (hm.le.trans (Nat.cast_le.mpr hr))
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ((8 * r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ = 8 * (r : ℝ) := by push_cast; rfl
    _ ≤ ((r : ℝ) * c) * r := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ = c * (r : ℝ) ^ 2 := by ring

variable {r n : ℕ}

def variance (n r : ℕ) (q : ℝ) : NNReal := ((r : NNReal) ^ (-q)) ^ 2 / n

theorem positive (hr : 0 < r) (hn : max 2 r ≤ n) (q : ℝ) : variance n r q ≠ 0 := by
  have h : 0 < n := by omega
  exact (div_pos (pow_pos (NNReal.rpow_pos (Nat.cast_pos.mpr hr)) _) (Nat.cast_pos.mpr h)).ne'

/-- The frame starts at zero or ends at the last coordinate, in increasing order. -/
def frame (hn : max 2 r ≤ n) (last : Bool) : Fin r ↪ Fin n where
  toFun i := ⟨(if last then n - r else 0) + i.val, by split <;> omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

def start (hn : max 2 r ≤ n) (last swap : Bool) : Start (Fin n) (Fin r) where
  idx := frame hn last
  g := ⟨if swap then 1 else 0, by split <;> omega⟩
  h := ⟨if swap then 0 else 1, by split <;> omega⟩
  distinct := by cases swap <;> simp

abbrev Mode (n r : ℕ) := Slots (Fin n) (Fin r) (Fin (2 * r - 1))

def x₀ (hr : 0 < r) (hn : max 2 r ≤ n) (b : Tape) : Mode n r :=
  (standard hr).initial (start hn b.1 b.2.2)

def y₀ (hr : 0 < r) (hn : max 2 r ≤ n) (b : Tape) : Mode n r :=
  (standard hr).initial (start hn b.2.1 b.2.2)

def z₀ (hn : max 2 r ≤ n) (b : Tape) : Mode n r :=
  Slots.tags (start hn b.2.1 b.2.2)

/-- The first comparison includes the overwritten X mode. The other comparisons
are over every entry of each new factor matrix, with both other modes fixed. -/
def alternate (hr : 0 < r) (hn : max 2 r ≤ n) (b : Tape) (T : Array3 (Fin n))
    (L : Run (Fin n) (Fin r) (Fin (2 * r - 1))) :=
  loss T (L.x₁.cp (y₀ hr hn b) (z₀ hn b)) ≤
    loss T ((x₀ hr hn b).cp (y₀ hr hn b) (z₀ hn b)) ∧
  Run.valid (standard hr) (start hn b.2.1 b.2.2) T L

def accurate (T U : Array3 (Fin n)) (ε : ℝ) :=
  Real.sqrt (loss T U) ≤ ε * Real.sqrt (loss T 0)

theorem exact_accurate (T : Array3 (Fin n)) {ε : ℝ} (hε : 0 < ε) : accurate T T ε := by
  have h : loss T T = 0 := by simp [loss]
  rw [accurate, h, Real.sqrt_zero]
  exact mul_nonneg hε.le (Real.sqrt_nonneg _)

def trials : Measure Tape := uniformOn Set.univ

theorem trials_one : trials Set.univ = 1 := by
  unfold trials
  exact measure_univ

def policy (hr : 0 < r) (hn : max 2 r ≤ n) (P : Tape → Algo n r) :=
  ∀ b, (P b).code.cost ≤ 4400 * n ^ 3 * r ∧
    ∀ T, (P b).eval T = run (standard hr) (start hn b.2.1 b.2.2) T ∧
      alternate hr hn b T ((P b).eval T)

theorem exists_policy (hr : 0 < r) (hn : max 2 r ≤ n) :
    ∃ P, policy hr hn P := by
  choose P h using fun b : Tape ↦ compiled hr hn (start hn b.2.1 b.2.2)
  refine ⟨P, fun b ↦ ⟨(h b).1, fun T ↦ ?_⟩⟩
  obtain ⟨eq, valid⟩ := (h b).2 T
  exact ⟨eq, valid.1 (x₀ hr hn b), valid⟩

/-- A uniform draw of three bits works with conditional probability one.
The event is the same for all accuracies and all eight tape values. -/
theorem answer (hr : 0 < r) (hn : max 2 r ≤ n) :
    Fintype.card (Index (Fin r) (Fin (2 * r - 1))) = width r ∧
    ∃ P : Tape → Algo n r, policy hr hn P ∧
      ∀ q : ℝ, 0 < q → ∀ base : Draw (Fin n) (Fin r),
      ∀ᵐ w ∂smoothed base (variance n r q),
        let T := Start.tensor w
        (∀ b, ((P b).eval T).output = T) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          trials {b | accurate T ((P b).eval T).output ε} = 1 := by
  obtain ⟨P, hp⟩ := exists_policy hr hn
  refine ⟨slots hr, P, hp, ?_⟩
  intro q _ base
  filter_upwards [run_exact hr hn base (positive hr hn q)] with w hw
  let T := Start.tensor w
  have he (b : Tape) : ((P b).eval T).output = T := by
    rw [((hp b).2 T).1]
    exact hw _
  refine ⟨he, fun ε hε _ ↦ ?_⟩
  have full : {b | accurate T ((P b).eval T).output ε} = Set.univ :=
    Set.eq_univ_of_forall fun b ↦ by
      show accurate T ((P b).eval T).output ε
      rw [he]
      exact exact_accurate T hε
  exact (congrArg trials full).trans trials_one

end TensorFit.TR09
