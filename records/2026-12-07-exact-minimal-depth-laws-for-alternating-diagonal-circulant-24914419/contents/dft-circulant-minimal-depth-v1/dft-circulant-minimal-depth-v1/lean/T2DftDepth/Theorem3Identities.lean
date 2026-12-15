import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Theorem 3 Core: Exact Trigonometric and Algebraic Pillars for `L_min(3, F_3) = 5`

Formalizes the exact analytical and algebraic backbone of Theorem 3:
1. **Lemma 3.1 (All-`N ≥ 2` Sharp Cosine-Modulus Sum):** Exact closed-form telescoping sum,
   universal upper bound `∑_{k=0}^{N-1} |cos(γ + πk/N)| ≤ 1 / sin(π / (2N))`, exact attainment
   at `γ = -π/2 + π/(2N)`, and the concavity lower bound `N sin(π / (2N)) ≥ 3 / 2 > √2` for
   all `N ≥ 3` (giving `1 - √2 / (N sin(π / (2N))) > 0` for all `N ≥ 3` and `(2 - √2)^2 / 6` at `N = 3`).
2. **Lemma 3.2 (Doubly-Stochastic Circulant Criterion in `N = 3`)** over any commutative ring `R`.
3. **Lemma 3.3 (Circulant-Modulus Rigidity in `U(3)`):** Exact phase-elimination equations and
   exact `3 × 3` matrix factorization `A₁ C_mid A₂ = M'`.
4. **Lemma 3.4 (Diagonal-Modulus Equalization Identities):** Exact circulant orthogonality
   parametrization `z₂(z₁)`, exact cube-root ray cancellation identity
   `|conj p₁ + z₂|^2 - csc^2 θ = -r(r^2 + r + 1) / (r + 1)^2 < 0`, and degenerate straight-line
   orthogonality + negative value `-3/4 < 0` at `y = 0`.
5. **5-Mask Fourier Assembly:** Exact noncommutative ring identity
   `D₅ F D₄ F D₃ F D₂ F D₁ = L F C₁† Λ₁ C_mid Λ₂ F† R_m`.
-/

namespace T2DftDepth

open Real Finset

section Lemma31CosineModulusSum

/-- Exact telescoping cosine sum on an arithmetic progression with step `π / N`. -/
theorem sum_cos_arith (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ∑ k ∈ Finset.range N, Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ)) =
      Real.cos (α + Real.pi / 2 - Real.pi / (2 * (N : ℝ))) /
        Real.sin (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      linarith [Real.pi_pos]
  rw [eq_div_iff hsin_pos.ne']
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  have hterm : ∀ k : ℕ,
      2 * (Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ)))) =
        Real.sin (α + Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * (N : ℝ))) -
        Real.sin (α + Real.pi * (2 * (k : ℝ) - 1) / (2 * (N : ℝ))) := by
    intro k
    rw [Real.sin_sub_sin]
    push_cast
    have h1 :
        (α + Real.pi * (2 * ((k : ℝ) + 1) - 1) / (2 * (N : ℝ)) -
          (α + Real.pi * (2 * (k : ℝ) - 1) / (2 * (N : ℝ)))) / 2 =
          Real.pi / (2 * (N : ℝ)) := by
      field_simp [hNpos.ne']
      ring
    have h2 :
        (α + Real.pi * (2 * ((k : ℝ) + 1) - 1) / (2 * (N : ℝ)) +
          (α + Real.pi * (2 * (k : ℝ) - 1) / (2 * (N : ℝ)))) / 2 =
          α + Real.pi * (k : ℝ) / (N : ℝ) := by
      field_simp [hNpos.ne']
      ring
    rw [h1, h2]
    ring
  calc
    2 * ((∑ k ∈ Finset.range N, Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ))) *
        Real.sin (Real.pi / (2 * (N : ℝ))))
      = ∑ k ∈ Finset.range N,
          2 * (Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ)) *
            Real.sin (Real.pi / (2 * (N : ℝ)))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range N,
          (Real.sin (α + Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * (N : ℝ))) -
            Real.sin (α + Real.pi * (2 * (k : ℝ) - 1) / (2 * (N : ℝ)))) := by
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = Real.sin (α + Real.pi * (2 * (N : ℝ) - 1) / (2 * (N : ℝ))) -
          Real.sin (α + Real.pi * (2 * ((0 : ℕ) : ℝ) - 1) / (2 * (N : ℝ))) := by
        exact Finset.sum_range_sub
          (fun k ↦ Real.sin (α + Real.pi * (2 * (k : ℝ) - 1) / (2 * (N : ℝ)))) N
    _ = 2 * Real.cos (α + Real.pi / 2 - Real.pi / (2 * (N : ℝ))) := by
        have hA : α + Real.pi * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) =
            (α - Real.pi / (2 * (N : ℝ))) + Real.pi := by
          field_simp [hNpos.ne']
          ring
        have hB : α + Real.pi * (2 * ((0 : ℕ) : ℝ) - 1) / (2 * (N : ℝ)) =
            α - Real.pi / (2 * (N : ℝ)) := by
          push_cast
          field_simp [hNpos.ne']
          ring
        have hC : α + Real.pi / 2 - Real.pi / (2 * (N : ℝ)) =
            (α - Real.pi / (2 * (N : ℝ))) + Real.pi / 2 := by ring
        rw [hA, hB, hC, Real.sin_add_pi, Real.cos_add_pi_div_two]
        ring

/-- `|cos(x + m * π)| = |cos x|` for every integer `m : ℤ`. -/
lemma abs_cos_add_int_mul_pi (x : ℝ) (m : ℤ) :
    |Real.cos (x + (m : ℝ) * Real.pi)| = |Real.cos x| := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : x + (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h, Real.cos_add_pi, abs_neg]
    exact ih
  | pred n ih =>
    have h : x + (((-n : ℤ) - 1 : ℤ) : ℝ) * Real.pi = (x + ((-n : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [h, Real.cos_sub_pi, abs_neg]
    exact ih

/-- **Lemma 3.1 (Upper Bound, All `N ≥ 2`):**
`∑_{k ∈ Fin N} |cos(γ + πk/N)| ≤ 1 / sin(π / (2N))` for every `γ ∈ ℝ`. -/
theorem sum_abs_cos_le (N : ℕ) (hN : 2 ≤ N) (γ : ℝ) :
    ∑ k : Fin N, |Real.cos (γ + Real.pi * (k.val : ℝ) / (N : ℝ))| ≤
      1 / Real.sin (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hstep_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  -- Shift `γ` by an integer multiple `q` of `π / N` into `[-π/2, -π/2 + π/N)`.
  let q : ℤ := ⌊(γ + Real.pi / 2) / (Real.pi / (N : ℝ))⌋
  let α : ℝ := γ - (q : ℝ) * (Real.pi / (N : ℝ))
  have hα_ge : -Real.pi / 2 ≤ α := by
    have hfl := Int.floor_le ((γ + Real.pi / 2) / (Real.pi / (N : ℝ)))
    have hmul := mul_le_mul_of_nonneg_right hfl hstep_pos.le
    rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
    dsimp [α, q]; linarith
  have hα_lt : α < -Real.pi / 2 + Real.pi / (N : ℝ) := by
    have hfl := Int.lt_floor_add_one ((γ + Real.pi / 2) / (Real.pi / (N : ℝ)))
    have hmul := mul_lt_mul_of_pos_right hfl hstep_pos
    rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
    dsimp [α, q]; linarith
  -- Reindex `k : Fin N` by the cyclic shift `k ↦ (k + q) mod N`.
  let e : Fin N ≃ Fin N :=
    { toFun := fun k ↦ ⟨Int.toNat (((k.val : ℤ) + q) % (N : ℤ)), by
        have hN_int : (0 : ℤ) < (N : ℤ) := by omega
        have hlt := Int.emod_lt_of_pos ((k.val : ℤ) + q) hN_int
        have hnn := Int.emod_nonneg ((k.val : ℤ) + q) hN_int.ne'
        omega⟩
      invFun := fun j ↦ ⟨Int.toNat (((j.val : ℤ) - q) % (N : ℤ)), by
        have hN_int : (0 : ℤ) < (N : ℤ) := by omega
        have hlt := Int.emod_lt_of_pos ((j.val : ℤ) - q) hN_int
        have hnn := Int.emod_nonneg ((j.val : ℤ) - q) hN_int.ne'
        omega⟩
      left_inv := fun k ↦ by
        ext
        have hN_int : (0 : ℤ) < (N : ℤ) := by omega
        have hnn1 := Int.emod_nonneg ((k.val : ℤ) + q) hN_int.ne'
        have hnn2 := Int.emod_nonneg ((((k.val : ℤ) + q) % (N : ℤ)) - q) hN_int.ne'
        have hmod : ((((k.val : ℤ) + q) % (N : ℤ)) - q) % (N : ℤ) = (k.val : ℤ) := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
            Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp
        rw [Int.toNat_of_nonneg hnn1, hmod]
        simp
      right_inv := fun j ↦ by
        ext
        have hN_int : (0 : ℤ) < (N : ℤ) := by omega
        have hnn1 := Int.emod_nonneg ((j.val : ℤ) - q) hN_int.ne'
        have hmod : ((((j.val : ℤ) - q) % (N : ℤ)) + q) % (N : ℤ) = (j.val : ℤ) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
            Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp
        rw [Int.toNat_of_nonneg hnn1, hmod]
        simp }
  have hterm_eq : ∀ k : Fin N,
      |Real.cos (γ + Real.pi * (k.val : ℝ) / (N : ℝ))| =
        |Real.cos (α + Real.pi * ((e k).val : ℝ) / (N : ℝ))| := by
    intro k
    have hN_int : (0 : ℤ) < (N : ℤ) := by omega
    have hnn := Int.emod_nonneg ((k.val : ℤ) + q) hN_int.ne'
    let d : ℤ := ((k.val : ℤ) + q) / (N : ℤ)
    have hdiv : ((e k).val : ℤ) + (N : ℤ) * d = (k.val : ℤ) + q := by
      have hek : ((e k).val : ℤ) = ((k.val : ℤ) + q) % (N : ℤ) := by
        dsimp [e]; exact Int.toNat_of_nonneg hnn
      rw [hek]
      have := Int.emod_add_mul_ediv ((k.val : ℤ) + q) (N : ℤ)
      linarith
    have hdivR : ((e k).val : ℝ) + (N : ℝ) * (d : ℝ) = (k.val : ℝ) + (q : ℝ) := by
      exact_mod_cast hdiv
    have harg : γ + Real.pi * (k.val : ℝ) / (N : ℝ) =
        (α + Real.pi * ((e k).val : ℝ) / (N : ℝ)) + (d : ℝ) * Real.pi := by
      dsimp [α]
      have : (k.val : ℝ) = ((e k).val : ℝ) + (N : ℝ) * (d : ℝ) - (q : ℝ) := by linarith
      rw [this]
      field_simp [hNpos.ne']
      ring
    rw [harg, abs_cos_add_int_mul_pi]
  have hsum_eq :
      ∑ k : Fin N, |Real.cos (γ + Real.pi * (k.val : ℝ) / (N : ℝ))| =
        ∑ j : Fin N, Real.cos (α + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
    calc
      ∑ k : Fin N, |Real.cos (γ + Real.pi * (k.val : ℝ) / (N : ℝ))|
        = ∑ k : Fin N, |Real.cos (α + Real.pi * ((e k).val : ℝ) / (N : ℝ))| :=
          Finset.sum_congr rfl fun k _ ↦ hterm_eq k
      _ = ∑ j : Fin N, |Real.cos (α + Real.pi * (j.val : ℝ) / (N : ℝ))| :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ j : Fin N, Real.cos (α + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          apply abs_of_nonneg
          apply Real.cos_nonneg_of_mem_Icc
          constructor
          · have : 0 ≤ Real.pi * (j.val : ℝ) / (N : ℝ) := by positivity
            linarith
          · have hj : (j.val : ℝ) ≤ (N : ℝ) - 1 := by
              have : j.val + 1 ≤ N := j.isLt
              exact_mod_cast (show (j.val : ℤ) ≤ (N : ℤ) - 1 by omega)
            have hbound : Real.pi * (j.val : ℝ) / (N : ℝ) ≤ Real.pi - Real.pi / (N : ℝ) := by
              have : Real.pi * (j.val : ℝ) / (N : ℝ) ≤
                  Real.pi * ((N : ℝ) - 1) / (N : ℝ) := by
                apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj Real.pi_pos.le)
                  hNpos.le
              have heq : Real.pi * ((N : ℝ) - 1) / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
                field_simp [hNpos.ne']
              linarith
            linarith
  rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ))),
    sum_cos_arith N (by omega) α]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 4 := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      linarith [Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hsin_pos.le

/-- **Lemma 3.1 (Exact Attainment, All `N ≥ 2`):**
At `γ* = -π/2 + π/(2N)`, equality holds in `sum_abs_cos_le`. -/
theorem sum_abs_cos_attained (N : ℕ) (hN : 2 ≤ N) :
    ∑ k : Fin N, |Real.cos ((-Real.pi / 2 + Real.pi / (2 * (N : ℝ))) +
        Real.pi * (k.val : ℝ) / (N : ℝ))| =
      1 / Real.sin (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let α : ℝ := -Real.pi / 2 + Real.pi / (2 * (N : ℝ))
  have hnonneg : ∀ k : Fin N,
      |Real.cos (α + Real.pi * (k.val : ℝ) / (N : ℝ))| =
        Real.cos (α + Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    intro k
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : 0 ≤ Real.pi / (2 * (N : ℝ)) + Real.pi * (k.val : ℝ) / (N : ℝ) := by positivity
      dsimp [α]; linarith
    · have hk : (k.val : ℝ) ≤ (N : ℝ) - 1 := by
        have : k.val + 1 ≤ N := k.isLt
        exact_mod_cast (show (k.val : ℤ) ≤ (N : ℤ) - 1 by omega)
      have h1 : α + Real.pi * (k.val : ℝ) / (N : ℝ) ≤
          α + Real.pi * ((N : ℝ) - 1) / (N : ℝ) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk Real.pi_pos.le) hNpos.le
        linarith
      have h2 : α + Real.pi * ((N : ℝ) - 1) / (N : ℝ) = Real.pi / 2 - Real.pi / (2 * (N : ℝ)) := by
        dsimp [α]; field_simp [hNpos.ne']; ring
      have h3 : 0 ≤ Real.pi / (2 * (N : ℝ)) := by positivity
      linarith
  calc
    ∑ k : Fin N, |Real.cos (α + Real.pi * (k.val : ℝ) / (N : ℝ))|
      = ∑ k : Fin N, Real.cos (α + Real.pi * (k.val : ℝ) / (N : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ hnonneg k
    _ = ∑ k ∈ Finset.range N, Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ)) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (α + Real.pi * (k : ℝ) / (N : ℝ))) N
    _ = Real.cos (α + Real.pi / 2 - Real.pi / (2 * (N : ℝ))) /
          Real.sin (Real.pi / (2 * (N : ℝ))) :=
        sum_cos_arith N (by omega) α
    _ = 1 / Real.sin (Real.pi / (2 * (N : ℝ))) := by
        have hzero : α + Real.pi / 2 - Real.pi / (2 * (N : ℝ)) = 0 := by dsimp [α]; ring
        rw [hzero, Real.cos_zero]

/-- Concavity lower bound: for all `N ≥ 3`, `N * sin(π / (2N)) ≥ 3 / 2`. -/
theorem N_mul_sin_pi_div_two_N_ge (N : ℕ) (hN : 3 ≤ N) :
    (3 : ℝ) / 2 ≤ (N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let t : ℝ := 3 / (N : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hNpos).mpr hN3
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (show 0 ≤ 1 - t by linarith) ht0 (by ring : (1 - t) + t = 1)
  have harg : (1 - t) • (0 : ℝ) + t • (Real.pi / 6) = Real.pi / (2 * (N : ℝ)) := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hNpos.ne']
    ring
  rw [harg, Real.sin_zero, Real.sin_pi_div_six] at hconc
  simp only [smul_eq_mul, mul_zero, zero_add, t] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hNpos.le
  have hlhs : (N : ℝ) * (3 / (N : ℝ) * (1 / 2)) = 3 / 2 := by field_simp [hNpos.ne']
  linarith

/-- Strict positivity of the depth-4 quantitative obstruction for every `N ≥ 3`. -/
theorem depth4_obstruction_pos (N : ℕ) (hN : 3 ≤ N) :
    0 < 1 - Real.sqrt 2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) := by
  have hge := N_mul_sin_pi_div_two_N_ge N hN
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hden : 0 < (N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ))) := by linarith
  rw [sub_pos, div_lt_one hden]
  linarith

/-- Exact closed form of the depth-4 obstruction bound at `N = 3`:
`1 - √2 / (3 sin(π / 6)) = (2 - √2)^2 / 6`. -/
theorem depth4_obstruction_N3 :
    1 - Real.sqrt 2 / ((3 : ℝ) * Real.sin (Real.pi / (2 * (3 : ℝ)))) =
      (2 - Real.sqrt 2) ^ 2 / 6 := by
  have harg : Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
  rw [harg, Real.sin_pi_div_six]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -hsq / 6

/-- Elementary two-row comparison inequality used in Theorem 3(a):
`∑ ((x_k - c_k)^2 + (y_k - c_k)^2) ≥ (1/2) ∑ (x_k - y_k)^2`. -/
theorem depth4_row_comparison {ι : Type*} (s : Finset ι) (x y c : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ k ∈ s, (x k - y k) ^ 2 ≤
      ∑ k ∈ s, ((x k - c k) ^ 2 + (y k - c k) ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  nlinarith [sq_nonneg (x k + y k - 2 * c k)]

end Lemma31CosineModulusSum

section Lemma32DoublyStochasticCirculant

/-- **Lemma 3.2 (Doubly-Stochastic Circulant Criterion in `N = 3`):**
Over any commutative ring `R`, a `3 × 3` matrix with all row and column sums equal to `1`
and constant diagonal `P 0 0 = P 1 1 = P 2 2` is automatically circulant. -/
theorem doubly_stochastic_eq_diag_circulant {R : Type*} [CommRing R]
    (P : Matrix (Fin 3) (Fin 3) R)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, P i j = 1)
    (hcol : ∀ j : Fin 3, ∑ i : Fin 3, P i j = 1)
    (hd01 : P 0 0 = P 1 1) (hd12 : P 1 1 = P 2 2) :
    (P 0 1 = P 1 2 ∧ P 1 2 = P 2 0) ∧ (P 0 2 = P 1 0 ∧ P 1 0 = P 2 1) := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
  have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linear_combination hr0 - hc2 - hd01 - hd12
  · linear_combination hr1 - hc0 + hd01
  · linear_combination hc2 - hr1 + hd12
  · linear_combination hc0 - hr2 - hd01 - hd12

end Lemma32DoublyStochasticCirculant

section Lemma33CirculantModulusRigidity

/-- **Lemma 3.3 (Phase-Elimination Equations in `U(3)`):**
From the three orthogonality equations of the normalized matrix `M'` with positive moduli
`r₀, r₁, r₂ > 0`, the phases satisfy `e^{iδ} = e^{iα}` and `e^{iγ} = e^{i(α - β)}`. -/
theorem circulant_modulus_rigidity_phase_elim (r₀ r₁ r₂ : ℝ)
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (α β γ δ : ℝ)
    (hR0R2 : (r₀ : ℂ) * r₁ + r₁ * r₂ * Complex.exp (Complex.I * γ) +
        r₂ * r₀ * Complex.exp (Complex.I * δ) = 0)
    (hC0C1 : (r₀ : ℂ) * r₁ + r₂ * r₀ * Complex.exp (Complex.I * α) +
        r₁ * r₂ * Complex.exp (Complex.I * γ) = 0)
    (hR0R1 : (r₀ : ℂ) * r₂ + r₀ * r₁ * Complex.exp (Complex.I * α) +
        r₁ * r₂ * Complex.exp (Complex.I * β) = 0) :
    Complex.exp (Complex.I * δ) = Complex.exp (Complex.I * α) ∧
      Complex.exp (Complex.I * γ) = Complex.exp (Complex.I * (α - β)) := by
  have hr0C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hr1C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁
  have hr2C : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂
  constructor
  · have hsub : (r₂ : ℂ) * r₀ * (Complex.exp (Complex.I * δ) - Complex.exp (Complex.I * α)) = 0 := by
      linear_combination hR0R2 - hC0C1
    have hzero := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hr2C hr0C)
    exact sub_eq_zero.mp hzero
  · have hconj : starRingEnd ℂ ((r₀ : ℂ) * r₂ + r₀ * r₁ * Complex.exp (Complex.I * α) +
        r₁ * r₂ * Complex.exp (Complex.I * β)) = 0 := by
      rw [hR0R1, map_zero]
    simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, neg_mul] at hconj
    have hmul : Complex.exp (Complex.I * α) *
        ((r₀ : ℂ) * r₂ + r₀ * r₁ * Complex.exp (-(Complex.I * α)) +
          r₁ * r₂ * Complex.exp (-(Complex.I * β))) = 0 := by
      rw [hconj, mul_zero]
    have hexp1 : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * β)) =
        Complex.exp (Complex.I * (α - β)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hR0R1' : (r₀ : ℂ) * r₁ + r₂ * r₀ * Complex.exp (Complex.I * α) +
        r₁ * r₂ * Complex.exp (Complex.I * (α - β)) = 0 := by
      calc (r₀ : ℂ) * r₁ + r₂ * r₀ * Complex.exp (Complex.I * α) +
            r₁ * r₂ * Complex.exp (Complex.I * (α - β))
          = Complex.exp (Complex.I * α) * ((r₀ : ℂ) * r₂ +
              r₀ * r₁ * Complex.exp (-(Complex.I * α)) +
              r₁ * r₂ * Complex.exp (-(Complex.I * β))) := by
            rw [mul_add, mul_add]
            have t1 : Complex.exp (Complex.I * α) * ((r₀ : ℂ) * r₁ * Complex.exp (-(Complex.I * α))) =
                (r₀ : ℂ) * r₁ := by
              calc Complex.exp (Complex.I * α) * ((r₀ : ℂ) * r₁ * Complex.exp (-(Complex.I * α)))
                  = (r₀ : ℂ) * r₁ * (Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α))) := by ring
                _ = (r₀ : ℂ) * r₁ := by rw [hexp1, mul_one]
            have t2 : Complex.exp (Complex.I * α) * ((r₁ : ℂ) * r₂ * Complex.exp (-(Complex.I * β))) =
                (r₁ : ℂ) * r₂ * Complex.exp (Complex.I * (α - β)) := by
              calc Complex.exp (Complex.I * α) * ((r₁ : ℂ) * r₂ * Complex.exp (-(Complex.I * β)))
                  = (r₁ : ℂ) * r₂ * (Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * β))) := by ring
                _ = (r₁ : ℂ) * r₂ * Complex.exp (Complex.I * (α - β)) := by rw [hexp2]
            rw [t1, t2]; ring
        _ = 0 := hmul
    have hsub : (r₁ : ℂ) * r₂ *
        (Complex.exp (Complex.I * γ) - Complex.exp (Complex.I * (α - β))) = 0 := by
      linear_combination hC0C1 - hR0R1'
    have hzero := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hr1C hr2C)
    exact sub_eq_zero.mp hzero

/-- **Lemma 3.3 (Exact `3 × 3` Matrix Assembly `A₁ C_mid A₂ = M'`):**
Given `φ₂ = (-α - β) / 3` and `φ₁ = -α - φ₂`, the product `A₁ C_mid A₂` equals `M'` entrywise. -/
theorem circulant_modulus_rigidity_assembly (r₀ r₁ r₂ α β : ℝ) :
    let φ₂ : ℝ := (-α - β) / 3
    let φ₁ : ℝ := -α - φ₂
    let A₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![1, Complex.exp (Complex.I * (-φ₂)), Complex.exp (Complex.I * (-φ₁))]
    let A₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![1, Complex.exp (Complex.I * (-φ₁)), Complex.exp (Complex.I * (-φ₂))]
    let Cmid : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(r₀ : ℂ), (r₁ : ℂ) * Complex.exp (Complex.I * φ₁), (r₂ : ℂ) * Complex.exp (Complex.I * φ₂);
         (r₂ : ℂ) * Complex.exp (Complex.I * φ₂), (r₀ : ℂ), (r₁ : ℂ) * Complex.exp (Complex.I * φ₁);
         (r₁ : ℂ) * Complex.exp (Complex.I * φ₁), (r₂ : ℂ) * Complex.exp (Complex.I * φ₂), (r₀ : ℂ)]
    let M' : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(r₀ : ℂ), (r₁ : ℂ), (r₂ : ℂ);
         (r₂ : ℂ), (r₀ : ℂ) * Complex.exp (Complex.I * α), (r₁ : ℂ) * Complex.exp (Complex.I * β);
         (r₁ : ℂ), (r₂ : ℂ) * Complex.exp (Complex.I * (α - β)), (r₀ : ℂ) * Complex.exp (Complex.I * α)]
    A₁ * Cmid * A₂ = M' := by
  intro φ₂ φ₁ A₁ A₂ Cmid M'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A₁, A₂, Cmid, M', Matrix.mul_apply, Fin.sum_univ_three]
  · rw [mul_assoc, ← Complex.exp_add]; simp
  · rw [mul_assoc, ← Complex.exp_add]; simp
  · rw [mul_left_comm, ← Complex.exp_add]; simp
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; dsimp [φ₁, φ₂]; push_cast; ring
  · calc Complex.exp (-(Complex.I * ↑φ₂)) * ((r₁ : ℂ) * Complex.exp (Complex.I * ↑φ₁)) *
          Complex.exp (-(Complex.I * ↑φ₂))
        = (r₁ : ℂ) * (Complex.exp (-(Complex.I * ↑φ₂)) * Complex.exp (Complex.I * ↑φ₁) *
            Complex.exp (-(Complex.I * ↑φ₂))) := by ring
      _ = (r₁ : ℂ) * Complex.exp (Complex.I * ↑β) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp [φ₁, φ₂]; push_cast; ring
  · rw [mul_left_comm, ← Complex.exp_add]; simp
  · calc Complex.exp (-(Complex.I * ↑φ₁)) * ((r₂ : ℂ) * Complex.exp (Complex.I * ↑φ₂)) *
          Complex.exp (-(Complex.I * ↑φ₁))
        = (r₂ : ℂ) * (Complex.exp (-(Complex.I * ↑φ₁)) * Complex.exp (Complex.I * ↑φ₂) *
            Complex.exp (-(Complex.I * ↑φ₁))) := by ring
      _ = (r₂ : ℂ) * Complex.exp (Complex.I * ((α : ℂ) - β)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp [φ₁, φ₂]; push_cast; ring
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; dsimp [φ₁, φ₂]; push_cast; ring

end Lemma33CirculantModulusRigidity

section Lemma34CubeRootRay

/-- **Lemma 3.4 (Circulant Orthogonality Parametrization):**
Whenever `|z₁|^2 ≠ 1`, `z₂ = (conj z₁ - z₁^2) / (|z₁|^2 - 1)` solves `z₁ + conj z₁ * z₂ + conj z₂ = 0`. -/
theorem circulant_orthogonality_param (z₁ : ℂ)
    (h : (Complex.normSq z₁ : ℂ) - 1 ≠ 0) :
    let z₂ : ℂ := (starRingEnd ℂ z₁ - z₁ ^ 2) / ((Complex.normSq z₁ : ℂ) - 1)
    z₁ + starRingEnd ℂ z₁ * z₂ + starRingEnd ℂ z₂ = 0 := by
  intro z₂
  have hnorm : z₁ * starRingEnd ℂ z₁ = (Complex.normSq z₁ : ℂ) := Complex.mul_conj z₁
  have hconj_den : starRingEnd ℂ ((Complex.normSq z₁ : ℂ) - 1) = (Complex.normSq z₁ : ℂ) - 1 := by
    simp
  dsimp [z₂]
  rw [map_div₀, map_sub, Complex.conj_conj, map_pow, hconj_den]
  field_simp [h]
  rw [← hnorm]
  ring

/-- **Lemma 3.4 (Cube-Root Ray Reduction for `z₂`):**
Along `z₁ = r ω` with `ω^3 = 1`, `conj ω = ω^2`, and `r ≠ ±1`, the denominator factor `r - 1`
cancels and `z₂(r ω) = -(r / (r + 1)) ω^2`. -/
theorem cube_root_ray_z2 (r : ℝ) (ω : ℂ) (hr1 : r - 1 ≠ 0) (hr2 : r + 1 ≠ 0)
    (hω3 : ω ^ 3 = 1) (hωconj : starRingEnd ℂ ω = ω ^ 2) :
    let z₁ : ℂ := (r : ℂ) * ω
    (starRingEnd ℂ z₁ - z₁ ^ 2) / ((Complex.normSq z₁ : ℂ) - 1) =
      -((r : ℂ) / ((r : ℂ) + 1)) * ω ^ 2 := by
  intro z₁
  have hωnorm : Complex.normSq ω = 1 := by
    have : (Complex.normSq ω : ℂ) = ω * starRingEnd ℂ ω := (Complex.mul_conj ω).symm
    rw [hωconj] at this
    have h1 : (Complex.normSq ω : ℂ) = 1 := by
      calc (Complex.normSq ω : ℂ) = ω * ω ^ 2 := this
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    exact_mod_cast h1
  have hns : (Complex.normSq z₁ : ℂ) = (r : ℂ) ^ 2 := by
    dsimp [z₁]
    rw [map_mul, Complex.normSq_ofReal, hωnorm, mul_one]
    push_cast; ring
  have hden1 : (r : ℂ) - 1 ≠ 0 := by exact_mod_cast hr1
  have hden2 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast hr2
  have hden : (r : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (r : ℂ) ^ 2 - 1 = ((r : ℂ) - 1) * ((r : ℂ) + 1) := by ring
    rw [this]; exact mul_ne_zero hden1 hden2
  rw [hns]
  dsimp [z₁]
  rw [map_mul, Complex.conj_ofReal, hωconj]
  field_simp [hden, hden2]
  ring

/-- **Lemma 3.4 (Exact Cube-Root Ray Cancellation Identity):**
For any `r > 0`, `θ ∈ (0, π/2)`, `c_k ∈ ℝ`, and `ω` with `ω^3 = 1`, `conj ω = ω^2`,
if `p₁` has `|p₁|^2 = cot^2 θ` and `2 Re(p₁ * conj ω) = 2 c_k cot θ = r - r⁻¹`, then
`|conj p₁ + z₂|^2 - csc^2 θ = -r (r^2 + r + 1) / (r + 1)^2 < 0`. -/
theorem cube_root_ray_neg (r cotθ cscθ : ℝ) (hr : 0 < r)
    (hpyth : cscθ ^ 2 - cotθ ^ 2 = 1)
    (p₁ ω : ℂ) (hω3 : ω ^ 3 = 1) (hωconj : starRingEnd ℂ ω = ω ^ 2)
    (hp₁_norm : Complex.normSq p₁ = cotθ ^ 2)
    (hray : 2 * (p₁ * starRingEnd ℂ ω).re = r - r⁻¹) :
    let z₂ : ℂ := -((r : ℂ) / ((r : ℂ) + 1)) * ω ^ 2
    Complex.normSq (starRingEnd ℂ p₁ + z₂) - cscθ ^ 2 =
      -(r * (r ^ 2 + r + 1)) / (r + 1) ^ 2 ∧
    Complex.normSq (starRingEnd ℂ p₁ + z₂) - cscθ ^ 2 < 0 := by
  intro z₂
  have hr1 : r + 1 ≠ 0 := by linarith
  have hωnorm : Complex.normSq ω = 1 := by
    have : (Complex.normSq ω : ℂ) = ω * starRingEnd ℂ ω := (Complex.mul_conj ω).symm
    rw [hωconj] at this
    have h1 : (Complex.normSq ω : ℂ) = 1 := by
      calc (Complex.normSq ω : ℂ) = ω * ω ^ 2 := this
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    exact_mod_cast h1
  have hz2_norm : Complex.normSq z₂ = (r / (r + 1)) ^ 2 := by
    have hz2_eq : z₂ = ((-(r / (r + 1)) : ℝ) : ℂ) * ω ^ 2 := by
      dsimp [z₂]; push_cast; ring
    rw [hz2_eq, map_mul, Complex.normSq_ofReal, map_pow, hωnorm, one_pow, mul_one]
    ring
  have hcross : (starRingEnd ℂ p₁ * starRingEnd ℂ z₂).re =
      -(r / (r + 1)) * (p₁ * starRingEnd ℂ ω).re := by
    dsimp [z₂]
    have hcz2 : starRingEnd ℂ (-((r : ℂ) / ((r : ℂ) + 1)) * ω ^ 2) =
        -((r : ℂ) / ((r : ℂ) + 1)) * ω := by
      rw [map_mul, map_neg, map_div₀, map_add, map_one, Complex.conj_ofReal, map_pow, hωconj]
      have hω4 : (ω ^ 2) ^ 2 = ω := by
        calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [hω3]
          _ = ω := one_mul ω
      rw [hω4]
    rw [hcz2]
    have hmul : starRingEnd ℂ p₁ * (-((r : ℂ) / ((r : ℂ) + 1)) * ω) =
        ((-(r / (r + 1)) : ℝ) : ℂ) * starRingEnd ℂ (p₁ * starRingEnd ℂ ω) := by
      rw [map_mul, Complex.conj_conj]
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.conj_re]
  have hexpand : Complex.normSq (starRingEnd ℂ p₁ + z₂) =
      Complex.normSq p₁ + Complex.normSq z₂ + 2 * (starRingEnd ℂ p₁ * starRingEnd ℂ z₂).re := by
    rw [Complex.normSq_add, Complex.normSq_conj]
  have hid : Complex.normSq (starRingEnd ℂ p₁ + z₂) - cscθ ^ 2 =
      -(r * (r ^ 2 + r + 1)) / (r + 1) ^ 2 := by
    rw [hexpand, hp₁_norm, hz2_norm, hcross]
    have hrew : 2 * (-(r / (r + 1)) * (p₁ * starRingEnd ℂ ω).re) =
        -(r / (r + 1)) * (r - r⁻¹) := by
      calc 2 * (-(r / (r + 1)) * (p₁ * starRingEnd ℂ ω).re)
          = -(r / (r + 1)) * (2 * (p₁ * starRingEnd ℂ ω).re) := by ring
        _ = -(r / (r + 1)) * (r - r⁻¹) := by rw [hray]
    rw [hrew]
    have hcot : cotθ ^ 2 - cscθ ^ 2 = -1 := by linarith [hpyth]
    have : cotθ ^ 2 + (r / (r + 1)) ^ 2 + -(r / (r + 1)) * (r - r⁻¹) - cscθ ^ 2 =
        (cotθ ^ 2 - cscθ ^ 2) + (r / (r + 1)) ^ 2 - (r / (r + 1)) * (r - r⁻¹) := by ring
    rw [this, hcot]
    field_simp [hr.ne', hr1]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : 0 < r * (r ^ 2 + r + 1) := by nlinarith
  have hden : 0 < (r + 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- **Lemma 3.4 (Subcase 3b Degenerate Straight-Line Orthogonality):**
For `ω^3 = 1`, `conj ω = ω^2`, and any `y ∈ ℝ`, `z₁ = ω` and `z₂ = ω^2 (-1/2 + i y)`
satisfy `z₁ + conj z₁ * z₂ + conj z₂ = 0` identically. -/
theorem degenerate_straight_line_orth (ω : ℂ) (y : ℝ)
    (hω3 : ω ^ 3 = 1) (hωconj : starRingEnd ℂ ω = ω ^ 2) :
    let z₂ : ℂ := ω ^ 2 * (-(1 / 2 : ℂ) + Complex.I * y)
    ω + starRingEnd ℂ ω * z₂ + starRingEnd ℂ z₂ = 0 := by
  intro z₂
  dsimp [z₂]
  rw [hωconj, map_mul, map_pow, hωconj, map_add, map_neg, map_div₀, map_one, map_ofNat,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = 1 * ω := by rw [hω3]
      _ = ω := one_mul ω
  have hω4' : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = 1 * ω := by rw [hω3]
      _ = ω := one_mul ω
  rw [hω4]
  linear_combination (-(1 / 2 : ℂ) + Complex.I * y) * hω4'

/-- **Lemma 3.4 (Subcase 3b Negative Value at `y = 0`):**
When `|ω - p₁|^2 = csc^2 θ` (so `2 Re(p₁ conj ω) = 0`), `|conj p₁ - (1/2) ω^2|^2 - csc^2 θ = -3/4 < 0`. -/
theorem degenerate_y0_neg (cotθ cscθ : ℝ) (hpyth : cscθ ^ 2 - cotθ ^ 2 = 1)
    (p₁ ω : ℂ) (hω3 : ω ^ 3 = 1) (hωconj : starRingEnd ℂ ω = ω ^ 2)
    (hp₁_norm : Complex.normSq p₁ = cotθ ^ 2)
    (horth : 2 * (p₁ * starRingEnd ℂ ω).re = 0) :
    Complex.normSq (starRingEnd ℂ p₁ + ω ^ 2 * (-(1 / 2 : ℂ))) - cscθ ^ 2 = -3 / 4 := by
  have h := (cube_root_ray_neg 1 cotθ cscθ (by norm_num) hpyth p₁ ω hω3 hωconj hp₁_norm
    (by rw [horth]; norm_num)).1
  have hrew : ω ^ 2 * (-(1 / 2 : ℂ)) = -(((1 : ℝ) : ℂ) / (((1 : ℝ) : ℂ) + 1)) * ω ^ 2 := by
    push_cast; ring
  rw [hrew, h]
  norm_num

end Lemma34CubeRootRay

section FiveMaskFourierAssembly

/-- **Theorem 3(b) 5-Mask Fourier Assembly Identity:**
In any associative unital ring (e.g., `Matrix (Fin 3) (Fin 3) ℂ`) with elements obeying the
DFT-reversal identities `F† F = 1`, `J^2 = 1`, `F† = J F = F J`,
defining the five diagonal masks `D₅, D₄, D₃, D₂, D₁` recovers `L F (C₁† Λ₁ C_mid Λ₂) F† R_m`. -/
theorem five_mask_fourier_assembly {A : Type*} [Ring A]
    (F Fdag J L R_m C₁dag Λ₁ Cmid Λ₂ : A)
    (hFdagF : Fdag * F = 1) (hJ2 : J * J = 1)
    (hFdag_eq1 : Fdag = J * F) (hFdag_eq2 : Fdag = F * J) :
    let D₅ := L * (F * C₁dag * Fdag)
    let D₄ := Λ₁
    let D₃ := J * (F * Cmid * Fdag) * J
    let D₂ := J * Λ₂ * J
    let D₁ := R_m
    D₅ * F * D₄ * F * D₃ * F * D₂ * F * D₁ =
      L * F * (C₁dag * Λ₁ * Cmid * Λ₂) * Fdag * R_m := by
  intro D₅ D₄ D₃ D₂ D₁
  have hFJF : F * J * F = 1 := by
    rw [← hFdag_eq2, hFdagF]
  have hFdagJFJ : Fdag * J * F * J = 1 := by
    calc Fdag * J * F * J = Fdag * (J * F) * J := by simp only [mul_assoc]
      _ = Fdag * Fdag * J := by rw [← hFdag_eq1]
      _ = Fdag * (F * J) * J := by rw [← hFdag_eq2]
      _ = (Fdag * F) * (J * J) := by simp only [mul_assoc]
      _ = 1 := by rw [hFdagF, hJ2, mul_one]
  dsimp [D₅, D₄, D₃, D₂, D₁]
  calc
    L * (F * C₁dag * Fdag) * F * Λ₁ * F * (J * (F * Cmid * Fdag) * J) * F * (J * Λ₂ * J) * F * R_m
      = L * F * C₁dag * (Fdag * F) * Λ₁ * (F * J * F) * Cmid * (Fdag * J * F * J) * Λ₂ *
          (J * F) * R_m := by
        simp only [mul_assoc]
    _ = L * F * C₁dag * 1 * Λ₁ * 1 * Cmid * 1 * Λ₂ * Fdag * R_m := by
        rw [hFdagF, hFJF, hFdagJFJ, ← hFdag_eq1]
    _ = L * F * (C₁dag * Λ₁ * Cmid * Λ₂) * Fdag * R_m := by
        simp only [mul_one, mul_assoc]

end FiveMaskFourierAssembly

end T2DftDepth
