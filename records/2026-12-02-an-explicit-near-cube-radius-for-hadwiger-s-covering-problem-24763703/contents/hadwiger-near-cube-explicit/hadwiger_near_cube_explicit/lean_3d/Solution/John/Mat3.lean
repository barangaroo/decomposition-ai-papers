import Mathlib
import Solution.Interfaces

open Set Metric Finset
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Euclidean 3×3 matrix helpers for John's ellipsoid theorem -/

/-- `3 × 3` real matrices equipped with the Frobenius Euclidean norm and inner product. -/
abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Convert `M : Mat3` to `Matrix (Fin 3) (Fin 3) ℝ`. -/
def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

/-- Convert `Matrix (Fin 3) (Fin 3) ℝ` to `Mat3`. -/
def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

/-- Identity matrix in `Mat3`. -/
def matOne : Mat3 := ofMat 1

/-- Matrix determinant on `Mat3`. -/
def matDet (M : Mat3) : ℝ := (toMat M).det

/-- Matrix trace on `Mat3`. -/
def matTrace (M : Mat3) : ℝ := (toMat M).trace

/-- Action of `M : Mat3` on `R3` as a continuous linear map. -/
def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

/-- Rank-1 matrix `v vᵀ` in `Mat3`. -/
def rankOne (v : R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => v p.1 * v p.2)

@[simp] lemma toMat_ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : toMat (ofMat M) = M := by
  ext i j
  rfl

@[simp] lemma ofMat_toMat (M : Mat3) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩
  rfl

lemma toMat_add (M N : Mat3) : toMat (M + N) = toMat M + toMat N := by
  ext i j
  rfl

lemma toMat_sub (M N : Mat3) : toMat (M - N) = toMat M - toMat N := by
  ext i j
  rfl

lemma toMat_smul (c : ℝ) (M : Mat3) : toMat (c • M) = c • toMat M := by
  ext i j
  rfl

lemma toMat_matOne : toMat matOne = 1 := toMat_ofMat 1

lemma matApply_apply_coord (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = ∑ j : Fin 3, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_matOne (x : R3) : matApply matOne x = x := by
  ext i
  rw [matApply_apply_coord]
  simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add (M N : Mat3) (x : R3) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_smul (c : ℝ) (M : Mat3) (x : R3) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_mul (M N : Mat3) (x : R3) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin 3, (∑ k : Fin 3, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin 3, M (i, k) * ∑ j : Fin 3, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDet_matOne : matDet matOne = 1 := by
  simp [matDet, toMat_matOne]

lemma matDet_smul (c : ℝ) (M : Mat3) : matDet (c • M) = c ^ 3 * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul (M N : Mat3) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet : Continuous matDet := by
  have hcoord : ∀ i j : Fin 3, Continuous (fun M : Mat3 => toMat M i j) := fun i j =>
    (EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous
  have heq : matDet = fun M =>
      toMat M 0 0 * toMat M 1 1 * toMat M 2 2 -
      toMat M 0 0 * toMat M 1 2 * toMat M 2 1 -
      toMat M 0 1 * toMat M 1 0 * toMat M 2 2 +
      toMat M 0 1 * toMat M 1 2 * toMat M 2 0 +
      toMat M 0 2 * toMat M 1 0 * toMat M 2 1 -
      toMat M 0 2 * toMat M 1 1 * toMat M 2 0 := by
    funext M
    exact Matrix.det_fin_three (toMat M)
  rw [heq]
  fun_prop

lemma continuous_matApply_fst (x : R3) : Continuous (fun M : Mat3 => matApply M x) := by
  have hpi : Continuous (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat3 => matApply M x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) := by
    funext M
    ext i
    exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne : Continuous rankOne := by
  have hpi : Continuous (fun v : R3 => fun p : Fin 3 × Fin 3 => v p.1 * v p.2) :=
    continuous_pi fun p =>
      ((EuclideanSpace.proj p.1 : R3 →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : R3 →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous.comp hpi

lemma inner_mat3_eq (A B : Mat3) :
    inner ℝ A B = ∑ i : Fin 3, ∑ j : Fin 3, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma inner_mat3_matOne (A : Mat3) : inner ℝ A matOne = matTrace A := by
  rw [inner_mat3_eq]
  unfold matTrace Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat3_rankOne (A : Mat3) (v : R3) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat3_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin 3, A (i, j) * (v i * v j) = (∑ j : Fin 3, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma matTrace_matOne : matTrace matOne = 3 := by
  unfold matTrace Matrix.trace Matrix.diag
  simp [toMat_matOne]

lemma matTrace_sub (A B : Mat3) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace
  rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul (c : ℝ) (A : Mat3) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace
  rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

lemma matDet_one_add_smul_expansion (A : Mat3) :
    ∃ c₂ c₃ : ℝ, ∀ ε : ℝ,
      matDet (matOne + ε • A) = 1 + ε * matTrace A + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
  let a := toMat A
  refine ⟨a 0 0 * a 1 1 + a 0 0 * a 2 2 + a 1 1 * a 2 2 -
            a 0 1 * a 1 0 - a 0 2 * a 2 0 - a 1 2 * a 2 1,
          a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
            a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
            a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0, fun ε => ?_⟩
  unfold matDet matTrace Matrix.trace Matrix.diag
  rw [Matrix.det_fin_three, toMat_add, toMat_matOne, toMat_smul, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, a]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-- Invertible `Mat3` yields a continuous linear equivalence `R3 ≃L[ℝ] R3`. -/
def matEquiv (M : Mat3) (hdet : matDet M ≠ 0) : R3 ≃L[ℝ] R3 :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

@[simp] lemma matEquiv_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    matEquiv M hdet x = matApply M x := rfl

@[simp] lemma matEquiv_symm_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    (matEquiv M hdet).symm x = matApply (ofMat (toMat M)⁻¹) x := rfl

lemma rankOne_eq_iff {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rankOne u = rankOne v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hcoord : ∀ i j : Fin 3, u i * u j = v i * v j := fun i j =>
      congr_arg (fun M : Mat3 => M (i, j)) h
    have hu_sq : ∑ j : Fin 3, u j * u j = 1 := by
      have h1 : inner ℝ u u = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hu]; norm_num
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    have hlin : u = (inner ℝ v u) • v := by
      ext i
      change u i = (∑ j : Fin 3, u j * v j) * v i
      calc u i = u i * ∑ j : Fin 3, u j * u j := by rw [hu_sq, mul_one]
        _ = ∑ j : Fin 3, (u i * u j) * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 3, (v i * v j) * u j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcoord i j]
        _ = (∑ j : Fin 3, u j * v j) * v i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hnorm : |inner ℝ v u| = 1 := by
      have h1 := congr_arg norm hlin
      rw [hu, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h1 | h1
    · left; simpa [h1] using hlin
    · right; simpa [h1] using hlin
  · rintro (rfl | rfl)
    · rfl
    · ext ⟨i, j⟩
      change (-v i) * (-v j) = v i * v j
      ring

/-- Carathéodory compactness: the convex hull of a compact subset of `Mat3` is compact. -/
lemma isCompact_convexHull_mat3 {s : Set Mat3} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let d := Module.finrank ℝ Mat3
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3)) :=
      stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi Set.univ (fun _ => s)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3) → Mat3 :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hK_comp : IsCompact K :=
      IsCompact.prod (isCompact_stdSimplex ℝ (Fin (d + 1)))
        (isCompact_univ_pi fun _ => hs)
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ s = Φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ d + 1 :=
          (AffineIndependent.card_le_finrank_succ hind).trans
            (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e := Fintype.equivFin ι
        let w' : Fin (d + 1) → ℝ := fun k =>
          if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
        let z' : Fin (d + 1) → Mat3 := fun k =>
          if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else x₀
        refine ⟨(w', z'), ⟨?_, ?_⟩, ?_⟩
        · refine ⟨fun k => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with hk
            · exact le_of_lt (hwpos _)
            · exact le_refl 0
          · have hsum_eq : ∑ k : Fin (d + 1), w' k = ∑ j : Fin (Fintype.card ι), w (e.symm j) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
              have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι), w' k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', hnk]
              rw [hzero, add_zero]
              refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
                (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
                (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun k hk => by
                  have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                  simp [w', hk'])
            rw [hsum_eq, Equiv.sum_comp e.symm w, hwsum]
        · intro k _
          dsimp only [z']
          split_ifs with hk
          · exact hz (Set.mem_range_self _)
          · exact hx₀
        · dsimp only [Φ]
          have hsum_eq : ∑ k : Fin (d + 1), w' k • z' k =
              ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι),
                w' k • z' k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [w', hnk]
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
              (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun k hk => by
                have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', z', hk'])
          rw [hsum_eq, Equiv.sum_comp e.symm (fun i => w i • z i), hcomb]
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
    rw [hEq]
    exact hK_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

end

end John

end Hadwiger3D
