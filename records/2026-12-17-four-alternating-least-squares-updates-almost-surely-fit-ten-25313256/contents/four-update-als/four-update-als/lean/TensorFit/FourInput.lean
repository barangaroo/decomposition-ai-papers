import TensorFit.Solve

/-!
# Latent equations for four whole-mode solves

All matrices in this file have the component index type I. The actual
updates on the tensor will be defined independently of these matrices.
-/

noncomputable section
namespace TensorFit.Four
open Matrix

/-- The distinguished position and fixed plane changes for each mark. -/
structure Config (I J : Type*) where
  e : I
  t : J → ℝ

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

namespace Config

variable (C : Config I J)

/-- Number of marks as a real scalar. -/
def m (_ : Config I J) : ℝ := Fintype.card J

def c := (C.m + 4)⁻¹

def a := (C.m + 2)⁻¹

def l := C.m⁻¹

def w (i : I) := if i = C.e then (1 : ℝ) else 1 + C.m / 2

omit [Fintype I] [DecidableEq I] in
lemma m_nonneg : 0 ≤ C.m := Nat.cast_nonneg _

omit [Fintype I] [DecidableEq I] in
lemma c_pos : 0 < C.c := inv_pos.mpr (add_pos_of_nonneg_of_pos C.m_nonneg (by norm_num))

omit [Fintype I] [DecidableEq I] in
lemma a_pos : 0 < C.a := inv_pos.mpr (add_pos_of_nonneg_of_pos C.m_nonneg (by norm_num))

omit [Fintype I] [DecidableEq I] in
lemma m_pos [Nonempty J] : 0 < C.m := by
  unfold m
  exact_mod_cast Fintype.card_pos (α := J)

omit [Fintype I] [DecidableEq I] in
lemma l_pos [Nonempty J] : 0 < C.l := inv_pos.mpr C.m_pos

omit [Fintype I] in
lemma w_pos (i : I) : 0 < C.w i := by
  have hm := C.m_nonneg
  unfold w
  split <;> positivity

variable (F : Input I)

def P := C.c • (diagonal F.v * F.U * diagonal C.w)

def Q (_ : Config I J) (F : Input I) := F.Uᵀ⁻¹

def D (j : J) := diagonal F.v - C.t j • diagonal F.u

def fromU (j : J) := frame (C.D F j) C.c (C.Q F)

def fromR (j : J) := frame (C.D F j) C.a (C.P F)

def mixU (j : J) := (C.fromU F j).updateCol C.e ((C.P F).col C.e)

def y (j : J) := C.a • (diagonal F.v * (C.mixU F j)ᵀ⁻¹).col C.e

def mixR (j : J) := (C.fromR F j).updateCol C.e (C.y F j)

def x (j : J) := C.l • (diagonal F.v * (C.mixR F j)ᵀ⁻¹).col C.e

lemma P_col (i : I) : C.P F i C.e = C.c * (F.v i * F.U i C.e) := by
  simp [P, mul_diagonal, diagonal_mul, w]

lemma fromU_eq (hU : IsUnit F.U.det) (j : J) :
    C.fromU F j = C.c • (C.D F j * F.U) := by
  rw [fromU, frame, Q, transpose_nonsing_inv, transpose_transpose,
    Matrix.nonsing_inv_nonsing_inv _ hU]

omit [Fintype I] [Fintype J] in
lemma D_symm (j : J) : (C.D F j)ᵀ = C.D F j := by
  simp only [D, transpose_sub, transpose_smul, diagonal_transpose]

/-- All nondegeneracy conditions needed by the first three updates and interpolation. -/
structure Regular : Prop where
  hu : ∀ i, F.u i ≠ 0
  hv : ∀ i, F.v i ≠ 0
  hU : IsUnit F.U.det
  hd : Function.Injective F.d
  hsep : ∀ j i, C.t j ≠ F.d i
  hp : ∀ i, C.P F i C.e ≠ 0
  hq : ∀ i, C.Q F i C.e ≠ 0
  huMix : ∀ j, IsUnit (C.mixU F j).det
  hrMix : ∀ j, IsUnit (C.mixR F j).det

variable {C F}

lemma Regular.P (h : C.Regular F) : IsUnit (C.P F).det :=
  unit_smul C.c_pos.ne' (unit_mul (unit_mul (Witness.Regular.det h.hv) h.hU)
    (Witness.Regular.det (fun i ↦ (C.w_pos i).ne')))

lemma Regular.Q (h : C.Regular F) : IsUnit (C.Q F).det :=
  unit_inv (by rw [det_transpose]; exact h.hU)

omit [Fintype J] in
lemma scaled_col_ne {U : Matrix I I ℝ} (hu : IsUnit U.det) (e : I)
    {r : ℝ} (hr : r ≠ 0) : r • U.col e ≠ 0 := by
  apply smul_ne_zero hr
  intro he
  have eq : U *ᵥ Pi.single e 1 = U *ᵥ 0 := by rw [mulVec_single_one, he, mulVec_zero]
  have hh := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu) eq
  simpa using congrFun hh e

lemma Regular.extract {D A : Matrix I I ℝ} {x v : I → ℝ} {s r : ℝ} {j : J}
    (h : C.Regular F) (hs : s ≠ 0) (hr : r ≠ 0) (hu : IsUnit A.det)
    (heq : D = (frame (C.D F j) s A).updateCol C.e v) (hd : IsUnit D.det)
    (hx : x = r • (diagonal F.v * Dᵀ⁻¹).col C.e) :
    Direction F.d (F.d * A.col C.e) (C.t j) x := by
  have h₀ : Stable F.d (F.d * A.col C.e) (diagonal F.u) (diagonal F.v) :=
    Stable.diag (fun i ↦ (div_mul_cancel₀ _ (h.hu i)).symm) _
  apply h₀.direction (h.hsep j)
  have eq : A * (frame (C.D F j) s A)ᵀ = s • C.D F j := by
    simpa only [transpose_mul, transpose_smul, transpose_transpose, D_symm] using
      congrArg Matrix.transpose (frame_fit (C.D F j) s hu)
  have hn : x ≠ 0 := by
    rw [hx]
    exact scaled_col_ne (unit_mul (Witness.Regular.det h.hv)
      (unit_inv (by rwa [det_transpose]))) C.e hr
  subst D
  exact extract_from_frames (b := s⁻¹) (c := r) (by rw [eq, inv_smul_smul₀ hs]; rfl) hd hx hn

theorem Regular.spans [Nonempty J] (h : C.Regular F)
    (ht : Function.Injective C.t) (hm : 2 * (Fintype.card I - 1) < Fintype.card J) :
    Spans (C.x F) (C.y F) := by
  classical
  apply fit_diagonal h.hd ht h.hsep hm (a := F.d * (C.P F).col C.e)
    (b := F.d * (C.Q F).col C.e)
  · exact fun i ↦ mul_ne_zero (div_ne_zero (h.hv i) (h.hu i)) (h.hp i)
  · exact fun i ↦ mul_ne_zero (div_ne_zero (h.hv i) (h.hu i)) (h.hq i)
  · exact fun j ↦ h.extract C.a_pos.ne' C.l_pos.ne' h.P
      (v := C.y F j) (j := j) rfl (h.hrMix j) rfl
  exact fun j ↦ h.extract C.c_pos.ne' C.a_pos.ne' h.Q
    (v := (C.P F).col C.e) (j := j) rfl (h.huMix j) rfl

end Config
end TensorFit.Four
