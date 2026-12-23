import TensorFit.RealRank
import Mathlib.Tactic.FinCases

/-!
# At rank two a real square root can separate the summands

Ratios from every slice lie in the radical closure, by a quadratic
determinant calculation. Two distinct ratios in a single slice then
separate the rank-one matrices in the reference slice.
-/

noncomputable section
namespace TensorFit.Radical.Two
open Matrix Lower Four Symmetry

variable {L : Subfield ℝ}

lemma both {a b : ℝ} (h : a * b ∈ L) (k : (1 + a) * (1 + b) ∈ L) :
    a ∈ closure L ∧ b ∈ closure L := by
  have hs : a + b ∈ L := by
    rw [show a + b = (1 + a) * (1 + b) - 1 - a * b by ring]
    exact L.sub_mem (L.sub_mem k L.one_mem) h
  have hd : a - b ∈ closure L := by
    apply root (n := 2) (by decide)
    rw [show (a - b)^2 = (a + b)^2 - 4 * (a * b) by ring]
    exact subset _ (L.sub_mem (L.pow_mem hs _) (L.mul_mem (by simp) h))
  have ha := (closure L).div_mem ((closure L).add_mem (subset L hs) hd)
    (show (2 : ℝ) ∈ closure L by simp)
  rw [show (a + b + (a - b)) / 2 = a by ring] at ha
  exact ⟨ha, by simpa using (closure L).sub_mem (subset L hs) ha⟩

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

lemma det_ratio (ha : IsUnit A.det) (hb : IsUnit B.det) (u v : Fin 2 → ℝ)
    : (A * diagonal v * Bᵀ).det / (A * diagonal u * Bᵀ).det =
      (v 0 / u 0) * (v 1 / u 1) := by
  simp only [det_mul, det_diagonal, det_transpose, Fin.prod_univ_two]
  have ha' := ha.ne_zero
  have hb' := hb.ne_zero
  field_simp

lemma ratios (ha : IsUnit A.det) (hb : IsUnit B.det) (u v : Fin 2 → ℝ)
    (hu : ∀ i, u i ≠ 0) (a : Over L (A * diagonal u * Bᵀ))
    (b : Over L (A * diagonal v * Bᵀ)) (i : Fin 2) : v i / u i ∈ closure L := by
  have h₁ := L.div_mem b.det a.det
  have h₂ := L.div_mem (a.add b).det a.det
  rw [det_ratio ha hb u v] at h₁
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, det_ratio ha hb u _] at h₂
  have e (j : Fin 2) : (u j + v j) / u j = 1 + v j / u j := by
    rw [add_div, div_self (hu j)]
  rw [e, e] at h₂
  fin_cases i
  · exact (both h₁ h₂).1
  exact (both h₁ h₂).2

variable {N : Type} {X Y Z : Matrix N (Fin 2) ℝ} {g h : N}

lemma isolate (hg : ∀ i, Z g i ≠ 0)
    (hh : Function.Injective (fun i ↦ Z h i / Z g i))
    (hu : Over L (target X Y Z g)) (hv : Over L (target X Y Z h))
    (hd : ∀ i, Z h i / Z g i ∈ L) (a b : N) (i : Fin 2) :
    X a i * Y b i * Z g i ∈ L := by
  let d (i : Fin 2) := Z h i / Z g i
  let R (i : Fin 2) := X a i * Y b i * Z g i
  have e (j : Fin 2) : X a j * Y b j * Z h j = d j * R j := by
    unfold R d
    field_simp [hg j]
  have eq (j : Fin 2) (ne : i ≠ j) :
      R i = (target X Y Z h a b - d j * target X Y Z g a b) / (d i - d j) := by
    apply (eq_div_iff (sub_ne_zero.mpr (hh.ne ne))).mpr
    rw [target_entry, target_entry, Fin.sum_univ_two, Fin.sum_univ_two, e, e]
    change R i * (d i - d j) =
      d 0 * R 0 + d 1 * R 1 - d j * (R 0 + R 1)
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | ring!
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_ne
    (s := (Finset.univ : Finset (Fin 2))) (by simp) i
  change R i ∈ L
  rw [eq j (Ne.symm hj)]
  exact L.div_mem (L.sub_mem (hv a b) (L.mul_mem (hd j) (hu a b))) (L.sub_mem (hd i) (hd j))

lemma anchor (idx : Fin 2 → N) (hX : IsUnit (trim idx X).det) (i : Fin 2) :
    ∃ a, X a i ≠ 0 := by
  by_contra! hz
  have e : trim idx X *ᵥ Pi.single i (1 : ℝ) = trim idx X *ᵥ 0 := by
    rw [mulVec_single_one, mulVec_zero]
    exact funext fun j ↦ hz (idx j)
  have he := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hX) e
  simpa using congrFun he i

theorem two (idx : Fin 2 → N) (hX : IsUnit (trim idx X).det) (hY : IsUnit (trim idx Y).det)
    (hg : ∀ i, Z g i ≠ 0) (hh : Function.Injective (fun i ↦ Z h i / Z g i))
    (ht : ∀ k, Over L (target X Y Z k)) :
    2 ∈ lengths (closure L) (target X Y Z) := by
  have he (k : N) : Over L (trim idx X * diagonal (Z k) * (trim idx Y)ᵀ) := by
    change Over L (target (trim idx X) (trim idx Y) Z k)
    rw [← trim_slice]
    exact fun i j ↦ ht k (idx i) (idx j)
  have d (k : N) := ratios hX hY _ _ hg (he g) (he k)
  have hv (k : N) : Over (closure L) (target X Y Z k) :=
    fun i j ↦ subset _ (ht k i j)
  have piece := isolate hg hh (hv g) (hv h) (d h)
  choose a ha using anchor idx hX
  choose b hb using anchor idx hY
  let P (x y : N) (i : Fin 2) := X x i * Y y i * Z g i
  let U := of fun x i ↦ P x (b i) i
  let V := of fun y i ↦ P (a i) y i / P (a i) (b i) i
  let W := of fun k i ↦ Z k i / Z g i
  refine ⟨U, V, W, (fun x i ↦ piece _ _ _), ?_, (fun k i ↦ d k i), ?_⟩
  · exact fun y i ↦ (closure L).div_mem (piece _ _ _) (piece _ _ _)
  ext k x y
  rw [target_entry, target_entry]
  apply Finset.sum_congr rfl
  intro i _
  simp only [U, V, W, P, of_apply]
  field_simp [ha i, hb i, hg i]

end TensorFit.Radical.Two
