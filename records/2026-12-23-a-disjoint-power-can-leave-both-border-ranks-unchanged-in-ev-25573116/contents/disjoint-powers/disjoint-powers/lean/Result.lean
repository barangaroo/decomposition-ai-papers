import Path
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equalities over both fields

Over the real numbers symmetric rank uses real weights. Over the complex
numbers the coefficients are absorbed, even in even order.
-/

noncomputable section
namespace DisjointPowers
open Finset Function Filter Topology
variable {d n : ℕ} {X : Type}

def realPart (A : ArrayD d X ℂ) : ArrayD d X ℝ := fun p => (A p).re
def complexify (A : ArrayD d X ℝ) : ArrayD d X ℂ := fun p => (A p : ℂ)

theorem complexify_cont : Continuous (complexify (d := d) (X := X)) :=
  continuous_pi fun _ => Complex.continuous_ofReal.comp (continuous_apply _)

theorem Ordinary.extendComplex {A : ArrayD d X ℝ} (h : Ordinary A n) :
    Ordinary (complexify A) n := by
  have hm : Set.MapsTo complexify (Sums d X ℝ n) (Sums d X ℂ n) := by
    rintro t ⟨q,ht⟩
    exact ⟨fun j i x => ↑(q j i x),fun p => by simp [complexify,ht]⟩
  exact hm.closure complexify_cont h

theorem Signed.extendComplex {A : ArrayD d X ℝ} (hd : 4 ≤ d) (h : Signed A n) :
    Waring (complexify A) n := by
  have hm : Set.MapsTo complexify (Weighted d X ℝ n) (Powers d X ℂ n) := by
    rintro t ⟨w,q,ht⟩
    choose a ha using fun j => IsAlgClosed.exists_pow_nat_eq (w j : ℂ)
      (show 0 < d by omega)
    refine ⟨fun j x => a j * (q j x : ℂ), fun p => ?_⟩
    simp only [complexify,ht,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,
      prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ha]
  exact hm.closure complexify_cont h

theorem bit_real (A : ArrayD d X ℂ) (h : ∀ p, A p = 0 ∨ A p = 1) :
    complexify (realPart A) = A := by
  funext p
  rcases h p with hz|hz <;> simp [complexify,realPart,hz]

def realWt (A : Finset (B d)) := -((-1:ℝ)^A.card)

def realVec (t : ℝ) (S : Lab d) : Big d → ℝ
  | none => t
  | some (.inl b) => if b ∈ S.val then 1 else 0
  | some (.inr h) => t ^ d * (if S.val ⊆ h.val then realWt h.val else 0)

theorem real_cast (t : ℝ) (S : Lab d) (x : Big d) :
    (realVec t S x : ℂ) = vec t S x := by
  rcases x with _|b|h
  · rfl
  · by_cases hb : b ∈ S.val <;> simp [realVec,vec,hb]
  by_cases hh : S.val ⊆ h.val <;> simp [realVec,vec,mask,wt,realWt,hh]

theorem real_expansion (t : ℝ) :
    realPart (path (d := d) t) ∈ Weighted d (Big d) ℝ (Fintype.card (Lab d)) := by
  let e := (Fintype.equivFin (Lab d)).symm
  refine ⟨fun j => realWt (e j).val / t^d,fun j => realVec t (e j),fun p => ?_⟩
  let a (S : Lab d) := realWt S.val / t^d * ∏ i, realVec t S (p i)
  change (path (t:ℂ) p).re = ∑ j, a (e j)
  rw [e.sum_comp a]
  have he : (↑(∑ S, a S) : ℂ) = path t p := by
    simp only [Complex.ofReal_sum,a,Complex.ofReal_mul,Complex.ofReal_prod,real_cast,
      Complex.ofReal_div,Complex.ofReal_pow,realWt,Complex.ofReal_neg,Complex.ofReal_one]
    rw [path,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [wt,div_eq_mul_inv,mul_right_comm]
  rw [← he,Complex.ofReal_re]

theorem plus_signed (hd : 4 ≤ d) :
    Signed (realPart (plus (d := d))) (Fintype.card (Lab d)) := by
  have hx : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr ht
  have cont : Continuous (realPart (d := d) (X := Big d)) :=
    continuous_pi fun _ => Complex.continuous_re.comp (continuous_apply _)
  apply mem_closure_of_tendsto ((cont.tendsto _).comp ((path_limit hd).comp hx))
  exact Eventually.of_forall real_expansion

def BothC (A : ArrayD d X ℂ) (r : ℕ) :=
  (Ordinary A r ∧ ∀ n, Ordinary A n → r ≤ n) ∧
  (Waring A r ∧ ∀ n, Waring A n → r ≤ n)

def BothR (A : ArrayD d X ℝ) (r : ℕ) :=
  (Ordinary A r ∧ ∀ n, Ordinary A n → r ≤ n) ∧
  (Signed A r ∧ ∀ n, Signed A n → r ≤ n)

theorem exact_both (hd : 4 ≤ d) (A : ArrayD d X ℂ) (h : ∀ p, A p = 0 ∨ A p = 1)
    (hu : Signed (realPart A) n) (hl : ∀ k, Ordinary A k → n ≤ k) :
    BothC A n ∧ BothR (realPart A) n := by
  have hc := Signed.extendComplex hd hu
  rw [bit_real A h] at hc
  have hr (k : ℕ) (ho : Ordinary (realPart A) k) : n ≤ k := by
    have he := ho.extendComplex
    rw [bit_real A h] at he
    exact hl _ he
  exact ⟨⟨⟨hc.ordinary,hl⟩,hc,fun _ hw => hl _ hw.ordinary⟩,
    ⟨hu.ordinary hd,hr⟩,hu,fun _ hw => hr _ (hw.ordinary hd)⟩

def r (d : ℕ) := 2^(d+1)-1

theorem lab_eq (d : ℕ) : Fintype.card (Lab d) = r d := by
  unfold r
  have := num_lab d
  omega

theorem original (hd : 4 ≤ d) :
    BothC (T (d := d)) (r d) ∧ BothR (realPart (T (d := d))) (r d) := by
  rw [← lab_eq]
  have hu := (plus_signed hd).restrict some
  simp only [realPart,plus_old] at hu
  exact exact_both hd T T_bit hu (fun _ => Ordinary.lower hd)

theorem enlarged (hd : 4 ≤ d) :
    BothC (plus (d := d)) (r d) ∧ BothR (realPart (plus (d := d))) (r d) := by
  rw [← lab_eq]
  exact exact_both hd plus plus_bit (plus_signed hd) (fun _ => plus_lower hd)

theorem dimensions (hd : 4 ≤ d) :
    Fintype.card (Side d) + 1 = r d ∧ Fintype.card (Big d) = r d := by
  have hx := (num_side (d := d) (by omega)).trans (lab_eq d)
  exact ⟨hx, Fintype.card_option.trans hx⟩

theorem main_result (d : ℕ) (hd : 4 ≤ d) :
    (Fintype.card (Side d) + 1 = 2^(d+1)-1 ∧ Fintype.card (Big d) = 2^(d+1)-1) ∧
    Symmetric (T (d := d)) ∧ Symmetric (plus (d := d)) ∧
    (∀ p : Word d, T p = 0 ∨ T p = 1) ∧
    (BothC (T (d := d)) (2^(d+1)-1) ∧ BothR (realPart (T (d := d))) (2^(d+1)-1)) ∧
    (BothC (plus (d := d)) (2^(d+1)-1) ∧ BothR (realPart (plus (d := d))) (2^(d+1)-1)) :=
  ⟨dimensions hd,T_symm,plus_symm d,T_bit,original hd,enlarged hd⟩

end DisjointPowers
