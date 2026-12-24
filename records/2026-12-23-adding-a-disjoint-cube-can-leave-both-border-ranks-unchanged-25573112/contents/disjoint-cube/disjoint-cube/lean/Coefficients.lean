import Alternating

/-!
# Recovering the scalar part of the transformation

For every pair of distinct noninitial labels i,k one can choose j such
that k+j occurs in neither i+B nor 1+B. Examining that Fourier coefficient
in the alternating identity leaves just one unknown.
-/

noncomputable section
namespace DisjointCube

def spectral (d : G) (f : G → ℂ) := (∑ g, f g * ch (-d) g) / 29

theorem spectral_sub (d : G) (x y : G → ℂ) :
    spectral d (fun g => x g - y g) = spectral d x - spectral d y := by
  simp only [spectral,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem spectral_add (d : G) (x y : G → ℂ) :
    spectral d (fun g => x g + y g) = spectral d x + spectral d y := by
  simp only [spectral,add_mul,Finset.sum_add_distrib,add_div]

theorem spectral_mul (d : G) (c : ℂ) (x : G → ℂ) :
    spectral d (fun g => c * x g) = c * spectral d x := by
  simp only [spectral,mul_assoc,← Finset.mul_sum,mul_div_assoc]

theorem spectral_ch (d a : G) :
    spectral d (ch a) = if a = d then 1 else 0 := by
  simp only [spectral, ← ch_add, ch_sum, ← sub_eq_add_neg,sub_eq_zero]
  split <;> norm_num

theorem spectral_pair (d : G) (i j : B) :
    spectral d (fun g => pt i g * pt j g) =
      if b i + b j = d then 1 else 0 := by
  simp only [pt,← ch_add,spectral_ch]

theorem spectral_out (A : Rect) (d : G) (i j : B) :
    spectral d (fun g => out A i g * pt j g) =
    ∑ k, A i k * (if b k + b j = d then 1 else 0) := by
  unfold spectral out
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← spectral_pair,← spectral_mul]
  simp only [spectral,mul_assoc]

set_option maxHeartbeats 5000000 in
theorem avoid_sum : ∀ i k : B, i ≠ 0 → k ≠ 0 → k ≠ i →
    ∃ j, ∀ l, b l + b 0 ≠ b k + b j ∧ b l + b i ≠ b k + b j := by decide

variable {A : Rect} {p : H} {r : H → ℂ}

theorem Defect.sparse (hd : Defect A p r) (i k : B) (hi : i ≠ 0)
    (hk : k ≠ 0) (hne : k ≠ i) : A i k = A 0 k := by
  obtain ⟨j,hj⟩ := avoid_sum i k hi hk hne
  have hq := congrArg (spectral (b k + b j)) (funext (hd.zero_wedge i j))
  have h0 := fun l => (hj l).1
  have h1 := fun l => (hj l).2
  simp only [da,dp,mul_sub,sub_mul,spectral_sub,spectral_out,h0,h1,↓reduceIte,
    add_left_inj,b_inj.eq_iff] at hq
  simpa [sub_eq_zero] using hq

def diag (A : Rect) (i : B) := A i i - A 0 i
def edge (A : Rect) (i : B) := A i 0 - A 0 0

theorem Defect.two (hd : Defect A p r) (i : B) (hi : i ≠ 0) (g : G) :
    da A i g = diag A i * pt i g + edge A i * pt 0 g := by
  simp only [da,out,← Finset.sum_sub_distrib,← sub_mul]
  calc
    _ = ∑ k : B, ((if k = i then diag A i * pt i g else 0) +
        (if k = 0 then edge A i * pt 0 g else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k; simp [diag,hi]
      by_cases hk : k = 0
      · subst k; simp [edge, Ne.symm hi]
      simp [hk,hki,hd.sparse i k hi hk hki]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem Defect.compare (hd : Defect A p r) (i j : B) (hi : i ≠ 0)
    (hj : j ≠ 0) (hij : i ≠ j) : -(diag A i) = edge A j := by
  have hq := congrArg (spectral (b i + b 0)) (funext (hd.zero_wedge i j))
  have hn : b j + b i ≠ b i + b 0 := by
    rw [add_comm];simpa [b_inj.eq_iff] using hj
  simp only [hd.two i hi,hd.two j hj,dp,mul_sub,add_mul,mul_assoc,spectral_sub,
    spectral_add,spectral_mul,spectral_pair] at hq
  simpa [add_comm (b 0) (b j),add_comm (b 0) (b i),b_inj.eq_iff,
    hi,hj,hij,Ne.symm hi,Ne.symm hj,Ne.symm hij,hn] using hq

theorem Defect.common (hd : Defect A p r) :
    ∃ t : ℂ, ∀ i g, da A i g = t * dp i g := by
  have ex : ∀ i k : B, ∃ j : B, j ≠ 0 ∧ i ≠ j ∧ k ≠ j := by decide
  have ht (i) (hi : i ≠ 0) : diag A i = diag A 1 := by
    obtain ⟨j,hj,hij,h1j⟩ := ex i 1
    exact neg_injective ((hd.compare i j hi hj hij).trans
      (hd.compare 1 j (by decide) hj h1j).symm)
  refine ⟨diag A 1, fun i g => ?_⟩
  by_cases h : i = 0
  · simp [h,da,dp]
  obtain ⟨j,hj,hij,_⟩ := ex i i
  rw [hd.two i h,← hd.compare j i hj h (Ne.symm hij),ht j hj,ht i h,dp]
  ring

end DisjointCube
