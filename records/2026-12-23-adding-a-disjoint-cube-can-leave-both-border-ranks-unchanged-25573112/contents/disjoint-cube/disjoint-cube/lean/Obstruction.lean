import Coefficients

/-!
# Excluding the last possible limit

After removing a common scalar part, every row of the character output
has the same remainder. Three instances of the discrepancy identity show
that each remainder times each old character is a fixed multiple of one
and the same function. Two consecutive frequencies then give injectivity
on a set on which the nodes would have to be constant.
-/

noncomputable section
namespace DisjointCube

variable {A : Rect} {p : H} {r : H → ℂ}
def rest (A : Rect) (t : ℂ) (g : G) := out A 0 g - t * (pt 0 g - 1)

theorem old_sums (i : B) : ∃ j k, b j + b k = b i := by
  revert i;decide

theorem Defect.proportional (hd : Defect A p r) {t : ℂ}
    (ht : ∀ i g, da A i g = t * dp i g) (j : B) :
    ∃ u : ℂ, ∀ g, rest A t g * pt j g = coef r g * u := by
  obtain ⟨a,b',hab⟩ := old_sums j
  let M := err A p
  refine ⟨M a j - M j a + M b' a, fun g => ?_⟩
  obtain ⟨v,hv⟩ := hd.at_point g
  let w := fun h => v h - t * ch h g
  have hh (i l) : rest A t g * pt l g =
      coef r g * M i l + (w (b i + b l) - w (b l)) := by
    have he : out A i g = rest A t g + t * (pt i g - 1) := by
      have hk := ht i g
      unfold da dp at hk
      unfold rest
      linear_combination hk
    have hu := hv i l
    rw [he] at hu
    unfold w M
    rw [ch_add]
    change _ = _ + (v _ - t * (pt i g * pt l g) - (v _ - t * pt l g))
    linear_combination hu
  have h1 := hh j a
  have h2 := hh b' a
  rw [add_comm (b j)] at h1
  rw [add_comm (b b'),hab] at h2
  linear_combination hh a j - h1 + h2

theorem Defect.no_rest (hd : Defect A p r) {t : ℂ}
    (ht : ∀ i g, da A i g = t * dp i g) (g : G) : rest A t g = 0 := by
  choose u hu using hd.proportional ht
  by_contra hn
  have hv : coef r g * u 6 ≠ 0 :=
    (hu 6 g) ▸ mul_ne_zero hn (show pt 6 g ≠ 0 from ch_ne _ _)
  obtain ⟨hg,h6⟩ := mul_ne_zero_iff.mp hv
  have unique (k : G) (hk : k ∈ active r) : node k = u 5 / u 6 := by
    apply (eq_div_iff h6).mpr
    apply mul_left_cancel₀ ((active_iff r k).mp hk)
    rw [mul_left_comm,← hu,← hu,mul_left_comm]
    have he : node k * pt 6 k = pt 5 k := by
      change ch (-1) k * ch 25 k = ch 24 k
      rw [← ch_add]; rfl
    rw [he]
  have hle : (active r).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    node_inj ((unique i hi).trans (unique j hj).symm)
  have := four r g hg
  omega

theorem out_coeff (A : Rect) (i : B) (d : G) : spectral d (out A i) =
    ∑ k, A i k * (if b k = d then 1 else 0) := by
  unfold spectral out
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← spectral_ch,← spectral_mul]
  simp only [spectral,pt,mul_assoc]

theorem Defect.zero (hd : Defect A p r) (i j : B) : A i j = 0 := by
  obtain ⟨t,ht⟩ := hd.common
  have h (g : G) : out A i g = t * (pt i g - ch 0 g) := by
    have he := ht i g
    unfold da dp at he
    have hf := hd.no_rest ht g
    unfold rest at hf
    rw [ch_zero]
    linear_combination he + hf
  have hn := congrArg (spectral 0) (funext h)
  simp only [out_coeff,spectral_mul,spectral_sub,pt,spectral_ch,b_nonzero,↓reduceIte] at hn
  have ht0 : t = 0 := by simpa using hn
  have hz := congrArg (spectral (b j)) (funext h)
  rw [out_coeff,spectral_mul,ht0,zero_mul] at hz
  simpa [b_inj.eq_iff] using hz

theorem no_short : ¬BorderLE T 28 := by
  intro h
  obtain ⟨L,D,hq⟩ := reps (h.change num_slot.ge)
  obtain ⟨A,p,r,hd,i,j,hij⟩ := obtain_defect hq
  exact hij (hd.zero i j)

end DisjointCube
