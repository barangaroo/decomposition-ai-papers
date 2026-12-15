module

public import SixLocal
import OAI.NumberTheory.Beal.Numerics
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Height comparison on a hexagon
Use both square roots of a negative integer. Their inverses complete the envelope.
The composition with the cubic cover has degree six.
-/
set_option autoImplicit false
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open DegreeTwelve (fee)

namespace SixOrbit
noncomputable section
variable {a n T k : ℕ} {R Q μ : ℝ}

lemma closed_set (w : Qbar) {A : ℕ} (hA : 0 < A) :
    ∃ V : Finset Qbar, V.card ≤ 4 ∧ inverseStable w V ∧
      (∀ t ∈ V, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ (∀ t : Qbar, t^2 = -A → t ∈ V) := by
  classical
  let U := Polynomial.nthRootsFinset 2 (-(A:Qbar))
  let V := U ∪ U.image (fun x ↦ x⁻¹)
  have hm (x : Qbar) : x ∈ U ↔ x^2 = -A :=
    Polynomial.mem_nthRootsFinset (show 0 < 2 by decide) _
  have hv (x : Qbar) : x ∈ V ↔ x^2 = -A ∨ (x⁻¹)^2 = -A := by
    rw [← hm,← hm]
    simp only [V,Finset.mem_union,Finset.mem_image]
    exact or_congr Iff.rfl ⟨fun ⟨y,hy,h⟩ ↦ by rw [← h,inv_inv]; exact hy,
      fun h ↦ ⟨_,h,inv_inv _⟩⟩
  have ha : (1:Qbar) ≠ -A := by
    have ht : ((A:Qbar)+1) ≠ 0 := by exact_mod_cast (show A+1 ≠ 0 by omega)
    intro e
    exact ht (by rw [e]; ring)
  have h0 : (0:Qbar) ≠ -A := by exact Ne.symm (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hA.ne'))
  refine ⟨V,?_,?_,?_, fun t h ↦ (hv _).mpr (.inl h)⟩
  · have hc : U.card ≤ 2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
    exact Finset.card_union_le _ _ |>.trans (Nat.add_le_add hc (Finset.card_image_le.trans hc))
  · intro t ht σ
    have hmap : σ t ∈ V := by
      rw [hv] at ht ⊢
      simp only [← map_inv₀, ← map_pow]
      rcases ht with h|h <;> simp [h]
    refine ⟨fun _ ↦ hmap,fun _ ↦ ?_⟩
    rw [hv,inv_inv,or_comm,← hv]
    exact hmap
  · intro t ht
    rw [hv] at ht
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst t <;> simp [ha,h0] at ht

lemma arch (ha : 10000 ≤ a) (hn : 5 ≤ n) {u : ℂ} (hu : u^2 = -(a^n:ℕ)) :
    log (‖u‖ ^ ((2:ℝ)/hex.n) + 1) ≤ (n:ℝ) * log a / 3 + 0.001 := by
  let r := ‖u‖ ^ ((2:ℝ)/hex.n)
  have hc : r^3 = ((a^n:ℕ):ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (norm_nonneg _),
      show (2:ℝ)/hex.n*(3:ℕ) = ((2:ℕ):ℝ) by norm_num [Shape.n],
      Real.rpow_natCast, ← norm_pow, hu, norm_neg, Complex.norm_natCast]
  have hr : 1000 ≤ r := by
    have hx : 1000^3 ≤ a^n := by
      exact (Nat.pow_le_pow_left ha 5).trans' (by decide) |>.trans (Nat.pow_le_pow_right (by omega) hn)
    have h : (1000:ℝ)^3 ≤ r^3 := by rw [hc]; exact_mod_cast hx
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h
  have hp : 0 < r := by linarith
  have hh := congrArg log hc
  rw [log_pow,Nat.cast_pow, log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hb := log_le_log (by linarith : 0 < r+1) (show r+1 ≤ 1.001*r by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hb
  change log (r+1) ≤ _
  linarith only [hh,hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.001)]

set_option maxHeartbeats 1000000 in
public theorem compare (pr : Profile k Q R) (ha : 10000 ≤ a) (hn : 5 ≤ n)
    (hμ : 0 ≤ μ) (hc : 1 ≤ (n:ℝ)/6+μ) (ht : 0 < T)
    (hs : ¬2 ∣ T ∧ ¬3 ∣ T) (hdt : T ∣ a^n+1) (hf : Full k T) :
    R * log T ≤ (n:ℝ)*log a/3 + μ*log a +
        (0.001 + hex.delta + max 0 (log 6 + budget Q) + log 2 + log 3/2) := by
  have hg := global_of_spectral @Spectral.inequality localBridge
  have hapos : 0 < a := by omega
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(a^n:ℕ) : Qbar) (show 0 < 2 by decide)
  obtain ⟨V,card,stable,avoid,mem⟩ := closed_set w (pow_pos hapos n)
  let r : Fin 2 → Qbar := ![u,-u]
  have hr (i : Fin 2) : r i ^ 2 = -(a^n:ℕ) := by fin_cases i <;> simp [r,hu]
  let b : Fin 2 → Qbar := fun _ ↦ 1
  have hmem (i : Fin 2) : r i / b i ∈ V := by simpa [b] using mem _ (hr i)
  let f (p : Nat.Primes) := R * T.factorization p.val - cost a μ p
  have gs : HasPrimeSum f (R * log T - (log 2 + log 3/2 + μ * log a)) :=
    ((HasPrimeSum.factorization T).const_mul _).sub
      ((HasPrimeSum.two.add (HasPrimeSum.three.div_const 2)).add
        ((HasPrimeSum.factorization a).const_mul _))
  have hx : (9:ℝ) ≤ (n:ℝ)*log a/3 + 0.001 := by
    have hl : 9 ≤ log (a:ℝ) :=
      (show 9 ≤ log (10000:ℝ) by beal_num).trans
        (log_le_log (by norm_num) (by exact_mod_cast ha))
    have hh := mul_le_mul (show (5:ℝ) ≤ n by exact_mod_cast hn) hl (by norm_num)
      (Nat.cast_nonneg _)
    linarith
  have hb : primeSum f ≤ (n:ℝ)*log a/3 + 0.001 + hex.delta + max 0 (log 6 + budget Q) := by
    refine (hg hex w V r b Q ((n:ℝ)*log a/3 + 0.001) f (fun _ ↦ 0) hw stable avoid
      hmem pr.size gs.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
    · intro i σ
      simpa [b] using arch ha hn (u:=σ (r i)) (by rw [← map_pow, hr,map_neg,map_natCast])
    · intro p σ
      obtain ⟨l,m,hl,hm,hsum⟩ := together pr hapos hμ hc (p:=p) (u:=σ u)
        (by rw [← map_pow,hu,map_neg,map_natCast]) ht hs hdt hf
      have hz (i : Fin 2) : hex.padMin (σ (r i)) (σ (b i)) = 0 := by
        have he : VBound p.val (σ (r i)) 0 := by
          have hh : VBound p.val (σ (r i)^2) 0 := by
            rw [← map_pow,hr,map_neg,map_natCast]
            exact (JBound.natCast _).neg.val
          simp only [VBound, neg_zero, Real.rpow_zero, norm_pow] at hh ⊢
          nlinarith
        have hp : 0 ≤ padVal (σ (r i)) := by
          simp only [VBound,neg_zero,Real.rpow_zero] at he
          exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) he))
            (Real.log_nonneg (by exact_mod_cast p.property.one_le))
        simp [padMin,b,show padVal (1:PadicAlgCl p.val) = 0 by simp [padVal], min_eq_right hp]
      refine ⟨![l,m],fun i ↦ ⟨?_,(hz i).le⟩,?_⟩
      · fin_cases i
        · simpa [r,b] using hl
        · simpa [r,b] using hm
      · simpa [hz,Fin.sum_univ_two,f] using hsum
    · have hv : 0 < V.card := Finset.card_pos.mpr ⟨_,hmem 0⟩
      have hpos := hex.n_pos
      gcongr
      have hv' : (V.card:ℝ) ≤ 4 := by exact_mod_cast card
      norm_num [Shape.n]
      linarith
  rw [gs.eq] at hb
  linarith only [hb]

end
end SixOrbit
#print axioms SixOrbit.compare
