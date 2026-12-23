import Multipliers
import Separation

/-!
# Translation, rescaling and removal of old row components

Only exact operations on the original factors are used. In particular
the limit statements do not assume that the summands stay bounded.
-/
noncomputable section
namespace RankOneAddition

variable {L D : Factors} {P : Puncture}

theorem Rep.swap (h : Rep T (prod L D)) : Rep T (prod D L) := by
  intro s
  obtain ⟨x, hx⟩ := h s
  refine ⟨x, fun p => ?_⟩
  have he : T s p = T s (p.2,p.1) := by
    rw [← act_eval T s p, ← act_eval T s (p.2,p.1), block_symm]
  have hp : act (prod D L) x p = act (prod L D) x (p.2,p.1) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [prod,mul_comm (D i p.1)]
  rw [he,hp]
  exact hx _

def Aligned (P : Puncture) (L : Factors) :=
  (∀ i j, Red (L j (left i)) (P.row (b i) j)) ∧
  (∀ k j, Red (L j (right k)) 0)

namespace Puncture

def sideScale (P : Puncture) : Side → ℂ
  | .inl i => ch (b i) (-P.missing)
  | .inr _ => 1

def outScale (P : Puncture) : Slot → ℂ
  | .inl i => ch (freq i) (-P.missing)
  | .inr _ => 1

theorem out_ne (P : Puncture) (s) : P.outScale s ≠ 0 := by
  cases s
  · exact ch_ne _ _
  · exact one_ne_zero

theorem respects (P : Puncture) (s) (p : Side × Side) :
    P.sideScale p.1 * P.sideScale p.2 * T s p = P.outScale s * T s p := by
  by_cases he : entry p = some s
  · suffices hh : P.sideScale p.1 * P.sideScale p.2 = P.outScale s by rw [hh]
    rcases p with ⟨i|i,j|j⟩
    · simp only [entry,Option.some.injEq] at he
      subst s
      simp only [sideScale,outScale,freq_sum,ch_add]
    · simp [entry] at he
    · simp [entry] at he
    · cases h : pen i j <;> simp [entry,h] at he
      subst s
      exact one_mul _
  · simp [T,he]

def newFac (P : Puncture) (L : Factors) : Factors :=
  fun j i => lift (P.sideScale i) * (lift (ch 1 (P.idx j)) * L j i)

theorem aligned (P : Puncture) (L : Factors)
    (h : ∀ j i, Red (L j i) (point (P.idx j) i)) : Aligned P (P.newFac L) := by
  have hr (j i) := (Red.const (P.sideScale i)).mul ((Red.const _).mul (h j i) (z := ch 1 (P.idx j)))
  constructor
  · intro i j
    have ht := hr j (left i)
    rw [point_left,← ch_add,add_sub_cancel,show P.sideScale (left i) = _ from rfl] at ht
    simpa only [row,rel,sub_eq_add_neg,ch_add',mul_comm (ch (b i) (P.idx j)),newFac,
       sideScale,left] using ht
  · intro k j
    have ht := hr j (right k)
    rw [point_right,mul_zero,mul_zero] at ht
    exact ht

theorem shift_ok (P : Puncture) (h : Rep T (prod L D)) :
    Rep T (prod (P.newFac L) (P.newFac D)) := by
  let e := fun j => lift (ch 1 (P.idx j)) * lift (ch 1 (P.idx j))
  have hne j := (Red.const (ch 1 (P.idx j))).ne (ch_ne _ _)
  have hh := h.scale e (fun j => mul_ne_zero (hne j) (hne j))
  intro s
  obtain ⟨x,hx⟩ := hh s
  refine ⟨fun j => x j / lift (P.outScale s), fun p => ?_⟩
  let z := P.sideScale p.1 * P.sideScale p.2
  have he : act (prod (P.newFac L) (P.newFac D)) (fun j => x j / lift (P.outScale s)) p =
      (lift z * act (fun j k => e j * prod L D j k) x p) / lift (P.outScale s) := by
    simp only [act,prod,newFac,z,e,map_mul,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr := ((Red.const z).mul (hx p)).div (Red.const _) (P.out_ne s)
  have hs : z * T s p / P.outScale s = T s p := by
    rw [show z * T s p = _ from P.respects s p,mul_div_cancel_left₀ _ (P.out_ne s)]
  rw [hs] at hr
  rw [he]
  exact hr

end Puncture

/-- Kill all old components measured by the fixed dual Fourier tests. -/
def Clean (P : Puncture) (L : Factors) :=
  Aligned P L ∧ ∀ k i, dot (lifts (P.tb i)) (fun j => L j (right k)) = 0

def oldRows (L : Factors) (i : B) (j : Slot) := L j (left i)

def shear (L : Factors) (c : R → B → K) : Factors
  | j, .inl i => L j (left i)
  | j, .inr k => L j (right k) - act (oldRows L) (c k) j

theorem Rep.shear_left (h : Rep T (prod L D)) (c : R → B → K)
    (hc : ∀ k i, Red (c k i) 0) : Rep T (prod (shear L c) D) := by
  intro s
  obtain ⟨x,hx⟩ := h s
  refine ⟨x, ?_⟩
  rintro ⟨i|k,l⟩
  · exact hx (left i,l)
  have he : act (prod (shear L c) D) x (right k,l) = act (prod L D) x (right k,l) -
      ∑ i, c k i * act (prod L D) x (left i,l) := by
    simp only [act,prod,right,shear,oldRows,sub_mul,mul_sub,Finset.sum_sub_distrib,
      Finset.sum_mul,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr := Red.total fun i => (hc k i).mul (hx (left i,l))
  simp only [zero_mul,Finset.sum_const_zero] at hr
  change Red (act (prod (shear L c) D) x (right k,l)) (T s (right k,l))
  rw [he]
  simpa only [sub_zero] using (hx (right k,l)).sub hr

theorem clean_one (h : Rep T (prod L D)) (hl : Aligned P L) :
    ∃ L', Rep T (prod L' D) ∧ Clean P L' := by
  have ex (k : R) : ∃ c : B → K, (∀ i, Red (c i) 0) ∧
      ∀ i, dot (lifts (P.tb i)) ((fun j => L j (right k)) - act (oldRows L) c) = 0 := by
    apply correct (A := oldRows L) (a := fun i => P.row (b i)) hl.1
      (fun i => Red.lifts (P.tb i)) _ (hl.2 k)
    · intro i
      simp only [dot,mul_zero,Finset.sum_const_zero]
    · intro i j
      simp only [P.dual_b, eq_comm (a:=j)]
  choose c hc hz using ex
  refine ⟨shear L c,h.shear_left c hc, ⟨hl.1, ?_⟩,hz⟩
  intro k j
  have hr := Red.act (A := oldRows L) (a := fun i => P.row (b i))
    hl.1 (y := fun _ => 0) (hc k) j
  have he : act (fun i => P.row (b i)) (fun _ => 0) j = 0 := by simp [act]
  rw [he] at hr
  have hh := (hl.2 k j).sub hr
  rw [sub_self] at hh
  exact hh

theorem arrange (h : Rep T (prod L D)) :
    ∃ P A E, Rep T (prod A E) ∧ Clean P A ∧ Clean P E := by
  obtain ⟨X,Y,P,hp,_,_,hx,hy⟩ := all_but_one h
  obtain ⟨A,ha,ca⟩ := clean_one (P.shift_ok hp) (P.aligned X hx)
  obtain ⟨E,he,ce⟩ := clean_one ha.swap (P.aligned Y hy)
  exact ⟨P,A,E,he.swap,ca,ce⟩

end RankOneAddition
