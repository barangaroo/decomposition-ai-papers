import Support

/-!
# No five of the points lie in a projective plane

Divide by the row of frequency 25. Three rows are 1, z, z². Two more
are z⁵ and its inverse. Two polynomials of degree at most two whose
product is one at five distinct nodes multiply to one identically.
-/

noncomputable section
open Polynomial
namespace DisjointCube

def quad (x : Fin 3 → ℂ) : ℂ[X] := C (x 0) + C (x 1) * X + C (x 2) * X^2

theorem quad_eval (x : Fin 3 → ℂ) (g : G) :
    act (fun i t => pt (low i) t) x g = ch 25 g * (quad x).eval (node g) := by
  simp [act,Fin.sum_univ_succ,low_eval,quad]
  ring

theorem quad_degree (x : Fin 3 → ℂ) : (quad x).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem quad_free (x : Fin 3 → ℂ) (h : quad x = 0) : ∀ i, x i = 0 := by
  intro i
  have he := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  fin_cases i <;> simpa [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using he

theorem low_inj {S : Finset G} (hs : 5 ≤ S.card) {x : Fin 3 → ℂ}
    (hx : ∀ g ∈ S, act (fun i t => pt (low i) t) x g = 0) :
    ∀ i, x i = 0 := by
  apply quad_free
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (quad x)
    (f := fun g : S => node g.val) (node_inj.comp Subtype.val_injective)
  · intro g
    have hg := hx g.val g.property
    rw [quad_eval] at hg
    exact (mul_eq_zero.mp hg).resolve_left (ch_ne _ _)
  · rw [Fintype.card_coe]
    exact lt_of_le_of_lt (quad_degree _) (lt_of_lt_of_le (by decide : 2 < 5) hs)

theorem three_rows {S : Finset G} (hs : 5 ≤ S.card)
    (m : Fin 3 → G → ℂ) (c : B → Fin 3 → ℂ)
    (hc : ∀ g ∈ S, ∀ a, pt a g = act m (c a) g)
    (a : B) : ∃ x, ∀ g ∈ S, pt a g = ch 25 g * (quad x).eval (node g) := by
  let d := fun k => c (low k)
  have hd : Free d := by
    intro x hx
    apply low_inj hs
    intro g hg
    have eq : act (fun i t => pt (low i) t) x g = act m (act d x) g := by
      rw [← act_assoc]
      exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hc g hg (low i))
    simp [eq,show act d x = fun _ => 0 from funext hx]
    all_goals simp [act]
  obtain ⟨x,hx⟩ := hd.solve rfl (c a)
  refine ⟨x,fun g hg => ?_⟩
  rw [← quad_eval,hc _ hg,← funext hx,← act_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hc g hg (low i)).symm

theorem no_plane {S : Finset G} (hs : 5 ≤ S.card)
    (m : Fin 3 → G → ℂ) (c : B → Fin 3 → ℂ)
    (hc : ∀ g ∈ S, ∀ a, pt a g = act m (c a) g) : False := by
  obtain ⟨x,hx⟩ := three_rows hs m c hc 3
  obtain ⟨y,hy⟩ := three_rows hs m c hc 0
  have hx' (g) (hg : g ∈ S) : (quad x).eval (node g) = ch (-5) g := by
    apply mul_left_cancel₀ (ch_ne 25 g)
    rw [← hx g hg,← ch_add]
    rfl
  have hy' (g) (hg : g ∈ S) : (quad y).eval (node g) = ch 5 g := by
    apply mul_left_cancel₀ (ch_ne 25 g)
    rw [← hy g hg,← ch_add]
    rfl
  have hu : quad x * quad y = 1 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun g : S => node g.val) (node_inj.comp Subtype.val_injective)
    · intro g
      rw [eval_mul,hx' _ g.property,hy' _ g.property,← ch_add,neg_add_cancel,ch_zero,eval_one]
    · rw [Fintype.card_coe,natDegree_one,max_eq_left (Nat.zero_le _)]
      have hd := natDegree_mul_le (p := quad x) (q := quad y)
      have := quad_degree x
      have := quad_degree y
      omega
  have hn : quad x * quad y ≠ 0 := hu.symm ▸ (one_ne_zero : (1:ℂ[X]) ≠ 0)
  have hh := congrArg Polynomial.natDegree hu
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_one] at hh
  obtain ⟨z,hz⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hh)
  have hf : ∀ g ∈ S, ch (-5) g = z := by
    intro g hg
    rw [← hx' g hg,← hz,eval_C]
  have hle : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    five_inj ((hf i hi).trans (hf j hj).symm)
  omega

end DisjointCube
