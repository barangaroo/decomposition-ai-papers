import Conclusions

/-!
# Arbitrary partners for symmetric border rank

State the partner result with SymEq as the hypothesis. This directly
expresses minimality and avoids assigning any rank to nonsymmetric arrays.
-/
noncomputable section
namespace DisjointCube

variable {X A : Type}

theorem cube_push (x : A → ℂ) (t : Tensor ℂ X X) {r : ℕ}
    (h : SymLE (withScalar t) r) : SymLE (sum3 t (simplex x x x)) r := by
  have hc : Continuous (push (I := X) (X := X) x x x) :=
    continuous_pi fun i => continuous_pi fun p =>
      continuous_const.mul ((continuous_apply _).comp (continuous_apply _))
  have hm : Set.MapsTo (push (I := X) (X := X) x x x)
      (Cubes (Fin r)) (Cubes (Fin r)) := by
    rintro B ⟨u,hu⟩
    refine ⟨fun j k => takeWeight x k * u j (takeIndex k), fun i p => ?_⟩
    simp only [push,hu,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← push_eq]
  exact hm.closure hc h

theorem cube_add {s t : Tensor ℂ X X} {n m : ℕ} (hs : SymLE s n)
    (ht : t ∈ Cubes (Fin m)) : SymLE (s+t) (n+m) := by
  have h : Set.MapsTo (fun a => a+t) (Cubes (Fin n)) (Cubes (Fin (n+m))) := by
    rintro a ⟨u,hu⟩
    obtain ⟨v,hv⟩ := ht
    let w : Fin n ⊕ Fin m → X → ℂ := Sum.elim u v
    refine ⟨w ∘ finSumFinEquiv.symm,fun i p => ?_⟩
    simp only [Function.comp_apply,Pi.add_apply]
    rw [hu,hv,
      finSumFinEquiv.symm.sum_comp (fun j => w j i * (w j p.1 * w j p.2)),
      Fintype.sum_sum_type]
    rfl
  exact h.closure (continuous_id.add continuous_const) hs

theorem cube_split {s : Tensor ℂ A A} {n : ℕ} (h : s ∈ Cubes (Fin (n+1))) :
    ∃ x t, s = simplex x x x + t ∧ t ∈ Cubes (Fin n) := by
  obtain ⟨u,hu⟩ := h
  let t : Three A A A := fun i p =>
    ∑ j : Fin n, u j.succ i * (u j.succ p.1 * u j.succ p.2)
  refine ⟨u 0,t,?_,fun j => u j.succ,fun _ _ => rfl⟩
  funext i p
  rw [hu, Fin.sum_univ_succ]
  rfl

theorem pad_cubes {s : Tensor ℂ A A} {n : ℕ} (h : s ∈ Cubes (Fin n)) :
    (pad s : Tensor ℂ (X ⊕ A) (X ⊕ A)) ∈ Cubes (Fin n) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun j => Sum.elim (fun _ => 0) (u j),?_⟩
  rintro (i|i) ⟨j|j,k|k⟩ <;> simp [pad,sum3,hu]

theorem sym_partner_le (t : Tensor ℂ X X) {s : Tensor ℂ A A} {m n : ℕ}
    (ht : SymLE (withScalar t) (m+1)) (hs : SymLE s (n+1)) :
    SymLE (sum3 t s) (m+(n+1)) := by
  have hm : Set.MapsTo (sum3 t) (Cubes (Fin (n+1)) : Set (Tensor ℂ A A))
      (closure (Cubes (Fin (m+(n+1))))) := by
    intro v hv
    obtain ⟨x,w,rfl,hw⟩ := cube_split hv
    rw [sum_add,show m+(n+1) = (m+1)+n by omega]
    exact cube_add (cube_push x t ht) (pad_cubes hw)
  have hr := hm.closure (cont_sum t) hs
  rwa [closure_closure] at hr

theorem sym_copies_upper {s : Tensor ℂ A A} {r : ℕ}
    (hr : 0 < r) (hs : SymLE s r) (k : ℕ) :
    SymLE (copies s k) (28*k+r) := by
  induction k with
  | zero => rw [mul_zero,zero_add]; exact hs
  | succ k ih =>
    obtain ⟨n,hn⟩ : ∃ n, 28*k+r = n+1 := ⟨28*k+r-1,by omega⟩
    rw [hn] at ih
    rw [show 28*(k+1)+r = 28+(n+1) by omega]
    exact sym_partner_le T (m:=28) powers_big.1 ih

theorem waring_partner (s : Tensor ℂ A A) (hne : s ≠ 0) {r : ℕ}
    (hs : SymEq s r) (k : ℕ) (hk : 0 < k) :
    SymLE (copies s k) (28*k+r) ∧ 28*k+r < 29*k+r := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun he =>
    hne (le3_zero (he ▸ hs.1.ordinary : le3 s 0))
  exact ⟨sym_copies_upper hr hs.1 k, by omega⟩

theorem sym_diag_bound (n : ℕ) : SymLE (diagT n) n := by
  apply subset_closure
  let d := fun (i j : Fin n) => if i = j then (1:ℂ) else 0
  refine ⟨d, fun i p => ?_⟩
  rw [Finset.sum_eq_single i]
  · by_cases h : p.1 = i <;> simp [d,diagT,eq_comm (a:=i),h]
  · intro j _ hj
    simp [d,hj]
  · simp

theorem sym_diagonal (k n : ℕ) (hn : 0 < n) :
    SymEq (copies (diagT n) k) (28*k+n) :=
  ⟨sym_copies_upper hn (sym_diag_bound n) k,
    fun m h => (diag_copies k n hn).2 m h.ordinary⟩

theorem waring_copies (k : ℕ) :
    SymLE (copies (diagT 0) k) (28*k+1) ∧
    ∀ r, SymLE (copies (diagT 0) k) r → 28*k ≤ r := by
  have hu := (sym_diagonal k 1 (by decide)).1.restrict (inclusions Side k)
  change SymLE (project _ _ _ _) _ at hu
  rw [remove_scalar] at hu
  refine ⟨hu,fun r hr => ?_⟩
  exact (sandwich k).1.trans (Nat.sInf_le (show le3 _ r from hr.ordinary))

end DisjointCube
