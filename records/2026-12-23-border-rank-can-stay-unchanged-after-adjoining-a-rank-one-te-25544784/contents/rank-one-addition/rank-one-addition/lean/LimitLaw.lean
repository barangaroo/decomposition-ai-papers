import Flattening
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scalar partners and the normalized direct-sum limit

The limiting formula follows by projecting away one scalar and using
the first flattening. It does not require the stronger finite formula.
-/
noncomputable section
namespace RankOneAddition
open Filter Topology

def diagT (n : ℕ) : Three (Fin n) (Fin n) (Fin n) :=
  fun i p => if p.1 = i ∧ p.2 = i then 1 else 0

theorem diag_bound (n : ℕ) : le3 (diagT n) n := by
  apply subset_closure
  let d := fun (i j : Fin n) => if i = j then (1:ℂ) else 0
  refine ⟨d,d,d, fun i p => ?_⟩
  rw [Finset.sum_eq_single i]
  · by_cases h : p.1 = i <;> simp [d,diagT,eq_comm (a:=i),h]
  · intro j _ hj
    simp [d,Ne.symm hj]
  · simp

theorem diag_slices (n : ℕ) : HasSlices (diagT n) n := by
  refine ⟨Fin n,inferInstance,id,Fintype.card_fin _,?_⟩
  intro x hx i
  simpa [act,diagT] using hx (i,i)

theorem diag_copies (k n : ℕ) (hn : 0 < n) :
    eq3 (copies (diagT n) k) (27*k+n) := by
  refine ⟨copies_upper hn (diag_bound n) k,fun m hm => ?_⟩
  let _ := copiesFinite Slot (Fin n) k
  let _ := copiesFinite Side (Fin n) k
  exact ((diag_slices n).loop k).bound hm

variable {A B' I X Y C E : Type}

def project (a : I → A) (x : X → C) (y : Y → E) (s : Three A C E) :
    Three I X Y := fun i p => s (a i) (x p.1, y p.2)

theorem project_le (a : I → A) (x : X → C) (y : Y → E)
    {s : Three A C E} {n : ℕ} (h : le3 s n) : le3 (project a x y s) n := by
  have hm : Set.MapsTo (project a x y) (sums3 (Fin n)) (sums3 (Fin n)) := by
    rintro t ⟨c,v,w,ht⟩
    exact ⟨c ∘ a,fun j => v j ∘ x,fun j => w j ∘ y,fun i p => ht (a i) (x p.1,y p.2)⟩
  have hc : Continuous (project a x y) := continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_apply _)
  exact hm.closure hc h

def inclusions (I : Type) : (k : ℕ) → Copies I (Fin 0) k → Copies I (Fin 1) k
  | 0 => (fun i : Fin 0 => Fin.elim0 i)
  | k+1 => Sum.map id (inclusions I k)

theorem remove_scalar (k : ℕ) :
    project (inclusions Slot k) (inclusions Side k) (inclusions Side k) (copies (diagT 1) k) =
      copies (diagT 0) k := by
  induction k with
  | zero =>
    funext i
    exact Fin.elim0 (show Fin 0 from i)
  | succ k ih =>
    change project (Sum.map id (inclusions Slot k)) (Sum.map id (inclusions Side k))
        (Sum.map id (inclusions Side k)) (sum3 T (copies (diagT 1) k)) =
      sum3 T (copies (diagT 0) k)
    funext i p
    obtain ⟨j,l⟩ := p
    cases i <;> cases j <;> cases l <;> try rfl
    rename_i i j l
    exact congrFun (congrFun ih i) (j,l)

def br {A C E : Type} (s : Three A C E) := sInf {r : ℕ | le3 s r}

theorem br_eq {s : Three A C E} {n : ℕ} (h : eq3 s n) : br s = n := by
  have hn : {r | le3 s r}.Nonempty := ⟨n,h.1⟩
  exact le_antisymm (Nat.sInf_le h.1) (h.2 _ (Nat.sInf_mem hn))

theorem sandwich (k : ℕ) :
    27*k ≤ br (copies (diagT 0) k) ∧ br (copies (diagT 0) k) ≤ 27*k+1 := by
  have hu := project_le (inclusions Slot k) (inclusions Side k) (inclusions Side k)
    (diag_copies k 1 (by decide)).1
  rw [remove_scalar] at hu
  have hn : {n | le3 (copies (diagT 0) k) n}.Nonempty := ⟨_,hu⟩
  let _ := copiesFinite Slot (Fin 0) k
  let _ := copiesFinite Side (Fin 0) k
  exact ⟨((diag_slices 0).loop k).bound (Nat.sInf_mem hn), Nat.sInf_le hu⟩

theorem limit_law :
    Tendsto (fun k : ℕ => (br (copies (diagT 0) k) : ℝ) / k) atTop (𝓝 27) := by
  have ht : Tendsto (fun k : ℕ => (27:ℝ)+1/k) atTop (𝓝 27) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=(27:ℝ)) (f:=atTop (α:=ℕ))).add tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(27:ℝ))) ht
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast (sandwich k).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact_mod_cast (sandwich k).2

end RankOneAddition
