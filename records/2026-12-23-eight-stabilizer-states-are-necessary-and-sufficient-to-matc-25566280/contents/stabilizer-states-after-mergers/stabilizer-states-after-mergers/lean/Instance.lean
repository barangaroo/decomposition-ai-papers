import Cover
import GroupScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# The concrete sixteen-party functional and its unrestricted family bound

The model is a logarithmic subgroup-sum profile plus an arbitrary modular correction.
The connecting formula from a pure Pauli stabilizer state appears on page 3.
Only the signed value and square identities of the target are required.
-/

namespace MergerCover.Instance
open GroupScore
noncomputable section

inductive Site where
  | x1 | x2 | x3 | x4 | y1 | y2 | y3 | y4 | a
  | q12 | q34 | q13 | q24 | q23 | c | d
  deriving DecidableEq

open Site

instance : Fintype Site where
  elems := {x1, x2, x3, x4, y1, y2, y3, y4, a, q12, q34, q13, q24, q23, c, d}
  complete := by intro v; cases v <;> decide

theorem sixteen : Fintype.card Site = 16 := by decide

abbrev Cut := Finset Site
abbrev Profile := Cut → ℝ

structure Model where
  G : Type
  [add : AddCommGroup G]
  [fin : Finite G]
  P : AddSubgroup G
  E : Site → AddSubgroup G
  b : Site → ℝ

attribute [instance] Model.add Model.fin

def Model.K (m : Model) (S : Cut) : AddSubgroup m.G := m.P ⊔ S.sup m.E

theorem Model.join_eq (m : Model) (S T : Cut) : m.K (S ∪ T) = m.K S ⊔ m.K T := by
  unfold Model.K
  rw [Finset.sup_union, sup_sup_sup_comm m.P (S.sup m.E) m.P, sup_idem]

theorem Model.mono (m : Model) {S T : Cut} (st : S ⊆ T) : m.K S ≤ m.K T :=
  sup_le_sup_left (Finset.sup_mono st) _

def Model.rank (m : Model) (S : Cut) : ℝ := bits (m.K S)
def Model.profile (m : Model) (S : Cut) : ℝ := m.rank S - bits m.P - ∑ i ∈ S, m.b i

theorem Model.submod (m : Model) : Submod m.profile := by
  intro S T
  have eq := valuation (m.K S) (m.K T)
  have h := GroupScore.mono (show m.K (S ∩ T) ≤ m.K S ⊓ m.K T from
    le_inf (m.mono Finset.inter_subset_left) (m.mono Finset.inter_subset_right))
  have mod := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := m.b)
  unfold profile rank
  rw [m.join_eq]
  linarith only [h, eq, mod]

def B : Cut := (({x1} ∪ {y1}) ∪ ({x2} ∪ {y2})) ∪ (({x3} ∪ {y3}) ∪ ({x4} ∪ {y4}))

def rowTerms (v : Site) (P Q : Cut) : List (Term Site) :=
  [⟨P ∪ {v}, true⟩, ⟨Q ∪ {v}, true⟩, ⟨{v}, false⟩, ⟨P ∪ Q ∪ {v}, false⟩]

def conditional (x : Site) (Y : Cut) : List (Term Site) :=
  [⟨{x} ∪ Y, true⟩, ⟨Y, false⟩]

def terms : List (Term Site) :=
  rowTerms q12 ({x1} ∪ {y2}) ({x2} ∪ {y1}) ++
  rowTerms q34 ({x3} ∪ {y4}) ({x4} ∪ {y3}) ++
  rowTerms q13 ({x1} ∪ {y3}) ({x3} ∪ {y1}) ++
  rowTerms q24 ({x2} ∪ {y4}) ({x4} ∪ {y2}) ++
  rowTerms q23 ({x2} ∪ {y3}) ({x3} ∪ {y2}) ++
  rowTerms c ({q12} ∪ {q34}) ({q13} ∪ {q24}) ++
  rowTerms d ({c} ∪ {q23}) ({x4} ∪ {y1}) ++
  conditional a ({x2} ∪ {y2}) ++ conditional a ({x3} ∪ {y3}) ++
  conditional a ({x4} ∪ {y4}) ++ conditional x1 ({y1} ∪ {a}) ++
  [⟨{x1} ∪ ({d} ∪ {y4}), false⟩, ⟨{d} ∪ {y4}, true⟩,
   ⟨{a} ∪ B, false⟩, ⟨B, true⟩, ⟨{a} ∪ B, false⟩, ⟨B, true⟩,
   ⟨{a} ∪ B, false⟩, ⟨B, true⟩]

theorem sum_get (f : Term Site → ℝ) :
    ∑ i, f (terms.get i) = (terms.map f).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f ∘ terms.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

def score (s : Profile) : ℝ := (terms.map (fun t ↦ t.value s)).sum

theorem num_terms : terms.length = 44 := by decide

theorem score_add (s t : Profile) : score (fun A ↦ s A + t A) = score s + score t := by
  unfold score
  rw [← List.sum_map_add]
  congr 2
  funext u
  unfold Term.value
  split <;> simp [add_comm]

set_option maxHeartbeats 1500000 in
theorem cancels (b : Site → ℝ) (r : ℝ) :
    score (fun A ↦ -r - ∑ i ∈ A, b i) = 0 := by
  simp [score, terms, rowTerms, conditional, Term.value, B, Finset.sum_insert]
  ring

set_option maxHeartbeats 1500000 in
theorem Model.score_rank (m : Model) : 0 ≤ score m.rank := by
  have h := balanced (m.K {x1}) (m.K {x2}) (m.K {x3}) (m.K {x4})
    (m.K {y1}) (m.K {y2}) (m.K {y3}) (m.K {y4}) (m.K {a})
    (m.K {q12}) (m.K {q34}) (m.K {q13}) (m.K {q24}) (m.K {q23})
    (m.K {c}) (m.K {d}) (m.K B)
    (by rw [← m.join_eq]; exact m.mono (by decide))
    (by rw [← m.join_eq]; exact m.mono (by decide))
    (by rw [← m.join_eq]; exact m.mono (by decide))
    (by rw [← m.join_eq]; exact m.mono (by decide))
  simp only [cmi, cost_sup] at h
  simp only [score, terms, rowTerms, conditional, Term.value, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false,
    ite_true, rank, m.join_eq]
  linarith only [h]

theorem Model.valid (m : Model) : 0 ≤ score m.profile := by
  have eq : m.profile = (fun S ↦ m.rank S + (-bits m.P - ∑ i ∈ S, m.b i)) := by
    funext S
    unfold profile
    abel
  rw [eq, score_add, cancels, add_zero]
  exact m.score_rank

set_option maxHeartbeats 1500000 in
theorem budget (ε : ℝ) : ∑ i, (terms.get i).loss ε = 70 * ε := by
  rw [sum_get (fun t ↦ t.loss ε)]
  simp [terms, rowTerms, conditional, Term.loss, B]
  ring

/-- A fixed signed functional on 16 named labels, for arbitrary local group data.
All applications to the target use precisely two finite hypotheses: its score
and the signed square identities. The simulator side follows from the model. -/
theorem lower_bound {ι : Type*} [Fintype ι] (h : Profile)
    (gap : score h = -1) (sq : ∀ t ∈ terms, Tight h t)
    (ε : ℝ) (nonneg : 0 ≤ ε) (small : ε < 1 / 70) (M : ι → Model)
    (covers : ∀ x y, x ≠ y → ∃ i, Matches h (M i).profile ε x y) :
    8 ≤ Fintype.card ι := by
  have hn : (∑ i, (terms.get i).value h) + (∑ i, (terms.get i).loss ε) < 0 := by
    rw [sum_get (fun t ↦ t.value h), budget]
    change score h + 70 * ε < 0
    linarith only [gap, small]
  refine eight_le sixteen nonneg terms.get (fun i ↦ sq _ (List.get_mem terms i)) hn
    (fun i ↦ (M i).profile) (fun i ↦ (M i).submod) ?_ covers
  intro i
  rw [sum_get (fun t ↦ t.value (M i).profile)]
  exact (M i).valid

end
end MergerCover.Instance

#print axioms MergerCover.Instance.lower_bound
