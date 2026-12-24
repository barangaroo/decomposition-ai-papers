import Result

/-!
# The precise claim

There is no upper cutoff on d. 'Ordinary' takes the closure of sums of
products with d independent factors. 'Waring' uses actual complex powers,
'Signed' uses real scalar weights. The index set is enlarged by exactly one
letter. In 'plus' a word containing that letter has value one if it consists
only of that letter, and zero otherwise.
-/

noncomputable section
open DisjointPowers

example (d : ℕ) (hd : 4 ≤ d) :
    Fintype.card (Side d) + 1 = 2^(d+1)-1 ∧ Fintype.card (Big d) = 2^(d+1)-1 :=
  dimensions hd

example (d : ℕ) : Symmetric (T (d := d)) ∧ Symmetric (plus (d := d)) ∧
    (∀ p : Word d, T p = 0 ∨ T p = 1) ∧ (∀ p : D d → Big d, plus p = 0 ∨ plus p = 1) :=
  ⟨T_symm,plus_symm d,T_bit,plus_bit⟩

example (d : ℕ) (hd : 4 ≤ d) :
    (∀ p : Word d, plus (some ∘ p) = T p) ∧
    (∀ p : D d → Big d, (∀ i, p i = none) → plus p = 1) ∧
    (∀ p : D d → Big d, (∃ i, p i = none) → (∃ i, p i ≠ none) → plus p = 0) :=
  ⟨plus_old,plus_none hd,plus_mixed⟩

example (d : ℕ) (hd : 4 ≤ d) :
    (BothC (T (d := d)) (2^(d+1)-1) ∧ BothR (DisjointPowers.realPart (T (d := d))) (2^(d+1)-1)) ∧
    (BothC (plus (d := d)) (2^(d+1)-1) ∧ BothR (DisjointPowers.realPart (plus (d := d))) (2^(d+1)-1)) :=
  ⟨original hd,enlarged hd⟩

example (d : ℕ) (hd : 4 ≤ d) :
    T (d := d) ∈ closure {v : ArrayD d (Side d) ℂ |
      ∃ q : Fin (2^(d+1)-1) → Side d → ℂ, ∀ p, v p = ∑ j, ∏ i, q j (p i)} ∧
    (∀ n, T (d := d) ∈ closure {v : ArrayD d (Side d) ℂ |
      ∃ q : Fin n → D d → Side d → ℂ, ∀ p, v p = ∑ j, ∏ i, q j i (p i)} → 2^(d+1)-1 ≤ n) ∧
    plus (d := d) ∈ closure {v : ArrayD d (Big d) ℂ |
      ∃ q : Fin (2^(d+1)-1) → Big d → ℂ, ∀ p, v p = ∑ j, ∏ i, q j (p i)} ∧
    (∀ n, plus (d := d) ∈ closure {v : ArrayD d (Big d) ℂ |
      ∃ q : Fin n → D d → Big d → ℂ, ∀ p, v p = ∑ j, ∏ i, q j i (p i)} → 2^(d+1)-1 ≤ n) :=
  ⟨(original hd).1.2.1,(original hd).1.1.2,(enlarged hd).1.2.1,(enlarged hd).1.1.2⟩

example (d : ℕ) (hd : 4 ≤ d) :
    DisjointPowers.realPart (T (d := d)) ∈ closure {v : ArrayD d (Side d) ℝ |
      ∃ (w : Fin (2^(d+1)-1) → ℝ) (q : Fin (2^(d+1)-1) → Side d → ℝ),
      ∀ p, v p = ∑ j, w j * ∏ i, q j (p i)} ∧
    (∀ n, DisjointPowers.realPart (T (d := d)) ∈ closure {v : ArrayD d (Side d) ℝ |
      ∃ q : Fin n → D d → Side d → ℝ, ∀ p, v p = ∑ j, ∏ i, q j i (p i)} → 2^(d+1)-1 ≤ n) ∧
    DisjointPowers.realPart (plus (d := d)) ∈ closure {v : ArrayD d (Big d) ℝ |
      ∃ (w : Fin (2^(d+1)-1) → ℝ) (q : Fin (2^(d+1)-1) → Big d → ℝ),
      ∀ p, v p = ∑ j, w j * ∏ i, q j (p i)} ∧
    (∀ n, DisjointPowers.realPart (plus (d := d)) ∈ closure {v : ArrayD d (Big d) ℝ |
      ∃ q : Fin n → D d → Big d → ℝ, ∀ p, v p = ∑ j, ∏ i, q j i (p i)} → 2^(d+1)-1 ≤ n) :=
  ⟨(original hd).2.2.1,(original hd).2.1.2,(enlarged hd).2.2.1,(enlarged hd).2.1.2⟩

example (d : ℕ) (hd : 4 ≤ d) :
    (Fintype.card (Side d) + 1 = 2^(d+1)-1 ∧ Fintype.card (Big d) = 2^(d+1)-1) ∧
    Symmetric (T (d := d)) ∧ Symmetric (plus (d := d)) ∧
    (∀ p : Word d, T p = 0 ∨ T p = 1) ∧
    (BothC (T (d := d)) (2^(d+1)-1) ∧
      BothR (DisjointPowers.realPart (T (d := d))) (2^(d+1)-1)) ∧
    (BothC (plus (d := d)) (2^(d+1)-1) ∧
      BothR (DisjointPowers.realPart (plus (d := d))) (2^(d+1)-1)) :=
  main_result d hd

#print axioms DisjointPowers.main_result
#print axioms DisjointPowers.dimensions
#print axioms DisjointPowers.T_symm
#print axioms DisjointPowers.plus_symm
#print axioms DisjointPowers.T_bit
#print axioms DisjointPowers.plus_bit
#print axioms DisjointPowers.plus_old
#print axioms DisjointPowers.plus_none
#print axioms DisjointPowers.plus_mixed
#print axioms DisjointPowers.Approx.lower
#print axioms DisjointPowers.path_limit
#print axioms DisjointPowers.original
#print axioms DisjointPowers.enlarged
