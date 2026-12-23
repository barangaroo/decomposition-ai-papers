import GranvilleSquarefree

/-!
# Axiom and Interface Audit for `GranvilleSquarefree`

Checks that every main theorem depends exclusively on the three standard Lean axioms
`{propext, Classical.choice, Quot.sound}` — with zero `sorryAx`, zero `Lean.ofReduceBool`
(`native_decide`), and zero custom axioms — and verifies by `rfl` that all eight comparator
definitions (`radical`, `ClassicalABCStatement`, `PowerFree`, `rho`, `count`,
`LocallyAdmissible`, `localFactor`, `densityConstant`) are definitionally equal to the
verbatim specifications in `OAI.NumberTheory.ABC` and `OAI.QuarticPowerFree`.
-/

-- Definitional equality checks against verbatim `OAI.NumberTheory.ABC` specifications
example : GranvilleSquarefree.radical =
    (fun n : ℕ ↦ n.primeFactors.prod id) :=
  rfl

example : GranvilleSquarefree.ClassicalABCStatement =
    (∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (GranvilleSquarefree.radical <| a * b * c : ℝ) ^ (1 + ε) < c}.Finite) :=
  rfl

-- Definitional equality checks against verbatim `OAI.QuarticPowerFree` specifications
example : GranvilleSquarefree.PowerFree =
    (fun (k : ℕ) (a : ℤ) ↦ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ a) :=
  rfl

example : GranvilleSquarefree.rho =
    (fun (f : Polynomial ℤ) (q : ℕ) ↦
      ((Finset.range q).filter fun a : ℕ ↦ (q : ℤ) ∣ f.eval (a : ℤ)).card) :=
  rfl

example : GranvilleSquarefree.count =
    (fun (f : Polynomial ℤ) (k : ℕ) (X : ℝ) ↦ by
      classical
      exact ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ ↦
        GranvilleSquarefree.PowerFree k (f.eval (n : ℤ))).card) :=
  rfl

example : GranvilleSquarefree.LocallyAdmissible =
    (fun (f : Polynomial ℤ) (k : ℕ) ↦
      ∀ p : ℕ, p.Prime → GranvilleSquarefree.rho f (p ^ k) < p ^ k) :=
  rfl

example : GranvilleSquarefree.localFactor =
    (fun (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) ↦
      1 - (GranvilleSquarefree.rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) :=
  rfl

example : GranvilleSquarefree.densityConstant =
    (fun (f : Polynomial ℤ) (k : ℕ) ↦
      ∏' p : Nat.Primes, GranvilleSquarefree.localFactor f k p) :=
  rfl

#print axioms GranvilleSquarefree.exists_belyi_poly
#print axioms GranvilleSquarefree.belyi_radical_decomp
#print axioms GranvilleSquarefree.granville_radical_lower_bound
#print axioms GranvilleSquarefree.rho_prime_pow_le_of_squarefree
#print axioms GranvilleSquarefree.multipliable_localFactor
#print axioms GranvilleSquarefree.densityConstant_eq_zero_of_not_admissible
#print axioms GranvilleSquarefree.densityConstant_pos_iff
#print axioms GranvilleSquarefree.granville_kfree_density_tendsto
#print axioms GranvilleSquarefree.granville_kfree_density_isLittleO
#print axioms GranvilleSquarefree.granville_squarefree_density_tendsto
#print axioms GranvilleSquarefree.granville_kfree_infinite_iff
#print axioms GranvilleSquarefree.granville_squarefree_infinite_iff
#print axioms GranvilleSquarefree.sharpness_non_squarefree_X_sq
#print axioms GranvilleSquarefree.sharpness_k_eq_one_X
#print axioms GranvilleSquarefree.locally_obstructed_quartic_example
