import GranvilleSquarefree.Density

open Polynomial
open scoped Classical

namespace GranvilleSquarefree

/-!
# Unconditional Sharpness Counterexamples and Local Obstruction Witness

We prove three unconditional results demonstrating that every hypothesis of
`granville_kfree_infinite_iff` and `granville_squarefree_infinite_iff` is necessary:
1. `sharpness_non_squarefree_X_sq`: Dropping `Squarefree (f.map cast)` breaks the
   equivalence — `f(X) = X^2` is locally admissible (`ρ_{X^2}(p^2) < p^2` for all primes `p`),
   yet `f(n) = n^2` is squarefree only at `n = 1`.
2. `sharpness_k_eq_one_X`: Dropping `2 ≤ k` breaks the equivalence — `f(X) = X` satisfies
   `ρ_X(p) < p` for all primes `p`, yet `f(n) = n` is `1`-free only at `n = 1`.
3. `locally_obstructed_quartic_example`: The squarefree quartic `f(X) = X^4 + 3 X^2 + 8`
   has `ρ_f(4) = 4`, density constant `0`, and no squarefree values at all.
-/

theorem sharpness_non_squarefree_X_sq :
    LocallyAdmissible (Polynomial.X ^ 2 : Polynomial ℤ) 2 ∧
      {n : ℕ | Squarefree ((Polynomial.X ^ 2 : Polynomial ℤ).eval (n : ℤ))} = {1} := by
  constructor
  · intro p hp
    unfold rho
    have hlt : ((Finset.range (p ^ 2)).filter fun a : ℕ ↦
        ((p ^ 2 : ℕ) : ℤ) ∣ (Polynomial.X ^ 2 : Polynomial ℤ).eval (a : ℤ)) ⊂
        Finset.range (p ^ 2) := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨1, Finset.mem_range.mpr (by nlinarith [hp.two_le]), ?_⟩
      simp only [Finset.mem_filter, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_one, one_pow,
        not_and]
      intro _ hdvd
      have h1 : p ^ 2 ∣ 1 := Int.ofNat_dvd.mp hdvd
      have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
      nlinarith [hp.two_le]
    calc ((Finset.range (p ^ 2)).filter fun a : ℕ ↦
            ((p ^ 2 : ℕ) : ℤ) ∣ (Polynomial.X ^ 2 : Polynomial ℤ).eval (a : ℤ)).card
        < (Finset.range (p ^ 2)).card := Finset.card_lt_card hlt
      _ = p ^ 2 := Finset.card_range _
  · ext n
    simp only [Set.mem_singleton_iff, Polynomial.eval_pow, Polynomial.eval_X]
    constructor
    · intro hsqf
      have hu : IsUnit (n : ℤ) := hsqf (n : ℤ) (by rw [sq])
      have h1 : (n : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
      simpa using h1
    · intro hn
      subst hn
      exact squarefree_one

theorem sharpness_k_eq_one_X :
    LocallyAdmissible (Polynomial.X : Polynomial ℤ) 1 ∧
      {n : ℕ | PowerFree 1 ((Polynomial.X : Polynomial ℤ).eval (n : ℤ))} = {1} := by
  constructor
  · intro p hp
    unfold rho
    have hlt : ((Finset.range (p ^ 1)).filter fun a : ℕ ↦
        ((p ^ 1 : ℕ) : ℤ) ∣ (Polynomial.X : Polynomial ℤ).eval (a : ℤ)) ⊂
        Finset.range (p ^ 1) := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨1, Finset.mem_range.mpr (by simp; exact hp.one_lt), ?_⟩
      simp only [Finset.mem_filter, Polynomial.eval_X, Nat.cast_one, pow_one, not_and]
      intro _ hdvd
      have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
      exact hp.not_dvd_one h1
    calc ((Finset.range (p ^ 1)).filter fun a : ℕ ↦
            ((p ^ 1 : ℕ) : ℤ) ∣ (Polynomial.X : Polynomial ℤ).eval (a : ℤ)).card
        < (Finset.range (p ^ 1)).card := Finset.card_lt_card hlt
      _ = p ^ 1 := Finset.card_range _
  · ext n
    simp only [Set.mem_singleton_iff, Polynomial.eval_X]
    constructor
    · intro hpf
      have hn0 : n ≠ 0 := by
        intro h0
        exact hpf 2 Nat.prime_two (by simp [h0])
      by_contra hn1
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hdvd : (p : ℤ) ^ 1 ∣ (n : ℤ) := by
        rw [pow_one]
        exact Int.ofNat_dvd.mpr (Nat.minFac_dvd n)
      exact hpf p hp hdvd
    · intro hn
      subst hn
      intro p hp hdvd
      rw [pow_one] at hdvd
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)

/-- The concrete squarefree quartic `f(X) = X^4 + 3 X^2 + 8`. -/
noncomputable def obstructedQuartic : Polynomial ℤ :=
  Polynomial.X ^ 4 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 8

theorem locally_obstructed_quartic_example :
    obstructedQuartic ≠ 0 ∧
    Squarefree (obstructedQuartic.map (Int.castRingHom ℚ)) ∧
    rho obstructedQuartic (2 ^ 2) = 2 ^ 2 ∧
    ¬ LocallyAdmissible obstructedQuartic 2 ∧
    densityConstant obstructedQuartic 2 = 0 ∧
    {n : ℕ | Squarefree (obstructedQuartic.eval (n : ℤ))} = ∅ := by
  have hne : obstructedQuartic ≠ 0 := by
    intro h0
    have h8 := congrArg (fun g : Polynomial ℤ ↦ g.eval 0) h0
    simp [obstructedQuartic] at h8
  have hsqf : Squarefree (obstructedQuartic.map (Int.castRingHom ℚ)) := by
    rw [← PerfectField.separable_iff_squarefree]
    let fq := obstructedQuartic.map (Int.castRingHom ℚ)
    let U : Polynomial ℚ := Polynomial.C (92 / 736 : ℚ) - Polynomial.C (24 / 736 : ℚ) * Polynomial.X ^ 2
    let V : Polynomial ℚ := Polynomial.C (6 / 736 : ℚ) * Polynomial.X ^ 3 -
      Polynomial.C (14 / 736 : ℚ) * Polynomial.X
    refine ⟨U, V, ?_⟩
    change U * fq + V * fq.derivative = 1
    have hfq : fq = Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 + 8 := by
      simp [fq, obstructedQuartic]
    have hfq' : fq.derivative = 4 * Polynomial.X ^ 3 + 6 * Polynomial.X := by
      rw [hfq]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.derivative_ofNat, map_natCast]
      ring
    rw [hfq', hfq]
    dsimp only [U, V]
    have h1 : (Polynomial.C (92 / 736 : ℚ) - Polynomial.C (24 / 736 : ℚ) * Polynomial.X ^ 2) *
        (Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 + 8) +
        (Polynomial.C (6 / 736 : ℚ) * Polynomial.X ^ 3 - Polynomial.C (14 / 736 : ℚ) * Polynomial.X) *
        (4 * Polynomial.X ^ 3 + 6 * Polynomial.X) =
        Polynomial.C (92 / 736 * 8 : ℚ) +
        Polynomial.C (0 - 24 / 736 + 6 / 736 * 4 : ℚ) * Polynomial.X ^ 6 +
        Polynomial.C (92 / 736 - 24 / 736 * 3 + 6 / 736 * 6 - 14 / 736 * 4 : ℚ) * Polynomial.X ^ 4 +
        Polynomial.C (92 / 736 * 3 - 24 / 736 * 8 - 14 / 736 * 6 : ℚ) * Polynomial.X ^ 2 := by
      simp only [map_add, map_sub, map_mul, map_ofNat, map_zero]
      ring
    rw [h1]
    norm_num
  have h4dvd : ∀ n : ℤ, (4 : ℤ) ∣ obstructedQuartic.eval n := by
    intro n
    simp only [obstructedQuartic, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
      exact ⟨4 * k ^ 4 + 3 * k ^ 2 + 2, by ring⟩
    · have hk : n = 2 * (n / 2) + 1 := by omega
      set k := n / 2
      rw [hk]
      exact ⟨4 * k ^ 4 + 8 * k ^ 3 + 9 * k ^ 2 + 5 * k + 3, by ring⟩
  have hrho4 : rho obstructedQuartic (2 ^ 2) = 2 ^ 2 := by
    unfold rho
    have hall : ((Finset.range (2 ^ 2)).filter fun a : ℕ ↦
        ((2 ^ 2 : ℕ) : ℤ) ∣ obstructedQuartic.eval (a : ℤ)) = Finset.range (2 ^ 2) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro _
      exact h4dvd (a : ℤ)
    rw [hall, Finset.card_range]
  have hnotadm : ¬ LocallyAdmissible obstructedQuartic 2 := by
    intro hadm
    have hlt := hadm 2 Nat.prime_two
    omega
  have hdens0 : densityConstant obstructedQuartic 2 = 0 :=
    densityConstant_eq_zero_of_not_admissible obstructedQuartic 2 hnotadm
  have hemp : {n : ℕ | Squarefree (obstructedQuartic.eval (n : ℤ))} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    change ¬ Squarefree (obstructedQuartic.eval (n : ℤ))
    rw [← powerFree_two_iff_squarefree]
    intro hpf
    exact hpf 2 Nat.prime_two (by simpa using h4dvd (n : ℤ))
  exact ⟨hne, hsqf, hrho4, hnotadm, hdens0, hemp⟩

end GranvilleSquarefree
