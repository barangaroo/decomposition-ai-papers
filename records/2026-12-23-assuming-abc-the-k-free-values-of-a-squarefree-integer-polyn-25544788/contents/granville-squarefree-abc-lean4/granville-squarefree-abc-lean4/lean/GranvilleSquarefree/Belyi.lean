import GranvilleSquarefree.Defs

open Polynomial
open scoped Classical

namespace GranvilleSquarefree

/-!
# Polynomial Belyi's Theorem over `ℚ` and Riemann–Hurwitz Radical Degree

We prove an elementary, purely algebraic polynomial version of Belyi's theorem (1979):
for any finite subset `S ⊆ AlgebraicClosure ℚ`, there exists a non-constant polynomial
`P ∈ ℚ[X]` mapping `S` and every critical point of `P` into `{0, 1}`.

We then establish the Riemann–Hurwitz radical degree identity: for any such Belyi polynomial
`P` of degree `M ≥ 1`, the squarefree radical `R = Q / gcd(Q, Q')` of `Q = P(1 - P)` satisfies
`deg R = M + 1`, `F ∣ R` for every squarefree `F ∈ ℚ[X]` whose roots lie in `S`, and
`Q ∣ R ^ (2 * M)`.
-/

section AlgClosureHelpers

private abbrev QBar := AlgebraicClosure ℚ

private lemma isIntegral_qbar (x : QBar) : IsIntegral ℚ x :=
  Algebra.IsIntegral.isIntegral x

private lemma aeval_eq_eval_map (x : QBar) (P : Polynomial ℚ) :
    Polynomial.aeval x P = (P.map (algebraMap ℚ QBar)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma aeval_algebraMap_rat (q : ℚ) (P : Polynomial ℚ) :
    Polynomial.aeval (algebraMap ℚ QBar q) P = algebraMap ℚ QBar (P.eval q) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, Polynomial.eval_add, map_add, hp, hr]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]

private lemma aeval_mem_adjoin_singleton (x : QBar) (P : Polynomial ℚ) :
    Polynomial.aeval x P ∈ IntermediateField.adjoin ℚ ({x} : Set QBar) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (IntermediateField.algebraMap_mem _ a)
      (pow_mem (IntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton x)) n)

private lemma natDegree_minpoly_aeval_le (x : QBar) (P : Polynomial ℚ) :
    (minpoly ℚ (Polynomial.aeval x P)).natDegree ≤ (minpoly ℚ x).natDegree := by
  have hx : IsIntegral ℚ x := isIntegral_qbar x
  have hPx : IsIntegral ℚ (Polynomial.aeval x P) := isIntegral_qbar _
  let L := IntermediateField.adjoin ℚ ({x} : Set QBar)
  let M := IntermediateField.adjoin ℚ ({Polynomial.aeval x P} : Set QBar)
  have hML : M ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact aeval_mem_adjoin_singleton x P
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hx
  have hfin : Module.finrank ℚ M ≤ Module.finrank ℚ L :=
    Submodule.finrank_mono (show M.toSubmodule ≤ L.toSubmodule from hML)
  rw [IntermediateField.adjoin.finrank hPx, IntermediateField.adjoin.finrank hx] at hfin
  exact hfin

private lemma natDegree_minpoly_le_of_aeval_eq_zero (x : QBar) {Q : Polynomial ℚ}
    (hQ : Q ≠ 0) (h0 : Polynomial.aeval x Q = 0) :
    (minpoly ℚ x).natDegree ≤ Q.natDegree :=
  Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x h0) hQ

private lemma exists_rat_of_minpoly_natDegree_le_one (x : QBar)
    (hdeg : (minpoly ℚ x).natDegree ≤ 1) :
    ∃ q : ℚ, algebraMap ℚ QBar q = x := by
  have hx : IsIntegral ℚ x := isIntegral_qbar x
  have hmon : (minpoly ℚ x).Monic := minpoly.monic hx
  have hpos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hx
  have hdeg1 : (minpoly ℚ x).natDegree = 1 := le_antisymm hdeg hpos
  have heq : minpoly ℚ x = X + C ((minpoly ℚ x).coeff 0) := by
    have hlin := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg)
    have hcoeff1 : (minpoly ℚ x).coeff 1 = 1 := by
      rw [← hdeg1]; exact hmon.leadingCoeff
    rw [hcoeff1, map_one, one_mul] at hlin
    exact hlin
  have haev : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
  rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  refine ⟨-((minpoly ℚ x).coeff 0), ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left haev).symm

private lemma derivative_ne_zero_of_one_le_natDegree {R : Type*} [Field R] [CharZero R]
    {P : Polynomial R} (hM : 1 ≤ P.natDegree) : P.derivative ≠ 0 := by
  intro h0
  have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
  omega

private lemma natDegree_derivative_of_one_le {R : Type*} [Field R] [CharZero R]
    {P : Polynomial R} (hM : 1 ≤ P.natDegree) : P.derivative.natDegree = P.natDegree - 1 := by
  have hPne : P ≠ 0 := by intro h0; rw [h0] at hM; simp at hM
  have hle : P.derivative.natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
  have hcoeff : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
    rw [hsub]
    have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hcast : ((P.natDegree - 1 : ℕ) : R) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlc hcast
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)

end AlgClosureHelpers

/-! ### Belyi Step 1: Reducing a finite subset of `AlgebraicClosure ℚ` into `ℚ` -/

section BelyiStep1

private noncomputable def maxDeg (S : Finset QBar) : ℕ :=
  S.sup fun x ↦ (minpoly ℚ x).natDegree

private noncomputable def maxDegCount (S : Finset QBar) : ℕ :=
  (S.filter fun x ↦ (minpoly ℚ x).natDegree = maxDeg S).card

private lemma natDegree_minpoly_le_maxDeg {S : Finset QBar} {x : QBar} (hx : x ∈ S) :
    (minpoly ℚ x).natDegree ≤ maxDeg S :=
  Finset.le_sup (f := fun x ↦ (minpoly ℚ x).natDegree) hx

private lemma belyi_step1_aux : ∀ (p : ℕ ×ₗ ℕ) (S : Finset QBar),
    maxDeg S = (ofLex p).1 → maxDegCount S = (ofLex p).2 →
    ∃ φ : Polynomial ℚ, 1 ≤ φ.natDegree ∧
      (∀ x ∈ S, ∃ q : ℚ, algebraMap ℚ QBar q = Polynomial.aeval x φ) ∧
      (∀ γ : QBar, Polynomial.aeval γ φ.derivative = 0 →
        ∃ q : ℚ, algebraMap ℚ QBar q = Polynomial.aeval γ φ) := by
  intro p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    intro S hm hk
    obtain ⟨⟨m, k⟩, rfl⟩ := toLex.surjective p
    simp only [ofLex_toLex] at hm hk
    by_cases hm1 : m ≤ 1
    · refine ⟨X, by simp, ?_, ?_⟩
      · intro x hx
        have hle : (minpoly ℚ x).natDegree ≤ 1 :=
          le_trans (natDegree_minpoly_le_maxDeg hx) (hm ▸ hm1)
        simpa using exists_rat_of_minpoly_natDegree_le_one x hle
      · intro γ hγ
        simp at hγ
    · have hm2 : 2 ≤ m := by omega
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp, maxDeg] at hm
        omega
      obtain ⟨α, hαS, hαdeg⟩ :=
        Finset.exists_mem_eq_sup S hSne (fun x ↦ (minpoly ℚ x).natDegree)
      have hαm : (minpoly ℚ α).natDegree = m := by rw [← hαdeg]; exact hm
      let P : Polynomial ℚ := minpoly ℚ α
      have hPdeg : P.natDegree = m := hαm
      have hP'ne : P.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree (by omega)
      have hP'deg : P.derivative.natDegree = m - 1 := by
        rw [natDegree_derivative_of_one_le (by omega), hPdeg]
      let crit : Finset QBar := (P.derivative.map (algebraMap ℚ QBar)).roots.toFinset
      let S' : Finset QBar :=
        (S.image fun x ↦ Polynomial.aeval x P) ∪ (crit.image fun γ ↦ Polynomial.aeval γ P)
      have hS'_le : maxDeg S' ≤ m := by
        apply Finset.sup_le
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact le_trans (natDegree_minpoly_aeval_le x P)
            (le_trans (natDegree_minpoly_le_maxDeg hx) (le_of_eq hm))
        · rcases Finset.mem_image.mp hy with ⟨γ, hγ, rfl⟩
          have hγ0 : Polynomial.aeval γ P.derivative = 0 := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP'ne),
              Polynomial.IsRoot] at hγ
            rw [aeval_eq_eval_map]
            exact hγ
          have hdegγ : (minpoly ℚ γ).natDegree ≤ m - 1 :=
            hP'deg ▸ natDegree_minpoly_le_of_aeval_eq_zero γ hP'ne hγ0
          exact le_trans (natDegree_minpoly_aeval_le γ P) (le_trans hdegγ (Nat.sub_le m 1))
      have hlt : toLex (maxDeg S', maxDegCount S') < toLex (m, k) := by
        rcases lt_or_eq_of_le hS'_le with hmlt | hmeq
        · exact Prod.Lex.left _ _ hmlt
        · rw [hmeq]
          apply Prod.Lex.right
          let H := S.filter fun x ↦ (minpoly ℚ x).natDegree = m
          let H' := S'.filter fun y ↦ (minpoly ℚ y).natDegree = m
          have hsub : H' ⊆ (H.erase α).image (fun x ↦ Polynomial.aeval x P) := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyS', hydeg⟩
            rcases Finset.mem_union.mp hyS' with hyS' | hyS'
            · rcases Finset.mem_image.mp hyS' with ⟨x, hxS, rfl⟩
              have hxdeg : (minpoly ℚ x).natDegree = m := by
                have h1 : m ≤ (minpoly ℚ x).natDegree := hydeg ▸ natDegree_minpoly_aeval_le x P
                have h2 : (minpoly ℚ x).natDegree ≤ m := hm ▸ natDegree_minpoly_le_maxDeg hxS
                exact le_antisymm h2 h1
              have hxne : x ≠ α := by
                intro hxeq
                subst hxeq
                have hzero : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
                rw [hzero] at hydeg
                have h0deg : (minpoly ℚ (0 : QBar)).natDegree = 1 := by
                  have h1 : (minpoly ℚ (0 : QBar)).natDegree ≤ 1 := by
                    have hX : (X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
                    have h0le := natDegree_minpoly_le_of_aeval_eq_zero (0 : QBar) hX (by simp)
                    rwa [Polynomial.natDegree_X] at h0le
                  exact le_antisymm h1 (minpoly.natDegree_pos (isIntegral_qbar 0))
                omega
              exact Finset.mem_image.mpr
                ⟨x, Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr ⟨hxS, hxdeg⟩⟩, rfl⟩
            · rcases Finset.mem_image.mp hyS' with ⟨γ, hγ, rfl⟩
              have hγ0 : Polynomial.aeval γ P.derivative = 0 := by
                rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP'ne),
                  Polynomial.IsRoot] at hγ
                rw [aeval_eq_eval_map]
                exact hγ
              have hdegγ : (minpoly ℚ γ).natDegree ≤ m - 1 :=
                hP'deg ▸ natDegree_minpoly_le_of_aeval_eq_zero γ hP'ne hγ0
              have h1 := natDegree_minpoly_aeval_le γ P
              omega
          have hαH : α ∈ H := Finset.mem_filter.mpr ⟨hαS, hαm⟩
          have hcard : H'.card < H.card := by
            calc H'.card ≤ ((H.erase α).image fun x ↦ Polynomial.aeval x P).card :=
                  Finset.card_le_card hsub
              _ ≤ (H.erase α).card := Finset.card_image_le
              _ < H.card := Finset.card_erase_lt_of_mem hαH
          change maxDegCount S' < k
          rw [← hk]
          unfold maxDegCount
          rw [hmeq, hm]
          exact hcard
      obtain ⟨ψ, hψdeg, hψS', hψcrit⟩ :=
        ih (toLex (maxDeg S', maxDegCount S')) hlt S' rfl rfl
      refine ⟨ψ.comp P, ?_, ?_, ?_⟩
      · rw [Polynomial.natDegree_comp, hPdeg]
        nlinarith
      · intro x hx
        rw [Polynomial.aeval_comp]
        exact hψS' (Polynomial.aeval x P)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
      · intro γ hγ
        rw [Polynomial.derivative_comp, map_mul] at hγ
        rw [Polynomial.aeval_comp]
        rcases mul_eq_zero.mp hγ with h1 | h2
        · have hγcrit : γ ∈ crit := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP'ne),
              Polynomial.IsRoot, ← aeval_eq_eval_map]
            exact h1
          exact hψS' (Polynomial.aeval γ P)
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨γ, hγcrit, rfl⟩))
        · rw [Polynomial.aeval_comp] at h2
          exact hψcrit (Polynomial.aeval γ P) h2

lemma belyi_step1 (S : Finset QBar) :
    ∃ φ : Polynomial ℚ, 1 ≤ φ.natDegree ∧
      (∀ x ∈ S, ∃ q : ℚ, algebraMap ℚ QBar q = Polynomial.aeval x φ) ∧
      (∀ γ : QBar, Polynomial.aeval γ φ.derivative = 0 →
        ∃ q : ℚ, algebraMap ℚ QBar q = Polynomial.aeval γ φ) :=
  belyi_step1_aux (toLex (maxDeg S, maxDegCount S)) S rfl rfl

end BelyiStep1

/-! ### Belyi Step 2: Reducing a finite subset of `ℚ` into `{0, 1}` -/

section BelyiStep2

private lemma belyi_poly_pq_props {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let c : ℚ := ((p + q : ℚ) ^ (p + q)) / ((p : ℚ) ^ p * (q : ℚ) ^ q)
    let B : Polynomial ℚ := C c * X ^ p * (1 - X) ^ q
    B.natDegree = p + q ∧
    B.eval 0 = 0 ∧
    B.eval 1 = 0 ∧
    B.eval ((p : ℚ) / (p + q : ℚ)) = 1 ∧
    (∀ δ : QBar, Polynomial.aeval δ B.derivative = 0 →
      Polynomial.aeval δ B = 0 ∨ Polynomial.aeval δ B = 1) := by
  intro c B
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpq0 : (p + q : ℚ) ≠ 0 := by positivity
  have hc0 : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (pow_ne_zero _ hpq0) (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0))
  have h1mX : (1 - X : Polynomial ℚ).natDegree = 1 := by
    have : (1 - X : Polynomial ℚ) = -(X - C (1 : ℚ)) := by simp
    rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have h1mX_ne : (1 - X : Polynomial ℚ) ≠ 0 := by
    intro h0; rw [h0] at h1mX; simp at h1mX
  have hdeg : B.natDegree = p + q := by
    dsimp only [B]
    rw [Polynomial.natDegree_mul
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (pow_ne_zero p Polynomial.X_ne_zero))
        (pow_ne_zero q h1mX_ne),
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc0) (pow_ne_zero p Polynomial.X_ne_zero),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, h1mX, mul_one]
  have heval0 : B.eval 0 = 0 := by
    dsimp only [B]
    simp [zero_pow (by omega : p ≠ 0)]
  have heval1 : B.eval 1 = 0 := by
    dsimp only [B]
    simp [zero_pow (by omega : q ≠ 0)]
  have hevalr : B.eval ((p : ℚ) / (p + q : ℚ)) = 1 := by
    dsimp only [B, c]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    have h1sub : (1 : ℚ) - (p : ℚ) / (p + q : ℚ) = (q : ℚ) / (p + q : ℚ) := by
      field_simp [hpq0]; ring
    rw [h1sub, div_pow, div_pow]
    have hpow : (p + q : ℚ) ^ (p + q) = (p + q : ℚ) ^ p * (p + q : ℚ) ^ q := pow_add _ p q
    rw [hpow]
    field_simp [hp0, hq0, hpq0]
  have hderiv : B.derivative =
      C c * X ^ (p - 1) * (1 - X) ^ (q - 1) * (C (p : ℚ) - C (p + q : ℚ) * X) := by
    dsimp only [B]
    have hd1 : (C c * X ^ p).derivative = C c * (C (p : ℚ) * X ^ (p - 1)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow]
    have hd2 : ((1 - X : Polynomial ℚ) ^ q).derivative =
        -(C (q : ℚ) * (1 - X) ^ (q - 1)) := by
      rw [Polynomial.derivative_pow]
      have hd1x : (1 - X : Polynomial ℚ).derivative = -1 := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
      rw [hd1x]
      ring
    rw [Polynomial.derivative_mul, hd1, hd2]
    have hXp : (X : Polynomial ℚ) ^ p = X ^ (p - 1) * X := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    have h1Xq : (1 - X : Polynomial ℚ) ^ q = (1 - X) ^ (q - 1) * (1 - X) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    rw [hXp, h1Xq, map_add]
    ring
  refine ⟨hdeg, heval0, heval1, hevalr, ?_⟩
  intro δ hδ
  rw [hderiv] at hδ
  simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X] at hδ
  have hcK : algebraMap ℚ QBar c ≠ 0 := (map_ne_zero (algebraMap ℚ QBar)).mpr hc0
  rcases mul_eq_zero.mp hδ with h1 | hlin
  · rcases mul_eq_zero.mp h1 with h2 | h1m
    · rcases mul_eq_zero.mp h2 with hc0' | hX
      · exact (hcK hc0').elim
      · have hδ0 : δ = 0 := by by_contra hne; exact pow_ne_zero _ hne hX
        left
        rw [hδ0, show (0 : QBar) = algebraMap ℚ QBar 0 from (map_zero _).symm,
          aeval_algebraMap_rat, heval0, map_zero]
    · have hδ1 : δ = 1 := by
        have hsub0 : (1 : QBar) - δ = 0 := by by_contra hne; exact pow_ne_zero _ hne h1m
        exact (sub_eq_zero.mp hsub0).symm
      left
      rw [hδ1, show (1 : QBar) = algebraMap ℚ QBar 1 from (map_one _).symm,
        aeval_algebraMap_rat, heval1, map_zero]
  · have hδr : δ = algebraMap ℚ QBar ((p : ℚ) / (p + q : ℚ)) := by
      have hpqK : algebraMap ℚ QBar (p + q : ℚ) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ QBar)).mpr hpq0
      have heq : algebraMap ℚ QBar (p + q : ℚ) * δ = algebraMap ℚ QBar (p : ℚ) := by
        linear_combination -hlin
      rw [map_div₀]
      exact eq_div_of_mul_eq hpqK (mul_comm δ _ ▸ heq)
    right
    rw [hδr, aeval_algebraMap_rat, hevalr, map_one]

private lemma belyi_step2_aux : ∀ n : ℕ, ∀ T : Finset ℚ, T.card = n →
    ∃ Ψ : Polynomial ℚ, 1 ≤ Ψ.natDegree ∧
      (∀ t ∈ T, Ψ.eval t = 0 ∨ Ψ.eval t = 1) ∧
      (∀ γ : QBar, Polynomial.aeval γ Ψ.derivative = 0 →
        Polynomial.aeval γ Ψ = 0 ∨ Polynomial.aeval γ Ψ = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard
    by_cases hle2 : n ≤ 2
    · interval_cases n
      · refine ⟨X, by simp, ?_, ?_⟩
        · intro t ht; rw [Finset.card_eq_zero.mp hcard] at ht; simp at ht
        · intro γ hγ; simp at hγ
      · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
        refine ⟨X - C a, by simp, ?_, ?_⟩
        · intro t ht
          rw [Finset.mem_singleton.mp ht]
          left; simp
        · intro γ hγ
          simp at hγ
      · rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        let L : Polynomial ℚ := C (b - a)⁻¹ * (X - C a)
        refine ⟨L, ?_, ?_, ?_⟩
        · dsimp only [L]
          rw [Polynomial.natDegree_C_mul (inv_ne_zero hba), Polynomial.natDegree_X_sub_C]
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · left; simp [L]
          · rw [Finset.mem_singleton.mp ht]
            right; simp [L, inv_mul_cancel₀ hba]
        · intro γ hγ
          have hL' : L.derivative = C (b - a)⁻¹ := by
            dsimp only [L]
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
          rw [hL', Polynomial.aeval_C] at hγ
          exact ((map_ne_zero (algebraMap ℚ QBar)).mpr (inv_ne_zero hba) hγ).elim
    · have h3 : 3 ≤ T.card := by omega
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let a := T.min' hne
      let b := T.max' hne
      have haT : a ∈ T := Finset.min'_mem T hne
      have hbT : b ∈ T := Finset.max'_mem T hne
      have hab : a < b := by
        by_contra hnot
        have hba_le : b ≤ a := le_of_not_gt hnot
        have hsub : T ⊆ {a} := by
          intro t ht
          rw [Finset.mem_singleton]
          exact le_antisymm (le_trans (Finset.le_max' T t ht) hba_le) (Finset.min'_le T t ht)
        have := Finset.card_le_card hsub
        simp at this; omega
      have hT'ne : ((T.erase a).erase b).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem haT
        have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨ne_of_gt hab, hbT⟩
        have h2 : ((T.erase a).erase b).card = (T.erase a).card - 1 := Finset.card_erase_of_mem hb'
        omega
      obtain ⟨c, hc⟩ := hT'ne
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcT : c ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hac : a < c := lt_of_le_of_ne (Finset.min'_le T c hcT) hca.symm
      have hcb_lt : c < b := lt_of_le_of_ne (Finset.le_max' T c hcT) hcb
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      let L : Polynomial ℚ := C (b - a)⁻¹ * (X - C a)
      have hLdeg : L.natDegree = 1 := by
        dsimp only [L]
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hba_ne), Polynomial.natDegree_X_sub_C]
      have hL' : L.derivative = C (b - a)⁻¹ := by
        dsimp only [L]
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      let r : ℚ := L.eval c
      have hr_eq : r = (c - a) / (b - a) := by
        dsimp only [r, L]; simp [div_eq_inv_mul]
      have hr0 : 0 < r := by rw [hr_eq]; exact div_pos (sub_pos.mpr hac) hba_pos
      have hr1 : r < 1 := by rw [hr_eq, div_lt_one hba_pos]; linarith
      have hrnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
      have hrnum_lt_den : r.num < (r.den : ℤ) := by
        have h1 : (r.num : ℚ) / (r.den : ℚ) < 1 := by rwa [Rat.num_div_den]
        have hden : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
        have h2 : (r.num : ℚ) < (r.den : ℚ) := (div_lt_one hden).mp h1
        exact_mod_cast h2
      let p : ℕ := r.num.natAbs
      let q : ℕ := r.den - p
      have hp_eq : (p : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hrnum_pos)
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      have hpq_den : p + q = r.den := by omega
      have hr_pq : r = (p : ℚ) / (p + q : ℚ) := by
        rw [← Rat.num_div_den r]
        congr 1
        · exact_mod_cast hp_eq.symm
        · exact_mod_cast hpq_den.symm
      let B : Polynomial ℚ :=
        C (((p + q : ℚ) ^ (p + q)) / ((p : ℚ) ^ p * (q : ℚ) ^ q)) * X ^ p * (1 - X) ^ q
      obtain ⟨hBdeg, hB0, hB1, hBr, hBcrit⟩ := belyi_poly_pq_props hp1 hq1
      let g : Polynomial ℚ := B.comp L
      have hgdeg : 1 ≤ g.natDegree := by
        dsimp only [g]; rw [Polynomial.natDegree_comp, hBdeg, hLdeg]; omega
      have hga : g.eval a = 0 := by
        dsimp only [g]; rw [Polynomial.eval_comp]
        have hLa : L.eval a = 0 := by simp [L]
        rw [hLa, hB0]
      have hgb : g.eval b = 0 := by
        dsimp only [g]; rw [Polynomial.eval_comp]
        have hLb : L.eval b = 1 := by simp [L, inv_mul_cancel₀ hba_ne]
        rw [hLb, hB1]
      have hgc : g.eval c = 1 := by
        dsimp only [g]; rw [Polynomial.eval_comp]
        change B.eval r = 1
        rw [hr_pq]; exact hBr
      let T' : Finset ℚ := T.image fun t ↦ g.eval t
      have hT'card : T'.card < n := by
        rw [← hcard]
        have hsub : T' ⊆ (T.erase b).image fun t ↦ g.eval t := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          by_cases htb : t = b
          · subst htb
            exact Finset.mem_image.mpr
              ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab, haT⟩, hga.trans hgb.symm⟩
          · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htb, ht⟩, rfl⟩
        calc T'.card ≤ ((T.erase b).image fun t ↦ g.eval t).card := Finset.card_le_card hsub
          _ ≤ (T.erase b).card := Finset.card_image_le
          _ < T.card := Finset.card_erase_lt_of_mem hbT
      have h0T' : (0 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨a, haT, hga⟩
      have h1T' : (1 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨c, hcT, hgc⟩
      obtain ⟨Ψ₁, hΨ₁deg, hΨ₁T', hΨ₁crit⟩ := ih T'.card hT'card T' rfl
      refine ⟨Ψ₁.comp g, ?_, ?_, ?_⟩
      · rw [Polynomial.natDegree_comp]; nlinarith
      · intro t ht
        rw [Polynomial.eval_comp]
        exact hΨ₁T' (g.eval t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      · intro γ hγ
        rw [Polynomial.derivative_comp, map_mul] at hγ
        rw [Polynomial.aeval_comp]
        rcases mul_eq_zero.mp hγ with h1 | h2
        · have hg' : Polynomial.aeval γ g.derivative =
              algebraMap ℚ QBar (b - a)⁻¹ *
                Polynomial.aeval (Polynomial.aeval γ L) B.derivative := by
            change Polynomial.aeval γ (B.comp L).derivative = _
            rw [Polynomial.derivative_comp, map_mul, Polynomial.aeval_comp, hL', Polynomial.aeval_C]
          rw [hg'] at h1
          have hL'ne : algebraMap ℚ QBar (b - a)⁻¹ ≠ 0 :=
            (map_ne_zero (algebraMap ℚ QBar)).mpr (inv_ne_zero hba_ne)
          have hB0' : Polynomial.aeval (Polynomial.aeval γ L) B.derivative = 0 :=
            (mul_eq_zero.mp h1).resolve_left hL'ne
          have hgeval : Polynomial.aeval γ g = Polynomial.aeval (Polynomial.aeval γ L) B :=
            Polynomial.aeval_comp γ
          rw [hgeval]
          rcases hBcrit (Polynomial.aeval γ L) hB0' with h0 | h1'
          · rw [h0, show (0 : QBar) = algebraMap ℚ QBar 0 from (map_zero _).symm,
              aeval_algebraMap_rat]
            rcases hΨ₁T' 0 h0T' with h | h
            · left; rw [h, map_zero]
            · right; rw [h, map_one]
          · rw [h1', show (1 : QBar) = algebraMap ℚ QBar 1 from (map_one _).symm,
              aeval_algebraMap_rat]
            rcases hΨ₁T' 1 h1T' with h | h
            · left; rw [h, map_zero]
            · right; rw [h, map_one]
        · rw [Polynomial.aeval_comp] at h2
          exact hΨ₁crit (Polynomial.aeval γ g) h2

lemma belyi_step2 (T : Finset ℚ) :
    ∃ Ψ : Polynomial ℚ, 1 ≤ Ψ.natDegree ∧
      (∀ t ∈ T, Ψ.eval t = 0 ∨ Ψ.eval t = 1) ∧
      (∀ γ : QBar, Polynomial.aeval γ Ψ.derivative = 0 →
        Polynomial.aeval γ Ψ = 0 ∨ Polynomial.aeval γ Ψ = 1) :=
  belyi_step2_aux T.card T rfl

end BelyiStep2

/-! ### Full Polynomial Belyi's Theorem over `ℚ` -/

theorem exists_belyi_poly (S : Finset QBar) :
    ∃ P : Polynomial ℚ, 1 ≤ P.natDegree ∧
      (∀ x ∈ S, Polynomial.aeval x P = 0 ∨ Polynomial.aeval x P = 1) ∧
      (∀ γ : QBar, Polynomial.aeval γ P.derivative = 0 →
        Polynomial.aeval γ P = 0 ∨ Polynomial.aeval γ P = 1) := by
  obtain ⟨φ, hφdeg, hφS, hφcrit⟩ := belyi_step1 S
  have hφ'ne : φ.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hφdeg
  let crit : Finset QBar := (φ.derivative.map (algebraMap ℚ QBar)).roots.toFinset
  let allPts : Finset QBar := S ∪ crit
  have hall : ∀ y ∈ allPts, ∃ q : ℚ, algebraMap ℚ QBar q = Polynomial.aeval y φ := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hφS y hy
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hφ'ne),
        Polynomial.IsRoot, ← aeval_eq_eval_map] at hy
      exact hφcrit y hy
  let T : Finset ℚ := allPts.attach.image fun y ↦ (hall y.1 y.2).choose
  obtain ⟨Ψ, hΨdeg, hΨT, hΨcrit⟩ := belyi_step2 T
  refine ⟨Ψ.comp φ, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_comp]; nlinarith
  · intro x hx
    rw [Polynomial.aeval_comp]
    have hx' : x ∈ allPts := Finset.mem_union_left _ hx
    let q := (hall x hx').choose
    have hq : algebraMap ℚ QBar q = Polynomial.aeval x φ := (hall x hx').choose_spec
    have hqT : q ∈ T := Finset.mem_image.mpr ⟨⟨x, hx'⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hq, aeval_algebraMap_rat]
    rcases hΨT q hqT with h0 | h1
    · left; rw [h0, map_zero]
    · right; rw [h1, map_one]
  · intro γ hγ
    rw [Polynomial.derivative_comp, map_mul] at hγ
    rw [Polynomial.aeval_comp]
    rcases mul_eq_zero.mp hγ with h1 | h2
    · have hγc : γ ∈ crit := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hφ'ne),
          Polynomial.IsRoot, ← aeval_eq_eval_map]
        exact h1
      have hγ' : γ ∈ allPts := Finset.mem_union_right _ hγc
      let q := (hall γ hγ').choose
      have hq : algebraMap ℚ QBar q = Polynomial.aeval γ φ := (hall γ hγ').choose_spec
      have hqT : q ∈ T := Finset.mem_image.mpr ⟨⟨γ, hγ'⟩, Finset.mem_attach _ _, rfl⟩
      rw [← hq, aeval_algebraMap_rat]
      rcases hΨT q hqT with h0 | h1'
      · left; rw [h0, map_zero]
      · right; rw [h1', map_one]
    · rw [Polynomial.aeval_comp] at h2
      exact hΨcrit (Polynomial.aeval γ φ) h2

/-! ### Riemann–Hurwitz Radical Degree Formula for Belyi Polynomials -/

section RadicalPoly

private lemma rootMultiplicity_eq_zero_of_eval_ne_zero {p : Polynomial QBar} {α : QBar}
    (h : p.eval α ≠ 0) : p.rootMultiplicity α = 0 :=
  Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ (h hr).elim

private lemma rootMultiplicity_neg_eq (p : Polynomial QBar) (α : QBar) :
    (-p).rootMultiplicity α = p.rootMultiplicity α := by
  by_cases hp : p = 0
  · simp [hp]
  · have h1 : -p = C (-1 : QBar) * p := by simp
    have hCne : (C (-1 : QBar) : Polynomial QBar) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
    rw [h1, Polynomial.rootMultiplicity_mul (mul_ne_zero hCne hp)]
    have hC0 : (C (-1 : QBar) : Polynomial QBar).rootMultiplicity α = 0 :=
      rootMultiplicity_eq_zero_of_eval_ne_zero (by simp)
    rw [hC0, zero_add]

private lemma rootMultiplicity_pow_eq (p : Polynomial QBar) (hp : p ≠ 0) (α : QBar) :
    ∀ k : ℕ, (p ^ k).rootMultiplicity α = k * p.rootMultiplicity α
  | 0 => by
      simp only [pow_zero, zero_mul]
      exact rootMultiplicity_eq_zero_of_eval_ne_zero (by simp)
  | k + 1 => by
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp),
        rootMultiplicity_pow_eq p hp α k]
      ring

private lemma rootMultiplicity_derivative_eq_sub_one {p : Polynomial QBar}
    (hp : p ≠ 0) (α : QBar) (hm : 1 ≤ p.rootMultiplicity α) :
    p.derivative.rootMultiplicity α = p.rootMultiplicity α - 1 := by
  set m := p.rootMultiplicity α
  have hdvd : (X - C α) ^ m ∣ p := Polynomial.pow_rootMultiplicity_dvd p α
  rcases hdvd with ⟨q, hpq⟩
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpq; exact hp hpq
  have hqndvd : ¬ (X - C α) ∣ q := by
    intro hqα
    rcases hqα with ⟨r, rfl⟩
    have hdvd' : (X - C α) ^ (m + 1) ∣ p := by
      refine ⟨r, ?_⟩
      rw [hpq, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd'
    omega
  have hqα : q.eval α ≠ 0 := by
    intro h0
    exact hqndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hder : p.derivative =
      (X - C α) ^ (m - 1) * (C (m : QBar) * q + (X - C α) * q.derivative) := by
    rw [hpq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hdX : (X - C α : Polynomial QBar).derivative = 1 := by simp
    rw [hdX, mul_one]
    have hpow : (X - C α) ^ m = (X - C α) ^ (m - 1) * (X - C α) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    ring
  let r := C (m : QBar) * q + (X - C α) * q.derivative
  have hrα : r.eval α ≠ 0 := by
    dsimp only [r]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hqα
  have hrne : r ≠ 0 := by intro h0; rw [h0, Polynomial.eval_zero] at hrα; exact hrα rfl
  have hpowne : (X - C α : Polynomial QBar) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)
  rw [hder, Polynomial.rootMultiplicity_mul (mul_ne_zero hpowne hrne),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero_of_eval_ne_zero hrα, add_zero]

private lemma sum_rootMultiplicity_eq_natDegree (p : Polynomial QBar) :
    ∑ α ∈ p.roots.toFinset, p.rootMultiplicity α = p.natDegree := by
  have hcard : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  rw [← hcard]
  have h1 : ∀ α ∈ p.roots.toFinset, p.rootMultiplicity α = p.roots.count α :=
    fun α _ ↦ (Polynomial.count_roots p).symm
  rw [Finset.sum_congr rfl h1]
  exact Multiset.toFinset_sum_count_eq p.roots

private lemma rat_dvd_of_rootMultiplicity_le {A B : Polynomial ℚ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hmult : ∀ α : QBar,
      (A.map (algebraMap ℚ QBar)).rootMultiplicity α ≤
      (B.map (algebraMap ℚ QBar)).rootMultiplicity α) :
    A ∣ B := by
  let ι := algebraMap ℚ QBar
  have hA' : A.map ι ≠ 0 := Polynomial.map_ne_zero hA
  have hB' : B.map ι ≠ 0 := Polynomial.map_ne_zero hB
  have hdvdK : A.map ι ∣ B.map ι := by
    have hsplitA := IsAlgClosed.splits (A.map ι)
    have hsplitB := IsAlgClosed.splits (B.map ι)
    rw [hsplitA.eq_prod_roots, hsplitB.eq_prod_roots]
    have hsub : (A.map ι).roots ≤ (B.map ι).roots := by
      rw [Multiset.le_iff_count]
      intro α
      rw [Polynomial.count_roots, Polynomial.count_roots]
      exact hmult α
    have hprod : ((A.map ι).roots.map fun a ↦ X - C a).prod ∣
        ((B.map ι).roots.map fun a ↦ X - C a).prod :=
      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)
    have hunitA : IsUnit (C (A.map ι).leadingCoeff) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA'))
    exact (hunitA.mul_left_dvd).mpr (dvd_mul_of_dvd_right hprod _)
  have hrem0 : B % A = 0 := by
    by_contra hrne
    have hdiv : A * (B / A) + B % A = B := EuclideanDomain.div_add_mod B A
    have hdvd_rem : A.map ι ∣ (B % A).map ι := by
      have hmap : A.map ι * (B / A).map ι + (B % A).map ι = B.map ι := by
        simpa [Polynomial.map_add, Polynomial.map_mul] using congrArg (Polynomial.map ι) hdiv
      have : (B % A).map ι = B.map ι - A.map ι * (B / A).map ι := eq_sub_of_add_eq' hmap
      rw [this]
      exact dvd_sub hdvdK (dvd_mul_right _ _)
    have hdeg_le : (A.map ι).natDegree ≤ ((B % A).map ι).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_rem (Polynomial.map_ne_zero hrne)
    rw [Polynomial.natDegree_map, Polynomial.natDegree_map] at hdeg_le
    have hdeg_lt : (B % A).natDegree < A.natDegree :=
      Polynomial.natDegree_mod_lt B (by
        intro h0
        have hu : IsUnit A := Polynomial.isUnit_iff_degree_eq_zero.mpr
          ((Polynomial.degree_eq_iff_natDegree_eq hA).mpr h0)
        exact hrne (EuclideanDomain.mod_eq_zero.mpr hu.dvd))
    omega
  exact EuclideanDomain.mod_eq_zero.mp hrem0

/-- For a Belyi polynomial `P ∈ ℚ[X]` of degree `M ≥ 1` whose critical values lie in `{0, 1}`
and a squarefree `F ∈ ℚ[X]` whose roots all satisfy `P(α) ∈ {0, 1}`, the radical
`R = Q / gcd(Q, Q')` of `Q = P(1 - P)` has degree `M + 1`, is divisible by `F`,
and satisfies `Q ∣ R ^ (2 * M)`. -/
theorem belyi_radical_decomp {P F : Polynomial ℚ}
    (hM : 1 ≤ P.natDegree)
    (hcrit : ∀ γ : QBar, Polynomial.aeval γ P.derivative = 0 →
      Polynomial.aeval γ P = 0 ∨ Polynomial.aeval γ P = 1)
    (hFne : F ≠ 0) (hFsqf : Squarefree F)
    (hFroots : ∀ α : QBar, Polynomial.aeval α F = 0 →
      Polynomial.aeval α P = 0 ∨ Polynomial.aeval α P = 1) :
    ∃ R H S_poly : Polynomial ℚ,
      R ≠ 0 ∧
      R.natDegree = P.natDegree + 1 ∧
      R = F * H ∧
      P * (1 - P) * S_poly = R ^ (2 * P.natDegree) := by
  let ι := algebraMap ℚ QBar
  set M := P.natDegree with hMdef
  have hPne : P ≠ 0 := by intro h0; rw [h0] at hMdef; simp at hMdef; omega
  have h1Pdeg : (1 - P).natDegree = M := by
    have h1 : (1 - P : Polynomial ℚ) = -P + 1 := by ring
    rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_neg P
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega
  have h1Pne : 1 - P ≠ 0 := by intro h0; rw [h0] at h1Pdeg; simp at h1Pdeg; omega
  have hP'ne : P.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hM
  have hP'deg : P.derivative.natDegree = M - 1 := natDegree_derivative_of_one_le hM
  let Q : Polynomial ℚ := P * (1 - P)
  have hQne : Q ≠ 0 := mul_ne_zero hPne h1Pne
  have hQdeg : Q.natDegree = 2 * M := by
    dsimp only [Q]
    rw [Polynomial.natDegree_mul hPne h1Pne, h1Pdeg]; omega
  let G : Polynomial ℚ := EuclideanDomain.gcd Q Q.derivative
  have hGne : G ≠ 0 := by
    intro h0
    have hdvd := EuclideanDomain.gcd_dvd_left Q Q.derivative
    change G ∣ Q at hdvd
    rw [h0, zero_dvd_iff] at hdvd
    exact hQne hdvd
  let R : Polynomial ℚ := Q / G
  have hQGR : Q = G * R :=
    (EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left Q Q.derivative)).symm
  have hRne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hQGR; exact hQne hQGR
  let PK := P.map ι
  let P1K := (1 - P).map ι
  let QK := Q.map ι
  let GK := G.map ι
  let RK := R.map ι
  have hPKne : PK ≠ 0 := Polynomial.map_ne_zero hPne
  have hP1Kne : P1K ≠ 0 := Polynomial.map_ne_zero h1Pne
  have hQKne : QK ≠ 0 := Polynomial.map_ne_zero hQne
  have hGKne : GK ≠ 0 := Polynomial.map_ne_zero hGne
  have hRKne : RK ≠ 0 := Polynomial.map_ne_zero hRne
  have hQK_eq : QK = PK * P1K := by simp [QK, Q, PK, P1K, Polynomial.map_mul]
  have hQK_GR : QK = GK * RK := by
    simpa [QK, GK, RK, Polynomial.map_mul] using congrArg (Polynomial.map ι) hQGR
  have hQ'K : QK.derivative = Q.derivative.map ι := by
    dsimp only [QK]; exact (Polynomial.derivative_map Q ι)
  have hGmult : ∀ α : QBar,
      GK.rootMultiplicity α = min (QK.rootMultiplicity α) (QK.derivative.rootMultiplicity α) := by
    intro α
    have hd1 : GK ∣ QK := Polynomial.map_dvd ι (EuclideanDomain.gcd_dvd_left Q Q.derivative)
    have hd2 : GK ∣ QK.derivative := by
      rw [hQ'K]; exact Polynomial.map_dvd ι (EuclideanDomain.gcd_dvd_right Q Q.derivative)
    have hle1 : GK.rootMultiplicity α ≤ QK.rootMultiplicity α :=
      Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hQKne hd1 α
    have hle2 : GK.rootMultiplicity α ≤ QK.derivative.rootMultiplicity α := by
      have hQ'ne : QK.derivative ≠ 0 := by
        apply derivative_ne_zero_of_one_le_natDegree
        rw [Polynomial.natDegree_map, hQdeg]; omega
      exact Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hQ'ne hd2 α
    have hbez : G = Q * EuclideanDomain.gcdA Q Q.derivative +
        Q.derivative * EuclideanDomain.gcdB Q Q.derivative :=
      EuclideanDomain.gcd_eq_gcd_ab Q Q.derivative
    have hbezK : GK = QK * (EuclideanDomain.gcdA Q Q.derivative).map ι +
        QK.derivative * (EuclideanDomain.gcdB Q Q.derivative).map ι := by
      have := congrArg (Polynomial.map ι) hbez
      simpa [GK, QK, hQ'K, Polynomial.map_add, Polynomial.map_mul] using this
    set m := min (QK.rootMultiplicity α) (QK.derivative.rootMultiplicity α)
    have hdvdG : (X - C α) ^ m ∣ GK := by
      rw [hbezK]
      apply dvd_add
      · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_left _ _)).trans
          (Polynomial.pow_rootMultiplicity_dvd QK α)) _
      · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_right _ _)).trans
          (Polynomial.pow_rootMultiplicity_dvd QK.derivative α)) _
    have hge : m ≤ GK.rootMultiplicity α := (Polynomial.le_rootMultiplicity_iff hGKne).mpr hdvdG
    exact le_antisymm (le_min hle1 hle2) hge
  have hRmult : ∀ α : QBar, RK.rootMultiplicity α = if QK.eval α = 0 then 1 else 0 := by
    intro α
    have hadd : QK.rootMultiplicity α = GK.rootMultiplicity α + RK.rootMultiplicity α := by
      rw [hQK_GR, Polynomial.rootMultiplicity_mul (mul_ne_zero hGKne hRKne)]
    rw [hGmult α] at hadd
    by_cases h0 : QK.eval α = 0
    · simp only [h0, ↓reduceIte]
      have hpos : 1 ≤ QK.rootMultiplicity α := (Polynomial.rootMultiplicity_pos hQKne).mpr h0
      have hd := rootMultiplicity_derivative_eq_sub_one hQKne α hpos
      rw [hd] at hadd
      have hmin : min (QK.rootMultiplicity α) (QK.rootMultiplicity α - 1) =
          QK.rootMultiplicity α - 1 := min_eq_right (Nat.sub_le _ 1)
      rw [hmin] at hadd
      omega
    · simp only [h0, ↓reduceIte]
      have hzero : QK.rootMultiplicity α = 0 := rootMultiplicity_eq_zero_of_eval_ne_zero h0
      rw [hzero] at hadd
      omega
  let Z0 : Finset QBar := PK.roots.toFinset
  let Z1 : Finset QBar := P1K.roots.toFinset
  have hdisj : Disjoint Z0 Z1 := by
    rw [Finset.disjoint_left]
    intro α h0 h1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPKne, Polynomial.IsRoot] at h0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1Kne, Polynomial.IsRoot] at h1
    have h1eq : P1K.eval α = 1 - PK.eval α := by
      simp [P1K, PK, Polynomial.map_sub, Polynomial.map_one]
    rw [h1eq, h0, sub_zero] at h1
    exact one_ne_zero h1
  have hRK_roots : RK.roots.toFinset = Z0 ∪ Z1 := by
    ext α
    simp only [Z0, Z1, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hRKne, Polynomial.mem_roots hPKne, Polynomial.mem_roots hP1Kne,
      Polynomial.IsRoot]
    have hR0 : RK.eval α = 0 ↔ QK.eval α = 0 := by
      change RK.IsRoot α ↔ QK.eval α = 0
      rw [← Polynomial.rootMultiplicity_pos hRKne, hRmult α]
      split_ifs with h <;> simp [h]
    rw [hR0, hQK_eq, Polynomial.eval_mul, mul_eq_zero]
  have hRdeg_eq_card : R.natDegree = Z0.card + Z1.card := by
    have h1 : R.natDegree = RK.natDegree :=
      (Polynomial.natDegree_map_eq_of_injective ι.injective R).symm
    rw [h1, ← sum_rootMultiplicity_eq_natDegree RK, hRK_roots, Finset.sum_union hdisj]
    have hsum0 : ∑ α ∈ Z0, RK.rootMultiplicity α = Z0.card := by
      have : ∀ α ∈ Z0, RK.rootMultiplicity α = 1 := by
        intro α hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPKne, Polynomial.IsRoot] at hα
        have hQ0 : QK.eval α = 0 := by rw [hQK_eq, Polynomial.eval_mul, hα, zero_mul]
        simp [hRmult α, hQ0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum1 : ∑ α ∈ Z1, RK.rootMultiplicity α = Z1.card := by
      have : ∀ α ∈ Z1, RK.rootMultiplicity α = 1 := by
        intro α hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1Kne, Polynomial.IsRoot] at hα
        have hQ0 : QK.eval α = 0 := by rw [hQK_eq, Polynomial.eval_mul, hα, mul_zero]
        simp [hRmult α, hQ0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum0, hsum1]
  have hPK'ne : PK.derivative ≠ 0 := by
    dsimp only [PK]; rw [Polynomial.derivative_map]; exact Polynomial.map_ne_zero hP'ne
  have hPK'sub : PK.derivative.roots.toFinset ⊆ Z0 ∪ Z1 := by
    intro γ hγ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPK'ne, Polynomial.IsRoot] at hγ
    have hγ' : Polynomial.aeval γ P.derivative = 0 := by
      rw [aeval_eq_eval_map]
      dsimp only [PK] at hγ
      rwa [Polynomial.derivative_map] at hγ
    rcases hcrit γ hγ' with h0 | h1
    · apply Finset.mem_union_left
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPKne, Polynomial.IsRoot]
      rwa [← aeval_eq_eval_map]
    · apply Finset.mem_union_right
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1Kne, Polynomial.IsRoot]
      have h1eq : P1K.eval γ = 1 - PK.eval γ := by
        simp [P1K, PK, Polynomial.map_sub, Polynomial.map_one]
      rw [h1eq]
      have hPKγ : PK.eval γ = 1 := by rwa [← aeval_eq_eval_map]
      rw [hPKγ, sub_self]
  have hPK'deg : PK.derivative.natDegree = M - 1 := by
    dsimp only [PK]
    rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective ι.injective, hP'deg]
  have hRH : M - 1 = (M - Z0.card) + (M - Z1.card) := by
    have hsum_eq : ∑ γ ∈ Z0 ∪ Z1, PK.derivative.rootMultiplicity γ = M - 1 := by
      rw [← hPK'deg, ← sum_rootMultiplicity_eq_natDegree PK.derivative]
      symm
      apply Finset.sum_subset hPK'sub
      intro γ _ hnot
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPK'ne, Polynomial.IsRoot] at hnot
      exact rootMultiplicity_eq_zero_of_eval_ne_zero hnot
    rw [Finset.sum_union hdisj] at hsum_eq
    have h0eq : ∑ α ∈ Z0, PK.derivative.rootMultiplicity α = M - Z0.card := by
      have hterm : ∀ α ∈ Z0, PK.derivative.rootMultiplicity α + 1 = PK.rootMultiplicity α := by
        intro α hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPKne, Polynomial.IsRoot] at hα
        have hpos : 1 ≤ PK.rootMultiplicity α := (Polynomial.rootMultiplicity_pos hPKne).mpr hα
        have := rootMultiplicity_derivative_eq_sub_one hPKne α hpos
        omega
      have hadd := Finset.sum_congr rfl hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        sum_rootMultiplicity_eq_natDegree PK] at hadd
      have hPKdeg : PK.natDegree = M := Polynomial.natDegree_map_eq_of_injective ι.injective P
      rw [hPKdeg] at hadd
      omega
    have h1eq : ∑ β ∈ Z1, PK.derivative.rootMultiplicity β = M - Z1.card := by
      have hder1 : P1K.derivative = -PK.derivative := by
        have : P1K = 1 - PK := by simp [P1K, PK, Polynomial.map_sub, Polynomial.map_one]
        rw [this, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub]
      have hterm : ∀ β ∈ Z1, PK.derivative.rootMultiplicity β + 1 = P1K.rootMultiplicity β := by
        intro β hβ
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1Kne, Polynomial.IsRoot] at hβ
        have hpos : 1 ≤ P1K.rootMultiplicity β := (Polynomial.rootMultiplicity_pos hP1Kne).mpr hβ
        have hd := rootMultiplicity_derivative_eq_sub_one hP1Kne β hpos
        rw [hder1, rootMultiplicity_neg_eq] at hd
        omega
      have hadd := Finset.sum_congr rfl hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        sum_rootMultiplicity_eq_natDegree P1K] at hadd
      have hP1Kdeg : P1K.natDegree = M := by
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective, h1Pdeg]
      rw [hP1Kdeg] at hadd
      omega
    rw [h0eq, h1eq] at hsum_eq
    exact hsum_eq.symm
  have hZ0_le : Z0.card ≤ M := by
    have h := sum_rootMultiplicity_eq_natDegree PK
    change ∑ α ∈ Z0, PK.rootMultiplicity α = PK.natDegree at h
    have hle : Z0.card ≤ ∑ α ∈ Z0, PK.rootMultiplicity α := by
      calc Z0.card = ∑ _α ∈ Z0, 1 := by simp
        _ ≤ ∑ α ∈ Z0, PK.rootMultiplicity α := Finset.sum_le_sum fun α hα ↦ by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hPKne, Polynomial.IsRoot] at hα
            exact (Polynomial.rootMultiplicity_pos hPKne).mpr hα
    have hPKdeg : PK.natDegree = M := Polynomial.natDegree_map_eq_of_injective ι.injective P
    omega
  have hZ1_le : Z1.card ≤ M := by
    have h := sum_rootMultiplicity_eq_natDegree P1K
    change ∑ β ∈ Z1, P1K.rootMultiplicity β = P1K.natDegree at h
    have hle : Z1.card ≤ ∑ β ∈ Z1, P1K.rootMultiplicity β := by
      calc Z1.card = ∑ _β ∈ Z1, 1 := by simp
        _ ≤ ∑ β ∈ Z1, P1K.rootMultiplicity β := Finset.sum_le_sum fun β hβ ↦ by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hP1Kne, Polynomial.IsRoot] at hβ
            exact (Polynomial.rootMultiplicity_pos hP1Kne).mpr hβ
    have hP1Kdeg : P1K.natDegree = M := by
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, h1Pdeg]
    omega
  have hRdeg : R.natDegree = M + 1 := by omega
  have hFdvdR : F ∣ R := by
    apply rat_dvd_of_rootMultiplicity_le hFne hRne
    intro α
    by_cases hα : (F.map ι).eval α = 0
    · have hFsqfK : Squarefree (F.map ι) := by
        have hsep : F.Separable := PerfectField.separable_iff_squarefree.mpr hFsqf
        exact (hsep.map (f := ι)).squarefree
      have hFmult : (F.map ι).rootMultiplicity α ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd2 : (X - C α) ^ 2 ∣ F.map ι :=
          (pow_dvd_pow _ hgt).trans (Polynomial.pow_rootMultiplicity_dvd (F.map ι) α)
        rw [sq] at hdvd2
        have hu := hFsqfK (X - C α) hdvd2
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at hdeg0
      have hQ0 : QK.eval α = 0 := by
        have hα' : Polynomial.aeval α F = 0 := by rw [aeval_eq_eval_map]; exact hα
        rw [hQK_eq, Polynomial.eval_mul, mul_eq_zero]
        rcases hFroots α hα' with h0 | h1
        · left; rwa [← aeval_eq_eval_map]
        · right
          have h1eq : P1K.eval α = 1 - PK.eval α := by
            simp [P1K, PK, Polynomial.map_sub, Polynomial.map_one]
          rw [h1eq]
          have hPKα : PK.eval α = 1 := by rwa [← aeval_eq_eval_map]
          rw [hPKα, sub_self]
      have hR1 : RK.rootMultiplicity α = 1 := by simp [hRmult α, hQ0]
      change (F.map ι).rootMultiplicity α ≤ RK.rootMultiplicity α
      rw [hR1]
      exact hFmult
    · have h0 : (F.map ι).rootMultiplicity α = 0 := rootMultiplicity_eq_zero_of_eval_ne_zero hα
      rw [h0]
      exact Nat.zero_le _
  have hQdvdRpow : Q ∣ R ^ (2 * M) := by
    apply rat_dvd_of_rootMultiplicity_le hQne (pow_ne_zero _ hRne)
    intro α
    rw [Polynomial.map_pow, rootMultiplicity_pow_eq RK hRKne α (2 * M)]
    by_cases hQ0 : QK.eval α = 0
    · have hR1 : RK.rootMultiplicity α = 1 := by simp [hRmult α, hQ0]
      change QK.rootMultiplicity α ≤ 2 * M * RK.rootMultiplicity α
      rw [hR1, mul_one]
      have hle : QK.rootMultiplicity α ≤ QK.natDegree := by
        have hdvd := Polynomial.pow_rootMultiplicity_dvd QK α
        have hdegle := Polynomial.natDegree_le_of_dvd hdvd hQKne
        rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdegle
      rwa [Polynomial.natDegree_map_eq_of_injective ι.injective, hQdeg] at hle
    · have h0 : QK.rootMultiplicity α = 0 := rootMultiplicity_eq_zero_of_eval_ne_zero hQ0
      change QK.rootMultiplicity α ≤ _
      rw [h0]
      exact Nat.zero_le _
  rcases hFdvdR with ⟨H, hRFH⟩
  rcases hQdvdRpow with ⟨S_poly, hRQS⟩
  exact ⟨R, H, S_poly, hRne, hRdeg, hRFH, hRQS.symm⟩

end RadicalPoly

end GranvilleSquarefree
