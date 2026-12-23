import Mathlib

open Filter Asymptotics
open scoped Topology

namespace GranvilleSquarefree

/-- The radical of `n` is the product of the distinct prime factors of `n`.
Matches `OAI.NumberTheory.ABC.radical` definitionally. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The classical *abc* conjecture over `ℕ`.
Literally identical (definitionally equal) to `OAI.NumberTheory.ABC.abc`. -/
def ClassicalABCStatement : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ) ^ (1 + ε) < c}.Finite

/-- An integer `a` is `k`-free if no `k`-th power of a prime divides `a`.
Matches `OAI.QuarticPowerFree.PowerFree` definitionally. -/
def PowerFree (k : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ a

/-- Local root count `ρ_f(q) = #{0 ≤ a < q : q ∣ f(a)}`.
Matches `OAI.QuarticPowerFree.rho` definitionally. -/
def rho (f : Polynomial ℤ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun a : ℕ ↦ (q : ℤ) ∣ f.eval (a : ℤ)).card

/-- Number of positive integers `1 ≤ n ≤ N` for which `f(n)` is `k`-free. -/
noncomputable def countNat (f : Polynomial ℤ) (k : ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n : ℕ ↦ PowerFree k (f.eval (n : ℤ))).card

/-- Real-argument counting function `#{1 ≤ n ≤ ⌊X⌋₊ : f(n) is k-free}`.
Matches `OAI.QuarticPowerFree.count` definitionally. -/
noncomputable def count (f : Polynomial ℤ) (k : ℕ) (X : ℝ) : ℕ :=
  countNat f k ⌊X⌋₊

/-- Local admissibility: no prime `k`-th power divides `f(n)` for every `n`.
Matches `OAI.QuarticPowerFree.LocallyAdmissible` definitionally. -/
def LocallyAdmissible (f : Polynomial ℤ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → rho f (p ^ k) < p ^ k

/-- The local Euler factor `1 - ρ_f(p^k) / p^k` at a prime `p`.
Matches `OAI.QuarticPowerFree.localFactor` definitionally. -/
noncomputable def localFactor (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  1 - (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k

/-- The Euler product density constant `∏_p (1 - ρ_f(p^k) / p^k)`.
Matches `OAI.QuarticPowerFree.densityConstant` definitionally. -/
noncomputable def densityConstant (f : Polynomial ℤ) (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, localFactor f k p

/-! ### Basic properties of `PowerFree`, `Squarefree`, and `radical` -/

lemma powerFree_two_iff_squarefree (a : ℤ) : PowerFree 2 a ↔ Squarefree a := by
  constructor
  · intro h y hy
    have ha0 : a ≠ 0 := by
      intro h0
      exact h 2 Nat.prime_two (by simp [h0])
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hy
      exact ha0 (zero_dvd_iff.mp hy)
    by_contra hnu
    have hna : y.natAbs ≠ 1 := by
      intro h1
      exact hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
    have hne0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
    let p := y.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime hna
    have hpy : (p : ℤ) ∣ y := by
      have hd : p ∣ y.natAbs := Nat.minFac_dvd y.natAbs
      exact Int.natCast_dvd.mpr hd
    have hp2 : (p : ℤ) ^ 2 ∣ a := by
      rw [sq]
      exact (mul_dvd_mul hpy hpy).trans hy
    exact h p hp hp2
  · intro h p hp hdvd
    rw [sq] at hdvd
    have hu : IsUnit (p : ℤ) := h (p : ℤ) hdvd
    have h1 : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    simp only [Int.natAbs_natCast] at h1
    exact hp.ne_one h1

lemma powerFree_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a : ℤ} (h : PowerFree k₁ a) :
    PowerFree k₂ a := by
  intro p hp hdvd
  exact h p hp ((pow_dvd_pow (p : ℤ) hk).trans hdvd)

lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_le_of_primeFactors_subset {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    radical m ≤ radical n := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le h fun p hp _ ↦
    (Nat.prime_of_mem_primeFactors hp).one_le

lemma radical_dvd_self (n : ℕ) : radical n ∣ n := by
  unfold radical
  exact Nat.prod_primeFactors_dvd n

lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : radical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (radical_dvd_self n)

lemma radical_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : radical m ≤ radical n :=
  radical_le_of_primeFactors_subset (Nat.primeFactors_mono h hn)

lemma radical_mul_le (m n : ℕ) : radical (m * n) ≤ radical m * radical n := by
  by_cases hm : m = 0
  · rw [hm, zero_mul, show radical 0 = 1 by simp [radical], one_mul]
    exact radical_pos n
  by_cases hn : n = 0
  · rw [hn, mul_zero, show radical 0 = 1 by simp [radical], mul_one]
    exact radical_pos m
  have hsub : (m * n).primeFactors ⊆ m.primeFactors ∪ n.primeFactors := by
    rw [Nat.primeFactors_mul hm hn]
  calc radical (m * n)
      ≤ (m.primeFactors ∪ n.primeFactors).prod id := by
        unfold radical
        exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦ by
          rcases Finset.mem_union.mp hp with hp | hp
          · exact (Nat.prime_of_mem_primeFactors hp).one_le
          · exact (Nat.prime_of_mem_primeFactors hp).one_le
    _ ≤ m.primeFactors.prod id * n.primeFactors.prod id := by
        have h1 : (m.primeFactors ∪ n.primeFactors).prod id =
            m.primeFactors.prod id * ((m.primeFactors ∪ n.primeFactors) \ m.primeFactors).prod id := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union,
            ← Finset.union_assoc, Finset.union_idempotent]
        rw [h1]
        apply Nat.mul_le_mul_left
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx
          exact hx.1.resolve_left hx.2
        · intro p hp _
          exact (Nat.prime_of_mem_primeFactors hp).one_le
    _ = radical m * radical n := rfl

lemma radical_le_mul_of_dvd_mul_pow {a b c k : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hdvd : a ∣ c * b ^ k) : radical a ≤ c * radical b := by
  have hcbk : c * b ^ k ≠ 0 := mul_ne_zero hc (pow_ne_zero k hb)
  have hsub : a.primeFactors ⊆ (c * b).primeFactors := by
    intro p hp
    have h1 := Nat.primeFactors_mono hdvd hcbk hp
    rw [Nat.primeFactors_mul hc (pow_ne_zero k hb)] at h1
    rw [Nat.primeFactors_mul hc hb]
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact Finset.mem_union_left _ h1
    · apply Finset.mem_union_right
      rw [Nat.mem_primeFactors] at h1 ⊢
      exact ⟨h1.1, h1.1.dvd_of_dvd_pow h1.2.1, hb⟩
  calc radical a
      ≤ radical (c * b) := radical_le_of_primeFactors_subset hsub
    _ ≤ radical c * radical b := radical_mul_le c b
    _ ≤ c * radical b := Nat.mul_le_mul_right _ (radical_le_self hc)

/-! ### Multiplicative constant form of `ClassicalABCStatement` -/

lemma abc_le_constant_mul (habc : ClassicalABCStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
  have hfin := habc ε hε
  let S := hfin.toFinset
  let M : ℕ := S.sup fun t ↦ t.2.2
  let K : ℝ := 1 + (M : ℝ)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) M]
  refine ⟨K, by linarith, ?_⟩
  intro a b c ha hb hc hcop hsum
  have hrad_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := by
    exact_mod_cast radical_pos (a * b * c)
  have hpow_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hrad_ge1 (by linarith)
  by_cases hlt : (radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)
  · have hmem : (a, b, c) ∈ S := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨ha, hb, hc, hcop, hsum, hlt⟩
    have hcM : c ≤ M := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ ↦ t.2.2) hmem
    have hle : (c : ℝ) ≤ K := by
      have : (c : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hcM
      dsimp only [K]; linarith
    calc (c : ℝ) ≤ K := hle
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hpow_ge1 (by linarith)
  · push Not at hlt
    calc (c : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) := hlt
      _ = 1 * (radical (a * b * c) : ℝ) ^ (1 + ε) := (one_mul _).symm
      _ ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right hK1 (by linarith)

/-- Pairwise coprimality of `{a, b, c}` from `Nat.Coprime a b` and `a + b = c`. -/
lemma pairwise_coprime_of_add {a b c : ℕ} (hcop : Nat.Coprime a b) (hsum : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by
    rw [← hsum]
    exact (Nat.coprime_self_add_right).mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← hsum, add_comm]
    exact (Nat.coprime_self_add_right).mpr hcop.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hcop
  · exact hac
  · exact hcop.symm
  · exact (hxy rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (hxy rfl).elim

/-- Integer-triple consequence of `ClassicalABCStatement` for `A + B = L` with `L > 0`
and `|A| > L`. Eliminates gcd division and sign handling once and for all. -/
lemma abc_int_add_eq_const (habc : ClassicalABCStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (A B : ℤ), 0 < L → A + B = (L : ℤ) → L < A.natAbs →
      (max A.natAbs B.natAbs : ℝ) ≤
        (L : ℝ) * K * (radical (L * A.natAbs * B.natAbs) : ℝ) ^ (1 + ε) := by
  rcases abc_le_constant_mul habc hε with ⟨K, hKpos, hK⟩
  refine ⟨K, hKpos, fun L A B hL hsum hbig ↦ ?_⟩
  have hcases : L + B.natAbs = A.natAbs ∨ L + A.natAbs = B.natAbs := by
    rcases le_or_gt 0 A with hA | hA
    · left
      have hAn : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA
      have hBneg : B < 0 := by omega
      have hBn : (B.natAbs : ℤ) = -B := Int.ofNat_natAbs_of_nonpos (le_of_lt hBneg)
      omega
    · right
      have hAn : (A.natAbs : ℤ) = -A := Int.ofNat_natAbs_of_nonpos (le_of_lt hA)
      have hBpos : 0 < B := by omega
      have hBn : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg (le_of_lt hBpos)
      omega
  have hBpos : 0 < B.natAbs := by
    rcases hcases with h | h <;> omega
  have hApos : 0 < A.natAbs := lt_trans hL hbig
  -- Reduce both cases cleanly via helper
  have hstep : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z → x + y = z → x = L →
      x * y * z = L * A.natAbs * B.natAbs ∨ x * y * z = L * B.natAbs * A.natAbs →
      (z : ℝ) ≤ (L : ℝ) * K * (radical (L * A.natAbs * B.natAbs) : ℝ) ^ (1 + ε) := by
    intro x y z hx hy hz hxyz hxL hprod
    let g := Nat.gcd x y
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    have hgx : g ∣ x := Nat.gcd_dvd_left x y
    have hgy : g ∣ y := Nat.gcd_dvd_right x y
    have hgz : g ∣ z := by rw [← hxyz]; exact dvd_add hgx hgy
    let x' := x / g
    let y' := y / g
    let z' := z / g
    have hx' : g * x' = x := Nat.mul_div_cancel' hgx
    have hy' : g * y' = y := Nat.mul_div_cancel' hgy
    have hz' : g * z' = z := Nat.mul_div_cancel' hgz
    have hx'pos : 0 < x' := by
      rcases Nat.eq_zero_or_pos x' with h0 | hpos
      · rw [h0, mul_zero] at hx'; omega
      · exact hpos
    have hy'pos : 0 < y' := by
      rcases Nat.eq_zero_or_pos y' with h0 | hpos
      · rw [h0, mul_zero] at hy'; omega
      · exact hpos
    have hz'pos : 0 < z' := by
      rcases Nat.eq_zero_or_pos z' with h0 | hpos
      · rw [h0, mul_zero] at hz'; omega
      · exact hpos
    have hsum' : x' + y' = z' := by
      apply Nat.eq_of_mul_eq_mul_left hgpos
      rw [mul_add, hx', hy', hz', hxyz]
    have hcop' : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hgpos
    have hpw := pairwise_coprime_of_add hcop' hsum'
    have habc' := hK x' y' z' hx'pos hy'pos hz'pos hpw hsum'
    have hgle : g ≤ L := by rw [← hxL]; exact Nat.le_of_dvd hx hgx
    have hrad_le : radical (x' * y' * z') ≤ radical (L * A.natAbs * B.natAbs) := by
      have hne : L * A.natAbs * B.natAbs ≠ 0 := by positivity
      have hdvd : x' * y' * z' ∣ L * A.natAbs * B.natAbs := by
        have h1 : x' * y' * z' ∣ x * y * z := by
          exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgx) (Nat.div_dvd_of_dvd hgy))
            (Nat.div_dvd_of_dvd hgz)
        rcases hprod with hp | hp
        · rwa [← hp]
        · have heq : L * B.natAbs * A.natAbs = L * A.natAbs * B.natAbs := by ring
          rwa [← heq, ← hp]
      exact radical_dvd_of_dvd hne hdvd
    have hpow_le : (radical (x' * y' * z') : ℝ) ^ (1 + ε) ≤
        (radical (L * A.natAbs * B.natAbs) : ℝ) ^ (1 + ε) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by linarith)
    calc (z : ℝ) = (g : ℝ) * (z' : ℝ) := by exact_mod_cast hz'.symm
      _ ≤ (L : ℝ) * (K * (radical (x' * y' * z') : ℝ) ^ (1 + ε)) := by
          apply mul_le_mul (Nat.cast_le.mpr hgle) habc' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (L : ℝ) * K * (radical (x' * y' * z') : ℝ) ^ (1 + ε) := by ring
      _ ≤ (L : ℝ) * K * (radical (L * A.natAbs * B.natAbs) : ℝ) ^ (1 + ε) := by
          apply mul_le_mul_of_nonneg_left hpow_le (by positivity)
  rcases hcases with h | h
  · have hmax : max (A.natAbs : ℝ) (B.natAbs : ℝ) = (A.natAbs : ℝ) :=
      max_eq_left (Nat.cast_le.mpr (by omega))
    rw [hmax]
    exact hstep L B.natAbs A.natAbs hL hBpos hApos h rfl (Or.inr rfl)
  · have hmax : max (A.natAbs : ℝ) (B.natAbs : ℝ) = (B.natAbs : ℝ) :=
      max_eq_right (Nat.cast_le.mpr (by omega))
    rw [hmax]
    exact hstep L A.natAbs B.natAbs hL hApos hBpos h rfl (Or.inl rfl)

end GranvilleSquarefree
