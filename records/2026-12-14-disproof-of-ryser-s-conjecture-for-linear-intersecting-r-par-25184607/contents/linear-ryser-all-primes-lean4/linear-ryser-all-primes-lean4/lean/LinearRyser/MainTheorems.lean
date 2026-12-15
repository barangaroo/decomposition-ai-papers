import LinearRyser.PowerConfiguration
import LinearRyser.ClusterDuality
import OAI.Combinatorics.Ryser.OddExtensions

/-!
# Main Theorems: Linear Intersecting Ryser Disproof for All Primes and Dual Cluster Colorings

Combines the generalized power-map configuration (`LinearRyser.PowerConfiguration`) with the
exact cluster-coloring duality (`LinearRyser.ClusterDuality`) to prove:

1. `linearEventualPowerOddPrimePowers`: for every exponent `e ≥ 2`, a uniform threshold `Q₀(e)`
   such that every odd prime power `p^a ≥ Q₀(e)` with `gcd(e, p^a - 1) = 1` and every
   sufficiently large odd `m` gives `LinearExplicitFailureAt ((p^a)^m + 1)`.
2. `linearEventualAllPrimes`: **every prime `p ≥ 2`** (including `p = 2`, `p = 3`, `p = 5`,
   `p = 7`, and all `p ≡ 1 (mod 3)`, with zero congruence restriction and zero base-prime
   threshold) admits an odd `a` and `M ≥ 3` such that for all odd `m ≥ M`,
   `LinearExplicitFailureAt (p^(a * m) + 1)` — proved by instantiating the Frobenius exponent
   `e = p`!
3. `linearEventualOddPrimePowers_cubic`, `linearEventualOddFailures_and_infinite`,
   `linearEventualAllNonOneMod3Primes`, `linearEventualPowersOfTwo`,
   `linearEventualPowersOfThree`, `linearEventualPowersOfSeven`, and
   `linearEventualModFiveNonOnePrimes`: concrete uniform and characteristic-specific corollaries.
4. `clusterCliqueCover_allPrimes` and `clusterCliqueCover_infinite`: the exact dual `P₃`-free
   cluster `r`-edge-colored complete-graph monochromatic clique-cover refutation for every
   prime `p ≥ 2`.
-/

namespace LinearRyser

noncomputable section

open scoped Classical
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.Construction

/-- Ring embedding `GF(p^a) →+* GF(p^(a * m))` for positive `a, m`. -/
def extensionFieldEmbedding (p a m : ℕ) [Fact p.Prime] (ha : a ≠ 0) (hm : m ≠ 0) :
    ExtensionField p a →+* ExtensionField p (a * m) := by
  have hdvd : Module.finrank (ZMod p) (ExtensionField p a) ∣
      Module.finrank (ZMod p) (ExtensionField p (a * m)) := by
    rw [extensionField_finrank p a ha, extensionField_finrank p (a * m) (mul_ne_zero ha hm)]
    exact dvd_mul_right a m
  exact (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd hdvd)).toRingHom

/-- Master uniform-exponent theorem: for every fixed exponent `e ≥ 2`, there is a uniform
threshold `Q₀(e)` such that for every prime `p` and odd `a` with `gcd(e, p^a - 1) = 1` and
`Q₀(e) ≤ p^a`, there exists `M ≥ 3` such that for every odd `m ≥ M`, rank `r = (p^a)^m + 1`
admits a finite **linear intersecting** (`|e₁ ∩ e₂| = 1`) `r`-partite `r`-uniform hypergraph
with `ν(H) = 1` and `τ(H) = r`. -/
theorem linearEventualPowerOddPrimePowers (e : ℕ) (he : 2 ≤ e) :
    ∃ Q₀ : ℕ, ∀ (p a : ℕ), p.Prime → Nat.Coprime e (p ^ a - 1) → Odd a → Q₀ ≤ p ^ a →
      ∃ M : ℕ, 3 ≤ M ∧ ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt ((p ^ a) ^ m + 1) := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_threshold_goodPowerGadget e he
  refine ⟨max Q₀ 3, ?_⟩
  intro p a hp hcopNat haOdd hbound
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by obtain ⟨t, ht⟩ := haOdd; omega
  have hcardk : Fintype.card (ExtensionField p a) = p ^ a := extensionField_card p a ha0
  have hcop : Nat.Coprime e (Fintype.card (ExtensionField p a) - 1) := by
    rwa [hcardk]
  have hsubk : Incidence.SmallProperSubfields (ExtensionField p a) := by
    intro S hS
    exact subfield_natCard_cube_le_of_odd_degree hp haOdd hcardk S hS
  obtain ⟨g, hg⟩ := hQ₀ (ExtensionField p a)
    (by rw [hcardk]; exact (le_max_left _ _).trans hbound) hcop hsubk
  have hlt2 : 2 < Fintype.card (ExtensionField p a) := by
    have h3 : 3 ≤ p ^ a := (le_max_right _ _).trans hbound
    omega
  have hs : 2 ≤ Fintype.card (ExtensionField p a) := hlt2.le
  obtain ⟨u, v, hu, hv, huv⟩ := exists_distinct_nonzero (k := ExtensionField p a) hlt2
  obtain ⟨K, Q, _hK, hpool⟩ := exists_goodAmbientPool_uniform.{0, 0} u v huv g hg.1 hs
  refine ⟨max 3 Q, le_max_left _ _, ?_⟩
  intro m hm hmOdd
  have hm0 : m ≠ 0 := by obtain ⟨t, ht⟩ := hmOdd; omega
  have ham0 : a * m ≠ 0 := mul_ne_zero ha0 hm0
  have hamOdd : Odd (a * m) := haOdd.mul hmOdd
  have hQm : Q ≤ m := (le_max_right 3 Q).trans hm
  have hsize : Q ≤ Fintype.card (ExtensionField p (a * m)) := by
    rw [extensionField_card p (a * m) ham0]
    have h1 : m ≤ a * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero ha0)
    have h2 : a * m < p ^ (a * m) := Nat.lt_pow_self hp.one_lt
    exact (hQm.trans h1).trans h2.le
  have hsubF : Incidence.SmallProperSubfields (ExtensionField p (a * m)) := by
    intro S hS
    exact subfield_natCard_cube_le_of_odd_degree hp hamOdd
      (extensionField_card p (a * m) ham0) S hS
  let σ : ExtensionField p a →+* ExtensionField p (a * m) :=
    extensionFieldEmbedding p a m ha0 hm0
  obtain ⟨hgap, pool, hgood⟩ := hpool (ExtensionField p (a * m)) σ hsize hsubF
  have hr := linearExplicitFailureAt_of_goodAmbientPool_power (by omega : 1 ≤ e)
    σ u v huv hu hv g hg hcop K pool hgood hgap
  simpa only [extensionField_card p (a * m) ham0, pow_mul] using hr

/-- Every prime `p` is coprime to `p^a - 1` whenever `a ≠ 0` (the Frobenius exponent property). -/
theorem coprime_prime_pow_sub_one {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    Nat.Coprime p (p ^ a - 1) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hpow : p ∣ p ^ a := dvd_pow_self p ha
  have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpow hd
    have heq : p ^ a - (p ^ a - 1) = 1 := by omega
    rwa [heq] at hsub
  exact hp.not_dvd_one h1

/-- **All-Primes Frobenius Theorem (Zero Congruence Restriction, Zero Base-Prime Threshold):**
For **every** prime `p` (`p = 2, 3, 5, 7, 11, 13, ...`, including all `p ≡ 1 (mod 3)`), there
exists an odd `a` and `M ≥ 3` such that for every odd `m ≥ M`, rank `r = p^(a * m) + 1` admits
a finite linear intersecting `r`-partite `r`-uniform hypergraph with `ν(H) = 1` and `τ(H) = r`. -/
theorem linearEventualAllPrimes :
    ∀ p : ℕ, p.Prime →
      ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
        ∀ m : ℕ, M ≤ m → Odd m →
          LinearExplicitFailureAt (p ^ (a * m) + 1) := by
  intro p hp
  obtain ⟨Q₀, hQ₀⟩ := linearEventualPowerOddPrimePowers p hp.two_le
  let a := 2 * Q₀ + 1
  have haOdd : Odd a := ⟨Q₀, rfl⟩
  have ha0 : a ≠ 0 := by dsimp [a]; omega
  have hcop : Nat.Coprime p (p ^ a - 1) := coprime_prime_pow_sub_one hp ha0
  have hbound : Q₀ ≤ p ^ a := by
    have hlt : a < p ^ a := Nat.lt_pow_self hp.one_lt
    have hQa : Q₀ ≤ a := by dsimp [a]; omega
    exact hQa.trans hlt.le
  obtain ⟨M, hM3, hM⟩ := hQ₀ p a hp hcop haOdd hbound
  refine ⟨a, haOdd, M, hM3, fun m hm hmOdd ↦ ?_⟩
  simpa only [pow_mul] using hM m hm hmOdd

/-- Every prime `p` produces infinitely many linear intersecting counterexample ranks of the
form `r = p^n + 1` with `n` odd. -/
theorem linearInfiniteRanks_for_every_prime (p : ℕ) (hp : p.Prime) :
    Set.Infinite {r : ℕ | (∃ n : ℕ, Odd n ∧ r = p ^ n + 1) ∧ LinearExplicitFailureAt r} := by
  obtain ⟨a, haOdd, M, _, hM⟩ := linearEventualAllPrimes p hp
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  let m := 2 * (M + b) + 1
  have hm : M ≤ m := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨M + b, by dsimp [m]⟩
  have ha1 : 1 ≤ a := by obtain ⟨t, rfl⟩ := haOdd; omega
  have hbm : b < a * m := by
    have h1 : b < m := by dsimp [m]; omega
    have h2 : m ≤ a * m := Nat.le_mul_of_pos_left m ha1
    omega
  have hpow : a * m < p ^ (a * m) := Nat.lt_pow_self hp.one_lt
  have hgt : b < p ^ (a * m) + 1 := (hbm.trans hpow).trans (Nat.lt_succ_self _)
  exact (not_le_of_gt hgt) (hb ⟨⟨a * m, haOdd.mul hmOdd, rfl⟩, hM m hm hmOdd⟩)

/-- Uniform-threshold cubic specialization (`e = 3`): one single constant `Q₀` works for all
odd prime powers `p^a ≥ Q₀` with `p % 3 ≠ 1` (covering `p = 2`, `p = 3`, and all
`p ≡ 2 (mod 3)`). -/
theorem linearEventualOddPrimePowers_cubic :
    ∃ Q₀ : ℕ, ∀ (p a : ℕ), p.Prime → p % 3 ≠ 1 → Odd a → Q₀ ≤ p ^ a →
      ∃ M : ℕ, 3 ≤ M ∧ ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt ((p ^ a) ^ m + 1) := by
  obtain ⟨Q₀, hQ₀⟩ := linearEventualPowerOddPrimePowers 3 (by decide)
  refine ⟨Q₀, fun p a hp hpmod haOdd hbound ↦ ?_⟩
  have ha0 : a ≠ 0 := by obtain ⟨t, ht⟩ := haOdd; omega
  have hpa_mod : (p ^ a) % 3 ≠ 1 := by
    have hcases : p % 3 = 0 ∨ p % 3 = 2 := by omega
    rcases hcases with hp0 | hp2
    · have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
      have h3pow : 3 ∣ p ^ a := dvd_pow h3dvd ha0
      have h0 : (p ^ a) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3pow
      omega
    · obtain ⟨t, rfl⟩ := haOdd
      have hpow : (p ^ (2 * t + 1)) % 3 = (2 ^ (2 * t + 1)) % 3 := by
        rw [Nat.pow_mod, hp2]
      rw [hpow, pow_succ, pow_mul]
      have h4 : (2 ^ 2) % 3 = 1 := by decide
      rw [Nat.mul_mod, Nat.pow_mod, h4]
      simp
  have hcop : Nat.Coprime 3 (p ^ a - 1) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    omega
  exact hQ₀ p a hp hcop haOdd hbound

/-- Exact linear strengthening of `OAI.RyserOdd.eventualOddFailures_and_infinite` (`a = 1`,
`r = p^n + 1` for every sufficiently large prime `p ≡ 2 (mod 3)`). -/
theorem linearEventualOddFailures_and_infinite :
    (∃ primeThreshold : ℕ, ∀ prime : ℕ, primeThreshold ≤ prime →
      prime.Prime → prime % 3 = 2 →
      ∃ degreeThreshold : ℕ, 3 ≤ degreeThreshold ∧
        ∀ degree : ℕ, degreeThreshold ≤ degree → Odd degree →
          LinearExplicitFailureAt (prime ^ degree + 1)) ∧
    Set.Infinite {rank : ℕ | LinearExplicitFailureAt rank} := by
  obtain ⟨Q₀, hQ₀⟩ := linearEventualOddPrimePowers_cubic
  refine ⟨⟨Q₀, fun p hpQ hp hpmod ↦ ?_⟩, ?_⟩
  · simpa only [pow_one] using
      hQ₀ p 1 hp (by omega) odd_one (by simpa only [pow_one] using hpQ)
  · exact (linearInfiniteRanks_for_every_prime 2 Nat.prime_two).mono (fun _ h ↦ h.2)

/-- Uniform `a = 1` (`r = p^m + 1`) theorem for all sufficiently large primes `p ≢ 1 (mod 5)`,
explicitly including primes `p ≡ 4, 7, 13 (mod 15)` that satisfy `p ≡ 1 (mod 3)`. -/
theorem linearEventualModFiveNonOnePrimes :
    ∃ primeThreshold : ℕ, ∀ p : ℕ, primeThreshold ≤ p → p.Prime → p % 5 ≠ 1 →
      ∃ M : ℕ, 3 ≤ M ∧ ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt (p ^ m + 1) := by
  obtain ⟨Q₀, hQ₀⟩ := linearEventualPowerOddPrimePowers 5 (by decide)
  refine ⟨max Q₀ 2, fun p hpQ hp hpmod ↦ ?_⟩
  have hcop : Nat.Coprime 5 (p ^ 1 - 1) := by
    rw [pow_one]
    apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hp1 : 1 ≤ p := hp.one_le
    omega
  simpa only [pow_one] using
    hQ₀ p 1 hp hcop odd_one (by simpa only [pow_one] using (le_max_left Q₀ 2).trans hpQ)

/-- Every prime `p ≢ 1 (mod 3)` — including `p = 2`, `p = 3`, `p = 5`, `p = 11`, ... — yields
infinitely many linear intersecting counterexamples at `r = p^(a * m) + 1`. -/
theorem linearEventualAllNonOneMod3Primes :
    ∀ p : ℕ, p.Prime → p % 3 ≠ 1 →
      ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
        ∀ m : ℕ, M ≤ m → Odd m →
          LinearExplicitFailureAt (p ^ (a * m) + 1) :=
  fun p hp _ ↦ linearEventualAllPrimes p hp

/-- Characteristic-2 specialization (`r = 2^(a * m) + 1`). -/
theorem linearEventualPowersOfTwo :
    ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
      ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt (2 ^ (a * m) + 1) :=
  linearEventualAllPrimes 2 Nat.prime_two

/-- Characteristic-3 specialization (`r = 3^(a * m) + 1`). -/
theorem linearEventualPowersOfThree :
    ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
      ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt (3 ^ (a * m) + 1) :=
  linearEventualAllPrimes 3 Nat.prime_three

/-- Characteristic-7 specialization (`p = 7 ≡ 1 (mod 3)`, `r = 7^(a * m) + 1`). -/
theorem linearEventualPowersOfSeven :
    ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
      ∀ m : ℕ, M ≤ m → Odd m →
        LinearExplicitFailureAt (7 ^ (a * m) + 1) :=
  linearEventualAllPrimes 7 (by decide)

/-- Dual all-primes cluster-colored complete-graph refutation: for **every** prime `p ≥ 2`,
there exists an odd `a` and `M ≥ 3` such that for every odd `m ≥ M`, rank `r = p^(a * m) + 1`
admits a nonempty finite complete graph with a `P₃`-free cluster `r`-edge-coloring coverable
by `r` monochromatic cliques yet not coverable by fewer than `r` monochromatic connected
components (nor fewer than `r` monochromatic cliques or trees). -/
theorem clusterCliqueCover_allPrimes :
    ∀ p : ℕ, p.Prime →
      ∃ a : ℕ, Odd a ∧ ∃ M : ℕ, 3 ≤ M ∧
        ∀ m : ℕ, M ≤ m → Odd m →
          ClusterCliqueCoverFailureAt (p ^ (a * m) + 1) := by
  intro p hp
  obtain ⟨a, ha, M, hM3, hM⟩ := linearEventualAllPrimes p hp
  exact ⟨a, ha, M, hM3, fun m hm hmOdd ↦
    clusterCliqueCoverFailureAt_of_linearExplicitFailureAt (hM m hm hmOdd)⟩

/-- Infinitely many ranks admit `P₃`-free cluster-colored complete graphs with monochromatic
clique-cover number `r`. -/
theorem clusterCliqueCover_infinite :
    Set.Infinite {r : ℕ | ClusterCliqueCoverFailureAt r} :=
  linearEventualOddFailures_and_infinite.2.mono
    fun _ h ↦ clusterCliqueCoverFailureAt_of_linearExplicitFailureAt h

end

end LinearRyser
