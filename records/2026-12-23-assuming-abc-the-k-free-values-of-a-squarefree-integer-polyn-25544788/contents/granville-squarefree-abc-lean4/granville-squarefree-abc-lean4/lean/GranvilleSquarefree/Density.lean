import GranvilleSquarefree.LocalDensity

open Polynomial Filter Asymptotics
open scoped Classical Topology

namespace GranvilleSquarefree

/-!
# Granville's Exact Squarefree and `k`-Free Polynomial Value Density Theorem (1998)

We prove Granville's exact asymptotic density theorem and exact infinitude `iff` criterion
for arbitrary nonzero squarefree polynomials `f ∈ ℤ[X]` and all `k ≥ 2`, assuming
`ClassicalABCStatement` (`OAI.NumberTheory.ABC.abc`).

The large-prime tail (`p > δ N`) is bounded via a shifted-product pigeonhole argument
applied to `F_h(X) = f(X) f(X + h)` and `granville_radical_lower_bound` (with `ε = 1/2`),
requiring neither the Prime Number Theorem nor separate low-degree cases.
-/

/-! ### Part 1: Radical bound with two distinct prime-square divisors -/

lemma mul_radical_le_of_distinct_prime_sq_dvd {m p₁ p₂ : ℕ} (hm : m ≠ 0)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hd₁ : p₁ ^ 2 ∣ m) (hd₂ : p₂ ^ 2 ∣ m) :
    p₁ * p₂ * radical m ≤ m := by
  have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow 2 2
  have hd12 : p₁ ^ 2 * p₂ ^ 2 ∣ m := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hprod_dvd : p₁ * p₂ ∣ m :=
    (show p₁ * p₂ ∣ p₁ ^ 2 * p₂ ^ 2 from ⟨p₁ * p₂, by ring⟩).trans hd12
  let q := m / (p₁ * p₂)
  have hmq : p₁ * p₂ * q = m := Nat.mul_div_cancel' hprod_dvd
  have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hmq; exact hm hmq.symm
  have hsub : m.primeFactors ⊆ q.primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    refine ⟨hr.1, ?_, hqne⟩
    by_cases hr1 : r = p₁
    · rw [hr1]
      rcases hd12 with ⟨t, ht⟩
      have hqt : p₁ * p₂ * q = p₁ * p₂ * (p₁ * p₂ * t) := by rw [hmq, ht]; ring
      have hqeq : q = p₁ * p₂ * t := Nat.eq_of_mul_eq_mul_left (mul_pos hp₁.pos hp₂.pos) hqt
      exact ⟨p₂ * t, by rw [hqeq]; ring⟩
    · by_cases hr2 : r = p₂
      · rw [hr2]
        rcases hd12 with ⟨t, ht⟩
        have hqt : p₁ * p₂ * q = p₁ * p₂ * (p₁ * p₂ * t) := by rw [hmq, ht]; ring
        have hqeq : q = p₁ * p₂ * t := Nat.eq_of_mul_eq_mul_left (mul_pos hp₁.pos hp₂.pos) hqt
        exact ⟨p₁ * t, by rw [hqeq]; ring⟩
      · have hcop1 : Nat.Coprime r p₁ := (Nat.coprime_primes hr.1 hp₁).mpr hr1
        have hcop2 : Nat.Coprime r p₂ := (Nat.coprime_primes hr.1 hp₂).mpr hr2
        have hcop12 : Nat.Coprime r (p₁ * p₂) := hcop1.mul_right hcop2
        rw [← hmq] at hr
        exact hcop12.dvd_of_dvd_mul_left hr.2.1
  calc p₁ * p₂ * radical m
      ≤ p₁ * p₂ * radical q := Nat.mul_le_mul_left _ (radical_le_of_primeFactors_subset hsub)
    _ ≤ p₁ * p₂ * q := Nat.mul_le_mul_left _ (radical_le_self hqne)
    _ = m := hmq

/-! ### Part 2: Shifted polynomial coprimality threshold -/

lemma exists_shift_coprime_threshold (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      let fh := f.comp (Polynomial.X + Polynomial.C (h : ℤ))
      (∃ (R : ℕ) (U V : Polynomial ℤ), 0 < R ∧ U * f + V * fh = Polynomial.C (R : ℤ)) ∧
      Squarefree ((f * fh).map (Int.castRingHom ℚ)) := by
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfqne : fq ≠ 0 := by
    intro h0
    exact hf (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa [fq] using h0))
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  let Z : Finset (AlgebraicClosure ℚ) := (fq.map ι).roots.toFinset
  let diffs : Finset (AlgebraicClosure ℚ) := (Z ×ˢ Z).image fun p ↦ p.1 - p.2
  have hbad_fin : {h : ℕ | (h : AlgebraicClosure ℚ) ∈ diffs}.Finite := by
    apply Set.Finite.preimage (f := fun h : ℕ ↦ (h : AlgebraicClosure ℚ))
    · intro a _ b _ hab; exact Nat.cast_injective hab
    · exact diffs.finite_toSet
  let h₀ : ℕ := 1 + hbad_fin.toFinset.sup id
  refine ⟨h₀, by omega, fun h hh ↦ ?_⟩
  intro fh
  have hnot_diff : (h : AlgebraicClosure ℚ) ∉ diffs := by
    intro hmem
    have hmem' : h ∈ hbad_fin.toFinset := hbad_fin.mem_toFinset.mpr hmem
    have hle : h ≤ hbad_fin.toFinset.sup id := Finset.le_sup (f := id) hmem'
    omega
  let fhq : Polynomial ℚ := fh.map (Int.castRingHom ℚ)
  have hfhq_eq : fhq = fq.comp (Polynomial.X + Polynomial.C (h : ℚ)) := by
    dsimp only [fhq, fh, fq]
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    simp
  have hfhqne : fhq ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X - Polynomial.C (h : ℚ)))
      (hfhq_eq.symm.trans h0)
    rw [Polynomial.comp_assoc] at hcomp
    have hlin : (Polynomial.X + Polynomial.C (h : ℚ)).comp (Polynomial.X - Polynomial.C (h : ℚ)) =
        Polynomial.X := by simp
    rw [hlin, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
    exact hfqne hcomp
  -- Show fq and fhq are coprime in ℚ[X]
  have hcop : IsCoprime fq fhq := by
    let g := EuclideanDomain.gcd fq fhq
    have hgne : g ≠ 0 := by
      intro h0
      have hdvd := EuclideanDomain.gcd_dvd_left fq fhq
      change g ∣ fq at hdvd
      rw [h0, zero_dvd_iff] at hdvd
      exact hfqne hdvd
    have hgdeg0 : g.natDegree = 0 := by
      by_contra hpos
      have hgK_ne : g.map ι ≠ 0 := Polynomial.map_ne_zero hgne
      have hgK_deg : (g.map ι).natDegree ≠ 0 := by
        rwa [Polynomial.natDegree_map_eq_of_injective ι.injective]
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map ι)
        (by
          intro hdeg0
          have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
          exact hgK_deg this)
      have hα1 : (fq.map ι).eval α = 0 := by
        have hdvd := Polynomial.map_dvd ι (EuclideanDomain.gcd_dvd_left fq fhq)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Polynomial.eval_mul, hα, zero_mul]
      have hα2 : (fhq.map ι).eval α = 0 := by
        have hdvd := Polynomial.map_dvd ι (EuclideanDomain.gcd_dvd_right fq fhq)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Polynomial.eval_mul, hα, zero_mul]
      have hα2' : (fq.map ι).eval (α + (h : AlgebraicClosure ℚ)) = 0 := by
        have hmap : fhq.map ι = (fq.map ι).comp (Polynomial.X + Polynomial.C (h : AlgebraicClosure ℚ)) := by
          rw [hfhq_eq, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
          simp [ι]
        rw [hmap, Polynomial.eval_comp] at hα2
        simpa using hα2
      have hmem1 : α ∈ Z :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.map_ne_zero hfqne)).mpr hα1)
      have hmem2 : α + (h : AlgebraicClosure ℚ) ∈ Z :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.map_ne_zero hfqne)).mpr hα2')
      have hdiff : (h : AlgebraicClosure ℚ) ∈ diffs := by
        refine Finset.mem_image.mpr ⟨(α + (h : AlgebraicClosure ℚ), α),
          Finset.mem_product.mpr ⟨hmem2, hmem1⟩, ?_⟩
        ring
      exact hnot_diff hdiff
    have hgu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hgne).mpr hgdeg0)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab fq fhq
    change g = fq * EuclideanDomain.gcdA fq fhq + fhq * EuclideanDomain.gcdB fq fhq at hbez
    rcases hgu with ⟨u, hu⟩
    refine ⟨EuclideanDomain.gcdA fq fhq * (u⁻¹ : (Polynomial ℚ)ˣ),
      EuclideanDomain.gcdB fq fhq * (u⁻¹ : (Polynomial ℚ)ˣ), ?_⟩
    have h1 : fq * EuclideanDomain.gcdA fq fhq + fhq * EuclideanDomain.gcdB fq fhq = u :=
      hbez.symm.trans hu.symm
    calc EuclideanDomain.gcdA fq fhq * ↑u⁻¹ * fq + EuclideanDomain.gcdB fq fhq * ↑u⁻¹ * fhq
        = (fq * EuclideanDomain.gcdA fq fhq + fhq * EuclideanDomain.gcdB fq fhq) * ↑u⁻¹ := by ring
      _ = (u : Polynomial ℚ) * ↑u⁻¹ := by rw [h1]
      _ = 1 := Units.mul_inv u
  -- Part (a): clear denominators in Bézout identity
  constructor
  · obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨du, U, hdu, hU⟩ := exists_int_poly_clearing_den u
    obtain ⟨dv, V, hdv, hV⟩ := exists_int_poly_clearing_den v
    refine ⟨du * dv, Polynomial.C (dv : ℤ) * U, Polynomial.C (du : ℤ) * V, mul_pos hdu hdv, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_natCast, hU, hV]
    change Polynomial.C (dv : ℚ) * (Polynomial.C (du : ℚ) * u) * fq +
      Polynomial.C (du : ℚ) * (Polynomial.C (dv : ℚ) * v) * fhq =
      Polynomial.C ((du * dv : ℕ) : ℚ)
    have h1 : Polynomial.C (dv : ℚ) * (Polynomial.C (du : ℚ) * u) * fq +
        Polynomial.C (du : ℚ) * (Polynomial.C (dv : ℚ) * v) * fhq =
        Polynomial.C ((du * dv : ℕ) : ℚ) * (u * fq + v * fhq) := by
      have hC : Polynomial.C ((du * dv : ℕ) : ℚ) = Polynomial.C (du : ℚ) * Polynomial.C (dv : ℚ) := by
        push_cast; rw [map_mul]
      rw [hC]; ring
    rw [h1, huv, mul_one]
  -- Part (b): f * fh is squarefree over ℚ
  · rw [Polynomial.map_mul]
    have hsep1 : fq.Separable := PerfectField.separable_iff_squarefree.mpr hsqf
    have hsqf2 : Squarefree fhq := by
      intro g hg
      let g' := g.comp (Polynomial.X - Polynomial.C (h : ℚ))
      have hg' : g' * g' ∣ fq := by
        rcases hg with ⟨q, hq⟩
        refine ⟨q.comp (Polynomial.X - Polynomial.C (h : ℚ)), ?_⟩
        have hc := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X - Polynomial.C (h : ℚ))) hq
        rw [hfhq_eq, Polynomial.comp_assoc] at hc
        have hlin : (Polynomial.X + Polynomial.C (h : ℚ)).comp (Polynomial.X - Polynomial.C (h : ℚ)) =
            Polynomial.X := by simp
        rw [hlin, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.mul_comp] at hc
        exact hc
      have hu' : IsUnit g' := hsqf g' hg'
      rcases hu' with ⟨u, hu⟩
      have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X + Polynomial.C (h : ℚ)))
        hu.symm
      dsimp only [g'] at hcomp
      rw [Polynomial.comp_assoc] at hcomp
      have hlin2 : (Polynomial.X - Polynomial.C (h : ℚ)).comp (Polynomial.X + Polynomial.C (h : ℚ)) =
          Polynomial.X := by simp
      rw [hlin2, Polynomial.comp_X] at hcomp
      rw [hcomp]
      have hdeg0 : (u : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.C_comp]
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact u.isUnit
    have hsep2 : fhq.Separable := PerfectField.separable_iff_squarefree.mpr hsqf2
    exact PerfectField.separable_iff_squarefree.mp (hsep1.mul hsep2 hcop)

/-! ### Part 3: Combinatorial pigeonhole gap lemma -/

lemma exists_bounded_shift_pair {h₀ : ℕ} (hh₀ : 1 ≤ h₀) {η : ℝ} (hη : 0 < η) :
    let H : ℕ := h₀ * (Nat.ceil (4 / η) + 2)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → η * (N : ℝ) ≤ (A.card : ℝ) →
        ∃ n h : ℕ, n ∈ A ∧ n + h ∈ A ∧
          (η / 4) * (N : ℝ) ≤ (n : ℝ) ∧ h₀ ≤ h ∧ h ≤ H := by
  intro H
  let N₀ : ℕ := Nat.ceil (8 * (h₀ : ℝ) / η) + 4
  refine ⟨N₀, fun N hN A hAsub hAcard ↦ ?_⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh₀posR : (0 : ℝ) < (h₀ : ℝ) := Nat.cast_pos.mpr hh₀
  let A' : Finset ℕ := A.filter fun n : ℕ ↦ (η / 4) * (N : ℝ) ≤ (n : ℝ)
  let Asmall : Finset ℕ := A.filter fun n : ℕ ↦ ¬ ((η / 4) * (N : ℝ) ≤ (n : ℝ))
  have hAsmall_sub : Asmall ⊆ Finset.Icc 1 ⌊(η / 4) * (N : ℝ)⌋₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hmem := hAsub hn.1
    rw [Finset.mem_Icc] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have hlt : (n : ℝ) < (η / 4) * (N : ℝ) := lt_of_not_ge hn.2
    exact Nat.le_floor (le_of_lt hlt)
  have hAsmall_card : (Asmall.card : ℝ) ≤ (η / 4) * (N : ℝ) := by
    have h1 : Asmall.card ≤ ⌊(η / 4) * (N : ℝ)⌋₊ := by
      calc Asmall.card ≤ (Finset.Icc 1 ⌊(η / 4) * (N : ℝ)⌋₊).card := Finset.card_le_card hAsmall_sub
        _ = ⌊(η / 4) * (N : ℝ)⌋₊ := by simp
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
  have hA'_card : (3 * η / 4) * (N : ℝ) ≤ (A'.card : ℝ) := by
    have hsum := card_filter_add_card_filter_not_aux A
      (fun n : ℕ ↦ (η / 4) * (N : ℝ) ≤ (n : ℝ))
    have hsumR : (A'.card : ℝ) + (Asmall.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
    linarith
  -- Pigeonhole over residue classes mod h₀
  have hpart : ∑ r ∈ Finset.range h₀, (A'.filter fun n ↦ n % h₀ = r).card = A'.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hn, _⟩ ↦ hn, fun hn ↦ ⟨n % h₀, Nat.mod_lt n hh₀, hn, rfl⟩⟩
    · intro r₁ _ r₂ _ hr
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hr (h1.2.symm.trans h2.2)
  have hex_r : ∃ r ∈ Finset.range h₀,
      (3 * η / 4) * (N : ℝ) ≤ (h₀ : ℝ) * ((A'.filter fun n ↦ n % h₀ = r).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ r ∈ Finset.range h₀,
        (h₀ : ℝ) * ((A'.filter fun n ↦ n % h₀ = r).card : ℝ)) <
        ∑ _r ∈ Finset.range h₀, (3 * η / 4) * (N : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      exact hall
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hpartR : (∑ r ∈ Finset.range h₀, ((A'.filter fun n ↦ n % h₀ = r).card : ℝ)) =
        (A'.card : ℝ) := by exact_mod_cast hpart
    rw [hpartR] at hsum_lt
    have : (A'.card : ℝ) < (3 * η / 4) * (N : ℝ) := by nlinarith
    linarith
  obtain ⟨r, hr, hBbig⟩ := hex_r
  let B := A'.filter fun n ↦ n % h₀ = r
  set m := B.card with hmdef
  have hNge : 8 * (h₀ : ℝ) / η ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (8 * (h₀ : ℝ) / η) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 * (h₀ : ℝ) / η) ≤ N)
    exact le_trans (Nat.le_ceil _) h1
  have hm_ge2 : 2 ≤ m := by
    have h1 : 6 * (h₀ : ℝ) ≤ (h₀ : ℝ) * (m : ℝ) := by
      have h2 : 8 * (h₀ : ℝ) ≤ (N : ℝ) * η := (div_le_iff₀ hη).mp hNge
      linarith
    have h2 : (6 : ℝ) ≤ (m : ℝ) := by nlinarith
    have h3 : 6 ≤ m := by exact_mod_cast h2
    omega
  have hm_sub1 : (η / (2 * (h₀ : ℝ))) * (N : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have h2 : 8 * (h₀ : ℝ) ≤ (N : ℝ) * η := (div_le_iff₀ hη).mp hNge
    have hm1 : 1 ≤ m := by omega
    have hmR : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hm1
    rw [hmR]
    have h3 : (3 * η / 4) * (N : ℝ) / (h₀ : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hh₀posR]; linarith
    have h4 : (1 : ℝ) ≤ (η / 4) * (N : ℝ) / (h₀ : ℝ) := by
      rw [le_div_iff₀ hh₀posR]; linarith
    have h5 : (η / (2 * (h₀ : ℝ))) * (N : ℝ) = (3 * η / 4) * (N : ℝ) / (h₀ : ℝ) -
        (η / 4) * (N : ℝ) / (h₀ : ℝ) := by
      field_simp [ne_of_gt hh₀posR]; ring
    linarith
  -- Order the elements of B using orderEmbOfFin
  let e : Fin m ↪o ℕ := B.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then e ⟨i, hi⟩ else 0
  have hg_mem : ∀ i (hi : i < m), g i ∈ B := by
    intro i hi
    simp only [g, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem B rfl ⟨i, hi⟩
  have hg_lt : ∀ i (hi : i + 1 < m), g i < g (i + 1) := by
    intro i hi
    have hi0 : i < m := by omega
    simp only [g, hi0, hi, ↓reduceDIte]
    exact e.strictMono (by change i < i + 1; omega)
  have hg_gap_ge : ∀ i (hi : i + 1 < m), h₀ ≤ g (i + 1) - g i := by
    intro i hi
    have hlt := hg_lt i hi
    have h1 := (Finset.mem_filter.mp (hg_mem i (by omega))).2
    have h2 := (Finset.mem_filter.mp (hg_mem (i + 1) hi)).2
    have hdvd : h₀ ∣ g (i + 1) - g i := by
      have hmod : g i ≡ g (i + 1) [MOD h₀] := h1.trans h2.symm
      exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  -- Telescoping sum of consecutive gaps equals g (m - 1) - g 0 ≤ N
  have htelesc : ∀ k < m, ∑ i ∈ Finset.range k, (g (i + 1) - g i) = g k - g 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have h0k : g 0 ≤ g k := by
        simp only [g, show 0 < m by omega, show k < m by omega, ↓reduceDIte]
        exact e.monotone (Nat.zero_le _)
      have hkk1 : g k ≤ g (k + 1) := le_of_lt (hg_lt k hk)
      omega
  have hsum_le_N : ∑ i ∈ Finset.range (m - 1), (g (i + 1) - g i) ≤ N := by
    rw [htelesc (m - 1) (by omega)]
    have hmem_last : g (m - 1) ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp (hg_mem (m - 1) (by omega))).1).1
    have hleN : g (m - 1) ≤ N := (Finset.mem_Icc.mp (hAsub hmem_last)).2
    omega
  -- Find an index i < m - 1 with gap g (i + 1) - g i ≤ H
  have hex_i : ∃ i ∈ Finset.range (m - 1), g (i + 1) - g i ≤ H := by
    by_contra hall
    push Not at hall
    have hsum_ge : (m - 1) * (H + 1) ≤ ∑ i ∈ Finset.range (m - 1), (g (i + 1) - g i) := by
      calc (m - 1) * (H + 1) = ∑ _i ∈ Finset.range (m - 1), (H + 1) := by simp
        _ ≤ ∑ i ∈ Finset.range (m - 1), (g (i + 1) - g i) :=
            Finset.sum_le_sum fun i hi ↦ hall i hi
    have hle : ((m - 1 : ℕ) : ℝ) * ((H : ℝ) + 1) ≤ (N : ℝ) := by
      exact_mod_cast le_trans hsum_ge hsum_le_N
    have hHgt : 2 * (h₀ : ℝ) / η < (H : ℝ) + 1 := by
      have hceil : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
      have hHR : (H : ℝ) = (h₀ : ℝ) * ((Nat.ceil (4 / η) : ℝ) + 2) := by
        dsimp only [H]; push_cast; ring
      rw [hHR]
      have h1 : (h₀ : ℝ) * (4 / η) ≤ (h₀ : ℝ) * (Nat.ceil (4 / η) : ℝ) :=
        mul_le_mul_of_nonneg_left hceil (le_of_lt hh₀posR)
      have h2 : 2 * (h₀ : ℝ) / η < (h₀ : ℝ) * (4 / η) := by
        have hpos_q : 0 < (h₀ : ℝ) / η := div_pos hh₀posR hη
        have ha : (h₀ : ℝ) * (4 / η) = 4 * ((h₀ : ℝ) / η) := by ring
        have hb : 2 * (h₀ : ℝ) / η = 2 * ((h₀ : ℝ) / η) := by ring
        linarith
      nlinarith
    have hprod_gt : (N : ℝ) < ((m - 1 : ℕ) : ℝ) * ((H : ℝ) + 1) := by
      have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (N : ℝ) = ((η / (2 * (h₀ : ℝ))) * (N : ℝ)) * (2 * (h₀ : ℝ) / η) := by
            field_simp [ne_of_gt hη, ne_of_gt hh₀posR]
        _ ≤ ((m - 1 : ℕ) : ℝ) * (2 * (h₀ : ℝ) / η) :=
            mul_le_mul_of_nonneg_right hm_sub1 (by positivity)
        _ < ((m - 1 : ℕ) : ℝ) * ((H : ℝ) + 1) :=
            mul_lt_mul_of_pos_left hHgt hm1pos
    linarith
  obtain ⟨i, hi, hgap_le⟩ := hex_i
  have hi_lt : i + 1 < m := by have := Finset.mem_range.mp hi; omega
  have hmem_i := hg_mem i (by omega)
  have hmem_i1 := hg_mem (i + 1) hi_lt
  have hA'_i := (Finset.mem_filter.mp hmem_i).1
  have hA'_i1 := (Finset.mem_filter.mp hmem_i1).1
  refine ⟨g i, g (i + 1) - g i, (Finset.mem_filter.mp hA'_i).1, ?_,
    (Finset.mem_filter.mp hA'_i).2, hg_gap_ge i hi_lt, hgap_le⟩
  have hadd : g i + (g (i + 1) - g i) = g (i + 1) := Nat.add_sub_cancel' (le_of_lt (hg_lt i hi_lt))
  rw [hadd]
  exact (Finset.mem_filter.mp hA'_i1).1

/-! ### Part 4: Large-prime tail bound (`p > δ N`) from `ClassicalABCStatement` -/

lemma large_prime_tail_eventually_lt (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hdeg : 1 ≤ f.natDegree) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((((Finset.Icc 1 N).filter fun n : ℕ ↦
        f.eval (n : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ δ * (N : ℝ) < (p : ℝ) ∧
          (p : ℤ) ^ 2 ∣ f.eval (n : ℤ)).card : ℝ) < η * (N : ℝ)) := by
  obtain ⟨h₀, hh₀, hshift⟩ := exists_shift_coprime_threshold f hf hsqf
  let H : ℕ := h₀ * (Nat.ceil (4 / η) + 2)
  obtain ⟨N₀, hN₀⟩ := exists_bounded_shift_pair hh₀ hη
  -- For each shift h ∈ [h₀, H], eventually no pair (n, n + h) with n ≥ (η/4) N lies in the tail
  have hpair_excl : ∀ h ∈ Finset.Icc h₀ H,
      ∃ Nh : ℕ, ∀ N : ℕ, Nh ≤ N → ∀ n : ℕ, 1 ≤ n → n ≤ N → (η / 4) * (N : ℝ) ≤ (n : ℝ) →
        f.eval (n : ℤ) ≠ 0 → f.eval ((n + h : ℕ) : ℤ) ≠ 0 →
        ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
          δ * (N : ℝ) < (p₁ : ℝ) → δ * (N : ℝ) < (p₂ : ℝ) →
          (p₁ : ℤ) ^ 2 ∣ f.eval (n : ℤ) → (p₂ : ℤ) ^ 2 ∣ f.eval ((n + h : ℕ) : ℤ) → False := by
    intro h hh
    have hh_ge : h₀ ≤ h := (Finset.mem_Icc.mp hh).1
    let fh : Polynomial ℤ := f.comp (Polynomial.X + Polynomial.C (h : ℤ))
    let Fh : Polynomial ℤ := f * fh
    obtain ⟨⟨Rh, Uh, Vh, hRhpos, hbez⟩, hFhsqf⟩ := hshift h hh_ge
    have hfh_deg : fh.natDegree = f.natDegree := by
      dsimp only [fh]
      rw [Polynomial.natDegree_comp]
      have hlin : (Polynomial.X + Polynomial.C (h : ℤ)).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_add_C (h : ℤ)
      rw [hlin, mul_one]
    have hfh_ne : fh ≠ 0 := by intro h0; rw [h0] at hfh_deg; simp at hfh_deg; omega
    have hFh_ne : Fh ≠ 0 := mul_ne_zero hf hfh_ne
    have hFh_deg : Fh.natDegree = 2 * f.natDegree := by
      dsimp only [Fh]; rw [Polynomial.natDegree_mul hf hfh_ne, hfh_deg]; omega
    obtain ⟨Ch, hChpos, hCh⟩ := int_poly_eval_natAbs_le Fh
    obtain ⟨ch, hchpos, hrad_ev⟩ :=
      granville_radical_lower_bound habc Fh hFh_ne hFhsqf (ε := 1 / 2) (by norm_num)
    rw [Filter.eventually_atTop] at hrad_ev
    obtain ⟨Mh, hMh⟩ := hrad_ev
    -- Choose Nh large enough for: (1) δ N > Rh, (2) (η/4) N ≥ Mh, (3) c_h (η/4)^(2d-3/2) N^(1/2) > Ch / δ^2
    set d := f.natDegree
    have hexp_pos : (0 : ℝ) < ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2) := by positivity
    let Bconst : ℝ := (Ch / δ ^ 2) / (ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2))
    let Nh : ℕ := max (Nat.ceil ((Rh : ℝ) / δ) + 2)
      (max (Nat.ceil (4 * (Mh : ℝ) / η) + 2) (Nat.ceil (Bconst ^ 2) + 2))
    refine ⟨Nh, fun N hN n hn1 hnN hnlo hfn0 hfnh0 p₁ p₂ hp₁ hp₂ hp₁big hp₂big hd₁ hd₂ ↦ ?_⟩
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Step 1: p₁ ≠ p₂ because δ N > Rh
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      subst heq
      have hfh_ev : fh.eval (n : ℤ) = f.eval ((n + h : ℕ) : ℤ) := by
        dsimp only [fh]; rw [Polynomial.eval_comp]; simp
      have hp1_dvd_f : (p₁ : ℤ) ∣ f.eval (n : ℤ) := (dvd_pow_self _ (by norm_num)).trans hd₁
      have hp1_dvd_fh : (p₁ : ℤ) ∣ fh.eval (n : ℤ) := by
        rw [hfh_ev]; exact (dvd_pow_self _ (by norm_num)).trans hd₂
      have hev := congrArg (fun g : Polynomial ℤ ↦ g.eval (n : ℤ)) hbez
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
      have hp1_Rh : (p₁ : ℤ) ∣ (Rh : ℤ) := by
        rw [← hev]
        exact dvd_add (dvd_mul_of_dvd_right hp1_dvd_f _) (dvd_mul_of_dvd_right hp1_dvd_fh _)
      have hp1_le : p₁ ≤ Rh := Nat.le_of_dvd hRhpos (Int.ofNat_dvd.mp hp1_Rh)
      have hN_Rh : (Rh : ℝ) < δ * (N : ℝ) := by
        have h1 : (Nat.ceil ((Rh : ℝ) / δ) : ℝ) < (N : ℝ) := by
          have : Nat.ceil ((Rh : ℝ) / δ) < N := by
            have : Nat.ceil ((Rh : ℝ) / δ) + 2 ≤ Nh := le_max_left _ _
            omega
          exact_mod_cast this
        have h2 : (Rh : ℝ) / δ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) h1
        have h3 := (div_lt_iff₀ hδ).mp h2
        linarith
      have : (p₁ : ℝ) ≤ (Rh : ℝ) := Nat.cast_le.mpr hp1_le
      linarith
    -- Step 2: n ≥ Mh so Granville radical lower bound applies to Fh(n)
    have hnMh : Mh ≤ n := by
      have h1 : (Nat.ceil (4 * (Mh : ℝ) / η) : ℝ) ≤ (N : ℝ) := by
        have : Nat.ceil (4 * (Mh : ℝ) / η) + 2 ≤ Nh :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact_mod_cast (by omega : Nat.ceil (4 * (Mh : ℝ) / η) ≤ N)
      have h2 : 4 * (Mh : ℝ) / η ≤ (N : ℝ) := le_trans (Nat.le_ceil _) h1
      have h3 : (Mh : ℝ) ≤ (η / 4) * (N : ℝ) := by
        have := (div_le_iff₀ hη).mp h2
        linarith
      exact_mod_cast le_trans h3 hnlo
    have hrad_lo := hMh n hnMh
    rw [hFh_deg] at hrad_lo
    -- Step 3: Upper bound radical |Fh(n)| ≤ |Fh(n)| / (p₁ * p₂) ≤ (Ch / δ^2) * N^(2d - 2)
    have hFh_eval : Fh.eval (n : ℤ) = f.eval (n : ℤ) * f.eval ((n + h : ℕ) : ℤ) := by
      dsimp only [Fh, fh]; rw [Polynomial.eval_mul, Polynomial.eval_comp]; simp
    have hFh_n_ne : (Fh.eval (n : ℤ)).natAbs ≠ 0 := by
      rw [hFh_eval, Int.natAbs_mul]
      exact mul_ne_zero (Int.natAbs_ne_zero.mpr hfn0) (Int.natAbs_ne_zero.mpr hfnh0)
    have hd1_nat : p₁ ^ 2 ∣ (Fh.eval (n : ℤ)).natAbs := by
      rw [hFh_eval, Int.natAbs_mul]
      have h1 : p₁ ^ 2 ∣ (f.eval (n : ℤ)).natAbs := by
        exact_mod_cast (Int.natCast_dvd.mp (by simpa [Nat.cast_pow] using hd₁))
      exact dvd_mul_of_dvd_left h1 _
    have hd2_nat : p₂ ^ 2 ∣ (Fh.eval (n : ℤ)).natAbs := by
      rw [hFh_eval, Int.natAbs_mul]
      have h2 : p₂ ^ 2 ∣ (f.eval ((n + h : ℕ) : ℤ)).natAbs := by
        exact_mod_cast (Int.natCast_dvd.mp (by simpa [Nat.cast_pow] using hd₂))
      exact dvd_mul_of_dvd_right h2 _
    have hmul_rad : (p₁ : ℝ) * (p₂ : ℝ) * (radical (Fh.eval (n : ℤ)).natAbs : ℝ) ≤
        ((Fh.eval (n : ℤ)).natAbs : ℝ) := by
      exact_mod_cast mul_radical_le_of_distinct_prime_sq_dvd hFh_n_ne hp₁ hp₂ hp_ne hd1_nat hd2_nat
    have hFh_hi : ((Fh.eval (n : ℤ)).natAbs : ℝ) ≤ Ch * (N : ℝ) ^ (2 * d) := by
      have h1 := hCh n hn1
      rw [hFh_deg] at h1
      calc ((Fh.eval (n : ℤ)).natAbs : ℝ) ≤ Ch * (n : ℝ) ^ (2 * d) := h1
        _ ≤ Ch * (N : ℝ) ^ (2 * d) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hnN) _)
              (le_of_lt hChpos)
    have hrad_hi : (radical (Fh.eval (n : ℤ)).natAbs : ℝ) ≤
        (Ch / δ ^ 2) * (N : ℝ) ^ ((2 * d : ℝ) - 2) := by
      have hp1p2 : (δ * (N : ℝ)) ^ 2 ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
        rw [sq]
        exact mul_le_mul (le_of_lt hp₁big) (le_of_lt hp₂big) (by positivity) (by positivity)
      have hstep : (δ * (N : ℝ)) ^ 2 * (radical (Fh.eval (n : ℤ)).natAbs : ℝ) ≤
          Ch * (N : ℝ) ^ (2 * d) := by
        calc (δ * (N : ℝ)) ^ 2 * (radical (Fh.eval (n : ℤ)).natAbs : ℝ)
            ≤ (p₁ : ℝ) * (p₂ : ℝ) * (radical (Fh.eval (n : ℤ)).natAbs : ℝ) :=
              mul_le_mul_of_nonneg_right hp1p2 (Nat.cast_nonneg _)
          _ ≤ ((Fh.eval (n : ℤ)).natAbs : ℝ) := hmul_rad
          _ ≤ Ch * (N : ℝ) ^ (2 * d) := hFh_hi
      have hpow_eq : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ 2 * (N : ℝ) ^ ((2 * d : ℝ) - 2) := by
        rw [← Real.rpow_natCast (N : ℝ) (2 * d), ← Real.rpow_natCast (N : ℝ) 2,
          ← Real.rpow_add hNposR]
        congr 1; push_cast; ring
      rw [mul_pow, hpow_eq] at hstep
      have hpos_dN : (0 : ℝ) < δ ^ 2 * (N : ℝ) ^ 2 := by positivity
      have hstep' : δ ^ 2 * (N : ℝ) ^ 2 * (radical (Fh.eval (n : ℤ)).natAbs : ℝ) ≤
          δ ^ 2 * (N : ℝ) ^ 2 * ((Ch / δ ^ 2) * (N : ℝ) ^ ((2 * d : ℝ) - 2)) := by
        calc δ ^ 2 * (N : ℝ) ^ 2 * (radical (Fh.eval (n : ℤ)).natAbs : ℝ)
            ≤ Ch * ((N : ℝ) ^ 2 * (N : ℝ) ^ ((2 * d : ℝ) - 2)) := hstep
          _ = δ ^ 2 * (N : ℝ) ^ 2 * ((Ch / δ ^ 2) * (N : ℝ) ^ ((2 * d : ℝ) - 2)) := by
              field_simp [ne_of_gt hδ]
      exact le_of_mul_le_mul_left hstep' hpos_dN
    -- Step 4: Compare lower bound ch * ((η/4) N)^(2d - 3/2) with upper bound (Ch/δ^2) N^(2d - 2)
    have h2d_ge : (0 : ℝ) ≤ (2 * d : ℝ) - 3 / 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdeg
      linarith
    have hlo2 : ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2) * (N : ℝ) ^ ((2 * d : ℝ) - 3 / 2) ≤
        (radical (Fh.eval (n : ℤ)).natAbs : ℝ) := by
      have hpow_n : ((η / 4) * (N : ℝ)) ^ ((2 * d : ℝ) - 3 / 2) ≤
          (n : ℝ) ^ ((2 * d : ℝ) - 3 / 2) :=
        Real.rpow_le_rpow (by positivity) hnlo h2d_ge
      rw [Real.mul_rpow (by positivity) (le_of_lt hNposR)] at hpow_n
      have hexp_eq : ((2 * d : ℕ) : ℝ) - 1 - 1 / 2 = (2 * d : ℝ) - 3 / 2 := by push_cast; ring
      rw [hexp_eq] at hrad_lo
      calc ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2) * (N : ℝ) ^ ((2 * d : ℝ) - 3 / 2)
          = ch * ((η / 4) ^ ((2 * d : ℝ) - 3 / 2) * (N : ℝ) ^ ((2 * d : ℝ) - 3 / 2)) := by ring
        _ ≤ ch * (n : ℝ) ^ ((2 * d : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_left hpow_n (le_of_lt hchpos)
        _ ≤ (radical (Fh.eval (n : ℤ)).natAbs : ℝ) := hrad_lo
    have hcomb := le_trans hlo2 hrad_hi
    -- Cancel N^(2d - 2) to get N^(1/2) ≤ Bconst, contradicting N > Bconst^2
    have hsplit_pow : (N : ℝ) ^ ((2 * d : ℝ) - 3 / 2) =
        (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((2 * d : ℝ) - 2) := by
      rw [← Real.rpow_add hNposR]; congr 1; ring
    rw [hsplit_pow] at hcomb
    have hcomb' : ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ Ch / δ ^ 2 := by
      have h1 : (ch * (η / 4) ^ ((2 * d : ℝ) - 3 / 2) * (N : ℝ) ^ (1 / 2 : ℝ)) *
          (N : ℝ) ^ ((2 * d : ℝ) - 2) ≤ (Ch / δ ^ 2) * (N : ℝ) ^ ((2 * d : ℝ) - 2) := by
        linarith
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hNposR _)
    have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ Bconst := by
      dsimp only [Bconst]
      rw [le_div_iff₀ hexp_pos]
      linarith
    have hN_le_B2 : (N : ℝ) ≤ Bconst ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hNposR) _) hsqrt_le 2
      have h1 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNposR)]
        norm_num
      rwa [h1] at hsq
    have hN_gt_B2 : Bconst ^ 2 < (N : ℝ) := by
      have h1 : Nat.ceil (Bconst ^ 2) < N := by
        have : Nat.ceil (Bconst ^ 2) + 2 ≤ Nh :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    linarith
  -- Take supremum of Nh over the finite interval [h₀, H]
  let Nmax : ℕ := max N₀ ((Finset.Icc h₀ H).attach.sup fun h ↦ (hpair_excl h.1 h.2).choose)
  filter_upwards [Filter.eventually_ge_atTop Nmax] with N hN
  let Big := (Finset.Icc 1 N).filter fun n : ℕ ↦
    f.eval (n : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ δ * (N : ℝ) < (p : ℝ) ∧ (p : ℤ) ^ 2 ∣ f.eval (n : ℤ)
  change (Big.card : ℝ) < η * (N : ℝ)
  by_contra hge
  push Not at hge
  have hBig_sub : Big ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  obtain ⟨n, h, hnBig, hnhBig, hnlo, hhlo, hhhi⟩ :=
    hN₀ N (le_trans (le_max_left _ _) hN) Big hBig_sub hge
  have hhmem : h ∈ Finset.Icc h₀ H := Finset.mem_Icc.mpr ⟨hhlo, hhhi⟩
  have hN_ge_Nh : (hpair_excl h hhmem).choose ≤ N := by
    have hle : (hpair_excl h hhmem).choose ≤
        (Finset.Icc h₀ H).attach.sup fun x ↦ (hpair_excl x.1 x.2).choose :=
      Finset.le_sup (f := fun x : {x // x ∈ Finset.Icc h₀ H} ↦ (hpair_excl x.1 x.2).choose)
        (Finset.mem_attach _ ⟨h, hhmem⟩)
    exact le_trans hle (le_trans (le_max_right _ _) hN)
  have hn_props := Finset.mem_filter.mp hnBig
  have hnh_props := Finset.mem_filter.mp hnhBig
  have hnIcc := Finset.mem_Icc.mp hn_props.1
  rcases hn_props.2.2 with ⟨p₁, hp₁, hp₁big, hd₁⟩
  rcases hnh_props.2.2 with ⟨p₂, hp₂, hp₂big, hd₂⟩
  exact (hpair_excl h hhmem).choose_spec N hN_ge_Nh n hnIcc.1 hnIcc.2 hnlo
    hn_props.2.1 hnh_props.2.1 p₁ p₂ hp₁ hp₂ hp₁big hp₂big hd₁ hd₂

/-! ### Part 5: Telescoping tail bound for `∑_{M < m ≤ K} 1 / m^2 ≤ 1 / M` -/

private lemma sum_inv_sq_Ioc_le_sub (M : ℕ) (hM : 1 ≤ M) :
    ∀ K : ℕ, M ≤ K →
      ∑ m ∈ Finset.Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (K : ℝ) := by
  intro K hMK
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hMK with rfl | hlt
    · simp
    · have hMk : M ≤ k := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hIoc, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hkpos, ne_of_gt hk1pos]
          push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact mul_le_mul_of_nonneg_right hle (le_of_lt hk1pos)
      linarith [ih hMk]

lemma sum_inv_sq_Ioc_le {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ m ∈ Finset.Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / (M : ℝ) := by
  by_cases hMK : M ≤ K
  · have h1 := sum_inv_sq_Ioc_le_sub M hM K hMK
    have hK0 : (0 : ℝ) ≤ (1 : ℝ) / (K : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc M K = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

/-! ### Part 6: Main Theorems — Granville's Exact `k`-Free and Squarefree Density Theorems -/

/-- **Theorem 1 (Granville 1998 — Exact `k`-Free Polynomial Value Density Theorem):**
Assuming `ClassicalABCStatement`, for EVERY nonzero polynomial `f ∈ ℤ[X]` with no repeated roots
over `ℚ` (`Squarefree (f.map (Int.castRingHom ℚ))`, arbitrary degree `d ≥ 0`, reducible or
irreducible) and EVERY `k ≥ 2`, the natural density of `k`-free values `f(n)` exists and equals
the convergent Euler product `∏_p (1 - ρ_f(p^k) / p^k)`. -/
theorem granville_kfree_density_tendsto (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ (countNat f k N : ℝ) / (N : ℝ)) atTop (𝓝 (densityConstant f k)) := by
  -- Handle degree 0 (nonzero constant polynomial) directly
  by_cases hdeg0 : f.natDegree = 0
  · obtain ⟨c, rfl⟩ : ∃ c : ℤ, f = Polynomial.C c := ⟨f.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg0⟩
    have hcne : c ≠ 0 := fun h0 ↦ hf (by rw [h0, map_zero])
    by_cases hpf : PowerFree k c
    · -- Constant k-free value: countNat = N and every localFactor = 1, densityConstant = 1
      have hfac1 : ∀ p : Nat.Primes, localFactor (Polynomial.C c) k p = 1 := by
        intro p
        unfold localFactor rho
        have hemp : ((Finset.range (p.val ^ k)).filter fun a : ℕ ↦
            ((p.val ^ k : ℕ) : ℤ) ∣ (Polynomial.C c).eval (a : ℤ)) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
            Polynomial.eval_C, Nat.cast_pow]
          intro _
          exact hpf p.val p.prop
        rw [hemp, Finset.card_empty]
        simp
      have hdens1 : densityConstant (Polynomial.C c) k = 1 := by
        unfold densityConstant
        rw [show localFactor (Polynomial.C c) k = fun _ ↦ 1 from funext hfac1]
        simp
      rw [hdens1]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hcnt : countNat (Polynomial.C c) k N = N := by
        unfold countNat
        have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦ PowerFree k ((Polynomial.C c).eval (n : ℤ))) =
            Finset.Icc 1 N := by
          ext n; simp [hpf]
        rw [hfilt]; simp
      rw [hcnt]
      exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
    · -- Constant non-k-free value: countNat = 0 and densityConstant = 0
      have hnotadm : ¬ LocallyAdmissible (Polynomial.C c) k := by
        unfold PowerFree at hpf
        push Not at hpf
        rcases hpf with ⟨p, hp, hdvd⟩
        unfold LocallyAdmissible
        push Not
        refine ⟨p, hp, ?_⟩
        unfold rho
        have hall : ((Finset.range (p ^ k)).filter fun a : ℕ ↦
            ((p ^ k : ℕ) : ℤ) ∣ (Polynomial.C c).eval (a : ℤ)) = Finset.range (p ^ k) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Polynomial.eval_C, Nat.cast_pow,
            and_iff_left_iff_imp]
          intro _; exact hdvd
        rw [hall, Finset.card_range]
      rw [densityConstant_eq_zero_of_not_admissible _ k hnotadm]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      have hcnt : countNat (Polynomial.C c) k N = 0 := by
        unfold countNat
        have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦ PowerFree k ((Polynomial.C c).eval (n : ℤ))) = ∅ := by
          ext n; simp [hpf]
        rw [hfilt]; simp
      rw [hcnt]; simp
  -- Main case: 1 ≤ f.natDegree
  have hdeg : 1 ≤ f.natDegree := by omega
  set d := f.natDegree
  have hdposR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdeg
  obtain ⟨D, hDpos, hD⟩ := rho_prime_pow_le_of_squarefree f hsqf
  have hprod := hasProd_localFactor f hsqf hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose finite prime cutoff M ≥ max(2, D, sup P₀, ⌈5 d / ε⌉ + 1)
  rw [HasProd] at hprod
  change Tendsto (fun s : Finset Nat.Primes ↦ ∏ b ∈ s, localFactor f k b) atTop
    (𝓝 (densityConstant f k)) at hprod
  rw [Metric.tendsto_atTop] at hprod
  obtain ⟨P₀, hP₀⟩ := hprod (ε / 5) (by linarith)
  let M : ℕ := max 2 (max D (max (P₀.sup Subtype.val) (Nat.ceil (5 * (d : ℝ) / ε) + 1)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMD : D ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMP₀ : P₀.sup Subtype.val ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMdε : Nat.ceil (5 * (d : ℝ) / ε) + 1 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let PM : Finset Nat.Primes :=
    ((Finset.Icc 1 M).filter Nat.Prime).attach.image fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
  have hP₀sub : P₀ ⊆ PM := by
    intro p hp
    have hpM : p.val ≤ M := le_trans (Finset.le_sup (f := Subtype.val) hp) hMP₀
    have hpIcc : p.val ∈ (Finset.Icc 1 M).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.prop.one_le, hpM⟩, p.prop⟩
    exact Finset.mem_image.mpr ⟨⟨p.val, hpIcc⟩, Finset.mem_attach _ _, rfl⟩
  have h2PM : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ PM := by
    have h2Icc : 2 ∈ (Finset.Icc 1 M).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hM2⟩, Nat.prime_two⟩
    exact Finset.mem_image.mpr ⟨⟨2, h2Icc⟩, Finset.mem_attach _ _, rfl⟩
  have hPM_mem_iff : ∀ p : Nat.Primes, p ∈ PM ↔ p.val ≤ M := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, _, hqp⟩
      have hqM : q ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have : p.val = q := congrArg Subtype.val hqp.symm
      omega
    · intro hpM
      have hpIcc : p.val ∈ (Finset.Icc 1 M).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.prop.one_le, hpM⟩, p.prop⟩
      exact Finset.mem_image.mpr ⟨⟨p.val, hpIcc⟩, Finset.mem_attach _ _, rfl⟩
  have hdist_prod : |∏ p ∈ PM, localFactor f k p - densityConstant f k| < ε / 5 := by
    simpa [Real.dist_eq] using hP₀ PM hP₀sub
  -- Step 2: CRT truncated density on PM
  have hcrt := Metric.tendsto_atTop.mp (crt_truncated_density_tendsto f k PM) (ε / 5) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hcrt
  -- Step 3: Large-prime tail bound with δ = ε / (5 * d) and η = ε / 5
  let δ : ℝ := ε / (5 * (d : ℝ))
  have hδpos : 0 < δ := by positivity
  have htail := large_prime_tail_eventually_lt habc f hf hsqf hdeg hδpos (by linarith : 0 < ε / 5)
  rw [Filter.eventually_atTop] at htail
  obtain ⟨N₂, hN₂⟩ := htail
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_N₁ : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_trans (le_max_right 1 _) hN)
  have hN_N₂ : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_trans (le_max_right 1 _) hN)
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let S := (Finset.Icc 1 N).filter fun n : ℕ ↦ PowerFree k (f.eval (n : ℤ))
  let SM := (Finset.Icc 1 N).filter fun n : ℕ ↦
    ∀ p ∈ PM, ¬ (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)
  have hSsub : S ⊆ SM := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun p _ ↦ hn.2 p.val p.prop⟩
  let Med := ((Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime).biUnion fun p ↦
    (Finset.Icc 1 N).filter fun n : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)
  let Big := (Finset.Icc 1 N).filter fun n : ℕ ↦
    f.eval (n : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ δ * (N : ℝ) < (p : ℝ) ∧ (p : ℤ) ^ 2 ∣ f.eval (n : ℤ)
  have hdiff_sub : SM \ S ⊆ Med ∪ Big := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    have hnSM := Finset.mem_filter.mp hn.1
    have hnotS : ¬ PowerFree k (f.eval (n : ℤ)) := fun hpf ↦
      hn.2 (Finset.mem_filter.mpr ⟨hnSM.1, hpf⟩)
    have hfn0 : f.eval (n : ℤ) ≠ 0 := by
      intro h0
      exact hnSM.2 ⟨2, Nat.prime_two⟩ h2PM (by simp [h0])
    unfold PowerFree at hnotS
    push Not at hnotS
    rcases hnotS with ⟨p, hp, hpkdvd⟩
    have hp_gt_M : M < p := by
      by_contra hle
      have hpM : p ≤ M := by omega
      exact hnSM.2 ⟨p, hp⟩ ((hPM_mem_iff ⟨p, hp⟩).mpr hpM) hpkdvd
    by_cases hbig : δ * (N : ℝ) < (p : ℝ)
    · apply Finset.mem_union_right
      rw [Finset.mem_filter]
      refine ⟨hnSM.1, hfn0, p, hp, hbig, (pow_dvd_pow (p : ℤ) hk).trans hpkdvd⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_M, ?_⟩, hp⟩,
        Finset.mem_filter.mpr ⟨hnSM.1, by simpa [Nat.cast_pow] using hpkdvd⟩⟩
      exact Nat.le_floor (le_of_not_gt hbig)
  -- Bound Med.card < (2 * ε / 5) * N
  have hMed_bd : (Med.card : ℝ) < (2 * ε / 5) * (N : ℝ) := by
    have hcard_le : Med.card ≤ ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card :=
      Finset.card_biUnion_le
    have hsum_le : (Med.card : ℝ) ≤
        ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
          (d : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2 + 1) := by
      calc (Med.card : ℝ)
          ≤ ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
              (((Finset.Icc 1 N).filter fun n : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
              (d : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2 + 1) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Ioc] at hp
            have hpr : p.Prime := hp.2
            have hpD : ¬ p ∣ D := by
              intro hdvd
              have hle := Nat.le_of_dvd hDpos hdvd
              omega
            have hrho_le : rho f (p ^ k) ≤ d := (hD p hpr hpD k (by omega)).2
            have hcnt := card_filter_dvd_Icc_le f (pow_pos hpr.pos k) N
            have hcntR : (((Finset.Icc 1 N).filter fun n : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) ≤
                (rho f (p ^ k) : ℝ) * (((N / p ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast hcnt
            have hdiv : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
              have h1 : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ k := by
                rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hpr.pos) k)]
                exact_mod_cast Nat.div_mul_le_self N (p ^ k)
              have h2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
                pow_le_pow_right₀ (Nat.one_le_cast.mpr hpr.one_le) hk
              exact le_trans h1 (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
                (pow_pos (Nat.cast_pos.mpr hpr.pos) 2) h2)
            calc (((Finset.Icc 1 N).filter fun n : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ)
                ≤ (rho f (p ^ k) : ℝ) * (((N / p ^ k : ℕ) : ℝ) + 1) := hcntR
              _ ≤ (d : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2 + 1) := by
                  apply mul_le_mul (Nat.cast_le.mpr hrho_le) (by linarith) (by positivity) (by positivity)
    have hsplit : ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
        (d : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2 + 1) =
        (d : ℝ) * (N : ℝ) * (∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ^ 2) +
        (d : ℝ) * (((Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      have h1 : ∀ p : ℕ, (d : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2 + 1) =
          (d : ℝ) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + (d : ℝ) := fun p ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit] at hsum_le
    have hinv_le : ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        (1 : ℝ) / (M : ℝ) := by
      calc ∑ p ∈ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Ioc M ⌊δ * (N : ℝ)⌋₊, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
        _ ≤ (1 : ℝ) / (M : ℝ) := sum_inv_sq_Ioc_le (by omega) _
    have hcard_le2 : (((Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤ δ * (N : ℝ) := by
      have h1 : ((Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime).card ≤ ⌊δ * (N : ℝ)⌋₊ := by
        calc ((Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).filter Nat.Prime).card
            ≤ (Finset.Ioc M ⌊δ * (N : ℝ)⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊δ * (N : ℝ)⌋₊ - M := Nat.card_Ioc M _
          _ ≤ ⌊δ * (N : ℝ)⌋₊ := Nat.sub_le _ _
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
    have hdM_lt : (d : ℝ) * (1 / (M : ℝ)) < ε / 5 := by
      have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [mul_one_div, div_lt_iff₀ hMposR]
      have h1 : 5 * (d : ℝ) / ε < (M : ℝ) := by
        have h2 : (Nat.ceil (5 * (d : ℝ) / ε) : ℝ) < (M : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (5 * (d : ℝ) / ε) < M)
        exact lt_of_le_of_lt (Nat.le_ceil _) h2
      have := (div_lt_iff₀ hε).mp h1
      linarith
    have hdδ_eq : (d : ℝ) * (δ * (N : ℝ)) = (ε / 5) * (N : ℝ) := by
      dsimp only [δ]; field_simp [ne_of_gt hdposR]
    calc (Med.card : ℝ)
        ≤ (d : ℝ) * (N : ℝ) * (1 / (M : ℝ)) + (d : ℝ) * (δ * (N : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ (d : ℝ) * (N : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hcard_le2 (le_of_lt hdposR)
          linarith
      _ = (d : ℝ) * (1 / (M : ℝ)) * (N : ℝ) + (ε / 5) * (N : ℝ) := by rw [hdδ_eq]; ring
      _ < (ε / 5) * (N : ℝ) + (ε / 5) * (N : ℝ) := by
          linarith [mul_lt_mul_of_pos_right hdM_lt hNposR]
      _ = (2 * ε / 5) * (N : ℝ) := by ring
  -- Combine all five pieces: 2ε/5 + ε/5 + ε/5 + ε/5 = ε
  have hBig_bd : (Big.card : ℝ) < (ε / 5) * (N : ℝ) := hN₂ N hN_N₂
  have hdiff_bd : ((SM.card : ℝ) - (S.card : ℝ)) / (N : ℝ) < 3 * ε / 5 := by
    have hcard_diff : SM.card - S.card ≤ Med.card + Big.card := by
      rw [← Finset.card_sdiff_of_subset hSsub]
      exact le_trans (Finset.card_le_card hdiff_sub) (Finset.card_union_le Med Big)
    have hSle : S.card ≤ SM.card := Finset.card_le_card hSsub
    have hdiffR : (SM.card : ℝ) - (S.card : ℝ) ≤ (Med.card : ℝ) + (Big.card : ℝ) := by
      have : ((SM.card - S.card : ℕ) : ℝ) ≤ (Med.card : ℝ) + (Big.card : ℝ) := by
        exact_mod_cast hcard_diff
      rwa [Nat.cast_sub hSle] at this
    rw [div_lt_iff₀ hNposR]
    linarith
  have hdist_crt : |(SM.card : ℝ) / (N : ℝ) - ∏ p ∈ PM, localFactor f k p| < ε / 5 := by
    simpa [Real.dist_eq, SM] using hN₁ N hN_N₁
  have hS_le_SM : (S.card : ℝ) / (N : ℝ) ≤ (SM.card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSsub)) (le_of_lt hNposR)
  have hdist_S_SM : |(S.card : ℝ) / (N : ℝ) - (SM.card : ℝ) / (N : ℝ)| < 3 * ε / 5 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hS_le_SM), neg_sub, ← sub_div]
    exact hdiff_bd
  rw [Real.dist_eq]
  have hS_eq : (countNat f k N : ℝ) = (S.card : ℝ) := rfl
  rw [hS_eq]
  have htri : |(S.card : ℝ) / (N : ℝ) - densityConstant f k| ≤
      |(S.card : ℝ) / (N : ℝ) - (SM.card : ℝ) / (N : ℝ)| +
      |(SM.card : ℝ) / (N : ℝ) - ∏ p ∈ PM, localFactor f k p| +
      |∏ p ∈ PM, localFactor f k p - densityConstant f k| := by
    have h1 := abs_sub_le ((S.card : ℝ) / (N : ℝ)) ((SM.card : ℝ) / (N : ℝ)) (densityConstant f k)
    have h2 := abs_sub_le ((SM.card : ℝ) / (N : ℝ)) (∏ p ∈ PM, localFactor f k p) (densityConstant f k)
    linarith
  linarith

/-- **Theorem 1b (Real-argument asymptotic form, matching `OAI.QuarticPowerFree.DensityStatement`):**
Under `ClassicalABCStatement`, for every nonzero squarefree `f ∈ ℤ[X]` and `k ≥ 2`,
`count f k X = densityConstant f k * X + o(X)` as `X → ∞`. -/
theorem granville_kfree_density_isLittleO (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (count f k X : ℝ) - densityConstant f k * X) =o[atTop] (fun X : ℝ ↦ X) := by
  have htend := granville_kfree_density_tendsto habc f hf hsqf hk
  have hfloor : Tendsto (fun X : ℝ ↦ ⌊X⌋₊) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨(b : ℝ), fun X hX ↦ Nat.le_floor hX⟩
  have hcomp : Tendsto (fun X : ℝ ↦ (countNat f k ⌊X⌋₊ : ℝ) / (⌊X⌋₊ : ℝ)) atTop
      (𝓝 (densityConstant f k)) := htend.comp hfloor
  have hratio : Tendsto (fun X : ℝ ↦ (⌊X⌋₊ : ℝ) / X) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (1 / ε + 1), fun X hX ↦ ?_⟩
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hX)
    have hle : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (le_of_lt hXpos)
    have hgt : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
    rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_one hXpos]; exact hle), neg_sub]
    have hdiff : 1 - (⌊X⌋₊ : ℝ) / X < 1 / X := by
      rw [one_sub_div (ne_of_gt hXpos)]
      exact div_lt_div_of_pos_right (by linarith) hXpos
    have h1X : 1 / X < ε := by
      rw [div_lt_iff₀ hXpos]
      have h1 : 1 / ε < X := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hX)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    linarith
  have hmul : Tendsto (fun X : ℝ ↦ (count f k X : ℝ) / X) atTop (𝓝 (densityConstant f k)) := by
    have hprod := hcomp.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hflpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)
    unfold count
    field_simp [ne_of_gt hflpos]
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto (fun X : ℝ ↦ (count f k X : ℝ) / X - densityConstant f k) atTop (𝓝 0) := by
      simpa [sub_self] using hmul.sub (tendsto_const_nhds (x := densityConstant f k))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    field_simp [ne_of_gt hX]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX h0
    linarith

/-- **Theorem 1c (Squarefree specialization `k = 2` using Mathlib's `Squarefree` predicate):**
Under `ClassicalABCStatement`, for every nonzero squarefree `f ∈ ℤ[X]`,
`lim_{N → ∞} (1 / N) #{1 ≤ n ≤ N : Squarefree (f.eval n)} = ∏_p (1 - ρ_f(p^2) / p^2)`. -/
theorem granville_squarefree_density_tendsto (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    Tendsto (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter fun n : ℕ ↦ Squarefree (f.eval (n : ℤ))).card : ℝ) / (N : ℝ)))
      atTop (𝓝 (densityConstant f 2)) := by
  have h := granville_kfree_density_tendsto habc f hf hsqf (k := 2) (by omega)
  refine h.congr fun N ↦ ?_
  unfold countNat
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦ PowerFree 2 (f.eval (n : ℤ))) =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦ Squarefree (f.eval (n : ℤ))) := by
    ext n
    simp only [Finset.mem_filter, powerFree_two_iff_squarefree]
  rw [hfilt]

/-- **Theorem 2 (Exact Infinitude `iff` Criterion for `k`-Free Polynomial Values):**
Under `ClassicalABCStatement`, for every nonzero squarefree `f ∈ ℤ[X]` and `k ≥ 2`,
`f(n)` is `k`-free for infinitely many `n : ℕ` if and only if no prime `k`-th power divides
every value of `f` (`LocallyAdmissible f k`, i.e., `∀ p prime, ρ_f(p^k) < p^k`). -/
theorem granville_kfree_infinite_iff (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    {k : ℕ} (hk : 2 ≤ k) :
    {n : ℕ | PowerFree k (f.eval (n : ℤ))}.Infinite ↔ LocallyAdmissible f k := by
  constructor
  · intro hinf
    by_contra hnot
    unfold LocallyAdmissible at hnot
    push Not at hnot
    rcases hnot with ⟨p, hp, hge⟩
    have heq : rho f (p ^ k) = p ^ k := le_antisymm (rho_le_modulus f (p ^ k)) hge
    have hall_mod : ∀ a < p ^ k, (p : ℤ) ^ k ∣ f.eval (a : ℤ) := by
      intro a ha
      have hfilt_eq : ((Finset.range (p ^ k)).filter fun x : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (x : ℤ)) =
          Finset.range (p ^ k) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; exact heq.ge)
      have hmem : a ∈ (Finset.range (p ^ k)).filter fun x : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ f.eval (x : ℤ) := by
        rw [hfilt_eq]; exact Finset.mem_range.mpr ha
      simpa [Nat.cast_pow] using (Finset.mem_filter.mp hmem).2
    have hemp : {n : ℕ | PowerFree k (f.eval (n : ℤ))} = ∅ := by
      ext n
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hpf
      have ha : n % p ^ k < p ^ k := Nat.mod_lt n (pow_pos hp.pos k)
      have hdiv_a := hall_mod (n % p ^ k) ha
      have hmod : n % p ^ k = (n % p ^ k) % p ^ k := (Nat.mod_mod n (p ^ k)).symm
      have hdiv_n : (p : ℤ) ^ k ∣ f.eval (n : ℤ) := by
        have hiff := eval_dvd_of_mod_eq f hmod
        simp only [Nat.cast_pow] at hiff
        exact hiff.mpr hdiv_a
      exact hpf p hp hdiv_n
    rw [hemp] at hinf
    exact hinf Set.finite_empty
  · intro hadm
    have hpos : 0 < densityConstant f k := (densityConstant_pos_iff f hsqf hk).mpr hadm
    have htend := granville_kfree_density_tendsto habc f hf hsqf hk
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let C : ℕ := hfin.toFinset.card
    have hcnt_le : ∀ N : ℕ, countNat f k N ≤ C := by
      intro N
      unfold countNat
      apply Finset.card_le_card
      intro n hn
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hn).2
    have htend0 : Tendsto (fun N : ℕ ↦ (countNat f k N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero'
      · filter_upwards with N; positivity
      · filter_upwards with N
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_le N)) (Nat.cast_nonneg N)
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have heq0 : densityConstant f k = 0 := tendsto_nhds_unique htend htend0
    linarith

/-- **Theorem 2b (Exact Squarefree Infinitude `iff` Criterion):**
Under `ClassicalABCStatement`, for every nonzero squarefree `f ∈ ℤ[X]`,
`f(n)` is squarefree for infinitely many `n : ℕ` if and only if `∀ p prime, ρ_f(p^2) < p^2`. -/
theorem granville_squarefree_infinite_iff (habc : ClassicalABCStatement)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    {n : ℕ | Squarefree (f.eval (n : ℤ))}.Infinite ↔
      ∀ p : ℕ, p.Prime → rho f (p ^ 2) < p ^ 2 := by
  have h := granville_kfree_infinite_iff habc f hf hsqf (k := 2) (by omega)
  have hset : {n : ℕ | Squarefree (f.eval (n : ℤ))} = {n : ℕ | PowerFree 2 (f.eval (n : ℤ))} := by
    ext n; simp [powerFree_two_iff_squarefree]
  rw [hset]
  exact h

end GranvilleSquarefree
