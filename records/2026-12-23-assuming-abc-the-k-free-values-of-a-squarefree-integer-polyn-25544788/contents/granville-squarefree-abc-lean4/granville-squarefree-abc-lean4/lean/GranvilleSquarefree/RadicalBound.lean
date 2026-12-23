import GranvilleSquarefree.Belyi

open Polynomial Filter
open scoped Classical

namespace GranvilleSquarefree

/-!
# Granville–Langevin Radical Lower Bound from `ClassicalABCStatement`

Using Polynomial Belyi's Theorem (`exists_belyi_poly`) and the Riemann–Hurwitz radical degree
formula (`belyi_radical_decomp`), we prove that under `ClassicalABCStatement`, for any nonzero
integer polynomial `F ∈ ℤ[X]` that is squarefree over `ℚ`, and any `ε > 0`,
there exists `c > 0` such that eventually for `n : ℕ`,
`c * n ^ (F.natDegree - 1 - ε) ≤ radical (F.eval n).natAbs`.
-/

private lemma natAbs_cast_real (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  have h : ((a.natAbs : ℕ) : ℤ) = |a| := (Int.abs_eq_natAbs a).symm
  rw [← Int.cast_natCast (R := ℝ), h, Int.cast_abs]

lemma int_poly_eventually_eval_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, p.eval (n : ℤ) ≠ 0 := by
  let M : ℕ := p.roots.toFinset.sup fun z : ℤ ↦ z.natAbs
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn h0
  have hmem : (n : ℤ) ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
  have hle : (n : ℤ).natAbs ≤ M := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hmem
  simp only [Int.natAbs_natCast] at hle
  omega

/-- Clear denominators of a rational polynomial `p ∈ ℚ[X]`: there exist `d > 0` and `q ∈ ℤ[X]`
with `q.map (Int.castRingHom ℚ) = C (d : ℚ) * p`. -/
lemma exists_int_poly_clearing_den (p : Polynomial ℚ) :
    ∃ (d : ℕ) (q : Polynomial ℤ), 0 < d ∧
      q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * p := by
  let d : ℕ := p.support.prod fun i ↦ (p.coeff i).den
  have hdpos : 0 < d := Finset.prod_pos fun i _ ↦ (p.coeff i).pos
  let q : Polynomial ℤ :=
    ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ))
  refine ⟨d, q, hdpos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [q]
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp only [Polynomial.coeff_monomial, ite_true, Int.coe_castRingHom, Int.cast_mul,
        Int.cast_natCast]
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem (fun j ↦ (p.coeff j).den) hi
      have hden0 : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
      have hmul : ((p.coeff i).den : ℚ) * ((d / (p.coeff i).den : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hrat : ((p.coeff i).num : ℚ) = p.coeff i * ((p.coeff i).den : ℚ) := by
        have h1 := congrArg (· * ((p.coeff i).den : ℚ)) (Rat.num_div_den (p.coeff i))
        rwa [div_mul_cancel₀ _ hden0] at h1
      rw [hrat, mul_assoc, hmul, mul_comm]
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hni; exact (hni hi).elim
  · have hpi : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hpi, mul_zero]
    have hsum0 : (∑ j ∈ p.support,
        (Polynomial.monomial j ((p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ))).coeff i) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]
    rw [hsum0, map_zero]

/-- Upper polynomial growth bound for `|(H.eval n).natAbs|` at natural inputs `n ≥ 1`. -/
lemma int_poly_eval_natAbs_le (H : Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((H.eval (n : ℤ)).natAbs : ℝ) ≤ C * (n : ℝ) ^ H.natDegree := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (H.natDegree + 1), ((H.coeff i).natAbs : ℝ)
  have hCpos : 0 < C := by
    have h0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (H.natDegree + 1), ((H.coeff i).natAbs : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    dsimp only [C]; linarith
  refine ⟨C, hCpos, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have heval : ((H.eval (n : ℤ) : ℤ) : ℝ) =
      ∑ i ∈ Finset.range (H.natDegree + 1), (H.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [H.eval_eq_sum_range]
    push_cast
    rfl
  rw [natAbs_cast_real, heval]
  calc |∑ i ∈ Finset.range (H.natDegree + 1), (H.coeff i : ℝ) * (n : ℝ) ^ i|
      ≤ ∑ i ∈ Finset.range (H.natDegree + 1), |(H.coeff i : ℝ) * (n : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (H.natDegree + 1), ((H.coeff i).natAbs : ℝ) * (n : ℝ) ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_pow, ← natAbs_cast_real, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ ∑ i ∈ Finset.range (H.natDegree + 1), ((H.coeff i).natAbs : ℝ) * (n : ℝ) ^ H.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        have hile : i ≤ H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hile) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (H.natDegree + 1), ((H.coeff i).natAbs : ℝ)) * (n : ℝ) ^ H.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ C * (n : ℝ) ^ H.natDegree := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg n) _)
        dsimp only [C]; linarith

/-- Lower polynomial growth bound: for `A ∈ ℤ[X]` of degree `M ≥ 1`, eventually
`(1 / 2) * n ^ M ≤ |(A.eval n).natAbs|`. -/
lemma int_poly_eval_natAbs_ge {A : Polynomial ℤ} (hM : 1 ≤ A.natDegree) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ A.natDegree ≤ ((A.eval (n : ℤ)).natAbs : ℝ) := by
  have hAne : A ≠ 0 := by intro h0; rw [h0] at hM; simp at hM
  set M := A.natDegree
  have hlc_ne : A.coeff M ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAne
  have hlc_ge1 : (1 : ℝ) ≤ ((A.coeff M).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hlc_ne
  let S : ℝ := ∑ i ∈ Finset.range M, ((A.coeff i).natAbs : ℝ)
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil (2 * S) + 1))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hnS : 2 * S ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 * S) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have heval : ((A.eval (n : ℤ) : ℤ) : ℝ) =
      (A.coeff M : ℝ) * (n : ℝ) ^ M + ∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [A.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    push_cast
    rfl
  have htail : |∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i| ≤ S * (n : ℝ) ^ (M - 1) := by
    calc |∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range M, |(A.coeff i : ℝ) * (n : ℝ) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range M, ((A.coeff i).natAbs : ℝ) * (n : ℝ) ^ i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_pow, ← natAbs_cast_real, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ ∑ i ∈ Finset.range M, ((A.coeff i).natAbs : ℝ) * (n : ℝ) ^ (M - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hile : i ≤ M - 1 := by
            have := Finset.mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1R hile) (Nat.cast_nonneg _)
      _ = S * (n : ℝ) ^ (M - 1) := by rw [Finset.sum_mul]
  have hlead : (n : ℝ) ^ M ≤ |(A.coeff M : ℝ) * (n : ℝ) ^ M| := by
    rw [abs_mul, abs_pow, ← natAbs_cast_real, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) ^ M = 1 * (n : ℝ) ^ M := (one_mul _).symm
      _ ≤ ((A.coeff M).natAbs : ℝ) * (n : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right hlc_ge1 (pow_nonneg (Nat.cast_nonneg n) _)
  have htail2 : S * (n : ℝ) ^ (M - 1) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ M := by
    have hpow : (n : ℝ) ^ M = (n : ℝ) * (n : ℝ) ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hhalf : S ≤ (1 / 2 : ℝ) * (n : ℝ) := by linarith
    calc S * (n : ℝ) ^ (M - 1)
        ≤ ((1 / 2 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (M - 1) :=
          mul_le_mul_of_nonneg_right hhalf (pow_nonneg (Nat.cast_nonneg n) _)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (M - 1)) := by ring
  rw [natAbs_cast_real, heval]
  have htri : |(A.coeff M : ℝ) * (n : ℝ) ^ M| -
      |∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i| ≤
      |(A.coeff M : ℝ) * (n : ℝ) ^ M + ∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i| := by
    have := abs_sub_abs_le_abs_sub ((A.coeff M : ℝ) * (n : ℝ) ^ M)
      (-(∑ i ∈ Finset.range M, (A.coeff i : ℝ) * (n : ℝ) ^ i))
    simpa [sub_neg_eq_add, abs_neg] using this
  linarith

/-- **Granville–Langevin Radical Lower Bound (from `ClassicalABCStatement`):**
For any nonzero polynomial `F ∈ ℤ[X]` that is squarefree over `ℚ`, and
any `ε > 0`, there exists `c > 0` such that eventually for `n : ℕ`,
`c * n ^ (F.natDegree - 1 - ε) ≤ radical (F.eval n).natAbs`. -/
theorem granville_radical_lower_bound (habc : ClassicalABCStatement)
    (F : Polynomial ℤ) (hFne : F ≠ 0)
    (hFsqf : Squarefree (F.map (Int.castRingHom ℚ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((F.natDegree : ℝ) - 1 - ε) ≤
        (radical (F.eval (n : ℤ)).natAbs : ℝ) := by
  let Fq : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  have hFqne : Fq ≠ 0 := by
    intro h0
    exact hFne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa [Fq] using h0))
  have hFqdeg : Fq.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  set D := F.natDegree
  -- Step 1: Apply Polynomial Belyi's theorem to the roots of F in AlgebraicClosure ℚ
  let S : Finset (AlgebraicClosure ℚ) :=
    (Fq.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset
  obtain ⟨P, hM1, hPS, hPcrit⟩ := exists_belyi_poly S
  set M := P.natDegree
  have hFroots : ∀ α : AlgebraicClosure ℚ, Polynomial.aeval α Fq = 0 →
      Polynomial.aeval α P = 0 ∨ Polynomial.aeval α P = 1 := by
    intro α hα
    apply hPS α
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hFqne), Polynomial.IsRoot]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hα
    exact hα
  -- Step 2: Riemann–Hurwitz radical decomposition
  obtain ⟨R, H, S_poly, hRne, hRdeg, hRFH, hPQS⟩ :=
    belyi_radical_decomp hM1 hPcrit hFqne hFsqf hFroots
  have hHne : H ≠ 0 := by intro h0; rw [h0, mul_zero] at hRFH; exact hRne hRFH
  have hHdeg_add : D + H.natDegree = M + 1 := by
    have h1 := congrArg Polynomial.natDegree hRFH
    rw [hRdeg, Polynomial.natDegree_mul hFqne hHne, hFqdeg] at h1
    exact h1.symm
  -- Step 3: Clear denominators to ℤ[X]
  obtain ⟨L, A, hLpos, hAmap⟩ := exists_int_poly_clearing_den P
  obtain ⟨dH, Hz, hdHpos, hHmap⟩ := exists_int_poly_clearing_den H
  obtain ⟨dS, Sz, hdSpos, hSmap⟩ := exists_int_poly_clearing_den S_poly
  let B : Polynomial ℤ := Polynomial.C (L : ℤ) - A
  let Rz : Polynomial ℤ := F * Hz
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdH0 : (dH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHzne : Hz ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hHmap
    have h1 : Polynomial.C (dH : ℚ) * H = 0 := hHmap.symm
    rcases mul_eq_zero.mp h1 with hC | hH0
    · exact hdH0 (Polynomial.C_eq_zero.mp hC)
    · exact hHne hH0
  have hAdeg : A.natDegree = M := by
    have h1 := congrArg Polynomial.natDegree hAmap
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul hL0] at h1
    exact h1
  have hHzdeg : Hz.natDegree = H.natDegree := by
    have h1 := congrArg Polynomial.natDegree hHmap
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul hdH0] at h1
    exact h1
  have hBmap : B.map (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * (1 - P) := by
    dsimp only [B]
    rw [Polynomial.map_sub, Polynomial.map_C, hAmap]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    ring
  have hRzmap : Rz.map (Int.castRingHom ℚ) = Polynomial.C (dH : ℚ) * R := by
    dsimp only [Rz]
    rw [Polynomial.map_mul, hHmap, hRFH]
    change Fq * (Polynomial.C (dH : ℚ) * H) = Polynomial.C (dH : ℚ) * (Fq * H)
    ring
  -- Integer polynomial identity: (dH^(2M)) * (A * B * Sz) = (L^2 * dS) * Rz^(2M)
  have hint_id : Polynomial.C ((dH ^ (2 * M) : ℕ) : ℤ) * (A * B * Sz) =
      Polynomial.C ((L ^ 2 * dS : ℕ) : ℤ) * Rz ^ (2 * M) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast, hAmap, hBmap, hSmap, hRzmap]
    have h1 : (Polynomial.C (dH : ℚ) * R) ^ (2 * M) =
        Polynomial.C ((dH ^ (2 * M) : ℕ) : ℚ) * R ^ (2 * M) := by
      rw [mul_pow, ← map_pow]; push_cast; rfl
    rw [h1, ← hPQS]
    have hC : Polynomial.C ((L ^ 2 * dS : ℕ) : ℚ) =
        Polynomial.C (L : ℚ) * Polynomial.C (L : ℚ) * Polynomial.C (dS : ℚ) := by
      push_cast; simp [sq]
    rw [hC]
    ring
  -- Step 4: Choose δ = ε / M > 0 and apply abc_int_add_eq_const
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := ε / (M : ℝ)
  have hδpos : 0 < δ := div_pos hε hMposR
  obtain ⟨K, hKpos, hK⟩ := abc_int_add_eq_const habc hδpos
  obtain ⟨CH, hCHpos, hCH⟩ := int_poly_eval_natAbs_le Hz
  let C0 : ℕ := L ^ 3 * dS
  have hC0pos : 0 < C0 := by positivity
  let Den : ℝ := (L : ℝ) * K * ((C0 : ℝ) * CH) ^ (1 + δ)
  have hDenpos : 0 < Den := by positivity
  let c : ℝ := ((1 / 2 : ℝ) / Den) ^ ((1 + δ)⁻¹)
  have hcpos : 0 < c := Real.rpow_pos_of_pos (div_pos (by norm_num) hDenpos) _
  refine ⟨c, hcpos, ?_⟩
  have hAge := int_poly_eval_natAbs_ge (A := A) (by omega : 1 ≤ A.natDegree)
  rw [hAdeg] at hAge
  have hbig : ∀ᶠ n : ℕ in Filter.atTop, L < (A.eval (n : ℤ)).natAbs := by
    filter_upwards [hAge, Filter.eventually_ge_atTop (2 * L + 2)] with n hn h2L
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ M := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ M := pow_le_pow_right₀ hn1 hM1
    have hLlt : (L : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ M := by
      have : (2 * L + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2L
      linarith
    exact_mod_cast lt_of_lt_of_le hLlt hn
  have hFev := int_poly_eventually_eval_ne_zero hFne
  have hHzev := int_poly_eventually_eval_ne_zero hHzne
  filter_upwards [hAge, hbig, hFev, hHzev, Filter.eventually_ge_atTop 1] with
    n hAn hLltA hFn0 hHzn0 hn1
  have hnRpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnRge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hABsum : A.eval (n : ℤ) + B.eval (n : ℤ) = (L : ℤ) := by
    dsimp only [B]; simp
  have habc_n := hK L (A.eval (n : ℤ)) (B.eval (n : ℤ)) hLpos hABsum hLltA
  have hdvd_n : L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs ∣
      C0 * ((F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) ^ (2 * M) := by
    have hev := congrArg (fun p : Polynomial ℤ ↦ p.eval (n : ℤ)) hint_id
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at hev
    have hnat := congrArg Int.natAbs hev
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Rz, Polynomial.eval_mul] at hnat
    have hmulL : (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) *
        (dH ^ (2 * M) * (Sz.eval (n : ℤ)).natAbs) =
        C0 * ((F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) ^ (2 * M) := by
      dsimp only [C0]
      calc (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) *
            (dH ^ (2 * M) * (Sz.eval (n : ℤ)).natAbs)
          = L * (dH ^ (2 * M) * ((A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs *
              (Sz.eval (n : ℤ)).natAbs)) := by ring
        _ = L * (L ^ 2 * dS * ((F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) ^ (2 * M)) := by
              rw [hnat]
        _ = L ^ 3 * dS * ((F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) ^ (2 * M) := by ring
    exact ⟨dH ^ (2 * M) * (Sz.eval (n : ℤ)).natAbs, hmulL.symm⟩
  have hF_ne : (F.eval (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hFn0
  have hHz_ne : (Hz.eval (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hHzn0
  have hFHz_ne : (F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs ≠ 0 :=
    mul_ne_zero hF_ne hHz_ne
  have hrad_bd : radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) ≤
      C0 * radical (F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs := by
    calc radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs)
        ≤ C0 * radical ((F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) :=
          radical_le_mul_of_dvd_mul_pow hFHz_ne (by omega) hdvd_n
      _ ≤ C0 * (radical (F.eval (n : ℤ)).natAbs * radical (Hz.eval (n : ℤ)).natAbs) :=
          Nat.mul_le_mul_left C0 (radical_mul_le _ _)
      _ ≤ C0 * (radical (F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs) :=
          Nat.mul_le_mul_left C0 (Nat.mul_le_mul_left _ (radical_le_self hHz_ne))
      _ = C0 * radical (F.eval (n : ℤ)).natAbs * (Hz.eval (n : ℤ)).natAbs := by ring
  have hrad_real : (radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) : ℝ) ≤
      ((C0 : ℝ) * CH) * (radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree := by
    have h1 : (radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) : ℝ) ≤
        (C0 : ℝ) * (radical (F.eval (n : ℤ)).natAbs : ℝ) * ((Hz.eval (n : ℤ)).natAbs : ℝ) := by
      exact_mod_cast hrad_bd
    have h2 := hCH n hn1
    rw [hHzdeg] at h2
    calc (radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) : ℝ)
        ≤ (C0 : ℝ) * (radical (F.eval (n : ℤ)).natAbs : ℝ) * (CH * (n : ℝ) ^ H.natDegree) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((C0 : ℝ) * CH) * (radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree := by ring
  have hstep1 : (1 / 2 : ℝ) * (n : ℝ) ^ M ≤
      Den * ((radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree) ^ (1 + δ) := by
    have hpow_le : (radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) : ℝ) ^ (1 + δ) ≤
        (((C0 : ℝ) * CH) * ((radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree)) ^ (1 + δ) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
      · simpa [mul_assoc] using hrad_real
      · linarith
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow_le
    calc (1 / 2 : ℝ) * (n : ℝ) ^ M
        ≤ ((A.eval (n : ℤ)).natAbs : ℝ) := hAn
      _ ≤ max ((A.eval (n : ℤ)).natAbs : ℝ) ((B.eval (n : ℤ)).natAbs : ℝ) := le_max_left _ _
      _ ≤ (L : ℝ) * K * (radical (L * (A.eval (n : ℤ)).natAbs * (B.eval (n : ℤ)).natAbs) : ℝ) ^ (1 + δ) :=
          habc_n
      _ ≤ (L : ℝ) * K * (((C0 : ℝ) * CH) ^ (1 + δ) *
            ((radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree) ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Den * ((radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree) ^ (1 + δ) := by
          dsimp only [Den]; ring
  have h1dpos : (0 : ℝ) < 1 + δ := by linarith
  have hstep2 : ((1 / 2 : ℝ) / Den) * (n : ℝ) ^ M ≤
      ((radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree) ^ (1 + δ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDenpos]
    linarith
  have hstep3 : c * ((n : ℝ) ^ M) ^ ((1 + δ)⁻¹) ≤
      (radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ H.natDegree := by
    have hpow := Real.rpow_le_rpow (by positivity) hstep2 (inv_nonneg.mpr (le_of_lt h1dpos))
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt h1dpos), Real.rpow_one] at hpow
    exact hpow
  have hrad_ge : c * (n : ℝ) ^ ((M : ℝ) / (1 + δ) - (H.natDegree : ℝ)) ≤
      (radical (F.eval (n : ℤ)).natAbs : ℝ) := by
    have hnpowM : ((n : ℝ) ^ M) ^ ((1 + δ)⁻¹) = (n : ℝ) ^ ((M : ℝ) / (1 + δ)) := by
      rw [← Real.rpow_natCast (n : ℝ) M, ← Real.rpow_mul (le_of_lt hnRpos), div_eq_mul_inv]
    have hnpowH : (n : ℝ) ^ H.natDegree = (n : ℝ) ^ (H.natDegree : ℝ) :=
      (Real.rpow_natCast (n : ℝ) H.natDegree).symm
    rw [hnpowM, hnpowH] at hstep3
    have hmul : c * (n : ℝ) ^ ((M : ℝ) / (1 + δ) - (H.natDegree : ℝ)) * (n : ℝ) ^ (H.natDegree : ℝ) ≤
        (radical (F.eval (n : ℤ)).natAbs : ℝ) * (n : ℝ) ^ (H.natDegree : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnRpos, sub_add_cancel]
      exact hstep3
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hnRpos _)
  have hexp : (D : ℝ) - 1 - ε ≤ (M : ℝ) / (1 + δ) - (H.natDegree : ℝ) := by
    have hDH : (D : ℝ) + (H.natDegree : ℝ) = (M : ℝ) + 1 := by exact_mod_cast hHdeg_add
    have hδM : δ * (M : ℝ) = ε := div_mul_cancel₀ ε (ne_of_gt hMposR)
    have hfrac : (M : ℝ) - (M : ℝ) / (1 + δ) = ε / (1 + δ) := by
      field_simp [ne_of_gt h1dpos]
      linarith
    have hεle : ε / (1 + δ) ≤ ε := by
      rw [div_le_iff₀ h1dpos]
      nlinarith
    linarith
  calc c * (n : ℝ) ^ ((D : ℝ) - 1 - ε)
      ≤ c * (n : ℝ) ^ ((M : ℝ) / (1 + δ) - (H.natDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnRge1 hexp) (le_of_lt hcpos)
    _ ≤ (radical (F.eval (n : ℤ)).natAbs : ℝ) := hrad_ge

end GranvilleSquarefree
