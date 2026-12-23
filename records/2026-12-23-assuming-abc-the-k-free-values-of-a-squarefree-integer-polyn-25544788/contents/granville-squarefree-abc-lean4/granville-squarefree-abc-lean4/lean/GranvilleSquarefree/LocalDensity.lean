import GranvilleSquarefree.RadicalBound

open Polynomial Filter
open scoped Classical Topology

namespace GranvilleSquarefree

/-!
# Hensel Lifting, Local Root Counts, CRT Truncated Density, and Euler Product Convergence

We establish the unconditional local arithmetic backbone of Granville's theorem:
1. First-order Taylor expansion for integer polynomials and Bézout identity for squarefree `f ∈ ℤ[X]`.
2. Hensel lifting: for every prime `p ∤ D` and every `k ≥ 1`, `ρ_f(p^k) = ρ_f(p) ≤ deg(f)`.
3. Convergence of the Euler product `∏_p (1 - ρ_f(p^k) / p^k)` for all `k ≥ 2`, together with the
   exact positivity equivalence `0 < densityConstant f k ↔ LocallyAdmissible f k`.
4. Periodic block counting and Chinese Remainder Theorem truncated density on finite prime sets.
-/

/-! ### Part 1: First-order Taylor expansion and Bézout identity -/

private lemma pow_taylor_dvd (a h : ℤ) :
    ∀ n : ℕ, h ^ 2 ∣ (a + h) ^ n - a ^ n - h * ((n : ℤ) * a ^ (n - 1))
  | 0 => by simp
  | 1 => by simp
  | n + 1 => by
      have ih := pow_taylor_dvd a h n
      have hid : (a + h) ^ (n + 1) - a ^ (n + 1) - h * (((n + 1 : ℕ) : ℤ) * a ^ n) =
          (a + h) * ((a + h) ^ n - a ^ n - h * ((n : ℤ) * a ^ (n - 1))) +
            h ^ 2 * ((n : ℤ) * a ^ (n - 1)) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
      simp only [Nat.add_sub_cancel]
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

lemma int_poly_taylor_dvd (f : Polynomial ℤ) (a h : ℤ) :
    h ^ 2 ∣ f.eval (a + h) - f.eval a - h * f.derivative.eval a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsplit : (p + q).eval (a + h) - (p + q).eval a - h * (p + q).derivative.eval a =
        (p.eval (a + h) - p.eval a - h * p.derivative.eval a) +
        (q.eval (a + h) - q.eval a - h * q.derivative.eval a) := by
      simp only [Polynomial.eval_add, Polynomial.derivative_add]; ring
    rw [hsplit]
    exact dvd_add hp hq
  | monomial n c =>
    rw [Polynomial.derivative_monomial]
    simp only [Polynomial.eval_monomial]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hid : c * (a + h) ^ (m + 1) - c * a ^ (m + 1) - h * (c * ↑(m + 1) * a ^ m) =
          c * ((a + h) ^ (m + 1) - a ^ (m + 1) - h * (((m + 1 : ℕ) : ℤ) * a ^ m)) := by
        ring
      rw [hid]
      exact dvd_mul_of_dvd_right (pow_taylor_dvd a h (m + 1)) c

lemma exists_bezout_of_squarefree (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ (D : ℕ) (U V : Polynomial ℤ), 0 < D ∧ U * f + V * f.derivative = Polynomial.C (D : ℤ) := by
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hsep : fq.Separable := PerfectField.separable_iff_squarefree.mpr hsqf
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨du, U, hdu, hU⟩ := exists_int_poly_clearing_den u
  obtain ⟨dv, V, hdv, hV⟩ := exists_int_poly_clearing_den v
  refine ⟨du * dv, Polynomial.C (dv : ℤ) * U, Polynomial.C (du : ℤ) * V, mul_pos hdu hdv, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_natCast, hU, hV, ← Polynomial.derivative_map]
  have h1 : Polynomial.C (dv : ℚ) * (Polynomial.C (du : ℚ) * u) * fq +
      Polynomial.C (du : ℚ) * (Polynomial.C (dv : ℚ) * v) * fq.derivative =
      Polynomial.C ((du * dv : ℕ) : ℚ) * (u * fq + v * fq.derivative) := by
    have hC : Polynomial.C ((du * dv : ℕ) : ℚ) = Polynomial.C (du : ℚ) * Polynomial.C (dv : ℚ) := by
      push_cast; rw [map_mul]
    rw [hC]; ring
  change Polynomial.C (dv : ℚ) * (Polynomial.C (du : ℚ) * u) * fq +
      Polynomial.C (du : ℚ) * (Polynomial.C (dv : ℚ) * v) * fq.derivative =
      Polynomial.C ((du * dv : ℕ) : ℚ)
  rw [h1, huv, mul_one]

/-! ### Part 2: Hensel lifting and local root count bound -/

lemma rho_le_modulus (f : Polynomial ℤ) (q : ℕ) : rho f q ≤ q := by
  unfold rho
  calc ((Finset.range q).filter fun a : ℕ ↦ (q : ℤ) ∣ f.eval (a : ℤ)).card
      ≤ (Finset.range q).card := Finset.card_filter_le _ _
    _ = q := Finset.card_range q

lemma eval_dvd_of_mod_eq (f : Polynomial ℤ) {q a b : ℕ} (hmod : a % q = b % q) :
    ((q : ℤ) ∣ f.eval (a : ℤ)) ↔ ((q : ℤ) ∣ f.eval (b : ℤ)) := by
  have hsub : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    refine ⟨(a / q : ℤ) - (b / q : ℤ), ?_⟩
    have ha := Nat.div_add_mod a q
    have hb := Nat.div_add_mod b q
    have haZ : (q : ℤ) * (a / q : ℤ) + (a % q : ℤ) = (a : ℤ) := by exact_mod_cast ha
    have hbZ : (q : ℤ) * (b / q : ℤ) + (b % q : ℤ) = (b : ℤ) := by exact_mod_cast hb
    have hmodZ : (a % q : ℤ) = (b % q : ℤ) := by exact_mod_cast hmod
    linarith
  have hfev : (q : ℤ) ∣ f.eval (a : ℤ) - f.eval (b : ℤ) :=
    hsub.trans (Polynomial.sub_dvd_eval_sub (a : ℤ) (b : ℤ) f)
  constructor
  · intro ha
    have : f.eval (b : ℤ) = f.eval (a : ℤ) - (f.eval (a : ℤ) - f.eval (b : ℤ)) := by ring
    rw [this]; exact dvd_sub ha hfev
  · intro hb
    have : f.eval (a : ℤ) = f.eval (b : ℤ) + (f.eval (a : ℤ) - f.eval (b : ℤ)) := by ring
    rw [this]; exact dvd_add hb hfev

private lemma eval_map_zmod (f : Polynomial ℤ) (p a : ℕ) :
    (f.map (Int.castRingHom (ZMod p))).eval (a : ZMod p) = ((f.eval (a : ℤ) : ℤ) : ZMod p) := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Int.cast_add, hg, hh]
  | monomial n c =>
    simp [Polynomial.map_monomial]

lemma rho_prime_le_natDegree (f U V : Polynomial ℤ) {D p : ℕ}
    (hbez : U * f + V * f.derivative = Polynomial.C (D : ℤ))
    (hp : p.Prime) (hpD : ¬ p ∣ D) :
    rho f p ≤ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
  have hfp_ne : fp ≠ 0 := by
    intro h0
    have hfp'_zero : fp.derivative = 0 := by rw [h0, Polynomial.derivative_zero]
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast, ← Polynomial.derivative_map] at hmap
    change U.map (Int.castRingHom (ZMod p)) * fp +
      V.map (Int.castRingHom (ZMod p)) * fp.derivative = Polynomial.C (D : ZMod p) at hmap
    rw [h0, Polynomial.derivative_zero, mul_zero, mul_zero, add_zero] at hmap
    have hD0 : (D : ZMod p) = 0 := by
      have := congrArg (fun g : Polynomial (ZMod p) ↦ g.coeff 0) hmap.symm
      simpa using this
    exact hpD ((ZMod.natCast_eq_zero_iff D p).mp hD0)
  let S := (Finset.range p).filter fun a : ℕ ↦ (p : ℤ) ∣ f.eval (a : ℤ)
  have hcard : S.card ≤ fp.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun a : ℕ ↦ (a : ZMod p))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne, Polynomial.IsRoot]
      rw [show fp.eval (a : ZMod p) = ((f.eval (a : ℤ) : ℤ) : ZMod p) from eval_map_zmod f p a]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval (a : ℤ)) p).mpr ha.2
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : (a : ZMod p).val = (b : ZMod p).val := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1
      exact h1
  calc rho f p = S.card := rfl
    _ ≤ fp.roots.toFinset.card := hcard
    _ ≤ fp.roots.card := Multiset.toFinset_card_le fp.roots
    _ ≤ fp.natDegree := Polynomial.card_roots' fp
    _ ≤ f.natDegree := Polynomial.natDegree_map_le

lemma rho_prime_pow_succ_eq (f U V : Polynomial ℤ) {D p m : ℕ}
    (hbez : U * f + V * f.derivative = Polynomial.C (D : ℤ))
    (hp : p.Prime) (hpD : ¬ p ∣ D) (hm : 1 ≤ m) :
    rho f (p ^ (m + 1)) = rho f (p ^ m) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hpm_pos : 0 < p ^ m := pow_pos hp_pos m
  let S_hi := (Finset.range (p ^ (m + 1))).filter fun b : ℕ ↦
    ((p ^ (m + 1) : ℕ) : ℤ) ∣ f.eval (b : ℤ)
  let S_lo := (Finset.range (p ^ m)).filter fun a : ℕ ↦
    ((p ^ m : ℕ) : ℤ) ∣ f.eval (a : ℤ)
  have hlift : ∀ a ∈ S_lo, ∃! t : ℕ, t < p ∧
      (p : ℤ) ^ (m + 1) ∣ f.eval ((a + t * p ^ m : ℕ) : ℤ) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have ha_dvd : (p : ℤ) ^ m ∣ f.eval (a : ℤ) := by simpa [Nat.cast_pow] using ha'.2
    rcases ha_dvd with ⟨q, hfa⟩
    have hp_dvd_fa : (p : ℤ) ∣ f.eval (a : ℤ) := by
      have h1 : (p : ℤ) ∣ (p : ℤ) ^ m := by
        have := pow_dvd_pow (p : ℤ) hm
        rwa [pow_one] at this
      exact h1.trans ⟨q, hfa⟩
    have hndvd_f' : ¬ (p : ℤ) ∣ f.derivative.eval (a : ℤ) := by
      intro hdiv
      have hev := congrArg (fun g : Polynomial ℤ ↦ g.eval (a : ℤ)) hbez
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
      have hpD_int : (p : ℤ) ∣ (D : ℤ) := by
        rw [← hev]
        exact dvd_add (dvd_mul_of_dvd_right hp_dvd_fa _) (dvd_mul_of_dvd_right hdiv _)
      exact hpD (Int.ofNat_dvd.mp hpD_int)
    let fp_a : ℤ := f.derivative.eval (a : ℤ)
    have hf'ne : (fp_a : ZMod p) ≠ 0 := by
      intro h0
      exact hndvd_f' ((ZMod.intCast_zmod_eq_zero_iff_dvd fp_a p).mp h0)
    have hiff : ∀ t : ℕ, (p : ℤ) ^ (m + 1) ∣ f.eval ((a + t * p ^ m : ℕ) : ℤ) ↔
        (q : ZMod p) + (t : ZMod p) * (fp_a : ZMod p) = 0 := by
      intro t
      have htay := int_poly_taylor_dvd f (a : ℤ) ((t : ℤ) * (p : ℤ) ^ m)
      have hsq : (p : ℤ) ^ (m + 1) ∣ ((t : ℤ) * (p : ℤ) ^ m) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega : m + 1 ≤ m * 2)) _
      have hdvd_rem : (p : ℤ) ^ (m + 1) ∣
          f.eval ((a + t * p ^ m : ℕ) : ℤ) - f.eval (a : ℤ) -
            ((t : ℤ) * (p : ℤ) ^ m) * fp_a := by
        have hcast : ((a + t * p ^ m : ℕ) : ℤ) = (a : ℤ) + (t : ℤ) * (p : ℤ) ^ m := by push_cast; rfl
        rw [hcast]
        exact hsq.trans htay
      have hiff1 : (p : ℤ) ^ (m + 1) ∣ f.eval ((a + t * p ^ m : ℕ) : ℤ) ↔
          (p : ℤ) ^ (m + 1) ∣ f.eval (a : ℤ) + ((t : ℤ) * (p : ℤ) ^ m) * fp_a := by
        constructor
        · intro h1
          have h2 : f.eval (a : ℤ) + ((t : ℤ) * (p : ℤ) ^ m) * fp_a =
              f.eval ((a + t * p ^ m : ℕ) : ℤ) -
                (f.eval ((a + t * p ^ m : ℕ) : ℤ) - f.eval (a : ℤ) -
                  ((t : ℤ) * (p : ℤ) ^ m) * fp_a) := by ring
          rw [h2]; exact dvd_sub h1 hdvd_rem
        · intro h1
          have h2 : f.eval ((a + t * p ^ m : ℕ) : ℤ) =
              (f.eval (a : ℤ) + ((t : ℤ) * (p : ℤ) ^ m) * fp_a) +
                (f.eval ((a + t * p ^ m : ℕ) : ℤ) - f.eval (a : ℤ) -
                  ((t : ℤ) * (p : ℤ) ^ m) * fp_a) := by ring
          rw [h2]; exact dvd_add h1 hdvd_rem
      rw [hiff1, hfa]
      have hfac : (p : ℤ) ^ m * q + (t : ℤ) * (p : ℤ) ^ m * fp_a =
          (p : ℤ) ^ m * (q + (t : ℤ) * fp_a) := by ring
      rw [hfac, pow_succ]
      have hpm0 : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)
      rw [mul_dvd_mul_iff_left hpm0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rfl
    let t0 : ZMod p := -(q : ZMod p) * (fp_a : ZMod p)⁻¹
    refine ⟨t0.val, ⟨ZMod.val_lt t0, (hiff t0.val).mpr ?_⟩, ?_⟩
    · rw [ZMod.natCast_zmod_val]
      dsimp only [t0]
      rw [mul_assoc, inv_mul_cancel₀ hf'ne, mul_one, add_neg_cancel]
    · intro t ⟨htlt, htdvd⟩
      have htz : (q : ZMod p) + (t : ZMod p) * (fp_a : ZMod p) = 0 :=
        (hiff t).mp htdvd
      have hteq : (t : ZMod p) = t0 := by
        dsimp only [t0]
        have h1 : (t : ZMod p) * (fp_a : ZMod p) = -(q : ZMod p) :=
          eq_neg_of_add_eq_zero_right htz
        calc (t : ZMod p)
            = (t : ZMod p) * ((fp_a : ZMod p) * (fp_a : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hf'ne, mul_one]
          _ = ((t : ZMod p) * (fp_a : ZMod p)) * (fp_a : ZMod p)⁻¹ := by ring
          _ = -(q : ZMod p) * (fp_a : ZMod p)⁻¹ := by rw [h1]
      rw [← ZMod.val_natCast_of_lt htlt, hteq]
  have hS_hi_eq : rho f (p ^ (m + 1)) = S_hi.card := by
    unfold rho S_hi; congr 1
  have hS_lo_eq : rho f (p ^ m) = S_lo.card := by
    unfold rho S_lo; congr 1
  rw [hS_hi_eq, hS_lo_eq]
  symm
  apply Finset.card_bij (fun a (ha : a ∈ S_lo) ↦ a + (hlift a ha).choose * p ^ m)
  · intro a ha
    have hspec := (hlift a ha).choose_spec.1
    have ha_lt : a < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : (hlift a ha).choose + 1 ≤ p := hspec.1
      have h2 : a + (hlift a ha).choose * p ^ m < ((hlift a ha).choose + 1) * p ^ m := by
        rw [add_mul, one_mul]; omega
      calc a + (hlift a ha).choose * p ^ m
          < ((hlift a ha).choose + 1) * p ^ m := h2
        _ ≤ p * p ^ m := Nat.mul_le_mul_right _ h1
        _ = p ^ (m + 1) := by rw [pow_succ']
    · simpa [Nat.cast_pow] using hspec.2
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁lt : a₁ < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have ha₂lt : a₂ < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    have hmod := congrArg (· % p ^ m) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha₁lt, Nat.mod_eq_of_lt ha₂lt] at hmod
    exact hmod
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hb_lt : b < p ^ (m + 1) := Finset.mem_range.mp hb'.1
    have hb_dvd : (p : ℤ) ^ (m + 1) ∣ f.eval (b : ℤ) := by simpa [Nat.cast_pow] using hb'.2
    let a := b % p ^ m
    let t := b / p ^ m
    have hba : a + t * p ^ m = b := by
      dsimp only [a, t]
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod b (p ^ m)
    have ha_lt : a < p ^ m := Nat.mod_lt b hpm_pos
    have ht_lt : t < p := by
      have h1 : b < p ^ m * p := by rw [← pow_succ]; exact hb_lt
      exact (Nat.div_lt_iff_lt_mul hpm_pos).mpr (by rw [mul_comm]; exact h1)
    have ha_dvd : ((p ^ m : ℕ) : ℤ) ∣ f.eval (a : ℤ) := by
      have hpm_dvd_b : ((p ^ m : ℕ) : ℤ) ∣ f.eval (b : ℤ) := by
        rw [Nat.cast_pow]
        exact (pow_dvd_pow (p : ℤ) (Nat.le_succ m)).trans hb_dvd
      have hmod : a % p ^ m = b % p ^ m := Nat.mod_eq_of_lt ha_lt
      exact (eval_dvd_of_mod_eq f hmod).mpr hpm_dvd_b
    have ha_mem : a ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_dvd⟩
    have ht_uniq : t = (hlift a ha_mem).choose :=
      (hlift a ha_mem).choose_spec.2 t ⟨ht_lt, by rwa [hba]⟩
    exact ⟨a, ha_mem, by rw [← ht_uniq, hba]⟩

lemma rho_prime_pow_le_of_squarefree (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ D → ∀ k : ℕ, 1 ≤ k →
      rho f (p ^ k) = rho f p ∧ rho f (p ^ k) ≤ f.natDegree := by
  obtain ⟨D, U, V, hDpos, hbez⟩ := exists_bezout_of_squarefree f hsqf
  refine ⟨D, hDpos, fun p hp hpD k hk ↦ ?_⟩
  have hle : rho f p ≤ f.natDegree := rho_prime_le_natDegree f U V hbez hp hpD
  have heq : ∀ m : ℕ, 1 ≤ m → rho f (p ^ m) = rho f p := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ r =>
        rw [rho_prime_pow_succ_eq f U V hbez hp hpD (by omega : 1 ≤ r + 1)]
        exact ih (by omega)
  exact ⟨heq k hk, (heq k hk) ▸ hle⟩

/-! ### Part 3: Euler product convergence and positivity `iff` -/

lemma summable_inv_prime_sq :
    Summable fun p : Nat.Primes ↦ (1 : ℝ) / (p.val : ℝ) ^ 2 := by
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
    have h := Real.summable_nat_pow_inv.mpr (show (1 : ℕ) < 2 by omega)
    simp only [← one_div] at h
    exact h
  exact hnat.comp_injective (fun p q h ↦ Subtype.ext h)

lemma summable_rho_div_prime_pow (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {k : ℕ} (hk : 2 ≤ k) :
    Summable fun p : Nat.Primes ↦ (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k := by
  obtain ⟨D, hDpos, hD⟩ := rho_prime_pow_le_of_squarefree f hsqf
  have hdom : Summable fun p : Nat.Primes ↦
      ((f.natDegree : ℝ) + 1) * ((1 : ℝ) / (p.val : ℝ) ^ 2) :=
    summable_inv_prime_sq.mul_left _
  have hfin : {p : Nat.Primes | p.val ∣ D}.Finite := by
    have hsub : {p : Nat.Primes | p.val ∣ D} ⊆
        (fun p : Nat.Primes ↦ p.val) ⁻¹' (D.divisors : Set ℕ) :=
      fun p hp ↦ Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hp, hDpos.ne'⟩)
    exact (D.divisors.finite_toSet.preimage (fun p _ q _ h ↦ Subtype.ext h)).subset hsub
  let g : Nat.Primes → ℝ := fun p ↦
    if p ∈ hfin.toFinset then (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k else 0
  have hg_sum : Summable g := summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ by
    simp only [g, hp, ↓reduceIte]
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) ?_ (hdom.add hg_sum)
  intro p
  by_cases hpD : p.val ∣ D
  · have hmem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr hpD
    simp only [g, hmem, ↓reduceIte]
    linarith [show (0 : ℝ) ≤ ((f.natDegree : ℝ) + 1) * (1 / (p.val : ℝ) ^ 2) by positivity]
  · have hnot : p ∉ hfin.toFinset := by rwa [Set.Finite.mem_toFinset]
    simp only [g, hnot, ↓reduceIte, add_zero]
    have hle : rho f (p.val ^ k) ≤ f.natDegree := (hD p.val p.prop hpD k (by omega)).2
    have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := Nat.one_le_cast.mpr p.prop.one_le
    have hpow : (p.val : ℝ) ^ 2 ≤ (p.val : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
    calc (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k
        ≤ (f.natDegree : ℝ) / (p.val : ℝ) ^ 2 := by
          apply div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity) hpow
      _ ≤ ((f.natDegree : ℝ) + 1) * (1 / (p.val : ℝ) ^ 2) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma multipliable_localFactor (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {k : ℕ} (hk : 2 ≤ k) :
    Multipliable (localFactor f k) := by
  have hsum := (summable_rho_div_prime_pow f hsqf hk).neg
  have h := Real.multipliable_one_add_of_summable hsum
  convert h using 1
  ext p
  unfold localFactor
  ring

lemma hasProd_localFactor (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {k : ℕ} (hk : 2 ≤ k) :
    HasProd (localFactor f k) (densityConstant f k) :=
  (multipliable_localFactor f hsqf hk).hasProd

lemma localFactor_nonneg (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) :
    0 ≤ localFactor f k p := by
  unfold localFactor
  have hle : (rho f (p.val ^ k) : ℝ) ≤ (p.val : ℝ) ^ k := by
    exact_mod_cast rho_le_modulus f (p.val ^ k)
  have hpos : (0 : ℝ) < (p.val : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr p.prop.pos) k
  rw [sub_nonneg, div_le_one hpos]
  exact hle

lemma localFactor_le_one (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) :
    localFactor f k p ≤ 1 := by
  unfold localFactor
  have h0 : 0 ≤ (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k := by positivity
  linarith

lemma densityConstant_eq_zero_of_not_admissible (f : Polynomial ℤ) (k : ℕ)
    (hnot : ¬ LocallyAdmissible f k) :
    densityConstant f k = 0 := by
  unfold LocallyAdmissible at hnot
  push Not at hnot
  rcases hnot with ⟨p, hp, hge⟩
  have heq : rho f (p ^ k) = p ^ k := le_antisymm (rho_le_modulus f (p ^ k)) hge
  have hfac0 : localFactor f k ⟨p, hp⟩ = 0 := by
    unfold localFactor
    have hpos : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [heq]
    push_cast
    rw [div_self hpos, sub_self]
  exact (hasProd_zero_of_exists_eq_zero ⟨⟨p, hp⟩, hfac0⟩).tprod_eq

lemma densityConstant_pos_of_admissible (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {k : ℕ} (hk : 2 ≤ k)
    (hadm : LocallyAdmissible f k) :
    0 < densityConstant f k := by
  have hpos_fac : ∀ p : Nat.Primes, 0 < localFactor f k p := by
    intro p
    unfold localFactor
    have hlt : (rho f (p.val ^ k) : ℝ) < (p.val : ℝ) ^ k := by
      exact_mod_cast hadm p.val p.prop
    have hpk : (0 : ℝ) < (p.val : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr p.prop.pos) k
    rw [sub_pos, div_lt_one hpk]
    exact hlt
  have hsum_neg := (summable_rho_div_prime_pow f hsqf hk).neg
  have hlog_sum : Summable fun p : Nat.Primes ↦ Real.log (localFactor f k p) := by
    have h := Real.summable_log_one_add_of_summable hsum_neg
    convert h using 1
    ext p
    unfold localFactor
    ring_nf
  have hhasSum : HasSum (fun p : Nat.Primes ↦ Real.log (localFactor f k p))
      (∑' p : Nat.Primes, Real.log (localFactor f k p)) := hlog_sum.hasSum
  have hhasProd : HasProd (localFactor f k)
      (Real.exp (∑' p : Nat.Primes, Real.log (localFactor f k p))) := by
    rw [HasProd]
    have hcomp := (Real.continuous_exp.tendsto _).comp hhasSum
    refine hcomp.congr fun s ↦ ?_
    simp only [Function.comp_apply, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    exact Real.exp_log (hpos_fac p)
  rw [show densityConstant f k = Real.exp (∑' p : Nat.Primes, Real.log (localFactor f k p))
    from hhasProd.tprod_eq]
  exact Real.exp_pos _

theorem densityConstant_pos_iff (f : Polynomial ℤ)
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {k : ℕ} (hk : 2 ≤ k) :
    0 < densityConstant f k ↔ LocallyAdmissible f k := by
  constructor
  · intro hpos
    by_contra hnot
    have h0 := densityConstant_eq_zero_of_not_admissible f k hnot
    linarith
  · exact densityConstant_pos_of_admissible f hsqf hk

/-! ### Part 4: Periodic block counting and CRT truncated density -/

section PeriodicAndCRT

lemma card_filter_add_card_filter_not_aux {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma card_filter_block_of_periodic {Q : ℕ} (hQ : 0 < Q) (pred : ℕ → Prop)
    [DecidablePred pred]
    (hper : ∀ a b : ℕ, a % Q = b % Q → (pred a ↔ pred b)) (j : ℕ) :
    ((Finset.Icc (j * Q + 1) ((j + 1) * Q)).filter pred).card =
      ((Finset.range Q).filter pred).card := by
  apply Finset.card_bij (fun n _ ↦ n % Q)
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt n hQ), ?_⟩
    exact (hper n (n % Q) (Nat.mod_mod n Q).symm).mp hn.2
  · intro n₁ hn₁ n₂ hn₂ hmod
    rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hhi : (j + 1) * Q = j * Q + Q := by ring
    have heq_of_le : ∀ x y : ℕ, j * Q + 1 ≤ x → y ≤ j * Q + Q → x ≤ y → x % Q = y % Q → x = y := by
      intro x y hx hy hxy hxy_mod
      have hdvd : Q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hxy_mod
      have hlt : y - x < Q := by omega
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    rcases le_total n₁ n₂ with hle | hle
    · exact heq_of_le n₁ n₂ hn₁.1.1 (hhi ▸ hn₂.1.2) hle hmod
    · exact (heq_of_le n₂ n₁ hn₂.1.1 (hhi ▸ hn₁.1.2) hle hmod.symm).symm
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · refine ⟨(j + 1) * Q, ?_, by rw [Nat.mul_mod_left, ha0]⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, le_rfl⟩, ?_⟩
      exact (hper ((j + 1) * Q) a (by rw [Nat.mul_mod_left, ha0, Nat.zero_mod])).mpr ha.2
    · refine ⟨j * Q + a, ?_, by rw [Nat.mul_add_mod_of_lt ha.1]⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by rw [add_mul, one_mul]; omega⟩, ?_⟩
      exact (hper (j * Q + a) a (by rw [Nat.mul_add_mod_of_lt ha.1, Nat.mod_eq_of_lt ha.1])).mpr ha.2

lemma card_filter_Icc_mul_of_periodic {Q : ℕ} (hQ : 0 < Q) (pred : ℕ → Prop)
    [DecidablePred pred]
    (hper : ∀ a b : ℕ, a % Q = b % Q → (pred a ↔ pred b)) :
    ∀ m : ℕ, ((Finset.Icc 1 (m * Q)).filter pred).card = m * ((Finset.range Q).filter pred).card
  | 0 => by simp
  | m + 1 => by
      have hsplit : Finset.Icc 1 ((m + 1) * Q) =
          Finset.Icc 1 (m * Q) ∪ Finset.Icc (m * Q + 1) ((m + 1) * Q) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have h1 : m * Q ≤ (m + 1) * Q := by rw [add_mul, one_mul]; omega
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m * Q)) (Finset.Icc (m * Q + 1) ((m + 1) * Q)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        card_filter_Icc_mul_of_periodic hQ pred hper m,
        card_filter_block_of_periodic hQ pred hper m]
      ring

lemma card_filter_Icc_bounds_of_periodic {Q : ℕ} (hQ : 0 < Q) (pred : ℕ → Prop)
    [DecidablePred pred]
    (hper : ∀ a b : ℕ, a % Q = b % Q → (pred a ↔ pred b)) (N : ℕ) :
    (N / Q) * ((Finset.range Q).filter pred).card ≤ ((Finset.Icc 1 N).filter pred).card ∧
    ((Finset.Icc 1 N).filter pred).card ≤ (N / Q + 1) * ((Finset.range Q).filter pred).card := by
  have h1 : (N / Q) * Q ≤ N := Nat.div_mul_le_self N Q
  have h2 : N ≤ (N / Q + 1) * Q := by
    have := Nat.lt_div_mul_add hQ (a := N)
    rw [add_mul, one_mul]; omega
  constructor
  · rw [← card_filter_Icc_mul_of_periodic hQ pred hper (N / Q)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h1))
  · rw [← card_filter_Icc_mul_of_periodic hQ pred hper (N / Q + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h2))

/-- Single-modulus upper bound: at most `ρ_f(q) * (N / q + 1)` integers in `[1, N]` satisfy
`q ∣ f(n)`. -/
lemma card_filter_dvd_Icc_le (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)).card ≤
      rho f q * (N / q + 1) := by
  have h := (card_filter_Icc_bounds_of_periodic hq (fun n ↦ (q : ℤ) ∣ f.eval (n : ℤ))
    (fun a b hab ↦ eval_dvd_of_mod_eq f hab) N).2
  rw [mul_comm] at h
  exact h

/-- CRT count of `k`-free residues modulo `∏_{p ∈ P} p^k`. -/
lemma crt_good_residues_card (f : Polynomial ℤ) (k : ℕ) (P : Finset Nat.Primes) :
    let Q := ∏ p ∈ P, p.val ^ k
    ((Finset.range Q).filter fun a : ℕ ↦
      ∀ p ∈ P, ¬ (p.val : ℤ) ^ k ∣ f.eval (a : ℤ)).card =
      ∏ p ∈ P, (p.val ^ k - rho f (p.val ^ k)) := by
  induction P using Finset.induction with
  | empty => simp
  | @insert p P hpP ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert hpP, Finset.prod_insert hpP]
    set q₁ := p.val ^ k
    set q₂ := ∏ r ∈ P, r.val ^ k
    have hq₁ : 0 < q₁ := pow_pos p.prop.pos k
    have hq₂ : 0 < q₂ := Finset.prod_pos fun r _ ↦ pow_pos r.prop.pos k
    have hcop : Nat.Coprime q₁ q₂ := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro r hr
      apply Nat.Coprime.pow_right
      have hne : p.val ≠ r.val := fun h ↦ hpP (Subtype.ext h ▸ hr)
      exact (Nat.coprime_primes p.prop r.prop).mpr hne
    let A₁ := (Finset.range q₁).filter fun a : ℕ ↦ ¬ (p.val : ℤ) ^ k ∣ f.eval (a : ℤ)
    let A₂ := (Finset.range q₂).filter fun a : ℕ ↦ ∀ r ∈ P, ¬ (r.val : ℤ) ^ k ∣ f.eval (a : ℤ)
    have hA₁_card : A₁.card = q₁ - rho f q₁ := by
      have hcompl := card_filter_add_card_filter_not_aux
        (Finset.range q₁) (fun a : ℕ ↦ ((q₁ : ℕ) : ℤ) ∣ f.eval (a : ℤ))
      rw [Finset.card_range] at hcompl
      have h1 : ((Finset.range q₁).filter fun a : ℕ ↦ ((q₁ : ℕ) : ℤ) ∣ f.eval (a : ℤ)).card =
          rho f q₁ := rfl
      have h2 : ((Finset.range q₁).filter fun a : ℕ ↦ ¬ ((q₁ : ℕ) : ℤ) ∣ f.eval (a : ℤ)).card =
          A₁.card := by
        dsimp only [A₁]
        congr 1
      rw [h1, h2] at hcompl
      omega
    rw [← ih, ← hA₁_card, ← Finset.card_product]
    apply Finset.card_bij (fun a _ ↦ (a % q₁, a % q₂))
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq₁), ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq₂), ?_⟩⟩
      · have hmod : (a % q₁) % q₁ = a % q₁ := Nat.mod_mod a q₁
        have hiff := eval_dvd_of_mod_eq f hmod
        simp only [q₁, Nat.cast_pow] at hiff
        rw [hiff]
        exact ha.2 p (Finset.mem_insert_self p P)
      · intro r hr
        have hr_dvd : r.val ^ k ∣ q₂ := Finset.dvd_prod_of_mem (fun s : Nat.Primes ↦ s.val ^ k) hr
        have hmod : (a % q₂) % r.val ^ k = a % r.val ^ k := Nat.mod_mod_of_dvd a hr_dvd
        have hiff := eval_dvd_of_mod_eq f hmod
        simp only [Nat.cast_pow] at hiff
        rw [hiff]
        exact ha.2 r (Finset.mem_insert_of_mem hr)
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h1 : a₁ % q₁ = a₂ % q₁ := congrArg Prod.fst heq
      have h2 : a₁ % q₂ = a₂ % q₂ := congrArg Prod.snd heq
      have hmod1 : a₁ ≡ a₂ [MOD q₁] := h1
      have hmod2 : a₁ ≡ a₂ [MOD q₂] := h2
      have hmod12 : a₁ ≡ a₂ [MOD q₁ * q₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
      change a₁ % (q₁ * q₂) = a₂ % (q₁ * q₂) at hmod12
      rwa [Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at hmod12
    · intro ⟨a₁, a₂⟩ hmem
      rw [Finset.mem_product] at hmem
      have ha₁ := Finset.mem_filter.mp hmem.1
      have ha₂ := Finset.mem_filter.mp hmem.2
      have ha₁lt : a₁ < q₁ := Finset.mem_range.mp ha₁.1
      have ha₂lt : a₂ < q₂ := Finset.mem_range.mp ha₂.1
      let crt := Nat.chineseRemainder hcop a₁ a₂
      let a := crt.val % (q₁ * q₂)
      have ha_lt : a < q₁ * q₂ := Nat.mod_lt _ (mul_pos hq₁ hq₂)
      have ha_m1 : a % q₁ = a₁ := by
        have h1 : a % q₁ = crt.val % q₁ := Nat.mod_mod_of_dvd crt.val (dvd_mul_right q₁ q₂)
        rw [h1, crt.prop.1, Nat.mod_eq_of_lt ha₁lt]
      have ha_m2 : a % q₂ = a₂ := by
        have h2 : a % q₂ = crt.val % q₂ := Nat.mod_mod_of_dvd crt.val (dvd_mul_left q₂ q₁)
        rw [h2, crt.prop.2, Nat.mod_eq_of_lt ha₂lt]
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ?_⟩, Prod.ext ha_m1 ha_m2⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrP
      · have hmod : a % q₁ = a₁ % q₁ := by rw [ha_m1, Nat.mod_eq_of_lt ha₁lt]
        have hiff := eval_dvd_of_mod_eq f hmod
        simp only [q₁, Nat.cast_pow] at hiff
        rw [hiff]
        exact ha₁.2
      · have hr_dvd : r.val ^ k ∣ q₂ := Finset.dvd_prod_of_mem (fun s : Nat.Primes ↦ s.val ^ k) hrP
        have hmod : a % r.val ^ k = a₂ % r.val ^ k := by
          rw [← Nat.mod_mod_of_dvd a hr_dvd, ha_m2]
        have hiff := eval_dvd_of_mod_eq f hmod
        simp only [Nat.cast_pow] at hiff
        rw [hiff]
        exact ha₂.2 r hrP

/-- Truncated density converges to the finite Euler product over any finite set of primes `P`. -/
theorem crt_truncated_density_tendsto (f : Polynomial ℤ) (k : ℕ) (P : Finset Nat.Primes) :
    Tendsto (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter fun n : ℕ ↦
        ∀ p ∈ P, ¬ (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)).card : ℝ) / (N : ℝ)))
      atTop (𝓝 (∏ p ∈ P, localFactor f k p)) := by
  let Q := ∏ p ∈ P, p.val ^ k
  have hQpos : 0 < Q := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos k
  have hQposR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  let pred : ℕ → Prop := fun n ↦ ∀ p ∈ P, ¬ (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)
  have hper : ∀ a b : ℕ, a % Q = b % Q → (pred a ↔ pred b) := by
    intro a b hab
    constructor <;> intro h p hp
    · have hp_dvd : p.val ^ k ∣ Q := Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val ^ k) hp
      have hmod : a % p.val ^ k = b % p.val ^ k := by
        rw [← Nat.mod_mod_of_dvd a hp_dvd, ← Nat.mod_mod_of_dvd b hp_dvd, hab]
      have hiff := eval_dvd_of_mod_eq f hmod
      simp only [Nat.cast_pow] at hiff
      rw [← hiff]; exact h p hp
    · have hp_dvd : p.val ^ k ∣ Q := Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val ^ k) hp
      have hmod : a % p.val ^ k = b % p.val ^ k := by
        rw [← Nat.mod_mod_of_dvd a hp_dvd, ← Nat.mod_mod_of_dvd b hp_dvd, hab]
      have hiff := eval_dvd_of_mod_eq f hmod
      simp only [Nat.cast_pow] at hiff
      rw [hiff]; exact h p hp
  let c := ((Finset.range Q).filter pred).card
  have hc_eq : c = ∏ p ∈ P, (p.val ^ k - rho f (p.val ^ k)) := by
    have h := crt_good_residues_card f k P
    dsimp only at h
    exact h
  have hratio : (c : ℝ) / (Q : ℝ) = ∏ p ∈ P, localFactor f k p := by
    rw [hc_eq]
    dsimp only [Q]
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    unfold localFactor
    have hle : rho f (p.val ^ k) ≤ p.val ^ k := rho_le_modulus f (p.val ^ k)
    have hpk0 : (p.val : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    rw [Nat.cast_sub hle, Nat.cast_pow, sub_div, div_self hpk0]
  rw [← hratio]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((c : ℝ) / ε) + 1, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hbd := card_filter_Icc_bounds_of_periodic hQpos pred hper N
  rw [Real.dist_eq]
  have hlo : ((N / Q : ℕ) : ℝ) * (c : ℝ) ≤ (((Finset.Icc 1 N).filter pred).card : ℝ) := by
    exact_mod_cast hbd.1
  have hhi : (((Finset.Icc 1 N).filter pred).card : ℝ) ≤ (((N / Q : ℕ) : ℝ) + 1) * (c : ℝ) := by
    exact_mod_cast hbd.2
  have hdiv_hi : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQposR]
    exact_mod_cast Nat.div_mul_le_self N Q
  have hdiv_lo : (N : ℝ) / (Q : ℝ) - 1 < ((N / Q : ℕ) : ℝ) := by
    have h1 : (N : ℝ) < (((N / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
      have := Nat.lt_div_mul_add hQpos (a := N)
      have h2 : N < (N / Q + 1) * Q := by rw [add_mul, one_mul]; omega
      exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hQposR]
    exact h1
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have habs : |(((Finset.Icc 1 N).filter pred).card : ℝ) / (N : ℝ) - (c : ℝ) / (Q : ℝ)| ≤
      (c : ℝ) / (N : ℝ) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 : (((Finset.Icc 1 N).filter pred).card : ℝ) ≤ ((N : ℝ) / (Q : ℝ) + 1) * (c : ℝ) :=
        le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hc0)
      have h2 : (((Finset.Icc 1 N).filter pred).card : ℝ) / (N : ℝ) ≤
          (c : ℝ) / (Q : ℝ) + (c : ℝ) / (N : ℝ) := by
        rw [div_le_iff₀ hNposR]
        have h3 : ((c : ℝ) / (Q : ℝ) + (c : ℝ) / (N : ℝ)) * (N : ℝ) =
            ((N : ℝ) / (Q : ℝ) + 1) * (c : ℝ) := by
          field_simp [ne_of_gt hQposR, ne_of_gt hNposR]
        linarith
      linarith
    · have h1 : ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) ≤ (((Finset.Icc 1 N).filter pred).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (le_of_lt hdiv_lo) hc0) hlo
      have h2 : (c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ) ≤
          (((Finset.Icc 1 N).filter pred).card : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hNposR]
        have h3 : ((c : ℝ) / (Q : ℝ) - (c : ℝ) / (N : ℝ)) * (N : ℝ) =
            ((N : ℝ) / (Q : ℝ) - 1) * (c : ℝ) := by
          field_simp [ne_of_gt hQposR, ne_of_gt hNposR]
        linarith
      linarith
  have hlt : (c : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNposR]
    have hceil : (c : ℝ) / ε < (N : ℝ) := by
      have h1 : (Nat.ceil ((c : ℝ) / ε) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((c : ℝ) / ε) < N)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hmul := (div_lt_iff₀ hε).mp hceil
    linarith
  exact lt_of_le_of_lt habs hlt

end PeriodicAndCRT

end GranvilleSquarefree
