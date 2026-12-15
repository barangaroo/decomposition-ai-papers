/-
  Core-Lean 4 Formalization (ZERO Mathlib, ZERO sorry, ZERO native_decide):
  Exact integer and polynomial inequality proofs supporting Theorems 1–3:
    - Theorem 1 (|E| = 91 in F_13^3):
        * veronese_deg7_m91, veronese_deg8_m91, veronese_deg9_m91, veronese_deg10_m91
          (exact integer lower bounds on the Veronese incidence quadratics)
        * pm1_sum_mod13_constant ((2*k - 13) % 13 = 0 for 0 <= k <= 13 => k in {0, 13})
        * m91_fourth_moment_forces_c_ge_8 (fourth-moment integer inequality for 0 <= c <= 7, c + n <= 10)
        * m91_expander_mixing_kill (exact positive-coefficient polynomial inequality for 78 <= MA <= ME, e <= 4*MA - 8)
    - Theorem 2 (All-prime Macaulay slope-3 inequalities & central lower-size divisibility):
        * macaulay_slope3_all_primes (exact integer inequalities 3*(p-3)*(p-1)+8 > 2*p*(p+1) and 4*(3*p-11) < p^2-1 for all p >= 13)
        * central_lower_size_divisibility (exact divisibility (p+1) | 12 from (p+1)*(u-2*c) = (p-2)*(p-1)^2)
    - Theorem 3 (|E| = 39 in F_13^3):
        * veronese_deg5_m39 (exact integer lower bound N^2 - 99*N + 2745 >= 295 > 75)
-/

namespace Alg2Lean

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

private theorem int_odd_sq_ge_one (x : Int) (hodd : x % 2 ≠ 0) : 1 ≤ x * x := by
  have hnz : x ≠ 0 := by
    intro hz
    subst hz
    exact hodd (by decide)
  by_cases h : 0 < x
  · have h1 : 1 ≤ x := by omega
    have := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  · have h1 : 1 ≤ -x := by omega
    have hmul := Int.mul_le_mul h1 h1 (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Theorem 1 Step 1.1: Degree-7 Veronese quadratic for |E| = 91 in F_13^3 (b=5, K<=13). -/
theorem veronese_deg7_m91 (N : Int) :
    N * N - 155 * N + 6405 ≥ 399 ∧ (399 : Int) > 7 * (13 - 5) * (13 - 7) := by
  have hodd : (2 * N - 155) % 2 ≠ 0 := by omega
  have hsq : 1 ≤ (2 * N - 155) * (2 * N - 155) := int_odd_sq_ge_one (2 * N - 155) hodd
  have hid : 4 * (N * N - 155 * N + 6405) = (2 * N - 155) * (2 * N - 155) + 1595 := by grind
  constructor <;> omega

/-- Theorem 1 Step 1.2: Any +-1 sum of length 13 vanishing mod 13 is constant (k in {0, 13}). -/
theorem pm1_sum_mod13_constant (k : Int) (h0 : 0 ≤ k) (h13 : k ≤ 13)
    (hmod : (2 * k - 13) % 13 = 0) : k = 0 ∨ k = 13 := by
  omega

/-- Theorem 1 Step 1.3a: Degree-8 Veronese quadratic for |E| = 91 in F_13^3 (b=6, K<=13). -/
theorem veronese_deg8_m91 (N : Int) :
    N * N - 183 * N + 8784 ≥ 412 ∧ (412 : Int) > 8 * (13 - 6) * (13 - 8) := by
  have hodd : (2 * N - 183) % 2 ≠ 0 := by omega
  have hsq : 1 ≤ (2 * N - 183) * (2 * N - 183) := int_odd_sq_ge_one (2 * N - 183) hodd
  have hid : 4 * (N * N - 183 * N + 8784) = (2 * N - 183) * (2 * N - 183) + 1647 := by grind
  constructor <;> omega

/-- Theorem 1 Step 1.3b: Degree-9 Veronese quadratic for |E| = 91 with N <= 84 (forced by M_E >= 99). -/
theorem veronese_deg9_m91 (N : Int) (hN : N ≤ 84) :
    N * N - 197 * N + 9882 ≥ 390 ∧ (390 : Int) > 9 * (13 - 6) * (13 - 9) := by
  have hprod : 0 ≤ (84 - N) * (113 - N) := Int.mul_nonneg (by omega) (by omega)
  have hid : (84 - N) * (113 - N) = (N * N - 197 * N + 9882) - 390 := by grind
  constructor <;> omega

/-- Theorem 1 Step 1.4: Degree-10 Veronese quadratic for |E| = 91 with N >= 135 (forced by c <= 1 fourth moment). -/
theorem veronese_deg10_m91 (N : Int) (hN : 135 ≤ N) :
    N * N - 211 * N + 10980 ≥ 720 ∧ (720 : Int) > 10 * (13 - 6) * (13 - 10) := by
  have hprod : 0 ≤ (N - 135) * (N - 76) := Int.mul_nonneg (by omega) (by omega)
  have hid : (N - 135) * (N - 76) = (N * N - 211 * N + 10980) - 720 := by grind
  constructor <;> omega

/-- Theorem 1 Step 1.5a: Fourth-moment bound forces c >= 8 whenever M_E >= 78 (N_E <= 105). -/
theorem m91_fourth_moment_forces_c_ge_8 (c n : Int)
    (hc0 : 0 ≤ c) (hc7 : c ≤ 7) (hn0 : 0 ≤ n) (hcn : c + n ≤ 10) :
    (3577392 + (546 * 546 * c + 260 * 260 * n + 234 * (14742 - 546 * c - 260 * n))) * 105
      < 13 * (91 * 90) * (91 * 90) := by
  omega

/-- Theorem 1 Step 1.5b: Exact polynomial Expander Mixing contradiction for ALL 78 <= M_A <= M_E with e <= 4*M_A - 8. -/
theorem m91_expander_mixing_kill (MA ME e : Int)
    (hMA : 78 ≤ MA) (hord : MA ≤ ME) (he : e ≤ 4 * MA - 8) :
    0 < 14 * MA * ME - 183 * e ∧
    (14 * MA * ME - 183 * e) * (14 * MA * ME - 183 * e)
      > 13 * MA * (183 - MA) * ME * (183 - ME) := by
  let a : Int := MA - 78
  let b : Int := ME - MA
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have ha2 : 0 ≤ a * a := Int.mul_nonneg ha ha
  have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have ha3 : 0 ≤ a * a * a := Int.mul_nonneg ha2 ha
  have ha4 : 0 ≤ a * a * a * a := Int.mul_nonneg ha3 ha
  have ha2b : 0 ≤ a * a * b := Int.mul_nonneg ha2 hb
  have hab2 : 0 ≤ a * b * b := Int.mul_nonneg hab hb
  have ha2b2 : 0 ≤ a * a * b * b := Int.mul_nonneg ha2b hb
  have ha3b : 0 ≤ a * a * a * b := Int.mul_nonneg ha3 hb
  let d0 : Int := 14 * MA * ME - 183 * (4 * MA - 8)
  have hd0_eq : d0 = 29544 + 1092 * b + 1452 * a + 14 * (a * b) + 14 * (a * a) := by
    dsimp [d0, a, b]
    grind
  have hd0_pos : 0 < d0 := by omega
  have hd_ge : d0 ≤ 14 * MA * ME - 183 * e := by
    dsimp [d0]
    omega
  have hd_pos : 0 < 14 * MA * ME - 183 * e := by omega
  have hsq_le : d0 * d0 ≤ (14 * MA * ME - 183 * e) * (14 * MA * ME - 183 * e) :=
    Int.mul_le_mul hd_ge hd_ge (by omega) (by omega)
  have hpoly :
      d0 * d0 - 13 * MA * (183 - MA) * ME * (183 - ME)
      = 858636 + 61649406 * b + 1298934 * (b * b) + 80046396 * a
        + 4201863 * (a * b) + 30927 * (a * b * b) + 3138999 * (a * a)
        + 72285 * (a * a * b) + 183 * (a * a * b * b) + 41358 * (a * a * a)
        + 366 * (a * a * a * b) + 183 * (a * a * a * a) := by
    dsimp [d0, a, b]
    grind
  have hpos_poly : 0 < d0 * d0 - 13 * MA * (183 - MA) * ME * (183 - ME) := by omega
  exact ⟨hd_pos, by omega⟩

/-- Theorem 2: All-prime Macaulay Slope-3 Catalecticant Compression threshold for EVERY integer p >= 13. -/
theorem macaulay_slope3_all_primes (p : Int) (hp : 13 ≤ p) :
    3 * (p - 3) * (p - 1) + 8 > 2 * p * (p + 1) ∧
    4 * (3 * p - 11) < p * p - 1 := by
  have hs1 : 0 ≤ (p - 13) * (p - 1) := Int.mul_nonneg (by omega) (by omega)
  have hid1 : 3 * (p - 3) * (p - 1) + 8 - 2 * p * (p + 1) = (p - 13) * (p - 1) + 4 := by grind
  have hs2 : 0 ≤ (p - 6) * (p - 6) := int_sq_nonneg (p - 6)
  have hid2 : (p * p - 1) - 4 * (3 * p - 11) = (p - 6) * (p - 6) + 7 := by grind
  constructor <;> omega

/-- Theorem 2(4) / Corollary 1.1: Exact integer divisibility (p + 1) | 12 from (p + 1)*(u - 2*c) = (p - 2)*(p - 1)^2. -/
theorem central_lower_size_divisibility (p u c : Int)
    (heq : (p + 1) * (u - 2 * c) = (p - 2) * ((p - 1) * (p - 1))) :
    (p + 1) ∣ 12 := by
  have hid : (p - 2) * ((p - 1) * (p - 1)) = (p + 1) * (p * p - 5 * p + 10) - 12 := by grind
  refine ⟨(p * p - 5 * p + 10) - (u - 2 * c), ?_⟩
  grind

/-- Theorem 3: Degree-5 Veronese quadratic for |E| = 39 in F_13^3 (b=3, K<=8). -/
theorem veronese_deg5_m39 (N : Int) :
    N * N - 99 * N + 2745 ≥ 295 ∧ (295 : Int) > 5 * (8 - 3) * (8 - 5) := by
  have hodd : (2 * N - 99) % 2 ≠ 0 := by omega
  have hsq : 1 ≤ (2 * N - 99) * (2 * N - 99) := int_odd_sq_ge_one (2 * N - 99) hodd
  have hid : 4 * (N * N - 99 * N + 2745) = (2 * N - 99) * (2 * N - 99) + 1179 := by grind
  constructor <;> omega

end Alg2Lean
