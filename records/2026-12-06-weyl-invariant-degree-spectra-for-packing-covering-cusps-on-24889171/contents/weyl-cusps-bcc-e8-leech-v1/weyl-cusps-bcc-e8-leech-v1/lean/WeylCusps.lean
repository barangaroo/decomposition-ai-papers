/-
  WeylCusps.lean — Zero-Mathlib Core Lean 4 (4.36.0) Formalization of
  finite rational/integer identities and two universal integer polynomial
  bounds used in:
  "Weyl-Invariant Degree Spectra for Packing-Covering Cusps on BCC, E_8,
   and Lambda_24, and Smooth Polynomial Convex Bodies"

  Scope: Formalizes finite algebraic identities (BCC equicentricity and
  strain decoupling, E_8 L_8 and Leech L_12 shell sums, Cauchy-Schwarz
  arithmetic, monotonicity of the E_8 interpolating ratio, and exact integer
  power comparisons) together with two universal polynomial inequalities over
  all integers (the Leech degree-10 SOS bound on [0, 4] and Bernstein bound
  on [0, 2]). It does NOT formalize Euclidean space, norms, lattices,
  spherical harmonics, or Voronoi polytopes.

  Axiom policy: 0 `sorry`, 0 `native_decide`, 0 `ofReduceBool`.
  Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace WeylCusps

-- ============================================================================
-- Part 1: Exact 3D BCC KKT Strain Decoupling & Equicentricity Identities
-- ============================================================================

/-- The 4 tetrahedral deep-hole contact vectors (scaled by 2) for h_X = (1, 1/2, 0). -/
def bccHoleX : List (Int × Int × Int) :=
  [(2, 1, 0), (-2, 1, 0), (0, -1, -2), (0, -1, 2)]

/-- The 4 antipodal packing contact pairs (scaled by sqrt(3)) of BCC. -/
def bccPackU4 : List (Int × Int × Int) :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]

/-- Every tetrahedral deep hole h_X is equicentric: sum_{q=1}^4 w_{X,q} = 0. -/
theorem bcc_holeX_equicentric :
    (bccHoleX.map (fun v => v.1)).sum = 0 ∧
    (bccHoleX.map (fun v => v.2.1)).sum = 0 ∧
    (bccHoleX.map (fun v => v.2.2)).sum = 0 := by
  decide

/-- Every tetrahedral deep-hole contact vector has squared norm 5 (in 2*w scaling). -/
theorem bcc_holeX_norm_sq :
    bccHoleX.all (fun v => v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 == 5) = true := by
  decide

/-- T_{2g} off-diagonal strain has zero average on the deep hole h_X. -/
theorem bcc_T2g_decouples_from_holes :
    (bccHoleX.map (fun v => v.1 * v.2.1)).sum = 0 ∧
    (bccHoleX.map (fun v => v.1 * v.2.2)).sum = 0 ∧
    (bccHoleX.map (fun v => v.2.1 * v.2.2)).sum = 0 := by
  decide

/-- E_g diagonal trace-free strain has second-moment tensor diag(2/5, 1/5, 2/5) on h_X
    (scaled by 20 = 4 * 5 -> (8, 4, 8)). -/
theorem bcc_holeX_second_moment :
    (bccHoleX.map (fun v => v.1 * v.1)).sum = 8 ∧
    (bccHoleX.map (fun v => v.2.1 * v.2.1)).sum = 4 ∧
    (bccHoleX.map (fun v => v.2.2 * v.2.2)).sum = 8 := by
  decide

/-- Every trace-free diagonal strain (s1 + s2 + s3 = 0) vanishes on all 4 BCC packing pairs. -/
theorem bcc_Eg_decouples_from_packing (s1 s2 s3 : Int) (htr : s1 + s2 + s3 = 0) :
    bccPackU4.all (fun u => u.1 * u.1 * s1 + u.2.1 * u.2.1 * s2 + u.2.2 * u.2.2 * s3 == 0) = true := by
  simp [bccPackU4, htr]

-- ============================================================================
-- Part 2: Exact 8D E_8 L_8 Smooth Convex Body K_c^{(8)} Arithmetic & Monotonicity
-- ============================================================================

/-- E_8 root shell L_8 sum: 2 * 2^8 + 112 * 1^8 = 624. -/
theorem e8_L8_root_value : 2 * (2 : Nat) ^ 8 + 112 * 1 ^ 8 = 624 := by decide

/-- E_8 deep-hole L_8 sum (cleared by 2^8 = 256):
    28 * 2^8 + 128 * 1^8 = 7296 = 57 * 128 = (57 / 2) * 256. -/
theorem e8_L8_deep_hole_value : 28 * (2 : Nat) ^ 8 + 128 * 1 ^ 8 = 57 * 128 := by decide

/-- E_8 7-design Cauchy-Schwarz shell-4 packing margin:
    30^2 / 36 = 25, and 25 * 4^4 = 6400 > 624 = ||r_0||_{K_inf}^8. -/
theorem e8_L8_shell4_strictly_larger :
    30 * 30 = 25 * 36 ∧ 25 * (4 : Nat) ^ 4 = 6400 ∧ 6400 > 624 := by decide

/-- E_8 non-adjacent deep-hole separation (||h_0 - w||_2^2 >= 2):
    25 * 2^4 = 400 > 57 / 2 (cleared by 2: 800 > 57). -/
theorem e8_L8_nonadj_dist2_bound :
    25 * (2 : Nat) ^ 4 = 400 ∧ 2 * 400 > 57 := by decide

/-- Ratio reduction: gamma(K_inf^{(8)}, E_8)^8 = (57/2) / (624/256) = 152/13. -/
theorem e8_L8_gamma_pow8_reduction :
    (57 * 128) * 13 = 624 * 152 := by decide

/-- Exact integer comparison of 152/13 against (14140967/10000000)^8 and 16 = (sqrt 2)^8. -/
theorem e8_L8_beats_gamma8_and_sqrt2 :
    152 * (10000000 : Nat) ^ 8 < 13 * (14140967 : Nat) ^ 8 ∧
    (14140967 : Nat) ^ 8 < 16 * (10000000 : Nat) ^ 8 := by decide

/-- Exact integer comparison at c = 1/50:
    16 * (160 + 19/50) / (160 + 26/50) = 64152 / 4013 < (14140967/10000000)^8. -/
theorem e8_Kc_at_one_fiftieth_beats_gamma8 :
    16 * (160 * 50 + 19) * 4013 = 64152 * (160 * 50 + 26) ∧
    64152 * (10000000 : Nat) ^ 8 < 4013 * (14140967 : Nat) ^ 8 := by decide

/-- Strict upper bound below (sqrt 2)^8 for every rational c = p/q > 0:
    160 + 19*c < 160 + 26*c. -/
theorem e8_Kc_strictly_below_sqrt2 (p q : Nat) (hp : 0 < p) :
    160 * q + 19 * p < 160 * q + 26 * p := by
  omega

/-- Strict monotonic decrease of (160 + 19*c) / (160 + 26*c) for 0 <= c_1 < c_2
    (c_1 = p1/q1, c_2 = p2/q2 with p1*q2 < p2*q1):
    (160*q2 + 19*p2)*(160*q1 + 26*p1) < (160*q1 + 19*p1)*(160*q2 + 26*p2). -/
theorem e8_Kc_strict_monotone (p1 q1 p2 q2 : Int) (hlt : p1 * q2 < p2 * q1) :
    (160 * q2 + 19 * p2) * (160 * q1 + 26 * p1) <
    (160 * q1 + 19 * p1) * (160 * q2 + 26 * p2) := by
  have hdiff :
      (160 * q1 + 19 * p1) * (160 * q2 + 26 * p2)
        - (160 * q2 + 19 * p2) * (160 * q1 + 26 * p1)
      = 1120 * (p2 * q1 - p1 * q2) := by
    grind
  omega

-- ============================================================================
-- Part 3: Exact 24D Leech Lattice Lambda_24 L_12 Body & Universal SOS Proof
-- ============================================================================

/-- Leech minimal-shell L_12 sum:
    2 * 4^12 + 9200 * 2^12 + 94208 * 1^12 = 71,331,840 = 4096 * 17,415. -/
theorem leech_L12_minimal_value :
    2 * (4 : Nat) ^ 12 + 9200 * (2 : Nat) ^ 12 + 94208 * 1 ^ 12 = 71331840 ∧
    71331840 = (2 : Nat) ^ 12 * 17415 := by decide

/-- Leech A_1^{24} deep-hole L_12 sum (cleared by 2^12 = 4096):
    92 * 4^12 + 4096 * 3^12 + 32384 * 2^12 + 94208 * 1^12 = 940,680 * 4096. -/
theorem leech_L12_A1_24_hole_value :
    92 * (4 : Nat) ^ 12 + 4096 * (3 : Nat) ^ 12 + 32384 * (2 : Nat) ^ 12 + 94208 * 1 ^ 12
      = 940680 * (2 : Nat) ^ 12 := by decide

/-- Leech 11-design Cauchy-Schwarz shell-6 packing margin:
    11340^2 / 10080 = 25515 / 2, and 6^6 * (25515 / 2) = 595,213,920 > 71,331,840. -/
theorem leech_L12_shell6_strictly_larger :
    2 * (11340 : Nat) ^ 2 = 25515 * 10080 ∧
    (6 : Nat) ^ 6 * 25515 = 2 * 595213920 ∧
    595213920 > 71331840 := by decide

/-- Leech non-nearest lattice point bound at A_1^{24} deep hole (||h_0 - w||_2^2 >= 3):
    3^6 * (25515 / 2) = 18,600,435 / 2 > 940,680 (cleared by 2: 18,600,435 > 1,881,360). -/
theorem leech_L12_dist3_bound :
    (3 : Nat) ^ 6 * 25515 = 18600435 ∧ 18600435 > 2 * 940680 := by decide

/-- Cleared-denominator (x 64) homogeneous degree-10 SOS identity:
    64 * q^6 * (P_10(p/q) - (p/q)^6) = (4q - p) * p * (2p - q)^2 * (4p - 7q)^2. -/
theorem leech_sos_homogeneous_identity (p q : Int) :
    (544 * p ^ 5 * q - 1588 * p ^ 4 * q ^ 2 + 1996 * p ^ 3 * q ^ 3
      - 1057 * p ^ 2 * q ^ 4 + 196 * p * q ^ 5) - 64 * p ^ 6
    = (4 * q - p) * p * (2 * p - q) ^ 2 * (4 * p - 7 * q) ^ 2 := by
  grind

/-- Elementary square nonnegativity over Int (zero Mathlib). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

/-- Nonnegativity of the Leech SOS polynomial difference for all integers 0 <= p <= 4q
    (so s^6 <= P_10(s) for every rational s = p/q in [0, 4], hence all real s in [0, 4] by continuity). -/
theorem leech_sos_nonneg_on_interval (p q : Int) (hp0 : 0 ≤ p) (hp4 : p ≤ 4 * q) :
    0 ≤ (4 * q - p) * p * (2 * p - q) ^ 2 * (4 * p - 7 * q) ^ 2 := by
  have h1 : 0 ≤ 4 * q - p := by omega
  have h2 : 0 ≤ (4 * q - p) * p := Int.mul_nonneg h1 hp0
  have h3 : 0 ≤ (2 * p - q) ^ 2 := int_sq_nonneg (2 * p - q)
  have h4 : 0 ≤ (4 * p - 7 * q) ^ 2 := int_sq_nonneg (4 * p - 7 * q)
  exact Int.mul_nonneg (Int.mul_nonneg h2 h3) h4

/-- Combined universal SOS bound: for all integers 0 <= p <= 4q,
    64 * p^6 <= 64 * q^6 * P_10(p/q). -/
theorem leech_sos_upper_bound_on_interval (p q : Int) (hp0 : 0 ≤ p) (hp4 : p ≤ 4 * q) :
    64 * p ^ 6 ≤ 544 * p ^ 5 * q - 1588 * p ^ 4 * q ^ 2 + 1996 * p ^ 3 * q ^ 3
      - 1057 * p ^ 2 * q ^ 4 + 196 * p * q ^ 5 := by
  have hid := leech_sos_homogeneous_identity p q
  have hnn := leech_sos_nonneg_on_interval p q hp0 hp4
  omega

/-- Exact homogeneous Bernstein identity for g(2) - g(2*p/q) (cleared by q^5). -/
theorem leech_bernstein_homogeneous_identity (p q : Int) :
    979110 * q ^ 5
      - (3084480 * p ^ 5 - 4001760 * p ^ 4 * q + 2694600 * p ^ 3 * q ^ 2
         - 998865 * p ^ 2 * q ^ 3 + 200655 * p * q ^ 4)
    = (q - p) * (5702085 * p ^ 4 + 8889165 * p ^ 3 * (q - p) + 9987345 * p ^ 2 * (q - p) ^ 2
                 + 4694895 * p * (q - p) ^ 3 + 979110 * (q - p) ^ 4) := by
  grind

/-- Nonnegativity of the Leech Bernstein form for all integers 0 <= p <= q
    (proving g(R) <= g(2) = 979,110 throughout [0, 2] by continuity). -/
theorem leech_bernstein_nonneg (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ (q - p) * (5702085 * p ^ 4 + 8889165 * p ^ 3 * (q - p) + 9987345 * p ^ 2 * (q - p) ^ 2
                   + 4694895 * p * (q - p) ^ 3 + 979110 * (q - p) ^ 4) := by
  have hv : 0 ≤ q - p := by omega
  have hp2 : 0 ≤ p ^ 2 := Int.pow_nonneg hp
  have hp3 : 0 ≤ p ^ 3 := Int.pow_nonneg hp
  have hp4 : 0 ≤ p ^ 4 := Int.pow_nonneg hp
  have hv2 : 0 ≤ (q - p) ^ 2 := Int.pow_nonneg hv
  have hv3 : 0 ≤ (q - p) ^ 3 := Int.pow_nonneg hv
  have hv4 : 0 ≤ (q - p) ^ 4 := Int.pow_nonneg hv
  have t1 : 0 ≤ 5702085 * p ^ 4 := Int.mul_nonneg (by decide) hp4
  have t2 : 0 ≤ 8889165 * p ^ 3 * (q - p) := Int.mul_nonneg (Int.mul_nonneg (by decide) hp3) hv
  have t3 : 0 ≤ 9987345 * p ^ 2 * (q - p) ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) hp2) hv2
  have t4 : 0 ≤ 4694895 * p * (q - p) ^ 3 := Int.mul_nonneg (Int.mul_nonneg (by decide) hp) hv3
  have t5 : 0 ≤ 979110 * (q - p) ^ 4 := Int.mul_nonneg (by decide) hv4
  exact Int.mul_nonneg hv (by omega)

/-- Combined universal Bernstein bound: for all integers 0 <= p <= q, g(2p/q) <= 979,110. -/
theorem leech_g_bounded_by_979110 (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    3084480 * p ^ 5 - 4001760 * p ^ 4 * q + 2694600 * p ^ 3 * q ^ 2
      - 998865 * p ^ 2 * q ^ 3 + 200655 * p * q ^ 4 ≤ 979110 * q ^ 5 := by
  have hid := leech_bernstein_homogeneous_identity p q
  have hnn := leech_bernstein_nonneg p q hp hpq
  omega

/-- Two-sided Leech ratio bounds (12th powers):
    6968/129 < 506/9 < 64 = (sqrt 2)^{12}. -/
theorem leech_L12_gamma_pow12_bounds :
    940680 * 129 = 17415 * 6968 ∧
    979110 * 9 = 17415 * 506 ∧
    6968 * 9 < 129 * 506 ∧
    506 < 64 * 9 := by decide

end WeylCusps

-- Print axioms for ALL 26 theorems in WeylCusps:
#print axioms WeylCusps.bcc_holeX_equicentric
#print axioms WeylCusps.bcc_holeX_norm_sq
#print axioms WeylCusps.bcc_T2g_decouples_from_holes
#print axioms WeylCusps.bcc_holeX_second_moment
#print axioms WeylCusps.bcc_Eg_decouples_from_packing
#print axioms WeylCusps.e8_L8_root_value
#print axioms WeylCusps.e8_L8_deep_hole_value
#print axioms WeylCusps.e8_L8_shell4_strictly_larger
#print axioms WeylCusps.e8_L8_nonadj_dist2_bound
#print axioms WeylCusps.e8_L8_gamma_pow8_reduction
#print axioms WeylCusps.e8_L8_beats_gamma8_and_sqrt2
#print axioms WeylCusps.e8_Kc_at_one_fiftieth_beats_gamma8
#print axioms WeylCusps.e8_Kc_strictly_below_sqrt2
#print axioms WeylCusps.e8_Kc_strict_monotone
#print axioms WeylCusps.leech_L12_minimal_value
#print axioms WeylCusps.leech_L12_A1_24_hole_value
#print axioms WeylCusps.leech_L12_shell6_strictly_larger
#print axioms WeylCusps.leech_L12_dist3_bound
#print axioms WeylCusps.leech_sos_homogeneous_identity
#print axioms WeylCusps.int_sq_nonneg
#print axioms WeylCusps.leech_sos_nonneg_on_interval
#print axioms WeylCusps.leech_sos_upper_bound_on_interval
#print axioms WeylCusps.leech_bernstein_homogeneous_identity
#print axioms WeylCusps.leech_bernstein_nonneg
#print axioms WeylCusps.leech_g_bounded_by_979110
#print axioms WeylCusps.leech_L12_gamma_pow12_bounds
