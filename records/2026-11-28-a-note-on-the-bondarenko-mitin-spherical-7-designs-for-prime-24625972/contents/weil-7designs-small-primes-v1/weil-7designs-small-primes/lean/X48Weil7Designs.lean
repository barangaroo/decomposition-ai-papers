import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# X-48: Weil Operator Spherical 7-Designs ($p \in \{7, 11, 13, 17, 19, 23\}$, $p=5$ Threshold)
# and Odd-Parity Weighted Complex Projective 3-Designs

This file formalizes and machine-checks the three algebraic pillars of the `X-48` extension
of Bondarenko & Mitin (`arXiv:2611.26879`):

1. **Part (b) — Weighted Complex Projective 3-Design (`weil_odd_weighted_3design_moments`)**:
   For every odd prime $p = 2m + 1 \ge 5$ (including $p = 13, m = 6$ on 183 orthonormal bases in $\mathbb{C}^6$),
   weighting the split, nonsplit, and nilpotent odd-subspace Weil eigenbases by
   $(p - 1)^2 : (p + 1)^2 : 4p^2$ converts Bondarenko–Mitin Proposition 2's family sums into the
   exact complex projective 3-design Haar moments $\frac{1}{m}$, $\frac{2}{m(m+1)}$, $\frac{6}{m(m+1)(m+2)}$.

2. **Threshold Impossibility at $p = 5$ (`weil_p5_no_nonneg_heights`)**:
   On $S^4$ ($p = 5$), for the forced single-latitude cube-root heights $h_7, h_8 \in \mathbb{R}$
   satisfying $(1 - h_8)^3 = \frac{28}{45}$ and $(1 - h_7)^3 = \frac{112}{125}$, **no** six nonnegative
   real squared heights $h_1, \dots, h_6 \ge 0$ (even allowing arbitrary 6-way splitting) can satisfy
   the degree-1, 2, 3 spherical moment equations (2.6), proved via rational cube-root enclosures and
   the Cauchy–Schwarz sum-of-squares obstruction $S_1 S_3 < S_2^2$.

3. **Part (a) — Exact Real Radical Height Existence & Distinctness for All Six Missing Primes
   $p \in \{7, 11, 13, 17, 19, 23\}$ (`weil_valid_heights_p7` .. `weil_valid_heights_p23`)**:
   Using a generic soundness theorem over `ℝ` (`exists_valid_heights_of_cert`, via `intermediate_value_Ioo`
   and strict monotonicity of $x \mapsto x^3$) paired with rational enclosure certificates, we prove
   that for every $p \in \{7, 11, 13, 17, 19, 23\}$, setting rational $h_1 = h_2 = h_3 = u_p / p$
   yields strictly ordered real heights $0 < h_7 < h_1 < h_8 < \frac{1}{p} < h_4 < h_5 < h_6 < 1$
   satisfying all spherical moment equations (2.6) and the equator sixth-moment identity (2.7).

Zero `sorry`, zero `native_decide`, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace X46X48.Weil7Designs

noncomputable section

/-! ## 1. Odd-Subspace Weighted Complex Projective 3-Design (All Odd $p = 2m + 1$) -/

def bSplit (p : ℝ) : ℝ := p * (p + 1) / 2
def bNonsplit (p : ℝ) : ℝ := p * (p - 1) / 2
def bNilpotent (p : ℝ) : ℝ := p + 1

def weilTotalWeight (m : ℝ) : ℝ :=
  let p := 2 * m + 1
  m * (bSplit p * (p - 1) ^ 2 + bNonsplit p * (p + 1) ^ 2 + bNilpotent p * (4 * p ^ 2))

lemma weilTotalWeight_eq (m : ℝ) :
    weilTotalWeight m = 4 * m * (m + 1) * (m + 2) * (2 * m + 1) ^ 2 := by
  unfold weilTotalWeight bSplit bNonsplit bNilpotent
  ring

theorem weil_odd_weighted_3design_moments (m : ℝ) (hm : 0 < m)
    (Ms2 Mn2 M02 Ms4 Mn4 M04 Ms6 Mn6 M06 : ℝ)
    (h2s : Ms2 = bSplit (2 * m + 1))
    (h2n : Mn2 = bNonsplit (2 * m + 1))
    (h20 : M02 = bNilpotent (2 * m + 1))
    (h4s : Ms4 = 2 * bSplit (2 * m + 1) / (m + 1))
    (h4n : Mn4 = 2 * bNonsplit (2 * m + 1) / (m + 1))
    (h40 : M04 = 2 * bNilpotent (2 * m + 1) / (m + 1))
    (h6 : ((2 * m + 1 - 1) / 2) ^ 2 * Ms6 + ((2 * m + 1 + 1) / 2) ^ 2 * Mn6 +
            (2 * m + 1) ^ 2 * M06 = 6 * (2 * m + 1) ^ 2) :
    let p := 2 * m + 1
    let W := weilTotalWeight m
    ((p - 1) ^ 2 * Ms2 + (p + 1) ^ 2 * Mn2 + 4 * p ^ 2 * M02) / W = 1 / m ∧
    ((p - 1) ^ 2 * Ms4 + (p + 1) ^ 2 * Mn4 + 4 * p ^ 2 * M04) / W = 2 / (m * (m + 1)) ∧
    ((p - 1) ^ 2 * Ms6 + (p + 1) ^ 2 * Mn6 + 4 * p ^ 2 * M06) / W =
      6 / (m * (m + 1) * (m + 2)) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hm1 : m + 1 ≠ 0 := by linarith
  have hm2 : m + 2 ≠ 0 := by linarith
  have hp0 : 2 * m + 1 ≠ 0 := by linarith
  have hW : weilTotalWeight m = 4 * m * (m + 1) * (m + 2) * (2 * m + 1) ^ 2 := weilTotalWeight_eq m
  have hW0 : weilTotalWeight m ≠ 0 := by rw [hW]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h2s, h2n, h20, hW]
    unfold bSplit bNonsplit bNilpotent
    field_simp
    ring
  · rw [h4s, h4n, h40, hW]
    unfold bSplit bNonsplit bNilpotent
    field_simp
    ring
  · have h6_scaled :
        (2 * m + 1 - 1) ^ 2 * Ms6 + (2 * m + 1 + 1) ^ 2 * Mn6 + 4 * (2 * m + 1) ^ 2 * M06 =
          24 * (2 * m + 1) ^ 2 := by
      linear_combination 4 * h6
    rw [h6_scaled, hW]
    field_simp
    ring

theorem weil_m6_p13_parameters :
    bSplit 13 + bNonsplit 13 + bNilpotent 13 = 183 ∧
    (1 : ℚ) / 6 = 1 / 6 ∧
    (2 : ℚ) / (6 * (6 + 1)) = 1 / 21 ∧
    (6 : ℚ) / (6 * (6 + 1) * (6 + 2)) = 1 / 56 := by
  norm_num [bSplit, bNonsplit, bNilpotent]

/-! ## 2. Exact Impossibility Theorem at the Threshold $p = 5$ ($S^4$) -/

lemma lt_of_pow_three_lt {a b : ℝ} (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hge
  have hab : b ≤ a := le_of_not_gt hge
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
  have hquad : 0 ≤ (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 := by positivity
  have hprod : 0 ≤ (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := mul_nonneg hsub hquad
  have hid : a ^ 3 - b ^ 3 = (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := by ring
  linarith only [h, hprod, hid]

lemma pow_three_lt_of_lt {a b : ℝ} (h : a < b) : a ^ 3 < b ^ 3 := by
  have hsub : 0 < b - a := sub_pos.mpr h
  have hquad : 0 < (b + a / 2) ^ 2 + 3 * a ^ 2 / 4 := by
    by_cases ha : a = 0
    · subst ha
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos (by linarith only [hsub])
      linarith only [hb2]
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hsq : 0 ≤ (b + a / 2) ^ 2 := sq_nonneg _
      linarith only [ha2, hsq]
  have hprod : 0 < (b - a) * ((b + a / 2) ^ 2 + 3 * a ^ 2 / 4) := mul_pos hsub hquad
  have hid : b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 * a ^ 2 / 4) := by ring
  linarith only [hprod, hid]

lemma sq_lt_sq_of_pos_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  have h1 : 0 < b - a := sub_pos.mpr h
  have h2 : 0 < b + a := by linarith only [ha, h]
  have hprod : 0 < (b - a) * (b + a) := mul_pos h1 h2
  have hid : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
  linarith only [hprod, hid]

lemma six_nonneg_cauchy_schwarz {x0 x1 x2 x3 x4 x5 : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5) :
    (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) ^ 2 ≤
      (x0 + x1 + x2 + x3 + x4 + x5) * (x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 + x5 ^ 3) := by
  have hsos :
      (x0 + x1 + x2 + x3 + x4 + x5) * (x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 + x5 ^ 3) -
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) ^ 2 =
      x0 * x1 * (x0 - x1) ^ 2 + x0 * x2 * (x0 - x2) ^ 2 + x0 * x3 * (x0 - x3) ^ 2 +
      x0 * x4 * (x0 - x4) ^ 2 + x0 * x5 * (x0 - x5) ^ 2 + x1 * x2 * (x1 - x2) ^ 2 +
      x1 * x3 * (x1 - x3) ^ 2 + x1 * x4 * (x1 - x4) ^ 2 + x1 * x5 * (x1 - x5) ^ 2 +
      x2 * x3 * (x2 - x3) ^ 2 + x2 * x4 * (x2 - x4) ^ 2 + x2 * x5 * (x2 - x5) ^ 2 +
      x3 * x4 * (x3 - x4) ^ 2 + x3 * x5 * (x3 - x5) ^ 2 + x4 * x5 * (x4 - x5) ^ 2 := by ring
  have hnn : 0 ≤
      x0 * x1 * (x0 - x1) ^ 2 + x0 * x2 * (x0 - x2) ^ 2 + x0 * x3 * (x0 - x3) ^ 2 +
      x0 * x4 * (x0 - x4) ^ 2 + x0 * x5 * (x0 - x5) ^ 2 + x1 * x2 * (x1 - x2) ^ 2 +
      x1 * x3 * (x1 - x3) ^ 2 + x1 * x4 * (x1 - x4) ^ 2 + x1 * x5 * (x1 - x5) ^ 2 +
      x2 * x3 * (x2 - x3) ^ 2 + x2 * x4 * (x2 - x4) ^ 2 + x2 * x5 * (x2 - x5) ^ 2 +
      x3 * x4 * (x3 - x4) ^ 2 + x3 * x5 * (x3 - x5) ^ 2 + x4 * x5 * (x4 - x5) ^ 2 := by positivity
  linarith only [hsos, hnn]

def SatisfiesWeilHeightSystem (p : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 : ℝ) : Prop :=
  (1 - h7) ^ 3 = (p - 1) * (p + 2) / (p * (p + 4)) * (1 + 1 / p) ^ 2 ∧
  (1 - h8) ^ 3 = (p - 1) * (p + 2) / (p * (p + 4)) ∧
  p * (p + 1) / 12 * (h1 + h2 + h3 + h4 + h5 + h6) +
    p * (p - 1) / 2 * h7 + 4 * (p + 1) * h8 = (p + 2) ^ 2 * (1 / p) ∧
  p * (p + 1) / 12 * (h1 ^ 2 + h2 ^ 2 + h3 ^ 2 + h4 ^ 2 + h5 ^ 2 + h6 ^ 2) +
    p * (p - 1) / 2 * h7 ^ 2 + 4 * (p + 1) * h8 ^ 2 = (p + 2) ^ 2 * (3 / (p * (p + 2))) ∧
  p * (p + 1) / 12 * (h1 ^ 3 + h2 ^ 3 + h3 ^ 3 + h4 ^ 3 + h5 ^ 3 + h6 ^ 3) +
    p * (p - 1) / 2 * h7 ^ 3 + 4 * (p + 1) * h8 ^ 3 =
      (p + 2) ^ 2 * (15 / (p * (p + 2) * (p + 4)))

/-- **Theorem (Boundary $p = 5$ Impossibility)**:
At $p = 5$ ($S^4$), **no** six nonnegative squared heights $h_1, \dots, h_6 \ge 0$ satisfy the
Bondarenko–Mitin height moment system. -/
theorem weil_p5_no_nonneg_heights :
    ¬ ∃ h1 h2 h3 h4 h5 h6 h7 h8 : ℝ,
        0 ≤ h1 ∧ 0 ≤ h2 ∧ 0 ≤ h3 ∧ 0 ≤ h4 ∧ 0 ≤ h5 ∧ 0 ≤ h6 ∧
        SatisfiesWeilHeightSystem 5 h1 h2 h3 h4 h5 h6 h7 h8 := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, hh1, hh2, hh3, hh4, hh5, hh6,
    hc7, hc8, hm1, hm2, hm3⟩
  have hu7_lo : (987 / 1024 : ℝ) < 1 - h7 := lt_of_pow_three_lt (by rw [hc7]; norm_num)
  have hu7_hi : 1 - h7 < (3949 / 4096 : ℝ) := lt_of_pow_three_lt (by rw [hc7]; norm_num)
  have hu8_lo : (437 / 512 : ℝ) < 1 - h8 := lt_of_pow_three_lt (by rw [hc8]; norm_num)
  have hu8_hi : 1 - h8 < (3497 / 4096 : ℝ) := lt_of_pow_three_lt (by rw [hc8]; norm_num)
  have hx7_lo : (735 / 4096 : ℝ) < 5 * h7 := by linarith only [hu7_hi]
  have hx7_hi : 5 * h7 < (185 / 1024 : ℝ) := by linarith only [hu7_lo]
  have hx8_lo : (2995 / 4096 : ℝ) < 5 * h8 := by linarith only [hu8_hi]
  have hx8_hi : 5 * h8 < (375 / 512 : ℝ) := by linarith only [hu8_lo]
  set S1 : ℝ := 5*h1 + 5*h2 + 5*h3 + 5*h4 + 5*h5 + 5*h6
  set S2 : ℝ := (5*h1)^2 + (5*h2)^2 + (5*h3)^2 + (5*h4)^2 + (5*h5)^2 + (5*h6)^2
  set S3 : ℝ := (5*h1)^3 + (5*h2)^3 + (5*h3)^3 + (5*h4)^3 + (5*h5)^3 + (5*h6)^3
  have hS1_eq : S1 = (98 / 5 : ℝ) - 4 * (5 * h7) - (48 / 5) * (5 * h8) := by
    linear_combination 2 * hm1
  have hS2_eq : S2 = (42 : ℝ) - 4 * (5 * h7) ^ 2 - (48 / 5) * (5 * h8) ^ 2 := by
    linear_combination 10 * hm2
  have hS3_eq : S3 = (350 / 3 : ℝ) - 4 * (5 * h7) ^ 3 - (48 / 5) * (5 * h8) ^ 3 := by
    linear_combination 50 * hm3
  have hS1_nn : 0 ≤ S1 := by positivity
  have hS3_nn : 0 ≤ S3 := by positivity
  have hS1_ub : S1 < (11863 / 1000 : ℝ) := by
    rw [hS1_eq]; linarith only [hx7_lo, hx8_lo]
  have hx7_sq : (5 * h7) ^ 2 < (185 / 1024 : ℝ) ^ 2 :=
    sq_lt_sq_of_pos_lt (by linarith only [hx7_lo]) hx7_hi
  have hx8_sq : (5 * h8) ^ 2 < (375 / 512 : ℝ) ^ 2 :=
    sq_lt_sq_of_pos_lt (by linarith only [hx8_lo]) hx8_hi
  have hS2_lb : (36719 / 1000 : ℝ) < S2 := by
    rw [hS2_eq]; linarith only [hx7_sq, hx8_sq]
  have hx7_cu : (735 / 4096 : ℝ) ^ 3 < (5 * h7) ^ 3 := pow_three_lt_of_lt hx7_lo
  have hx8_cu : (2995 / 4096 : ℝ) ^ 3 < (5 * h8) ^ 3 := pow_three_lt_of_lt hx8_lo
  have hS3_ub : S3 < (112891 / 1000 : ℝ) := by
    rw [hS3_eq]; linarith only [hx7_cu, hx8_cu]
  have hcs : S2 ^ 2 ≤ S1 * S3 := six_nonneg_cauchy_schwarz
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  have hprod : S1 * S3 ≤ (11863 / 1000 : ℝ) * (112891 / 1000) :=
    mul_le_mul (le_of_lt hS1_ub) (le_of_lt hS3_ub) hS3_nn (by norm_num)
  have hsq : (36719 / 1000 : ℝ) ^ 2 < S2 ^ 2 :=
    sq_lt_sq_of_pos_lt (by norm_num) hS2_lb
  have hnum : ((11863 / 1000 : ℝ) * (112891 / 1000)) < (36719 / 1000 : ℝ) ^ 2 := by norm_num
  linarith only [hcs, hprod, hsq, hnum]

/-! ## 3. Generic Certificate & Real Soundness for Missing Primes $p \in \{7, 11, 13, 17, 19, 23\}$ -/

structure PrimeCert where
  p : ℝ
  up : ℝ
  u7_lo : ℝ
  u7_hi : ℝ
  u8_lo : ℝ
  u8_hi : ℝ
  r0 : ℝ
  r1 : ℝ
  r2 : ℝ
  r3 : ℝ

def c8Cubed (p : ℝ) : ℝ := (p - 1) * (p + 2) / (p * (p + 4))
def c7Cubed (p : ℝ) : ℝ := c8Cubed p * (1 + 1 / p) ^ 2
def certPh7Lo (c : PrimeCert) : ℝ := c.p * (1 - c.u7_hi)
def certPh7Hi (c : PrimeCert) : ℝ := c.p * (1 - c.u7_lo)
def certPh8Lo (c : PrimeCert) : ℝ := c.p * (1 - c.u8_hi)
def certPh8Hi (c : PrimeCert) : ℝ := c.p * (1 - c.u8_lo)
def certW7 (p : ℝ) : ℝ := 6 * (p - 1) / (p + 1)
def certW8 (p : ℝ) : ℝ := 48 / p

def certS1Lo (c : PrimeCert) : ℝ :=
  12 * (c.p + 2) ^ 2 / (c.p * (c.p + 1)) - 3 * c.up -
    certW7 c.p * certPh7Hi c - certW8 c.p * certPh8Hi c

def certS1Hi (c : PrimeCert) : ℝ :=
  12 * (c.p + 2) ^ 2 / (c.p * (c.p + 1)) - 3 * c.up -
    certW7 c.p * certPh7Lo c - certW8 c.p * certPh8Lo c

def certS2Lo (c : PrimeCert) : ℝ :=
  36 * (c.p + 2) / (c.p + 1) - 3 * c.up ^ 2 -
    certW7 c.p * certPh7Hi c ^ 2 - certW8 c.p * certPh8Hi c ^ 2

def certS2Hi (c : PrimeCert) : ℝ :=
  36 * (c.p + 2) / (c.p + 1) - 3 * c.up ^ 2 -
    certW7 c.p * certPh7Lo c ^ 2 - certW8 c.p * certPh8Lo c ^ 2

def certS3Lo (c : PrimeCert) : ℝ :=
  180 * c.p * (c.p + 2) / ((c.p + 1) * (c.p + 4)) - 3 * c.up ^ 3 -
    certW7 c.p * certPh7Hi c ^ 3 - certW8 c.p * certPh8Hi c ^ 3

def certS3Hi (c : PrimeCert) : ℝ :=
  180 * c.p * (c.p + 2) / ((c.p + 1) * (c.p + 4)) - 3 * c.up ^ 3 -
    certW7 c.p * certPh7Lo c ^ 3 - certW8 c.p * certPh8Lo c ^ 3

def certE2Lo (c : PrimeCert) : ℝ := (certS1Lo c ^ 2 - certS2Hi c) / 2
def certE2Hi (c : PrimeCert) : ℝ := (certS1Hi c ^ 2 - certS2Lo c) / 2
def certE3Lo (c : PrimeCert) : ℝ :=
  (certS1Lo c ^ 3 - 3 * certS1Hi c * certS2Hi c + 2 * certS3Lo c) / 6
def certE3Hi (c : PrimeCert) : ℝ :=
  (certS1Hi c ^ 3 - 3 * certS1Lo c * certS2Lo c + 2 * certS3Hi c) / 6

def ValidPrimeCert (c : PrimeCert) : Prop :=
  4 < c.p ∧
  0 < c.u7_lo ∧ c.u7_lo ^ 3 < c7Cubed c.p ∧ c7Cubed c.p < c.u7_hi ^ 3 ∧ c.u7_hi < 1 ∧
  0 < c.u8_lo ∧ c.u8_lo ^ 3 < c8Cubed c.p ∧ c8Cubed c.p < c.u8_hi ^ 3 ∧ c.u8_hi < 1 ∧
  0 < certPh7Lo c ∧ certPh7Hi c < c.up ∧ c.up < certPh8Lo c ∧ certPh8Hi c < c.r0 ∧
  c.r0 < c.r1 ∧ c.r1 < c.r2 ∧ c.r2 < c.r3 ∧ c.r3 < c.p ∧
  0 < certS1Lo c ∧ 0 < certS2Lo c ∧
  c.r0 ^ 3 - certS1Lo c * c.r0 ^ 2 + certE2Hi c * c.r0 - certE3Lo c < 0 ∧
  0 < c.r1 ^ 3 - certS1Hi c * c.r1 ^ 2 + certE2Lo c * c.r1 - certE3Hi c ∧
  c.r2 ^ 3 - certS1Lo c * c.r2 ^ 2 + certE2Hi c * c.r2 - certE3Lo c < 0 ∧
  0 < c.r3 ^ 3 - certS1Hi c * c.r3 ^ 2 + certE2Lo c * c.r3 - certE3Hi c

lemma exists_real_cube_root_in_unit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u ^ 3 = q := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3) (Set.Icc 0 1) :=
    (continuous_pow 3).continuousOn
  have hmem : q ∈ Set.Ioo ((0 : ℝ) ^ 3) ((1 : ℝ) ^ 3) := by
    constructor <;> norm_num <;> assumption
  rcases intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨u, huIoo, hu3⟩
  exact ⟨u, huIoo.1, huIoo.2, hu3⟩

lemma cubic_roots_power_sums {s1 s2 s3 a b d : ℝ}
    (hab : a < b) (hbd : b < d)
    (ha : a ^ 3 - s1 * a ^ 2 + ((s1 ^ 2 - s2) / 2) * a - (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6 = 0)
    (hb : b ^ 3 - s1 * b ^ 2 + ((s1 ^ 2 - s2) / 2) * b - (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6 = 0)
    (hd : d ^ 3 - s1 * d ^ 2 + ((s1 ^ 2 - s2) / 2) * d - (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6 = 0) :
    a + b + d = s1 ∧ a ^ 2 + b ^ 2 + d ^ 2 = s2 ∧ a ^ 3 + b ^ 3 + d ^ 3 = s3 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbd)
  have hda : d - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans hab hbd))
  have hab_diff : (b - a) * (b ^ 2 + b * a + a ^ 2 - s1 * (b + a) + (s1 ^ 2 - s2) / 2) = 0 := by
    linear_combination hb - ha
  have hq1 : b ^ 2 + b * a + a ^ 2 - s1 * (b + a) + (s1 ^ 2 - s2) / 2 = 0 :=
    (mul_eq_zero.mp hab_diff).resolve_left hba
  have hbd_diff : (d - b) * (d ^ 2 + d * b + b ^ 2 - s1 * (d + b) + (s1 ^ 2 - s2) / 2) = 0 := by
    linear_combination hd - hb
  have hq2 : d ^ 2 + d * b + b ^ 2 - s1 * (d + b) + (s1 ^ 2 - s2) / 2 = 0 :=
    (mul_eq_zero.mp hbd_diff).resolve_left hdb
  have hda_diff : (d - a) * (a + b + d - s1) = 0 := by
    linear_combination hq2 - hq1
  have hs1 : a + b + d = s1 := sub_eq_zero.mp ((mul_eq_zero.mp hda_diff).resolve_left hda)
  have hs2 : a ^ 2 + b ^ 2 + d ^ 2 = s2 := by
    have hq1' := hq1
    rw [← hs1] at hq1'
    linear_combination 2 * hq1'
  have hs3 : a ^ 3 + b ^ 3 + d ^ 3 = s3 := by
    have ha' := ha
    rw [← hs1, ← hs2] at ha'
    linear_combination 3 * ha'
  exact ⟨hs1, hs2, hs3⟩

lemma weil_moments_of_power_sums (p up a b d h7 h8 : ℝ)
    (hp_ne : p ≠ 0) (hp1_ne : p + 1 ≠ 0) (_hp2_ne : p + 2 ≠ 0) (hp4_ne : p + 4 ≠ 0)
    (hsum1 : a + b + d = 12 * (p + 2) ^ 2 / (p * (p + 1)) - 3 * up -
      certW7 p * (p * h7) - certW8 p * (p * h8))
    (hsum2 : a ^ 2 + b ^ 2 + d ^ 2 = 36 * (p + 2) / (p + 1) - 3 * up ^ 2 -
      certW7 p * (p * h7) ^ 2 - certW8 p * (p * h8) ^ 2)
    (hsum3 : a ^ 3 + b ^ 3 + d ^ 3 = 180 * p * (p + 2) / ((p + 1) * (p + 4)) - 3 * up ^ 3 -
      certW7 p * (p * h7) ^ 3 - certW8 p * (p * h8) ^ 3) :
    (p * (p + 1) / 12 * (up / p + up / p + up / p + a / p + b / p + d / p) +
      p * (p - 1) / 2 * h7 + 4 * (p + 1) * h8 = (p + 2) ^ 2 * (1 / p)) ∧
    (p * (p + 1) / 12 * ((up / p) ^ 2 + (up / p) ^ 2 + (up / p) ^ 2 +
      (a / p) ^ 2 + (b / p) ^ 2 + (d / p) ^ 2) +
      p * (p - 1) / 2 * h7 ^ 2 + 4 * (p + 1) * h8 ^ 2 =
        (p + 2) ^ 2 * (3 / (p * (p + 2)))) ∧
    (p * (p + 1) / 12 * ((up / p) ^ 3 + (up / p) ^ 3 + (up / p) ^ 3 +
      (a / p) ^ 3 + (b / p) ^ 3 + (d / p) ^ 3) +
      p * (p - 1) / 2 * h7 ^ 3 + 4 * (p + 1) * h8 ^ 3 =
        (p + 2) ^ 2 * (15 / (p * (p + 2) * (p + 4)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum_div : up / p + up / p + up / p + a / p + b / p + d / p =
        (3 * up + (a + b + d)) / p := by ring
    rw [hsum_div, hsum1]
    unfold certW7 certW8
    field_simp
    ring
  · have hsum_div : (up / p) ^ 2 + (up / p) ^ 2 + (up / p) ^ 2 +
        (a / p) ^ 2 + (b / p) ^ 2 + (d / p) ^ 2 =
        (3 * up ^ 2 + (a ^ 2 + b ^ 2 + d ^ 2)) / p ^ 2 := by ring
    rw [hsum_div, hsum2]
    unfold certW7 certW8
    field_simp
    ring
  · have hsum_div : (up / p) ^ 3 + (up / p) ^ 3 + (up / p) ^ 3 +
        (a / p) ^ 3 + (b / p) ^ 3 + (d / p) ^ 3 =
        (3 * up ^ 3 + (a ^ 3 + b ^ 3 + d ^ 3)) / p ^ 3 := by ring
    rw [hsum_div, hsum3]
    unfold certW7 certW8
    field_simp
    ring

lemma weil_equator_sixth_rhs (p : ℝ)
    (hp_ne : p ≠ 0) (_hp2_ne : p + 2 ≠ 0) (hp4_ne : p + 4 ≠ 0) :
    p * (p + 1) / 2 + p * (p - 1) / 2 + 4 * (p + 1) -
      3 * ((p + 2) ^ 2 * (1 / p)) +
      3 * ((p + 2) ^ 2 * (3 / (p * (p + 2)))) -
      (p + 2) ^ 2 * (15 / (p * (p + 2) * (p + 4))) -
      p * (p - 1) / 2 * (c8Cubed p * (1 + 1 / p) ^ 2) -
      4 * (p + 1) * c8Cubed p =
    (p * (p + 1) / 12) * (6 * (c8Cubed p * (1 - 1 / p) ^ 2)) := by
  unfold c8Cubed
  field_simp
  ring

lemma weil_equator_sixth_of_system (p h1 h2 h3 h4 h5 h6 h7 h8 : ℝ)
    (hp_pos : 0 < p) (hp2_ne : p + 2 ≠ 0) (hp4_ne : p + 4 ≠ 0)
    (hsys : SatisfiesWeilHeightSystem p h1 h2 h3 h4 h5 h6 h7 h8) :
    ((1 - h1) ^ 3 + (1 - h2) ^ 3 + (1 - h3) ^ 3 +
      (1 - h4) ^ 3 + (1 - h5) ^ 3 + (1 - h6) ^ 3) =
      6 * (c8Cubed p * (1 - 1 / p) ^ 2) := by
  rcases hsys with ⟨hc7, hc8, hm1, hm2, hm3⟩
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hc7' : (1 - h7) ^ 3 = c8Cubed p * (1 + 1 / p) ^ 2 := by unfold c8Cubed; exact hc7
  have hc8' : (1 - h8) ^ 3 = c8Cubed p := by unfold c8Cubed; exact hc8
  have hlin : (p * (p + 1) / 12) *
      ((1 - h1) ^ 3 + (1 - h2) ^ 3 + (1 - h3) ^ 3 +
        (1 - h4) ^ 3 + (1 - h5) ^ 3 + (1 - h6) ^ 3) =
      p * (p + 1) / 2 + p * (p - 1) / 2 + 4 * (p + 1) -
        3 * ((p + 2) ^ 2 * (1 / p)) +
        3 * ((p + 2) ^ 2 * (3 / (p * (p + 2)))) -
        (p + 2) ^ 2 * (15 / (p * (p + 2) * (p + 4))) -
        p * (p - 1) / 2 * (1 - h7) ^ 3 -
        4 * (p + 1) * (1 - h8) ^ 3 := by
    linear_combination -3 * hm1 + 3 * hm2 - hm3
  rw [hc7', hc8', weil_equator_sixth_rhs p hp_ne hp2_ne hp4_ne] at hlin
  have hcoef_pos : 0 < p * (p + 1) / 12 := by positivity
  exact mul_left_cancel₀ (ne_of_gt hcoef_pos) hlin

/-- Proposition statement produced by a verified `PrimeCert`. -/
def ValidHeightsExist (c : PrimeCert) : Prop :=
  let h1 : ℝ := c.up / c.p
  ∃ h4 h5 h6 h7 h8 : ℝ,
    0 < h7 ∧ h7 < h1 ∧ h1 < h8 ∧ h8 < c.r0 / c.p ∧
    c.r0 / c.p < h4 ∧ h4 < c.r1 / c.p ∧
    c.r1 / c.p < h5 ∧ h5 < c.r2 / c.p ∧
    c.r2 / c.p < h6 ∧ h6 < c.r3 / c.p ∧ c.r3 / c.p < 1 ∧
    SatisfiesWeilHeightSystem c.p h1 h1 h1 h4 h5 h6 h7 h8 ∧
    ((1 - h1) ^ 3 + (1 - h1) ^ 3 + (1 - h1) ^ 3 + (1 - h4) ^ 3 + (1 - h5) ^ 3 + (1 - h6) ^ 3) =
      6 * (c8Cubed c.p * (1 - 1 / c.p) ^ 2)

theorem exists_valid_heights_of_cert (c : PrimeCert) (hcert : ValidPrimeCert c) :
    ValidHeightsExist c := by
  rcases hcert with ⟨hp4, hu7_pos, hu7_lo, hu7_hi, hu7_1,
    hu8_pos, hu8_lo, hu8_hi, hu8_1,
    hph7_pos, hsep1, hsep2, hsep3,
    hr01, hr12, hr23, hr3p, hs1_pos, hs2_pos,
    hFr0_raw, hFr1_raw, hFr2_raw, hFr3_raw⟩
  have hp_pos : 0 < c.p := by linarith only [hp4]
  have hp_ne : c.p ≠ 0 := ne_of_gt hp_pos
  have hc7_0 : 0 < c7Cubed c.p := lt_trans (pow_pos hu7_pos 3) hu7_lo
  have hc7_1 : c7Cubed c.p < 1 := by
    have h1 : c.u7_hi ^ 3 < 1 ^ 3 := pow_three_lt_of_lt hu7_1
    norm_num at h1
    exact lt_trans hu7_hi h1
  have hc8_0 : 0 < c8Cubed c.p := lt_trans (pow_pos hu8_pos 3) hu8_lo
  have hc8_1 : c8Cubed c.p < 1 := by
    have h1 : c.u8_hi ^ 3 < 1 ^ 3 := pow_three_lt_of_lt hu8_1
    norm_num at h1
    exact lt_trans hu8_hi h1
  rcases exists_real_cube_root_in_unit hc7_0 hc7_1 with ⟨u7, _, _, hu7_eq⟩
  rcases exists_real_cube_root_in_unit hc8_0 hc8_1 with ⟨u8, _, _, hu8_eq⟩
  have hu7_gt : c.u7_lo < u7 := lt_of_pow_three_lt (by rw [hu7_eq]; exact hu7_lo)
  have hu7_lt : u7 < c.u7_hi := lt_of_pow_three_lt (by rw [hu7_eq]; exact hu7_hi)
  have hu8_gt : c.u8_lo < u8 := lt_of_pow_three_lt (by rw [hu8_eq]; exact hu8_lo)
  have hu8_lt : u8 < c.u8_hi := lt_of_pow_three_lt (by rw [hu8_eq]; exact hu8_hi)
  set h7 : ℝ := 1 - u7
  set h8 : ℝ := 1 - u8
  have hph7_a : certPh7Lo c < c.p * h7 := by
    unfold certPh7Lo; exact mul_lt_mul_of_pos_left (by linarith only [hu7_lt]) hp_pos
  have hph7_b : c.p * h7 < certPh7Hi c := by
    unfold certPh7Hi; exact mul_lt_mul_of_pos_left (by linarith only [hu7_gt]) hp_pos
  have hph8_a : certPh8Lo c < c.p * h8 := by
    unfold certPh8Lo; exact mul_lt_mul_of_pos_left (by linarith only [hu8_lt]) hp_pos
  have hph8_b : c.p * h8 < certPh8Hi c := by
    unfold certPh8Hi; exact mul_lt_mul_of_pos_left (by linarith only [hu8_gt]) hp_pos
  have hph8_pos : 0 < certPh8Lo c := by
    have hlt7 : certPh7Lo c < certPh7Hi c := lt_trans hph7_a hph7_b
    linarith only [hph7_pos, hlt7, hsep1, hsep2]
  have hw7_pos : 0 < certW7 c.p := by
    unfold certW7; exact div_pos (by linarith only [hp4]) (by linarith only [hp4])
  have hw8_pos : 0 < certW8 c.p := by
    unfold certW8; exact div_pos (by norm_num) hp_pos
  set s1 : ℝ := 12 * (c.p + 2) ^ 2 / (c.p * (c.p + 1)) - 3 * c.up -
      certW7 c.p * (c.p * h7) - certW8 c.p * (c.p * h8)
  set s2 : ℝ := 36 * (c.p + 2) / (c.p + 1) - 3 * c.up ^ 2 -
      certW7 c.p * (c.p * h7) ^ 2 - certW8 c.p * (c.p * h8) ^ 2
  set s3 : ℝ := 180 * c.p * (c.p + 2) / ((c.p + 1) * (c.p + 4)) - 3 * c.up ^ 3 -
      certW7 c.p * (c.p * h7) ^ 3 - certW8 c.p * (c.p * h8) ^ 3
  have hs1_a : certS1Lo c < s1 := by
    have h1 := mul_lt_mul_of_pos_left hph7_b hw7_pos
    have h2 := mul_lt_mul_of_pos_left hph8_b hw8_pos
    dsimp only [s1]; unfold certS1Lo; linarith only [h1, h2]
  have hs1_b : s1 < certS1Hi c := by
    have h1 := mul_lt_mul_of_pos_left hph7_a hw7_pos
    have h2 := mul_lt_mul_of_pos_left hph8_a hw8_pos
    dsimp only [s1]; unfold certS1Hi; linarith only [h1, h2]
  have hs2_a : certS2Lo c < s2 := by
    have h1 := mul_lt_mul_of_pos_left (sq_lt_sq_of_pos_lt (le_of_lt (lt_trans hph7_pos hph7_a)) hph7_b) hw7_pos
    have h2 := mul_lt_mul_of_pos_left (sq_lt_sq_of_pos_lt (le_of_lt (lt_trans hph8_pos hph8_a)) hph8_b) hw8_pos
    dsimp only [s2]; unfold certS2Lo; linarith only [h1, h2]
  have hs2_b : s2 < certS2Hi c := by
    have h1 := mul_lt_mul_of_pos_left (sq_lt_sq_of_pos_lt (le_of_lt hph7_pos) hph7_a) hw7_pos
    have h2 := mul_lt_mul_of_pos_left (sq_lt_sq_of_pos_lt (le_of_lt hph8_pos) hph8_a) hw8_pos
    dsimp only [s2]; unfold certS2Hi; linarith only [h1, h2]
  have hs3_a : certS3Lo c < s3 := by
    have h1 := mul_lt_mul_of_pos_left (pow_three_lt_of_lt hph7_b) hw7_pos
    have h2 := mul_lt_mul_of_pos_left (pow_three_lt_of_lt hph8_b) hw8_pos
    dsimp only [s3]; unfold certS3Lo; linarith only [h1, h2]
  have hs3_b : s3 < certS3Hi c := by
    have h1 := mul_lt_mul_of_pos_left (pow_three_lt_of_lt hph7_a) hw7_pos
    have h2 := mul_lt_mul_of_pos_left (pow_three_lt_of_lt hph8_a) hw8_pos
    dsimp only [s3]; unfold certS3Hi; linarith only [h1, h2]
  set e2 : ℝ := (s1 ^ 2 - s2) / 2
  set e3 : ℝ := (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6
  have he2_a : certE2Lo c < e2 := by
    have hsq := sq_lt_sq_of_pos_lt (le_of_lt hs1_pos) hs1_a
    dsimp only [e2]; unfold certE2Lo; linarith only [hsq, hs2_b]
  have he2_b : e2 < certE2Hi c := by
    have hsq := sq_lt_sq_of_pos_lt (le_of_lt (lt_trans hs1_pos hs1_a)) hs1_b
    dsimp only [e2]; unfold certE2Hi; linarith only [hsq, hs2_a]
  have he3_a : certE3Lo c < e3 := by
    have hcu := pow_three_lt_of_lt hs1_a
    have hpr : s1 * s2 < certS1Hi c * certS2Hi c :=
      mul_lt_mul'' hs1_b hs2_b (le_of_lt (lt_trans hs1_pos hs1_a)) (le_of_lt (lt_trans hs2_pos hs2_a))
    dsimp only [e3]; unfold certE3Lo; linarith only [hcu, hpr, hs3_a]
  have he3_b : e3 < certE3Hi c := by
    have hcu := pow_three_lt_of_lt hs1_b
    have hpr : certS1Lo c * certS2Lo c < s1 * s2 :=
      mul_lt_mul'' hs1_a hs2_a (le_of_lt hs1_pos) (le_of_lt hs2_pos)
    dsimp only [e3]; unfold certE3Hi; linarith only [hcu, hpr, hs3_b]
  have hr0_pos : 0 < c.r0 := lt_trans (lt_trans hph8_pos (lt_trans hph8_a hph8_b)) hsep3
  have hr1_pos : 0 < c.r1 := lt_trans hr0_pos hr01
  have hr2_pos : 0 < c.r2 := lt_trans hr1_pos hr12
  have hr3_pos : 0 < c.r3 := lt_trans hr2_pos hr23
  set F : ℝ → ℝ := fun t => t ^ 3 - s1 * t ^ 2 + e2 * t - e3
  have hFr0 : F c.r0 < 0 := by
    have h1 := mul_lt_mul_of_pos_right hs1_a (sq_pos_of_pos hr0_pos)
    have h2 := mul_lt_mul_of_pos_right he2_b hr0_pos
    dsimp only [F]; linarith only [hFr0_raw, h1, h2, he3_a]
  have hFr1 : 0 < F c.r1 := by
    have h1 := mul_lt_mul_of_pos_right hs1_b (sq_pos_of_pos hr1_pos)
    have h2 := mul_lt_mul_of_pos_right he2_a hr1_pos
    dsimp only [F]; linarith only [hFr1_raw, h1, h2, he3_b]
  have hFr2 : F c.r2 < 0 := by
    have h1 := mul_lt_mul_of_pos_right hs1_a (sq_pos_of_pos hr2_pos)
    have h2 := mul_lt_mul_of_pos_right he2_b hr2_pos
    dsimp only [F]; linarith only [hFr2_raw, h1, h2, he3_a]
  have hFr3 : 0 < F c.r3 := by
    have h1 := mul_lt_mul_of_pos_right hs1_b (sq_pos_of_pos hr3_pos)
    have h2 := mul_lt_mul_of_pos_right he2_a hr3_pos
    dsimp only [F]; linarith only [hFr3_raw, h1, h2, he3_b]
  have hFcont : Continuous F := by continuity
  rcases intermediate_value_Ioo (le_of_lt hr01) hFcont.continuousOn ⟨hFr0, hFr1⟩ with ⟨a, haIoo, ha0⟩
  rcases intermediate_value_Ioo' (le_of_lt hr12) hFcont.continuousOn ⟨hFr2, hFr1⟩ with ⟨b, hbIoo, hb0⟩
  rcases intermediate_value_Ioo (le_of_lt hr23) hFcont.continuousOn ⟨hFr2, hFr3⟩ with ⟨d, hdIoo, hd0⟩
  have hab : a < b := lt_trans haIoo.2 hbIoo.1
  have hbd : b < d := lt_trans hbIoo.2 hdIoo.1
  rcases cubic_roots_power_sums hab hbd ha0 hb0 hd0 with ⟨hsum1, hsum2, hsum3⟩
  unfold ValidHeightsExist
  refine ⟨a / c.p, b / c.p, d / c.p, h7, h8, ?_⟩
  have hp1_ne : c.p + 1 ≠ 0 := by linarith only [hp4]
  have hp2_ne : c.p + 2 ≠ 0 := by linarith only [hp4]
  have hp4_ne : c.p + 4 ≠ 0 := by linarith only [hp4]
  have hdiv_lt : ∀ x y : ℝ, x < y → x / c.p < y / c.p := fun x y hxy =>
    div_lt_div_of_pos_right hxy hp_pos
  have hc7_val : (1 - h7) ^ 3 = (c.p - 1) * (c.p + 2) / (c.p * (c.p + 4)) * (1 + 1 / c.p) ^ 2 := by
    have : 1 - h7 = u7 := by dsimp only [h7]; ring
    rw [this, hu7_eq]; rfl
  have hc8_val : (1 - h8) ^ 3 = (c.p - 1) * (c.p + 2) / (c.p * (c.p + 4)) := by
    have : 1 - h8 = u8 := by dsimp only [h8]; ring
    rw [this, hu8_eq]; rfl
  rcases weil_moments_of_power_sums c.p c.up a b d h7 h8 hp_ne hp1_ne hp2_ne hp4_ne
    hsum1 hsum2 hsum3 with ⟨hm1, hm2, hm3⟩
  have hsys : SatisfiesWeilHeightSystem c.p (c.up / c.p) (c.up / c.p) (c.up / c.p)
      (a / c.p) (b / c.p) (d / c.p) h7 h8 := ⟨hc7_val, hc8_val, hm1, hm2, hm3⟩
  have heq6 := weil_equator_sixth_of_system c.p (c.up / c.p) (c.up / c.p) (c.up / c.p)
      (a / c.p) (b / c.p) (d / c.p) h7 h8 hp_pos hp2_ne hp4_ne hsys
  refine ⟨?_, ?_, ?_, ?_, hdiv_lt _ _ haIoo.1, hdiv_lt _ _ haIoo.2,
    hdiv_lt _ _ hbIoo.1, hdiv_lt _ _ hbIoo.2, hdiv_lt _ _ hdIoo.1, hdiv_lt _ _ hdIoo.2,
    (div_lt_one hp_pos).mpr hr3p, hsys, heq6⟩
  · have hph7_0 : 0 < c.p * h7 := lt_trans hph7_pos hph7_a
    have h7eq : h7 = (c.p * h7) / c.p := by field_simp
    rw [h7eq]; exact div_pos hph7_0 hp_pos
  · have hlt : c.p * h7 < c.up := lt_trans hph7_b hsep1
    have h7eq : h7 = (c.p * h7) / c.p := by field_simp
    rw [h7eq]; exact hdiv_lt _ _ hlt
  · have hlt : c.up < c.p * h8 := lt_trans hsep2 hph8_a
    have h8eq : h8 = (c.p * h8) / c.p := by field_simp
    rw [h8eq]; exact hdiv_lt _ _ hlt
  · have hlt : c.p * h8 < c.r0 := lt_trans hph8_b hsep3
    have h8eq : h8 = (c.p * h8) / c.p := by field_simp
    rw [h8eq]; exact hdiv_lt _ _ hlt

/-! ## 4. Six Kernel-Verified Certificates for $p \in \{7, 11, 13, 17, 19, 23\}$ -/

def cert_p7 : PrimeCert :=
  { p := 7, up := 123 / 500,
    u7_lo := 509173 / 524288, u7_hi := 1018347 / 1048576,
    u8_lo := 465805 / 524288, u8_hi := 931611 / 1048576,
    r0 := 1, r1 := 82 / 25, r2 := 181 / 50, r3 := 381 / 100 }

def cert_p11 : PrimeCert :=
  { p := 11, up := 1 / 4,
    u7_lo := 4009 / 4096, u7_hi := 64145 / 65536,
    u8_lo := 60529 / 65536, u8_hi := 30265 / 32768,
    r0 := 1, r1 := 63 / 25, r2 := 387 / 100, r3 := 237 / 50 }

def cert_p13 : PrimeCert :=
  { p := 13, up := 3 / 10,
    u7_lo := 32151 / 32768, u7_hi := 64303 / 65536,
    u8_lo := 61203 / 65536, u8_hi := 15301 / 16384,
    r0 := 1, r1 := 117 / 50, r2 := 99 / 25, r3 := 121 / 25 }

def cert_p17 : PrimeCert :=
  { p := 17, up := 7 / 20,
    u7_lo := 32265 / 32768, u7_hi := 64531 / 65536,
    u8_lo := 62117 / 65536, u8_hi := 31059 / 32768,
    r0 := 1, r1 := 209 / 100, r2 := 393 / 100, r3 := 126 / 25 }

def cert_p19 : PrimeCert :=
  { p := 19, up := 7 / 20,
    u7_lo := 64615 / 65536, u7_hi := 8077 / 8192,
    u8_lo := 31221 / 32768, u8_hi := 62443 / 65536,
    r0 := 1, r1 := 203 / 100, r2 := 387 / 100, r3 := 513 / 100 }

def cert_p23 : PrimeCert :=
  { p := 23, up := 2 / 5,
    u7_lo := 64747 / 65536, u7_hi := 16187 / 16384,
    u8_lo := 7867 / 8192, u8_hi := 62937 / 65536,
    r0 := 1, r1 := 47 / 25, r2 := 387 / 100, r3 := 521 / 100 }

theorem valid_cert_p7 : ValidPrimeCert cert_p7 := by
  simp only [ValidPrimeCert, cert_p7, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem valid_cert_p11 : ValidPrimeCert cert_p11 := by
  simp only [ValidPrimeCert, cert_p11, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem valid_cert_p13 : ValidPrimeCert cert_p13 := by
  simp only [ValidPrimeCert, cert_p13, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem valid_cert_p17 : ValidPrimeCert cert_p17 := by
  simp only [ValidPrimeCert, cert_p17, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem valid_cert_p19 : ValidPrimeCert cert_p19 := by
  simp only [ValidPrimeCert, cert_p19, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem valid_cert_p23 : ValidPrimeCert cert_p23 := by
  simp only [ValidPrimeCert, cert_p23, certE2Lo, certE2Hi, certE3Lo, certE3Hi,
    certS1Lo, certS1Hi, certS2Lo, certS2Hi, certS3Lo, certS3Hi,
    certPh7Lo, certPh7Hi, certPh8Lo, certPh8Hi, certW7, certW8, c7Cubed, c8Cubed]
  norm_num

theorem weil_valid_heights_p7 : ValidHeightsExist cert_p7 :=
  exists_valid_heights_of_cert cert_p7 valid_cert_p7

theorem weil_valid_heights_p11 : ValidHeightsExist cert_p11 :=
  exists_valid_heights_of_cert cert_p11 valid_cert_p11

theorem weil_valid_heights_p13 : ValidHeightsExist cert_p13 :=
  exists_valid_heights_of_cert cert_p13 valid_cert_p13

theorem weil_valid_heights_p17 : ValidHeightsExist cert_p17 :=
  exists_valid_heights_of_cert cert_p17 valid_cert_p17

theorem weil_valid_heights_p19 : ValidHeightsExist cert_p19 :=
  exists_valid_heights_of_cert cert_p19 valid_cert_p19

theorem weil_valid_heights_p23 : ValidHeightsExist cert_p23 :=
  exists_valid_heights_of_cert cert_p23 valid_cert_p23

#print axioms weil_odd_weighted_3design_moments
#print axioms weil_p5_no_nonneg_heights
#print axioms exists_valid_heights_of_cert
#print axioms weil_valid_heights_p7
#print axioms weil_valid_heights_p11
#print axioms weil_valid_heights_p13
#print axioms weil_valid_heights_p17
#print axioms weil_valid_heights_p19
#print axioms weil_valid_heights_p23

end

end X46X48.Weil7Designs
