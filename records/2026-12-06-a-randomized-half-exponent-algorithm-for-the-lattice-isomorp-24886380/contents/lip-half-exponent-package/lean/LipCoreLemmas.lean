/-
  LipCoreLemmas.lean — Standalone Lean 4.36 formalization of the core algebraic
  and combinatorial lemmas underlying the n^{n/2 + o(n)} General LIP algorithm.

  Zero external dependencies (pure Lean 4 Init/Std); zero `sorry`; zero custom axioms.
  Verified by: lean LipCoreLemmas.lean
-/

namespace LipCoreLemmas

-- ============================================================================
-- Theorem 1: Symmetrized Layer-Cake Identity (used in Gaussian Jump Lemma)
-- ============================================================================

/-- For all integers a, b,
    (max 0 (max a b) - max 0 (min a b)) + (max 0 (max (-a) (-b)) - max 0 (min (-a) (-b)))
      = |a - b|.
    By scaling and taking limits, this gives the exact symmetrized layer-cake identity
    \int_0^\infty (1_{t \in (min(a,b), max(a,b)]} + 1_{t \in (min(-a,-b), max(-a,-b)]}) dt = |a - b|. -/
theorem layer_cake_abs_identity (a b : Int) :
    (max 0 (max a b) - max 0 (min a b)) +
    (max 0 (max (-a) (-b)) - max 0 (min (-a) (-b))) = Int.ofNat (Int.natAbs (a - b)) := by
  have habs : Int.ofNat (Int.natAbs (a - b)) = if 0 ≤ a - b then a - b else -(a - b) := by
    cases h : a - b with
    | ofNat n => simp [Int.natAbs]
    | negSucc n => simp [Int.natAbs]
  rw [habs]
  omega

-- ============================================================================
-- Theorem 2: Eigenvalue Trace Inequality 4 * lambda * (1 - lambda) <= 1
-- ============================================================================

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Cleared-denominator form of 4 * lambda * (1 - lambda) <= 1 for lambda = p / q in [0, 1].
    Used in the Exact Fractional Matroid Connectivity-Matching Theorem to bound
    4 * tr(S_A (I - S_A)) <= #{r : lambda_r in (0, 1)} = lambda_M(A). -/
theorem eigenvalue_four_mul_bound (p q : Int) :
    4 * p * (q - p) ≤ q * q := by
  have h : 0 ≤ (q - 2 * p) * (q - 2 * p) := int_mul_self_nonneg (q - 2 * p)
  have h1 : (q - 2 * p) * (q - 2 * p) = q * q - q * (2 * p) - (2 * p * q - 2 * p * (2 * p)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : q * (2 * p) = 2 * (p * q) := by
    rw [Int.mul_comm q (2 * p), Int.mul_assoc]
  have h3 : 2 * p * q = 2 * (p * q) := Int.mul_assoc 2 p q
  have h4 : 2 * p * (2 * p) = 4 * (p * p) := by
    rw [← Int.mul_assoc, Int.mul_comm (2 * p) 2, ← Int.mul_assoc, Int.mul_assoc]
    rfl
  have h5 : 4 * p * (q - p) = 4 * (p * q) - 4 * (p * p) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  omega

/-- At the boundary eigenvalues lambda = 0 (p = 0) and lambda = 1 (p = q),
    the trace summand 4 * lambda * (1 - lambda) vanishes identically. -/
theorem eigenvalue_vanishes_at_endpoints (p q : Int) (h : p = 0 ∨ p = q) :
    4 * p * (q - p) = 0 := by
  cases h with
  | inl hp => subst hp; simp
  | inr hq => subst hq; simp

-- ============================================================================
-- Theorem 3: Submodularity Decomposition Lemma (Bounds + Pointwise Submodularity)
-- ============================================================================

/-- Pointwise submodularity of the outside-subspace indicator 1_{x not in R}:
    For any membership predicates inR1, inR2, inCap, inCup satisfying
      (inR1 ∧ inR2 -> inCap)  and  ((inR1 ∨ inR2) -> inCup),
    the outside indicator satisfies out(Cap) + out(Cup) <= out(R1) + out(R2). -/
theorem outside_indicator_submodular
    (inR1 inR2 inCap inCup : Bool)
    (hCap : (inR1 && inR2) = true → inCap = true)
    (hCup : (inR1 || inR2) = true → inCup = true) :
    (if inCap then (0 : Nat) else 1) + (if inCup then 0 else 1) ≤
    (if inR1 then 0 else 1) + (if inR2 then 0 else 1) := by
  cases inR1 <;> cases inR2 <;> cases inCap <;> cases inCup <;> simp_all

/-- Exact algebraic core of the Submodularity Decomposition Lemma:
    If 1 <= k <= d, r0 <= k, a0 + 2 * r0 <= d + k (from Edmonds' Matroid Union),
    and (a*, r*) minimizes k * a + d * r (equivalently phi(R) = |P \ R| + (d/k) * dim(R)),
    then a* <= 2 * d AND r* <= 2 * k. -/
theorem submodular_decomposition_bounds
    (d k a0 r0 aStar rStar : Nat)
    (hk_pos : 0 < k)
    (hk_le_d : k ≤ d)
    (hr0_le_k : r0 ≤ k)
    (hedmonds : a0 + 2 * r0 ≤ d + k)
    (hopt : k * aStar + d * rStar ≤ k * a0 + d * r0) :
    aStar ≤ 2 * d ∧ rStar ≤ 2 * k := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le hk_pos hk_le_d
  -- Step 1: Show k * a0 + d * r0 <= 2 * k * d
  have hbound : k * a0 + d * r0 ≤ 2 * k * d := by
    have hmul : k * (a0 + 2 * r0) ≤ k * (d + k) := Nat.mul_le_mul_left k hedmonds
    have hmul' : k * a0 + 2 * k * r0 ≤ k * d + k * k := by
      have hL : k * (a0 + 2 * r0) = k * a0 + 2 * k * r0 := by
        rw [Nat.mul_add]
        have : k * (2 * r0) = 2 * k * r0 := by
          rw [← Nat.mul_assoc, Nat.mul_comm k 2]
        omega
      have hR : k * (d + k) = k * d + k * k := Nat.mul_add k d k
      omega
    by_cases hcase : 2 * k ≤ d
    · -- Case d >= 2k: (d - 2k) * r0 <= (d - 2k) * k
      have hdiff : (d - 2 * k) * r0 ≤ (d - 2 * k) * k := Nat.mul_le_mul_left (d - 2 * k) hr0_le_k
      have hsub1 : (d - 2 * k) * r0 + 2 * k * r0 = d * r0 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcase]
      have hsub2 : (d - 2 * k) * k + 2 * k * k = d * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcase]
      have hcomm : d * k = k * d := Nat.mul_comm d k
      have h2kk : 2 * k * k = k * k + k * k := by
        rw [Nat.mul_assoc, Nat.two_mul]
      have h2kd : 2 * k * d = k * d + k * d := by
        rw [Nat.mul_assoc, Nat.two_mul]
      omega
    · -- Case d < 2k: d * r0 <= 2 * k * r0, and k * k <= k * d
      have hd_le_2k : d ≤ 2 * k := by omega
      have hr : d * r0 ≤ 2 * k * r0 := Nat.mul_le_mul_right r0 hd_le_2k
      have hkk : k * k ≤ k * d := Nat.mul_le_mul_left k hk_le_d
      have h2kd : 2 * k * d = k * d + k * d := by
        rw [Nat.mul_assoc, Nat.two_mul]
      omega
  have hstar : k * aStar + d * rStar ≤ 2 * k * d := Nat.le_trans hopt hbound
  -- Step 2: Deduce aStar <= 2 * d and rStar <= 2 * k
  constructor
  · have ha : k * aStar ≤ k * (2 * d) := by
      have : 2 * k * d = k * (2 * d) := by
        rw [Nat.mul_comm 2 k, Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left ha hk_pos
  · have hr : d * rStar ≤ d * (2 * k) := by
      have : 2 * k * d = d * (2 * k) := Nat.mul_comm (2 * k) d
      omega
    exact Nat.le_of_mul_le_mul_left hr hd_pos

-- ============================================================================
-- Theorem 4: Tight-Flat Chain Subadditivity of Matroid Connectivity
-- ============================================================================

/-- For a matroid M on ground set E and any flat T subset E, define
    lambda_M(A)     = r(A) + r(B) - r(E)
    lambda_{M|T}(A) = r(A cap T) + r(B cap T) - r(T)
    lambda_{M/T}(A) = (r((A \ T) U T) - r(T)) + (r((B \ T) U T) - r(T)) - (r(E) - r(T)).
    From two applications of rank submodularity:
      r(A U T) + r(A cap T) <= r(A) + r(T)
      r(B U T) + r(B cap T) <= r(B) + r(T),
    we obtain lambda_{M|T}(A cap T) + lambda_{M/T}(A \ T) <= lambda_M(A) identically. -/
theorem tight_flat_chain_subadditivity
    (rA rB rE rT rAcapT rBcapT rAunionT rBunionT : Int)
    (hsubA : rAunionT + rAcapT ≤ rA + rT)
    (hsubB : rBunionT + rBcapT ≤ rB + rT) :
    (rAcapT + rBcapT - rT) + ((rAunionT - rT) + (rBunionT - rT) - (rE - rT))
      ≤ rA + rB - rE := by
  omega

-- ============================================================================
-- Theorem 5: Local-Global / CRT Bezout Membership Identity
-- ============================================================================

/-- Abstract Local-Global / CRT Bezout membership principle for any Z-module M
    inside an ambient abelian group (modeled on Z^n or Q^n via scaling):
    If v satisfies D * v in M and m * v in M, and a * D + b * m = 1,
    then v in M. Applied inductively over all p | D, this yields
    L = L_{[1/D]} cap_{p | D} L_{(p)} and CRT injectivity. -/
theorem local_global_bezout_membership
    {V : Type}
    (add : V → V → V)
    (smul : Int → V → V)
    (h_smul_add : ∀ (x y : Int) (v : V), smul (x + y) v = add (smul x v) (smul y v))
    (h_smul_mul : ∀ (x y : Int) (v : V), smul (x * y) v = smul x (smul y v))
    (h_one_smul : ∀ (v : V), smul 1 v = v)
    (inM : V → Prop)
    (hM_add : ∀ u w, inM u → inM w → inM (add u w))
    (hM_smul : ∀ (c : Int) u, inM u → inM (smul c u))
    (D m a b : Int)
    (hbezout : a * D + b * m = 1)
    (v : V)
    (hDv : inM (smul D v))
    (hmv : inM (smul m v)) :
    inM v := by
  have h1 : v = smul 1 v := (h_one_smul v).symm
  rw [h1, ← hbezout, h_smul_add, h_smul_mul, h_smul_mul]
  exact hM_add _ _ (hM_smul a _ hDv) (hM_smul b _ hmv)

-- ============================================================================
-- Theorem 6: Paley-Zygmund Orbit-Free Third-Moment Inequality p_3^2 <= p_2^3
-- ============================================================================

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumCube : List Nat → Nat
  | [] => 0
  | x :: xs => x * x * x + sumCube xs

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

private theorem maxList_sq_le_sumSq : ∀ (L : List Nat), maxList L * maxList L ≤ sumSq L
  | [] => by simp [maxList, sumSq]
  | x :: xs => by
    simp only [maxList, sumSq]
    have ih := maxList_sq_le_sumSq xs
    by_cases h : x ≤ maxList xs
    · rw [Nat.max_eq_right h]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    · have h' : maxList xs ≤ x := by omega
      rw [Nat.max_eq_left h']
      exact Nat.le_add_right _ _

private theorem sumCube_le_max_mul_sumSq : ∀ (L : List Nat), sumCube L ≤ maxList L * sumSq L
  | [] => by simp [sumCube, maxList, sumSq]
  | x :: xs => by
    simp only [sumCube, maxList, sumSq]
    have ih := sumCube_le_max_mul_sumSq xs
    have hx_le : x ≤ max x (maxList xs) := Nat.le_max_left x (maxList xs)
    have hm_le : maxList xs ≤ max x (maxList xs) := Nat.le_max_right x (maxList xs)
    have h1 : x * x * x ≤ max x (maxList xs) * (x * x) := by
      have : x * x * x = x * (x * x) := Nat.mul_assoc x x x
      rw [this]
      exact Nat.mul_le_mul_right (x * x) hx_le
    have h2 : sumCube xs ≤ max x (maxList xs) * sumSq xs :=
      Nat.le_trans ih (Nat.mul_le_mul_right (sumSq xs) hm_le)
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- For any finite list of nonnegative weights q_i (scaled to Nat),
    (sum q_i^3)^2 <= (sum q_i^2)^3, i.e., p_3 <= p_2^{3/2}.
    Used in our Paley-Zygmund birthday-collision proof to eliminate all upper-bound
    assumptions on orbit probabilities. -/
theorem paley_zygmund_p3_sq_le_p2_cube (L : List Nat) :
    sumCube L * sumCube L ≤ sumSq L * sumSq L * sumSq L := by
  have h1 : sumCube L ≤ maxList L * sumSq L := sumCube_le_max_mul_sumSq L
  have h2 : sumCube L * sumCube L ≤ (maxList L * sumSq L) * (maxList L * sumSq L) :=
    Nat.mul_le_mul h1 h1
  have h3 : (maxList L * sumSq L) * (maxList L * sumSq L) =
      (maxList L * maxList L) * (sumSq L * sumSq L) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (sumSq L) (maxList L) (sumSq L),
        Nat.mul_comm (sumSq L) (maxList L), Nat.mul_assoc, ← Nat.mul_assoc]
  have h4 : (maxList L * maxList L) * (sumSq L * sumSq L) ≤
      sumSq L * (sumSq L * sumSq L) :=
    Nat.mul_le_mul_right (sumSq L * sumSq L) (maxList_sq_le_sumSq L)
  have h5 : sumSq L * (sumSq L * sumSq L) = sumSq L * sumSq L * sumSq L :=
    (Nat.mul_assoc _ _ _).symm
  exact Nat.le_trans h2 (by rw [h3, ← h5]; exact h4)

end LipCoreLemmas

#print axioms LipCoreLemmas.layer_cake_abs_identity
#print axioms LipCoreLemmas.eigenvalue_four_mul_bound
#print axioms LipCoreLemmas.eigenvalue_vanishes_at_endpoints
#print axioms LipCoreLemmas.outside_indicator_submodular
#print axioms LipCoreLemmas.submodular_decomposition_bounds
#print axioms LipCoreLemmas.tight_flat_chain_subadditivity
#print axioms LipCoreLemmas.local_global_bezout_membership
#print axioms LipCoreLemmas.paley_zygmund_p3_sq_le_p2_cube
