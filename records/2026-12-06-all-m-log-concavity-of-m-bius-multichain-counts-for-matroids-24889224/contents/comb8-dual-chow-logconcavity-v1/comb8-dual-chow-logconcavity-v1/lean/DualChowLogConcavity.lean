/-
  Core Lean 4 (v4.36.0, zero Mathlib, zero sorry, zero native_decide) formalization
  of the foundational algebraic and combinatorial theorems for Dual Chow Log-Concavity:
    1. `amgm_lc_from_linear`: Exact integer AM-GM reduction from a single linear
       inequality A * m0 >= B * m1 + E * m2 (with 4 * B * E > A^2) to m0^2 > m1 * m2.
    2. `telescoping_flow_nonneg`: General Weak-Bruhat / poset filter telescoping
       duality theorem for arbitrary finite duplicate-free vertex lists V, directed
       nonnegative flow edges E, upward-closed filters U, and integer weights w.
    3. `rank2_all_m_lc`: Unconditional all-m strict log-concavity of M_M(m) for all
       rank-2 matroids (all integers m >= 2, beta_0 >= 0, beta_1 >= 1).
    4. `rank3_m2_sharp_8_over_5`: Instantiation of `telescoping_flow_nonneg` on the
       hardcoded 6-vertex model `V_S3 = [0,1,2,3,4,5]` with hardcoded weights `w_r3_m2`
       (corresponding to A = 5, B = 10, E = 1, 4*B*E/A^2 = 8/5) and single directed
       edge `[(0, 1, 1)]` under the upward-closure hypothesis `U 0 = true -> U 1 = true`
       on `U : Nat -> Bool` (without formalizing S_3 or Weak-Bruhat order inside Lean).
    5. `rank8_chord_no_cross` & `rank9_chord_crosses`: Exact integer proof of the
       Theorem 4(1) phase transition between rank 8 (sum-of-squares positivity for
       every rational lambda = p/q) and rank 9 (strict violation at lambda = 9/512).
-/

namespace DualChowLogConcavity

/-- Helper: x * x >= 0 for any integer x. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn

/-- Theorem 2(2) AM-GM step: if A, B, E, m1, m2 > 0, 4*B*E > A^2, and
    A * m0 >= B * m1 + E * m2, then m0^2 > m1 * m2. -/
theorem amgm_lc_from_linear
    (A B E m0 m1 m2 : Int)
    (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hRatio : A * A < 4 * B * E)
    (hLin : B * m1 + E * m2 ≤ A * m0) :
    m1 * m2 < m0 * m0 := by
  have hSpos : 0 ≤ B * m1 + E * m2 := by
    have h1 : 0 < B * m1 := Int.mul_pos hB hm1
    have h2 : 0 < E * m2 := Int.mul_pos hE hm2
    omega
  have hAm0pos : 0 ≤ A * m0 := Int.le_trans hSpos hLin
  have hSq1 : (B * m1 + E * m2) * (B * m1 + E * m2) ≤ (A * m0) * (A * m0) :=
    Int.mul_le_mul hLin hLin hSpos hAm0pos
  have hDiffSq : 0 ≤ (B * m1 - E * m2) * (B * m1 - E * m2) := int_sq_nonneg _
  have hId : (B * m1 + E * m2) * (B * m1 + E * m2)
      = 4 * B * E * (m1 * m2) + (B * m1 - E * m2) * (B * m1 - E * m2) := by
    grind
  have hAMGM : 4 * B * E * (m1 * m2) ≤ (A * m0) * (A * m0) := by omega
  have hm12 : 0 < m1 * m2 := Int.mul_pos hm1 hm2
  have hStrict : (A * A) * (m1 * m2) < (4 * B * E) * (m1 * m2) :=
    Int.mul_lt_mul_of_pos_right hRatio hm12
  have hEq : (A * m0) * (A * m0) = (A * A) * (m0 * m0) := by grind
  have hProd : (A * A) * (m1 * m2) < (A * A) * (m0 * m0) := by omega
  have hAA : 0 < A * A := Int.mul_pos hA hA
  by_cases hlt : m1 * m2 < m0 * m0
  · exact hlt
  · have hge : m0 * m0 ≤ m1 * m2 := by omega
    have hBad : (A * A) * (m0 * m0) ≤ (A * A) * (m1 * m2) :=
      Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hAA)
    omega

/-- Sum of `g` over vertex list `V` restricted to `U x = true`. -/
def sumOver (V : List Nat) (U : Nat → Bool) (g : Nat → Int) : Int :=
  match V with
  | [] => 0
  | x :: xs => (if U x then g x else 0) + sumOver xs U g

/-- Net outgoing-minus-incoming flow at vertex `x` for directed edge list `E`. -/
def edgeDelta (E : List (Nat × Nat × Int)) (x : Nat) : Int :=
  match E with
  | [] => 0
  | (u, v, f) :: es =>
      (if x == u then f else 0) - (if x == v then f else 0) + edgeDelta es x

theorem sumOver_add (V : List Nat) (U : Nat → Bool) (g1 g2 : Nat → Int) :
    sumOver V U (fun x => g1 x + g2 x) = sumOver V U g1 + sumOver V U g2 := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumOver, ih]
      cases U x <;> simp <;> omega

theorem sumOver_nonneg (V : List Nat) (U : Nat → Bool) (g : Nat → Int)
    (hg : ∀ x ∈ V, 0 ≤ g x) : 0 ≤ sumOver V U g := by
  induction V with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      simp only [sumOver]
      have hx : 0 ≤ g x := hg x (List.Mem.head xs)
      have hxs : 0 ≤ sumOver xs U g := ih (fun y hy => hg y (List.Mem.tail x hy))
      cases U x <;> simp <;> omega

theorem sumOver_zero (V : List Nat) (U : Nat → Bool) :
    sumOver V U (fun _ => 0) = 0 := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumOver, ih]
      cases U x <;> simp

theorem sumOver_indicator (V : List Nat) (hnd : V.Nodup) (U : Nat → Bool) (a : Nat) (f : Int)
    (ha : a ∈ V) :
    sumOver V U (fun x => if x == a then f else 0) = if U a then f else 0 := by
  induction V with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [sumOver]
      by_cases hxa : x = a
      · subst hxa
        have haux : ∀ (L : List Nat), x ∉ L → sumOver L U (fun y => if y == x then f else 0) = 0 := by
          intro L hnot
          induction L with
          | nil => rfl
          | cons z zs ih2 =>
              simp only [sumOver]
              have hzx : z ≠ x := fun h => hnot (h ▸ List.Mem.head zs)
              have hbeq : (z == x) = false := beq_false_of_ne hzx
              have hnot2 : x ∉ zs := fun h => hnot (List.Mem.tail z h)
              rw [hbeq, ih2 hnot2]
              cases U z <;> simp
        rw [haux xs hnd.1]
        simp
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        have ha_xs : a ∈ xs := by
          cases ha with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
        rw [hbeq, ih hnd.2 ha_xs]
        cases U x <;> simp

theorem sumOver_edgeDelta_nonpos
    (V : List Nat) (hnd : V.Nodup) (U : Nat → Bool)
    (E : List (Nat × Nat × Int))
    (hMem : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V)
    (hNonneg : ∀ e ∈ E, 0 ≤ e.2.2)
    (hUpward : ∀ e ∈ E, U e.1 = true → U e.2.1 = true) :
    sumOver V U (edgeDelta E) ≤ 0 := by
  induction E with
  | nil =>
      have h0 : edgeDelta [] = (fun _ => 0) := rfl
      rw [h0, sumOver_zero]
      exact Int.le_refl 0
  | cons e es ih =>
      rcases e with ⟨u, v, f⟩
      have hEdgeMem := hMem (u, v, f) (List.Mem.head es)
      have hf : 0 ≤ f := hNonneg (u, v, f) (List.Mem.head es)
      have hUp : U u = true → U v = true := hUpward (u, v, f) (List.Mem.head es)
      have hStep :
          sumOver V U (edgeDelta ((u, v, f) :: es))
          = sumOver V U (fun x => (if x == u then f else 0) + (if x == v then -f else 0))
            + sumOver V U (edgeDelta es) := by
        have hfun : edgeDelta ((u, v, f) :: es)
            = fun x => ((if x == u then f else 0) + (if x == v then -f else 0)) + edgeDelta es x := by
          funext x
          simp only [edgeDelta]
          cases (x == v) <;> simp <;> omega
        rw [hfun, sumOver_add]
      rw [hStep, sumOver_add, sumOver_indicator V hnd U u f hEdgeMem.1,
          sumOver_indicator V hnd U v (-f) hEdgeMem.2]
      have hTail : sumOver V U (edgeDelta es) ≤ 0 :=
        ih (fun e' he' => hMem e' (List.Mem.tail _ he'))
           (fun e' he' => hNonneg e' (List.Mem.tail _ he'))
           (fun e' he' => hUpward e' (List.Mem.tail _ he'))
      cases hUu : U u
      · cases hUv : U v <;> simp <;> omega
      · have hUv : U v = true := hUp hUu
        rw [hUv]
        simp
        omega

/-- Master Poset-Filter Telescoping Duality Theorem (Theorem 2(2)):
    If every vertex x in V satisfies w(x) + out_flow(x) - in_flow(x) >= 0 for a
    nonnegative directed flow E on V, then sum_{x in U} w(x) >= 0 for EVERY
    upward-closed filter U on (V, E). -/
theorem telescoping_flow_nonneg
    (V : List Nat) (hnd : V.Nodup) (U : Nat → Bool)
    (w : Nat → Int) (E : List (Nat × Nat × Int))
    (hMem : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V)
    (hNonneg : ∀ e ∈ E, 0 ≤ e.2.2)
    (hUpward : ∀ e ∈ E, U e.1 = true → U e.2.1 = true)
    (hCons : ∀ x ∈ V, 0 ≤ w x + edgeDelta E x) :
    0 ≤ sumOver V U w := by
  have hSumRes : 0 ≤ sumOver V U (fun x => w x + edgeDelta E x) :=
    sumOver_nonneg V U (fun x => w x + edgeDelta E x) hCons
  rw [sumOver_add] at hSumRes
  have hDelta : sumOver V U (edgeDelta E) ≤ 0 :=
    sumOver_edgeDelta_nonpos V hnd U E hMem hNonneg hUpward
  omega

/-- Theorem 3 (Rank 2, all integers m >= 2):
    With M2(m) = 2 * M(m) = b0 * m * (m - 1) + b1 * (m + 1) * m,
    M2(m)^2 > M2(m - 1) * M2(m + 1) for all b0 >= 0, b1 >= 1, m >= 2. -/
theorem rank2_all_m_lc (b0 b1 m : Int) (hb0 : 0 ≤ b0) (hb1 : 1 ≤ b1) (hm : 2 ≤ m) :
    (b0 * (m - 1) * (m - 2) + b1 * m * (m - 1)) * (b0 * (m + 1) * m + b1 * (m + 2) * (m + 1))
    < (b0 * m * (m - 1) + b1 * (m + 1) * m) * (b0 * m * (m - 1) + b1 * (m + 1) * m) := by
  have hExpand :
      (b0 * m * (m - 1) + b1 * (m + 1) * m) * (b0 * m * (m - 1) + b1 * (m + 1) * m)
      - (b0 * (m - 1) * (m - 2) + b1 * m * (m - 1)) * (b0 * (m + 1) * m + b1 * (m + 2) * (m + 1))
      = (b0 * b0) * (2 * (m * (m - 1)))
        + (b0 * b1) * (4 * (m * m - 1))
        + (b1 * b1) * (2 * (m * (m + 1))) := by
    grind
  have hT1 : 0 ≤ (b0 * b0) * (2 * (m * (m - 1))) := by
    have h1 : 0 ≤ b0 * b0 := int_sq_nonneg b0
    have h2 : 0 ≤ 2 * (m * (m - 1)) := by
      have hm1 : 0 < m * (m - 1) := Int.mul_pos (by omega) (by omega)
      omega
    exact Int.mul_nonneg h1 h2
  have hT2 : 0 ≤ (b0 * b1) * (4 * (m * m - 1)) := by
    have h1 : 0 ≤ b0 * b1 := Int.mul_nonneg hb0 (by omega)
    have h2 : 0 ≤ 4 * (m * m - 1) := by
      have hmm : 4 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
      omega
    exact Int.mul_nonneg h1 h2
  have hT3 : 0 < (b1 * b1) * (2 * (m * (m + 1))) := by
    have h1 : 0 < b1 * b1 := Int.mul_pos (by omega) (by omega)
    have h2 : 0 < 2 * (m * (m + 1)) := by
      have hm2 : 0 < m * (m + 1) := Int.mul_pos (by omega) (by omega)
      omega
    exact Int.mul_pos h1 h2
  omega

/-- Instantiation of `telescoping_flow_nonneg` on the hardcoded 6-vertex model
    `V_S3 = [0,1,2,3,4,5]`, weights `w_r3_m2` (representing A = 5, B = 10, E = 1,
    4*B*E/A^2 = 8/5: w(0) = -1, w(1..4) = +1, w(5) = 0), and single directed edge
    `(0 -> 1, flow 1)` under the hypothesis `U 0 = true -> U 1 = true` on `Nat -> Bool`.
    (S_3 and the right Weak-Bruhat order themselves are verified in Python/C++17, not in Lean.) -/
def V_S3 : List Nat := [0, 1, 2, 3, 4, 5]
def w_r3_m2 (x : Nat) : Int :=
  if x == 0 then -1 else if x == 5 then 0 else 1
def E_r3_m2 : List (Nat × Nat × Int) := [(0, 1, 1)]

theorem rank3_m2_sharp_8_over_5 (U : Nat → Bool)
    (hUp : U 0 = true → U 1 = true) :
    0 ≤ sumOver V_S3 U w_r3_m2 := by
  apply telescoping_flow_nonneg V_S3 (by decide) U w_r3_m2 E_r3_m2
  · intro e he; simp [E_r3_m2] at he; subst he; decide
  · intro e he; simp [E_r3_m2] at he; subst he; decide
  · intro e he; simp [E_r3_m2] at he; subst he; exact hUp
  · intro x hx
    simp [V_S3] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem 4(1) Sharp Boundary — Rank 8 NEVER crosses for ANY rational lambda = p/q (q > 0):
    Exact sum-of-squares identity proving (9q + 247p)^2 > q * (45q + 6516p). -/
theorem rank8_chord_no_cross (p q : Int) (hq : 0 < q) :
    q * (45 * q + 6516 * p) < (9 * q + 247 * p) * (9 * q + 247 * p) := by
  have hSOS :
      244036 * ((9 * q + 247 * p) * (9 * q + 247 * p) - q * (45 * q + 6516 * p))
      = (122018 * p - 2070 * q) * (122018 * p - 2070 * q) + 4500396 * (q * q) := by
    grind
  have h1 : 0 ≤ (122018 * p - 2070 * q) * (122018 * p - 2070 * q) := int_sq_nonneg _
  have h2 : 0 < q * q := Int.mul_pos hq hq
  omega

/-- Theorem 4(1) Sharp Boundary — Rank 9 STRICTLY crosses at lambda = 9/512:
    (503 * 10 + 9 * 512)^2 < 512 * (503 * 55 + 9 * 19683). -/
theorem rank9_chord_crosses :
    (503 * 10 + 9 * 512 : Int) * (503 * 10 + 9 * 512)
    < 512 * (503 * 55 + 9 * 19683) := by
  decide

end DualChowLogConcavity

#print axioms DualChowLogConcavity.amgm_lc_from_linear
#print axioms DualChowLogConcavity.telescoping_flow_nonneg
#print axioms DualChowLogConcavity.rank2_all_m_lc
#print axioms DualChowLogConcavity.rank3_m2_sharp_8_over_5
#print axioms DualChowLogConcavity.rank8_chord_no_cross
#print axioms DualChowLogConcavity.rank9_chord_crosses
