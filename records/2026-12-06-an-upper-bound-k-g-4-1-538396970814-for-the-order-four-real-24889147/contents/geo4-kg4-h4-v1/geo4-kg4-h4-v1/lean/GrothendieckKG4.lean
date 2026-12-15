/-
Copyright (c) 2026 Aditya Reddy Pullagurla (decomposition.ai).
Released under MIT license.

Core algebraic and structural theorems for the certified H_4-symmetric polytope
upper bound on the order-4 real Grothendieck constant K_G(4):

1. Exact ring laws, √5 irrationality, and sign decision procedure in Z[φ]
   (justifying the 128-bit integer Z[φ] H_4 geometry and BSP cone-cover verifier).
2. Exact Double-Description Cone-Split Soundness Lemmas (`cone_split_pos`, `cone_split_neg`)
   proving (including the boundary `Sp = 0` / `Sm = 0` cases) that binary hyperplane splitting
   of the fundamental H_4 orthoscheme C preserves exact conic hull membership with zero
   topological assumptions.
3. Exact Simplicial Cone Inradius Decomposition (`simplex_cone_inradius_decomp`):
   if u ∈ cone(v_1, v_2, v_3, v_4) with ⟨n, v_j⟩ = d > 0 and ⟨n, u⟩ ≤ 1,
   then d · u is an explicit signed L1-unit combination of {v_1, v_2, v_3, v_4}.
4. Exact Linear Extreme-Point Principle on `[-1, 1]^n` (`linear_cube_le_signs`):
   for every linear functional f and all x ∈ [-1, 1]^n, ∑ f_i x_i ≤ ∑ f_i s_i for signs s_i ∈ {±1}
   (applied twice inside `grothendieck_polytope_reduction` to obtain the bilinear extreme-point bound).
5. Exact Polytope Reduction for the Grothendieck Constant (`grothendieck_polytope_reduction`):
   centrally symmetric polytope inradius η + exact local decomposition α G = ∑ q_k a_k b_k^T
   implies α η² ∑ M_{xy} ⟨u_x, w_y⟩ is bounded by the {±1}-bilinear maximum B.
6. Exact L2-Ball Residual Visibility Shrinkage (`l2_ball_visibility_shrinkage`):
   ν_2 = 1 / (1 + R) gives exact convex combination ν_2 X + (1 - ν_2) Y = (ν_2 v_0) P.

Zero external dependencies; zero `sorry`; zero `native_decide`; standard axioms only.
Compiles directly with Lean 4.36 core (`lean GrothendieckKG4.lean`).
-/

namespace GrothendieckKG4

/-! ### Helper `Rat` order and finite-sum lemmas -/

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have hnn : 0 ≤ a * b⁻¹ := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b⁻¹ ≠ 0 := by
    intro h0
    have h1 : (a * b⁻¹) * b = 0 * b := congrArg (· * b) h0
    have h2 : b⁻¹ * b = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel b (by grind)
    have h3 : a * (b⁻¹ * b) = 0 := by rw [← Rat.mul_assoc]; grind
    rw [h2] at h3
    grind
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (by grind)

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hsub : 0 ≤ c * b - a := by grind
  have hinv : 0 ≤ b⁻¹ := by have := Rat.inv_pos.mpr hb; grind
  have hmul : 0 ≤ (c * b - a) * b⁻¹ := Rat.mul_nonneg hsub hinv
  have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have heq : (c * b - a) * b⁻¹ = c - a / b := by
    rw [Rat.div_def]
    have hd : (c * b - a) * b⁻¹ = c * (b * b⁻¹) - a * b⁻¹ := by grind
    rw [hd, hbb]
    grind
  rw [heq] at hmul
  grind

def sumList {α : Type} (l : List α) (f : α → Rat) : Rat :=
  l.foldr (fun x acc ↦ f x + acc) 0

@[simp] theorem sumList_nil {α : Type} (f : α → Rat) : sumList [] f = 0 := rfl

@[simp] theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ ↦ 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]; grind

theorem sumList_add {α : Type} (l : List α) (f g : α → Rat) :
    sumList l (fun x ↦ f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp; grind
  | cons x xs ih => simp [ih]; grind

theorem sumList_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumList l (fun x ↦ c * f x) = c * sumList l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumList_mul_right {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumList l (fun x ↦ f x * c) = sumList l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumList_nonneg {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ f x := hf x (by simp)
    have hxs : 0 ≤ sumList xs f := ih (fun y hy ↦ hf y (by simp [hy]))
    simp; grind

theorem sumList_eq_zero_of_nonneg {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ x ∈ l, 0 ≤ f x) (hsum : sumList l f = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx
    have ha : 0 ≤ f a := hf a (by simp)
    have has : 0 ≤ sumList as f := sumList_nonneg as f (fun y hy ↦ hf y (by simp [hy]))
    simp only [sumList_cons] at hsum
    have ha0 : f a = 0 := by grind
    have has0 : sumList as f = 0 := by grind
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha0
    · exact ih (fun y hy ↦ hf y (by simp [hy])) has0 x hmem

theorem rat_eq_zero_of_mul_pos {a b : Rat} (hb : 0 < b) (h : a * b = 0) : a = 0 := by
  have h1 : (a * b) * b⁻¹ = 0 * b⁻¹ := congrArg (· * b⁻¹) h
  have h2 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have h3 : a * (b * b⁻¹) = 0 := by rw [← Rat.mul_assoc]; grind
  rw [h2] at h3
  grind

theorem sumList_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : f x ≤ g x := h x (by simp)
    have hxs : sumList xs f ≤ sumList xs g := ih (fun y hy ↦ h y (by simp [hy]))
    simp; grind

theorem sumList_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Rat) :
    sumList la (fun a ↦ sumList lb (fun b ↦ f a b)) =
    sumList lb (fun b ↦ sumList la (fun a ↦ f a b)) := by
  induction la with
  | nil => simp [sumList_zero]
  | cons a as iha => simp [iha, sumList_add]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Rat) (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem sumList_abs_le {α : Type} (l : List α) (f : α → Rat) :
    -sumList l (fun x ↦ ratAbs (f x)) ≤ sumList l f ∧ sumList l f ≤ sumList l (fun x ↦ ratAbs (f x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx1 : -ratAbs (f x) ≤ f x := by
      dsimp only [ratAbs]; split <;> grind
    have hx2 : f x ≤ ratAbs (f x) := by
      dsimp only [ratAbs]; split <;> grind
    simp; grind

/-! ### Section 1: Exact Ring Arithmetic and Sign Decision in `Z[φ]` -/

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def ZPhi.neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def ZPhi.mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

def ZPhi.sign (x : ZPhi) : Int :=
  let A := 2 * x.a + x.b
  let B := x.b
  if A = 0 ∧ B = 0 then 0
  else if A ≥ 0 ∧ B ≥ 0 then 1
  else if A ≤ 0 ∧ B ≤ 0 then -1
  else if A > 0 then (if A * A > 5 * B * B then 1 else -1)
  else (if 5 * B * B > A * A then 1 else -1)

theorem zphi_mul_comm (x y : ZPhi) : ZPhi.mul x y = ZPhi.mul y x := by
  cases x; cases y; simp only [ZPhi.mul]; congr 1 <;> grind

theorem zphi_mul_assoc (x y z : ZPhi) :
    ZPhi.mul (ZPhi.mul x y) z = ZPhi.mul x (ZPhi.mul y z) := by
  cases x; cases y; cases z; simp only [ZPhi.mul]; congr 1 <;> grind

theorem sq_eq_five_sq_imp_zero (m n : Int) (h : m * m = 5 * (n * n)) : m = 0 ∧ n = 0 := by
  suffices ∀ k : Nat, ∀ a b : Nat, a + b ≤ k → a * a = 5 * (b * b) → a = 0 ∧ b = 0 by
    have hm : m.natAbs * m.natAbs = 5 * (n.natAbs * n.natAbs) := by
      have h1 : (m * m).natAbs = (5 * (n * n)).natAbs := congrArg Int.natAbs h
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
      simpa using h1
    have ⟨ha, hb⟩ := this (m.natAbs + n.natAbs) m.natAbs n.natAbs (Nat.le_refl _) hm
    exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩
  intro k
  induction k with
  | zero => intro a b hab _; omega
  | succ k ih =>
    intro a b hab heq
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_cases hb : b = 0
        · exact hb
        · have : 0 < b * b := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
          omega
      exact ⟨rfl, hb0⟩
    · have hmod5 : a % 5 = 0 := by
        have h1 : (a * a) % 5 = 0 := by omega
        have h2 : ((a % 5) * (a % 5)) % 5 = 0 := by rw [← Nat.mul_mod]; exact h1
        have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
        match hrem : a % 5 with
        | 0 => rfl
        | 1 => rw [hrem] at h2; omega
        | 2 => rw [hrem] at h2; omega
        | 3 => rw [hrem] at h2; omega
        | 4 => rw [hrem] at h2; omega
        | n + 5 => omega
      let a' := a / 5
      have ha_eq : a = 5 * a' := by omega
      have hbb : b * b = 5 * (a' * a') := by
        rw [ha_eq] at heq
        have : 5 * (5 * (a' * a')) = 5 * (b * b) := by
          calc 5 * (5 * (a' * a')) = (5 * a') * (5 * a') := by grind
            _ = 5 * (b * b) := heq
        omega
      have hsum : b + a' ≤ k := by omega
      have ⟨hb0, ha'0⟩ := ih b a' hsum hbb
      omega

theorem zphi_sign_neg (x : ZPhi) : ZPhi.sign (ZPhi.neg x) = - ZPhi.sign x := by
  cases x with | mk a b =>
  have hne : ∀ A B : Int, B ≠ 0 → A * A ≠ 5 * B * B := by
    intro A B hB heq
    have h0 := sq_eq_five_sq_imp_zero A B (by grind)
    exact hB h0.2
  suffices hgen : ∀ A B : Int,
      (if (-A) = 0 ∧ (-B) = 0 then (0 : Int)
       else if (-A) ≥ 0 ∧ (-B) ≥ 0 then 1
       else if (-A) ≤ 0 ∧ (-B) ≤ 0 then -1
       else if (-A) > 0 then (if (-A) * (-A) > 5 * (-B) * (-B) then 1 else -1)
       else (if 5 * (-B) * (-B) > (-A) * (-A) then 1 else -1)) =
      -(if A = 0 ∧ B = 0 then (0 : Int)
        else if A ≥ 0 ∧ B ≥ 0 then 1
        else if A ≤ 0 ∧ B ≤ 0 then -1
        else if A > 0 then (if A * A > 5 * B * B then 1 else -1)
        else (if 5 * B * B > A * A then 1 else -1)) by
    have h1 := hgen (2 * a + b) b
    have hA : 2 * (-a) + (-b) = -(2 * a + b) := by omega
    simpa only [ZPhi.neg, ZPhi.sign, hA] using h1
  intro A B
  have hsqA : (-A) * (-A) = A * A := by grind
  have hsqB : 5 * (-B) * (-B) = 5 * B * B := by grind
  by_cases h1 : A = 0 ∧ B = 0
  · rcases h1 with ⟨rfl, rfl⟩; decide
  · have h1n : ¬((-A) = 0 ∧ (-B) = 0) := by omega
    simp only [h1, h1n, ↓reduceIte]
    by_cases h2 : A ≥ 0 ∧ B ≥ 0
    · have h2a : ¬((-A) ≥ 0 ∧ (-B) ≥ 0) := by omega
      have h2b : (-A) ≤ 0 ∧ (-B) ≤ 0 := by omega
      simp only [h2, h2a, h2b, and_self, ↓reduceIte]
    · by_cases h3 : A ≤ 0 ∧ B ≤ 0
      · have h3a : (-A) ≥ 0 ∧ (-B) ≥ 0 := by omega
        simp only [h2, h3, h3a, and_self, ↓reduceIte]; rfl
      · have h2n : ¬((-A) ≥ 0 ∧ (-B) ≥ 0) := by omega
        have h3n : ¬((-A) ≤ 0 ∧ (-B) ≤ 0) := by omega
        simp only [h2, h3, h2n, h3n, ↓reduceIte]
        have hbne : B ≠ 0 := by omega
        have hsqne := hne A B hbne
        by_cases h4 : A > 0
        · have h4n : ¬((-A) > 0) := by omega
          simp only [h4, h4n, ↓reduceIte]
          by_cases h5 : A * A > 5 * B * B
          · have h5n : ¬(5 * (-B) * (-B) > (-A) * (-A)) := by rw [hsqA, hsqB]; omega
            simp [h5, h5n]
          · have h5p : 5 * (-B) * (-B) > (-A) * (-A) := by rw [hsqA, hsqB]; omega
            simp [h5, h5p]
        · have h4p : (-A) > 0 := by omega
          simp only [h4, h4p, ↓reduceIte]
          by_cases h5 : 5 * B * B > A * A
          · have h5n : ¬((-A) * (-A) > 5 * (-B) * (-B)) := by rw [hsqA, hsqB]; omega
            simp [h5, h5n]
          · have h5p : (-A) * (-A) > 5 * (-B) * (-B) := by rw [hsqA, hsqB]; omega
            simp [h5, h5p]

/-! ### Section 2: Exact 4D Vectors and Double-Description Cone-Split Soundness -/

structure Vec4 where
  x0 : Rat
  x1 : Rat
  x2 : Rat
  x3 : Rat
  deriving DecidableEq, Repr

def Vec4.dot (u v : Vec4) : Rat :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def Vec4.scale (c : Rat) (u : Vec4) : Vec4 :=
  ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3⟩

def Vec4.add (u v : Vec4) : Vec4 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

def linComb4 {α : Type} (l : List α) (c : α → Rat) (v : α → Vec4) : Vec4 :=
  ⟨sumList l (fun i ↦ c i * (v i).x0),
   sumList l (fun i ↦ c i * (v i).x1),
   sumList l (fun i ↦ c i * (v i).x2),
   sumList l (fun i ↦ c i * (v i).x3)⟩

/-- **Theorem 2a (Exact Double-Description Cone-Split Soundness, Positive Halfspace).**
Suppose a vector `x = ∑_{p∈P} cp(p)·rp(p) + ∑_{z∈Z} cz(z)·rz(z) + ∑_{n∈N} cn(n)·rn(n)`
with nonnegative weights `cp, cz, cn ≥ 0` lies in the positive halfspace `h · x ≥ 0`,
where `h · rp(p) > 0`, `h · rz(z) = 0`, `h · rn(n) < 0`.
Then (unconditionally, including the boundary case `Sp = 0`) `x` is an explicit nonnegative
linear combination of the zero rays `rz`, the positive rays `rp`, and the exact pairwise
intersection rays `q(p, n) = (h·rp(p))·rn(n) + (-h·rn(n))·rp(p)`, each of which lies on
the splitting hyperplane `h · q(p, n) = 0`. -/
theorem cone_split_pos
    {P Z N : Type} (lP : List P) (lZ : List Z) (lN : List N)
    (rp : P → Vec4) (rz : Z → Vec4) (rn : N → Vec4)
    (cp : P → Rat) (cz : Z → Rat) (cn : N → Rat)
    (h : Vec4)
    (hcp : ∀ p ∈ lP, 0 ≤ cp p)
    (_hcz : ∀ z ∈ lZ, 0 ≤ cz z)
    (hcn : ∀ n ∈ lN, 0 ≤ cn n)
    (hdp : ∀ p ∈ lP, 0 < Vec4.dot h (rp p))
    (hdn : ∀ n ∈ lN, Vec4.dot h (rn n) < 0)
    (h_half : sumList lN (fun n ↦ cn n * (-Vec4.dot h (rn n))) ≤
              sumList lP (fun p ↦ cp p * Vec4.dot h (rp p))) :
    let Sp := sumList lP (fun p ↦ cp p * Vec4.dot h (rp p))
    let Sm := sumList lN (fun n ↦ cn n * (-Vec4.dot h (rn n)))
    let wP (p : P) : Rat := if Sp = 0 then 0 else cp p * ((Sp - Sm) / Sp)
    let wQ (p : P) (n : N) : Rat := if Sp = 0 then 0 else (cp p * cn n) / Sp
    let q (p : P) (n : N) : Vec4 :=
      Vec4.add (Vec4.scale (Vec4.dot h (rp p)) (rn n))
               (Vec4.scale (-Vec4.dot h (rn n)) (rp p))
    (∀ p n, Vec4.dot h (q p n) = 0) ∧
    (∀ p ∈ lP, 0 ≤ wP p) ∧
    (∀ p ∈ lP, ∀ n ∈ lN, 0 ≤ wQ p n) ∧
    ∀ (proj : Vec4 → Rat),
      (∀ a b, proj (Vec4.add a b) = proj a + proj b) →
      (∀ c a, proj (Vec4.scale c a) = c * proj a) →
      sumList lP (fun p ↦ cp p * proj (rp p)) +
      sumList lZ (fun z ↦ cz z * proj (rz z)) +
      sumList lN (fun n ↦ cn n * proj (rn n)) =
      sumList lP (fun p ↦ wP p * proj (rp p)) +
      sumList lZ (fun z ↦ cz z * proj (rz z)) +
      sumList lP (fun p ↦ sumList lN (fun n ↦ wQ p n * proj (q p n))) := by
  intro Sp Sm wP wQ q
  have hSp_nn : 0 ≤ Sp := sumList_nonneg lP _ (fun p hp ↦ Rat.mul_nonneg (hcp p hp) (by have := hdp p hp; grind))
  have hSm_nn : 0 ≤ Sm := sumList_nonneg lN _ (fun n hn ↦ Rat.mul_nonneg (hcn n hn) (by have := hdn n hn; grind))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n
    dsimp only [q, Vec4.dot, Vec4.add, Vec4.scale]
    grind
  · intro p hp
    dsimp only [wP]
    by_cases hSp0 : Sp = 0
    · simp [hSp0]
    · simp only [hSp0, ↓reduceIte]
      have hSp : 0 < Sp := by grind
      have h_ratio_nn : 0 ≤ (Sp - Sm) / Sp := rat_div_nonneg (by grind) hSp
      exact Rat.mul_nonneg (hcp p hp) h_ratio_nn
  · intro p hp n hn
    dsimp only [wQ]
    by_cases hSp0 : Sp = 0
    · simp [hSp0]
    · simp only [hSp0, ↓reduceIte]
      have hSp : 0 < Sp := by grind
      exact rat_div_nonneg (Rat.mul_nonneg (hcp p hp) (hcn n hn)) hSp
  · intro proj hadd hscale
    by_cases hSp0 : Sp = 0
    · have hcp0 : ∀ p ∈ lP, cp p = 0 := by
        intro p hp
        have hterm0 := sumList_eq_zero_of_nonneg lP (fun p ↦ cp p * Vec4.dot h (rp p))
          (fun p' hp' ↦ Rat.mul_nonneg (hcp p' hp') (by have := hdp p' hp'; grind)) hSp0 p hp
        exact rat_eq_zero_of_mul_pos (hdp p hp) hterm0
      have hSm0 : Sm = 0 := by grind
      have hcn0 : ∀ n ∈ lN, cn n = 0 := by
        intro n hn
        have hterm0 := sumList_eq_zero_of_nonneg lN (fun n ↦ cn n * (-Vec4.dot h (rn n)))
          (fun n' hn' ↦ Rat.mul_nonneg (hcn n' hn') (by have := hdn n' hn'; grind)) hSm0 n hn
        exact rat_eq_zero_of_mul_pos (by have := hdn n hn; grind) hterm0
      have hlP0 : sumList lP (fun p ↦ cp p * proj (rp p)) = 0 := by
        rw [sumList_congr lP _ (fun _ ↦ 0) (fun p hp ↦ by rw [hcp0 p hp]; grind), sumList_zero]
      have hlN0 : sumList lN (fun n ↦ cn n * proj (rn n)) = 0 := by
        rw [sumList_congr lN _ (fun _ ↦ 0) (fun n hn ↦ by rw [hcn0 n hn]; grind), sumList_zero]
      have hwP0 : sumList lP (fun p ↦ wP p * proj (rp p)) = 0 := by
        rw [sumList_congr lP _ (fun _ ↦ 0) (fun p _ ↦ by dsimp only [wP]; simp [hSp0]), sumList_zero]
      have hwQ0 : sumList lP (fun p ↦ sumList lN (fun n ↦ wQ p n * proj (q p n))) = 0 := by
        have hinner0 : ∀ p ∈ lP, sumList lN (fun n ↦ wQ p n * proj (q p n)) = 0 := by
          intro p _
          rw [sumList_congr lN _ (fun _ ↦ 0) (fun n _ ↦ by dsimp only [wQ]; simp [hSp0]), sumList_zero]
        rw [sumList_congr lP _ (fun _ ↦ 0) hinner0, sumList_zero]
      rw [hlP0, hlN0, hwP0, hwQ0]
    · have hSp : 0 < Sp := by grind
      have hSp_ne : Sp ≠ 0 := hSp0
      have hwP_eq : ∀ p, wP p = cp p * ((Sp - Sm) / Sp) := by
        intro p; dsimp only [wP]; simp [hSp0]
      have hwQ_eq : ∀ p n, wQ p n = (cp p * cn n) / Sp := by
        intro p n; dsimp only [wQ]; simp [hSp0]
      simp only [hwP_eq, hwQ_eq]
      have h_inner :
          sumList lP (fun p ↦ sumList lN (fun n ↦ ((cp p * cn n) / Sp) * proj (q p n))) =
          sumList lN (fun n ↦ cn n * proj (rn n)) +
          sumList lP (fun p ↦ (cp p * (Sm / Sp)) * proj (rp p)) := by
        have hstep1 :
            sumList lP (fun p ↦ sumList lN (fun n ↦ ((cp p * cn n) / Sp) * proj (q p n))) =
            sumList lP (fun p ↦ sumList lN (fun n ↦
              ((cp p * Vec4.dot h (rp p)) / Sp) * (cn n * proj (rn n)) +
              (cp p * proj (rp p) / Sp) * (cn n * (-Vec4.dot h (rn n))))) := by
          apply sumList_congr; intro p _
          apply sumList_congr; intro n _
          dsimp only [q]
          rw [hadd, hscale, hscale]
          rw [Rat.div_def, Rat.div_def, Rat.div_def]
          grind
        rw [hstep1]
        have hsplit :
            sumList lP (fun p ↦ sumList lN (fun n ↦
              ((cp p * Vec4.dot h (rp p)) / Sp) * (cn n * proj (rn n)) +
              (cp p * proj (rp p) / Sp) * (cn n * (-Vec4.dot h (rn n))))) =
            sumList lP (fun p ↦ sumList lN (fun n ↦
              ((cp p * Vec4.dot h (rp p)) / Sp) * (cn n * proj (rn n)))) +
            sumList lP (fun p ↦ sumList lN (fun n ↦
              (cp p * proj (rp p) / Sp) * (cn n * (-Vec4.dot h (rn n))))) := by
          rw [← sumList_add]
          apply sumList_congr; intro p _
          exact sumList_add lN _ _
        rw [hsplit]
        congr 1
        · rw [sumList_swap]
          apply sumList_congr; intro n _
          rw [sumList_mul_right]
          have hSp_div : sumList lP (fun p ↦ (cp p * Vec4.dot h (rp p)) / Sp) = 1 := by
            have hrw : sumList lP (fun p ↦ (cp p * Vec4.dot h (rp p)) / Sp) =
                sumList lP (fun p ↦ (1 / Sp) * (cp p * Vec4.dot h (rp p))) := by
              apply sumList_congr; intro p _; rw [Rat.div_def, Rat.div_def]; grind
            rw [hrw, sumList_mul_left]
            change (1 / Sp) * Sp = 1
            rw [Rat.div_def]
            have hinv : Sp⁻¹ * Sp = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel Sp hSp_ne
            grind
          rw [hSp_div]; grind
        · apply sumList_congr; intro p _
          rw [sumList_mul_left]
          change (cp p * proj (rp p) / Sp) * Sm = cp p * (Sm / Sp) * proj (rp p)
          rw [Rat.div_def, Rat.div_def]; grind
      rw [h_inner]
      have hP_combine :
          sumList lP (fun p ↦ cp p * ((Sp - Sm) / Sp) * proj (rp p)) +
          sumList lP (fun p ↦ cp p * (Sm / Sp) * proj (rp p)) =
          sumList lP (fun p ↦ cp p * proj (rp p)) := by
        rw [← sumList_add]
        apply sumList_congr; intro p _
        have hfrac : (Sp - Sm) / Sp + Sm / Sp = 1 := by
          rw [Rat.div_def, Rat.div_def]
          have hinv : Sp * Sp⁻¹ = 1 := Rat.mul_inv_cancel Sp hSp_ne
          grind
        grind
      grind

/-- **Theorem 2b (Exact Double-Description Cone-Split Soundness, Negative Halfspace).**
Symmetric companion of `cone_split_pos` for `h · x ≤ 0`, deduced directly by negating `h`
and reusing the exact same intersection rays `q(p, n) = (h·rp(p))·rn(n) + (-h·rn(n))·rp(p)`. -/
theorem cone_split_neg
    {P Z N : Type} (lP : List P) (lZ : List Z) (lN : List N)
    (rp : P → Vec4) (rz : Z → Vec4) (rn : N → Vec4)
    (cp : P → Rat) (cz : Z → Rat) (cn : N → Rat)
    (h : Vec4)
    (hcp : ∀ p ∈ lP, 0 ≤ cp p)
    (hcz : ∀ z ∈ lZ, 0 ≤ cz z)
    (hcn : ∀ n ∈ lN, 0 ≤ cn n)
    (hdp : ∀ p ∈ lP, 0 < Vec4.dot h (rp p))
    (hdn : ∀ n ∈ lN, Vec4.dot h (rn n) < 0)
    (h_half : sumList lP (fun p ↦ cp p * Vec4.dot h (rp p)) ≤
              sumList lN (fun n ↦ cn n * (-Vec4.dot h (rn n)))) :
    let Sp := sumList lP (fun p ↦ cp p * Vec4.dot h (rp p))
    let Sm := sumList lN (fun n ↦ cn n * (-Vec4.dot h (rn n)))
    let wN (n : N) : Rat := if Sm = 0 then 0 else cn n * ((Sm - Sp) / Sm)
    let wQ (n : N) (p : P) : Rat := if Sm = 0 then 0 else (cn n * cp p) / Sm
    let q (p : P) (n : N) : Vec4 :=
      Vec4.add (Vec4.scale (Vec4.dot h (rp p)) (rn n))
               (Vec4.scale (-Vec4.dot h (rn n)) (rp p))
    (∀ p n, Vec4.dot h (q p n) = 0) ∧
    (∀ n ∈ lN, 0 ≤ wN n) ∧
    (∀ n ∈ lN, ∀ p ∈ lP, 0 ≤ wQ n p) ∧
    ∀ (proj : Vec4 → Rat),
      (∀ a b, proj (Vec4.add a b) = proj a + proj b) →
      (∀ c a, proj (Vec4.scale c a) = c * proj a) →
      sumList lP (fun p ↦ cp p * proj (rp p)) +
      sumList lZ (fun z ↦ cz z * proj (rz z)) +
      sumList lN (fun n ↦ cn n * proj (rn n)) =
      sumList lN (fun n ↦ wN n * proj (rn n)) +
      sumList lZ (fun z ↦ cz z * proj (rz z)) +
      sumList lN (fun n ↦ sumList lP (fun p ↦ wQ n p * proj (q p n))) := by
  intro Sp Sm wN wQ q
  let mh : Vec4 := Vec4.scale (-1) h
  have hdot_mh : ∀ v, Vec4.dot mh v = -Vec4.dot h v := by
    intro v; dsimp only [mh, Vec4.dot, Vec4.scale]; grind
  have hdp' : ∀ n ∈ lN, 0 < Vec4.dot mh (rn n) := by
    intro n hn; rw [hdot_mh]; have := hdn n hn; grind
  have hdn' : ∀ p ∈ lP, Vec4.dot mh (rp p) < 0 := by
    intro p hp; rw [hdot_mh]; have := hdp p hp; grind
  have hSp_eq : sumList lP (fun p ↦ cp p * (-Vec4.dot mh (rp p))) = Sp := by
    apply sumList_congr; intro p _; rw [hdot_mh]; grind
  have hSm_eq : sumList lN (fun n ↦ cn n * Vec4.dot mh (rn n)) = Sm := by
    apply sumList_congr; intro n _; rw [hdot_mh]
  have h_half' : sumList lP (fun p ↦ cp p * (-Vec4.dot mh (rp p))) ≤
                 sumList lN (fun n ↦ cn n * Vec4.dot mh (rn n)) := by
    rw [hSp_eq, hSm_eq]; exact h_half
  have hpos := cone_split_pos lN lZ lP rn rz rp cn cz cp mh hcn hcz hcp hdp' hdn' h_half'
  have hq_eq : ∀ p n,
      Vec4.add (Vec4.scale (Vec4.dot mh (rn n)) (rp p))
               (Vec4.scale (-Vec4.dot mh (rp p)) (rn n)) = q p n := by
    intro p n
    dsimp only [q, mh, Vec4.dot, Vec4.add, Vec4.scale]
    cases rp p; cases rn n; congr 1 <;> grind
  rcases hpos with ⟨_, hwN', hwQ', hlin'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n; dsimp only [q, Vec4.dot, Vec4.add, Vec4.scale]; grind
  · intro n hn; simpa only [wN, hSm_eq, hSp_eq] using hwN' n hn
  · intro n hn p hp; simpa only [wQ, hSm_eq] using hwQ' n hn p hp
  · intro proj hadd hscale
    have hlin := hlin' proj hadd hscale
    simp only [hSm_eq, hSp_eq, hq_eq] at hlin
    dsimp only [wN, wQ]
    grind

/-! ### Section 3: Exact Simplicial Cone Inradius Decomposition -/

/-- **Theorem 3 (Simplicial Cone Inradius Decomposition).**
If `u = c1*v1 + c2*v2 + c3*v3 + c4*v4` with `c_j ≥ 0`, and `n` satisfies
`n · v_j = d > 0` for `j = 1..4` and `n · u ≤ 1`, then `w_j = d * c_j ≥ 0`
satisfy `w1 + w2 + w3 + w4 ≤ 1`, and `d · u = w1*v1 + w2*v2 + w3*v3 + w4*v4`
(a signed L1-unit combination of `{v1, v2, v3, v4}`, hence in `conv(±{v1, v2, v3, v4})`). -/
theorem simplex_cone_inradius_decomp
    (v1 v2 v3 v4 u n : Vec4) (c1 c2 c3 c4 d : Rat)
    (hd : 0 < d)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hu : u = Vec4.add (Vec4.add (Vec4.scale c1 v1) (Vec4.scale c2 v2))
                       (Vec4.add (Vec4.scale c3 v3) (Vec4.scale c4 v4)))
    (hv1 : Vec4.dot n v1 = d) (hv2 : Vec4.dot n v2 = d)
    (hv3 : Vec4.dot n v3 = d) (hv4 : Vec4.dot n v4 = d)
    (hnu : Vec4.dot n u ≤ 1) :
    let w1 := d * c1
    let w2 := d * c2
    let w3 := d * c3
    let w4 := d * c4
    let w0 := (1 - (w1 + w2 + w3 + w4)) / 2
    (0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧ 0 ≤ w0) ∧
    (w1 + w2 + w3 + w4 + w0 + w0 = 1) ∧
    Vec4.scale d u =
      Vec4.add (Vec4.add (Vec4.scale (w1 + w0) v1) (Vec4.scale w0 (Vec4.scale (-1) v1)))
               (Vec4.add (Vec4.scale w2 v2) (Vec4.add (Vec4.scale w3 v3) (Vec4.scale w4 v4))) := by
  intro w1 w2 w3 w4 w0
  have hsum : w1 + w2 + w3 + w4 = Vec4.dot n u := by
    rw [hu]
    dsimp only [w1, w2, w3, w4, Vec4.dot, Vec4.add, Vec4.scale] at *
    grind
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Rat.mul_nonneg (by grind) hc1, Rat.mul_nonneg (by grind) hc2,
            Rat.mul_nonneg (by grind) hc3, Rat.mul_nonneg (by grind) hc4, ?_⟩
    dsimp only [w0]; grind
  · dsimp only [w0]; grind
  · rw [hu]
    cases v1; cases v2; cases v3; cases v4
    dsimp only [w1, w2, w3, w4, w0, Vec4.add, Vec4.scale]
    congr 1 <;> grind

/-! ### Section 4: Bilinear Extreme-Point Principle & Grothendieck Polytope Upper Bound -/

/-- **Theorem 4 (Exact Linear Extreme-Point Principle on `[-1, 1]^n`).**
For any linear functional `f` over a finite index list `l` and any vector `x` with `-1 ≤ x_i ≤ 1`,
`∑_{i ∈ l} f_i x_i ≤ ∑_{i ∈ l} |f_i|`, which is attained by `s_i ∈ {-1, +1}` with `s_i = sign(f_i)`.
Applied twice inside `grothendieck_polytope_reduction` to bound bilinear forms on `[-1, 1]^{m1} × [-1, 1]^{m2}`. -/
theorem linear_cube_le_signs {α : Type} (l : List α) (f x : α → Rat)
    (hx : ∀ i ∈ l, -1 ≤ x i ∧ x i ≤ 1) :
    let s (i : α) : Rat := if 0 ≤ f i then 1 else -1
    (∀ i, s i = 1 ∨ s i = -1) ∧
    sumList l (fun i ↦ f i * x i) ≤ sumList l (fun i ↦ f i * s i) := by
  intro s
  constructor
  · intro i; dsimp only [s]; split <;> simp
  · apply sumList_le
    intro i hi
    have ⟨hlo, hhi⟩ := hx i hi
    dsimp only [s]
    split
    · rename_i hfi
      have : 0 ≤ f i * (1 - x i) := Rat.mul_nonneg hfi (by grind)
      grind
    · rename_i hfi
      have : 0 ≤ (-f i) * (x i + 1) := Rat.mul_nonneg (by grind) (by grind)
      grind

/-- **Theorem 5 (Exact Two-Sided Polytope Reduction for `K_G(d)` — Designolle-Vértesi-Pokutta Prop. 1).**
Suppose:
  1. For each Alice input `x`, `η · u_x = ∑_{i ∈ V} c(x, i) v_i` with `∑_i |c(x, i)| ≤ 1`.
  2. For each Bob input `y`, `η · w_y = ∑_{j ∈ V} d(y, j) v_j` with `∑_j |d(y, j)| ≤ 1`.
  3. The Gram matrix satisfies the local decomposition
     `α · ⟨v_i, v_j⟩ = ∑_{k ∈ K} q(k) a(k, i) b(k, j)` with `q(k) ≥ 0`, `∑ q(k) = 1`, `a, b ∈ {±1}`.
Then for EVERY matrix `M`:
  `α · η² · ∑_{x, y} M(x, y) ⟨u_x, w_y⟩ = ∑_{k ∈ K} q(k) ∑_{x, y} M(x, y) ã(k, x) b̃(k, y)`
where every effective coordinate satisfies `-1 ≤ ã(k, x) ≤ 1` and `-1 ≤ b̃(k, y) ≤ 1`!
Hence if `∑_{x,y} M(x,y) s_x t_y ≤ B` for all `s_x, t_y ∈ {±1}`, then
`α · η² · ∑_{x, y} M(x, y) ⟨u_x, w_y⟩ ≤ B`, i.e., `K_G(4) ≤ 1 / (α η²)`. -/
theorem grothendieck_polytope_reduction
    {X Y I K : Type} (lX : List X) (lY : List Y) (lI : List I) (lK : List K)
    (M : X → Y → Rat)
    (u : X → Vec4) (w : Y → Vec4) (v : I → Vec4)
    (η α B : Rat)
    (c : X → I → Rat) (d : Y → I → Rat)
    (q : K → Rat) (a b : K → I → Rat)
    (hc_l1 : ∀ x ∈ lX, sumList lI (fun i ↦ ratAbs (c x i)) ≤ 1)
    (hd_l1 : ∀ y ∈ lY, sumList lI (fun j ↦ ratAbs (d y j)) ≤ 1)
    (hu_rep : ∀ x ∈ lX, Vec4.scale η (u x) = linComb4 lI (c x) v)
    (hw_rep : ∀ y ∈ lY, Vec4.scale η (w y) = linComb4 lI (d y) v)
    (hq_nn : ∀ k ∈ lK, 0 ≤ q k)
    (hq_sum : sumList lK q = 1)
    (ha_pm : ∀ k ∈ lK, ∀ i ∈ lI, a k i = 1 ∨ a k i = -1)
    (hb_pm : ∀ k ∈ lK, ∀ j ∈ lI, b k j = 1 ∨ b k j = -1)
    (h_local : ∀ i ∈ lI, ∀ j ∈ lI,
      α * Vec4.dot (v i) (v j) = sumList lK (fun k ↦ q k * a k i * b k j))
    (h_B : ∀ (s : X → Rat) (t : Y → Rat),
      (∀ x, s x = 1 ∨ s x = -1) → (∀ y, t y = 1 ∨ t y = -1) →
      sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * s x * t y)) ≤ B) :
    α * (η * η) * sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * Vec4.dot (u x) (w y))) ≤ B := by
  let aTilde (k : K) (x : X) : Rat := sumList lI (fun i ↦ c x i * a k i)
  let bTilde (k : K) (y : Y) : Rat := sumList lI (fun j ↦ d y j * b k j)
  -- Step 1: Show every aTilde(k, x) and bTilde(k, y) lies in [-1, 1]
  have ha_bnd : ∀ k ∈ lK, ∀ x ∈ lX, -1 ≤ aTilde k x ∧ aTilde k x ≤ 1 := by
    intro k hk x hx
    have habs := sumList_abs_le lI (fun i ↦ c x i * a k i)
    have heq : sumList lI (fun i ↦ ratAbs (c x i * a k i)) = sumList lI (fun i ↦ ratAbs (c x i)) := by
      apply sumList_congr; intro i hi
      rcases ha_pm k hk i hi with h1 | h1 <;> rw [h1]
      · dsimp only [ratAbs]; grind
      · dsimp only [ratAbs]; split <;> split <;> grind
    have hl1 := hc_l1 x hx
    dsimp only [aTilde]
    rw [heq] at habs
    grind
  have hb_bnd : ∀ k ∈ lK, ∀ y ∈ lY, -1 ≤ bTilde k y ∧ bTilde k y ≤ 1 := by
    intro k hk y hy
    have habs := sumList_abs_le lI (fun j ↦ d y j * b k j)
    have heq : sumList lI (fun j ↦ ratAbs (d y j * b k j)) = sumList lI (fun j ↦ ratAbs (d y j)) := by
      apply sumList_congr; intro j hj
      rcases hb_pm k hk j hj with h1 | h1 <;> rw [h1]
      · dsimp only [ratAbs]; grind
      · dsimp only [ratAbs]; split <;> split <;> grind
    have hl1 := hd_l1 y hy
    dsimp only [bTilde]
    rw [heq] at habs
    grind
  -- Step 2: Bilinear expansion for each (x, y):
  -- α * η² * ⟨u_x, w_y⟩ = ∑_k q_k * aTilde(k, x) * bTilde(k, y)
  have h_entry : ∀ x ∈ lX, ∀ y ∈ lY,
      α * (η * η) * Vec4.dot (u x) (w y) =
      sumList lK (fun k ↦ q k * aTilde k x * bTilde k y) := by
    intro x hx y hy
    have hdot_eta : (η * η) * Vec4.dot (u x) (w y) =
        Vec4.dot (Vec4.scale η (u x)) (Vec4.scale η (w y)) := by
      dsimp only [Vec4.dot, Vec4.scale]; grind
    have hdot_lin :
        Vec4.dot (linComb4 lI (c x) v) (linComb4 lI (d y) v) =
        sumList lI (fun i ↦ sumList lI (fun j ↦ c x i * d y j * Vec4.dot (v i) (v j))) := by
      -- Expand each of the 4 coordinates using bilinearity of sumList
      have hcoord : ∀ (p : Vec4 → Rat),
          sumList lI (fun i ↦ c x i * p (v i)) * sumList lI (fun j ↦ d y j * p (v j)) =
          sumList lI (fun i ↦ sumList lI (fun j ↦ c x i * d y j * (p (v i) * p (v j)))) := by
        intro p
        rw [← sumList_mul_right]
        apply sumList_congr; intro i _
        rw [← sumList_mul_left]
        apply sumList_congr; intro j _
        grind
      dsimp only [Vec4.dot, linComb4]
      rw [hcoord Vec4.x0, hcoord Vec4.x1, hcoord Vec4.x2, hcoord Vec4.x3]
      rw [← sumList_add, ← sumList_add, ← sumList_add]
      apply sumList_congr; intro i _
      rw [← sumList_add, ← sumList_add, ← sumList_add]
      apply sumList_congr; intro j _
      grind
    rw [show α * (η * η) * Vec4.dot (u x) (w y) = α * ((η * η) * Vec4.dot (u x) (w y)) by grind]
    rw [hdot_eta, hu_rep x hx, hw_rep y hy, hdot_lin]
    rw [← sumList_mul_left]
    have h1 : sumList lI (fun i ↦ α * sumList lI (fun j ↦ c x i * d y j * Vec4.dot (v i) (v j))) =
        sumList lI (fun i ↦ sumList lI (fun j ↦
          sumList lK (fun k ↦ q k * (c x i * a k i) * (d y j * b k j)))) := by
      apply sumList_congr; intro i hi
      rw [← sumList_mul_left]
      apply sumList_congr; intro j hj
      have hl := h_local i hi j hj
      have hmul : α * (c x i * d y j * Vec4.dot (v i) (v j)) =
          (c x i * d y j) * (α * Vec4.dot (v i) (v j)) := by grind
      rw [hmul, hl, ← sumList_mul_left]
      apply sumList_congr; intro k _
      grind
    rw [h1]
    have h2 : sumList lI (fun i ↦ sumList lI (fun j ↦
          sumList lK (fun k ↦ q k * (c x i * a k i) * (d y j * b k j)))) =
        sumList lK (fun k ↦ q k * aTilde k x * bTilde k y) := by
      have hswap_inner : ∀ i,
          sumList lI (fun j ↦ sumList lK (fun k ↦ q k * (c x i * a k i) * (d y j * b k j))) =
          sumList lK (fun k ↦ sumList lI (fun j ↦ q k * (c x i * a k i) * (d y j * b k j))) :=
        fun i ↦ sumList_swap lI lK _
      rw [sumList_congr lI _ _ (fun i _ ↦ hswap_inner i), sumList_swap]
      apply sumList_congr; intro k _
      dsimp only [aTilde, bTilde]
      have h3 : sumList lI (fun i ↦ sumList lI (fun j ↦ q k * (c x i * a k i) * (d y j * b k j))) =
          sumList lI (fun i ↦ (q k * (c x i * a k i)) * sumList lI (fun j ↦ d y j * b k j)) := by
        apply sumList_congr; intro i _; rw [← sumList_mul_left]
      rw [h3, sumList_mul_right, sumList_mul_left]
    exact h2
  -- Step 3: For each k ∈ lK, bound ∑_{x,y} M(x,y) aTilde(k,x) bTilde(k,y) ≤ B via extreme points!
  have hk_bnd : ∀ k ∈ lK,
      sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * aTilde k x * bTilde k y)) ≤ B := by
    intro k hk
    -- First round aTilde(k, ·) to signs s(x) ∈ {±1}
    let fA (x : X) : Rat := sumList lY (fun y ↦ M x y * bTilde k y)
    have h_rew1 :
        sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * aTilde k x * bTilde k y)) =
        sumList lX (fun x ↦ fA x * aTilde k x) := by
      apply sumList_congr; intro x _
      dsimp only [fA]; rw [← sumList_mul_right]
      apply sumList_congr; intro y _; grind
    have ⟨hs_pm, hs_le⟩ := linear_cube_le_signs lX fA (aTilde k) (fun x hx ↦ ha_bnd k hk x hx)
    let s (x : X) : Rat := if 0 ≤ fA x then 1 else -1
    -- Next round bTilde(k, ·) to signs t(y) ∈ {±1}
    let fB (y : Y) : Rat := sumList lX (fun x ↦ M x y * s x)
    have h_rew2 :
        sumList lX (fun x ↦ fA x * s x) = sumList lY (fun y ↦ fB y * bTilde k y) := by
      have ha_exp : sumList lX (fun x ↦ fA x * s x) =
          sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * s x * bTilde k y)) := by
        apply sumList_congr; intro x _
        dsimp only [fA]; rw [← sumList_mul_right]
        apply sumList_congr; intro y _; grind
      rw [ha_exp, sumList_swap]
      apply sumList_congr; intro y _
      dsimp only [fB]; rw [← sumList_mul_right]
    have ⟨ht_pm, ht_le⟩ := linear_cube_le_signs lY fB (bTilde k) (fun y hy ↦ hb_bnd k hk y hy)
    let t (y : Y) : Rat := if 0 ≤ fB y then 1 else -1
    have h_rew3 :
        sumList lY (fun y ↦ fB y * t y) =
        sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * s x * t y)) := by
      have hb_exp : sumList lY (fun y ↦ fB y * t y) =
          sumList lY (fun y ↦ sumList lX (fun x ↦ M x y * s x * t y)) := by
        apply sumList_congr; intro y _
        dsimp only [fB]; rw [← sumList_mul_right]
      rw [hb_exp, sumList_swap]
    have hfinal := h_B s t hs_pm ht_pm
    rw [h_rew1]
    exact Rat.le_trans hs_le (Rat.le_trans (by rw [h_rew2]; exact ht_le) (by rw [h_rew3]; exact hfinal))
  -- Step 4: Average over q(k)
  have h_tot :
      α * (η * η) * sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * Vec4.dot (u x) (w y))) =
      sumList lK (fun k ↦ q k * sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * aTilde k x * bTilde k y))) := by
    rw [← sumList_mul_left]
    have h1 : sumList lX (fun x ↦ α * (η * η) * sumList lY (fun y ↦ M x y * Vec4.dot (u x) (w y))) =
        sumList lX (fun x ↦ sumList lY (fun y ↦ sumList lK (fun k ↦ q k * (M x y * aTilde k x * bTilde k y)))) := by
      apply sumList_congr; intro x hx
      rw [← sumList_mul_left]
      apply sumList_congr; intro y hy
      have he := h_entry x hx y hy
      have hmul : α * (η * η) * (M x y * Vec4.dot (u x) (w y)) =
          M x y * (α * (η * η) * Vec4.dot (u x) (w y)) := by grind
      rw [hmul, he, ← sumList_mul_left]
      apply sumList_congr; intro k _; grind
    rw [h1]
    have hswap1 : ∀ x,
        sumList lY (fun y ↦ sumList lK (fun k ↦ q k * (M x y * aTilde k x * bTilde k y))) =
        sumList lK (fun k ↦ sumList lY (fun y ↦ q k * (M x y * aTilde k x * bTilde k y))) :=
      fun x ↦ sumList_swap lY lK _
    rw [sumList_congr lX _ _ (fun x _ ↦ hswap1 x), sumList_swap]
    apply sumList_congr; intro k _
    rw [← sumList_mul_left]
    apply sumList_congr; intro x _
    rw [← sumList_mul_left]
  rw [h_tot]
  have hle_sum :
      sumList lK (fun k ↦ q k * sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * aTilde k x * bTilde k y))) ≤
      sumList lK (fun k ↦ q k * B) := by
    apply sumList_le; intro k hk
    have hqk := hq_nn k hk
    have hbk := hk_bnd k hk
    have : 0 ≤ q k * (B - sumList lX (fun x ↦ sumList lY (fun y ↦ M x y * aTilde k x * bTilde k y))) :=
      Rat.mul_nonneg hqk (by grind)
    grind
  rw [sumList_mul_right, hq_sum] at hle_sum
  grind

/-! ### Section 5: Exact L2-Ball Residual Absorption (`ν₂ = 1 / (1 + R)`) -/

/-- **Theorem 6 (Exact L2-Ball Visibility Shrinkage).**
For residual bound `R ≥ 0`, setting `ν₂ = 1 / (1 + R)` satisfies `0 < ν₂ ≤ 1` and
reproduces `(ν₂ * v₀) * p` identically as the convex mixture `ν₂ * x + (1 - ν₂) * y`
where `y = (v₀ * p - x) / R` lies in the unit L2-ball (hence in `L_m` by Designolle et al. Lemma 1). -/
theorem l2_ball_visibility_shrinkage (v0 R p x : Rat) (hR : 0 ≤ R) :
    let ν2 := 1 / (1 + R)
    let y := (v0 * p - x) / (if R = 0 then 1 else R)
    (0 < ν2 ∧ ν2 ≤ 1) ∧
    (R = 0 → x = v0 * p → ν2 * x = (ν2 * v0) * p) ∧
    (0 < R → ν2 * x + (1 - ν2) * y = (ν2 * v0) * p) := by
  intro ν2 y
  have h1R : (0 : Rat) < 1 + R := by grind
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ν2]
    exact ⟨rat_div_pos (by decide) h1R, rat_div_le_of_le_mul h1R (by grind)⟩
  · intro hR0 hx; dsimp only [ν2]; subst hR0; subst hx; grind
  · intro hRpos
    have hRne : R ≠ 0 := by grind
    have h1Rne : (1 + R) ≠ 0 := by grind
    dsimp only [ν2, y]
    simp only [hRne, ↓reduceIte]
    rw [Rat.div_def, Rat.div_def]
    have h1 : (1 + R) * (1 + R)⁻¹ = 1 := Rat.mul_inv_cancel (1 + R) h1Rne
    have h2 : R * R⁻¹ = 1 := Rat.mul_inv_cancel R hRne
    grind

#print axioms zphi_mul_comm
#print axioms zphi_mul_assoc
#print axioms sq_eq_five_sq_imp_zero
#print axioms zphi_sign_neg
#print axioms cone_split_pos
#print axioms cone_split_neg
#print axioms simplex_cone_inradius_decomp
#print axioms linear_cube_le_signs
#print axioms grothendieck_polytope_reduction
#print axioms l2_ball_visibility_shrinkage

end GrothendieckKG4
