import GenomicSep.QuadraticOrthogonal

/-!
# All-`K` Cauchy Matrix Invertibility Over Arbitrary Fields & Char-2 Trace Non-Degeneracy

Proves unconditionally (zero Mathlib, zero determinants):
1. `CommField.cauchy_injective_all_K`: For EVERY `K : Nat` and EVERY commutative field `F`,
   any `K × K` Cauchy matrix `C_{i, j} = (α_i - β_j)⁻¹` with `2K` pairwise distinct nodes
   is injective.
2. `trace_lift_nondegenerate`: For EVERY `K, m : Nat`, given an `F`-injective `K × K` matrix `A`
   and a field `F` with non-degenerate `𝔽₂`-trace `tr : F → Bool` (`∀ y ≠ 0, ∃ x, tr(x*y) = true`),
   the pairing `(u, w) ↦ tr(∑_a u_a * (A w)_a)` is right non-degenerate (`(∀ u, pair u w = false) → w = 0`).
   (Wiring `𝔽₂`-linearity `decode_xor` of `GF2mEncoding` to construct the explicit
   `(s*m) × (t*m)` binary matrix `traceBinMat` and prove `HasFullF2RowRank`,
   `cauchy_trace_rect_orthogonal`, and `cauchy_trace_rank_r_frob_lower_bound` is
   formalized in `GenomicSep/BridgeA.lean` and `GenomicSep/BridgeB.lean`.)
3. Concrete non-vacuity instances `GF4` (`𝔽₂[x]/(x²+x+1)`, `gf4_cauchy2_injective`) and
   `GF8` (`𝔽₂[x]/(x³+x+1)`, `gf8_cauchy3_injective`) satisfying every field and trace hypothesis
   (verified by kernel `decide`, zero `native_decide`).
-/

namespace GenomicSep

/-- Minimal self-contained commutative field typeclass (zero Mathlib). -/
class CommField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace CommField

variable {F : Type} [CommField F]

def sub (a b : F) : F := add a (neg b)

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : F) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_neg, h]
  exact add_left_cancel h1

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : F) : sub a a = zero := add_neg a

theorem sub_eq_zero_iff (a b : F) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z ↦ add z b) h
    simp only [sub, zero_add] at h1
    rw [add_assoc, neg_add, add_zero] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem sub_ne_zero {a b : F} (h : a ≠ b) : sub a b ≠ zero := by
  intro hz; exact h ((sub_eq_zero_iff a b).mp hz)

theorem mul_sub_left (a b c : F) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  simp only [sub, left_distrib, mul_neg]

theorem mul_sub_right (a b c : F) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub_left, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : F} (h : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a h]

theorem mul_eq_zero_iff {a b : F} : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (mul (inv a)) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  rcases mul_eq_zero_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem neg_zero : neg (zero : F) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem sub_zero (a : F) : sub a zero = a := by
  simp only [sub, neg_zero, add_zero]

theorem add_sub_cancel (a b : F) : add (sub a b) b = a := by
  simp only [sub, add_assoc, neg_add, add_zero]

theorem sub_add_sub (a b c : F) : add (sub a b) (sub b c) = sub a c := by
  simp only [sub]
  rw [add_assoc, ← add_assoc (neg b) b, neg_add, zero_add]

theorem add_sub_add (a b c d : F) : sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  have h : add (add c d) (add (sub a c) (sub b d)) = add a b := by
    calc add (add c d) (add (sub a c) (sub b d))
        = add (add c (sub a c)) (add d (sub b d)) := by
          rw [add_assoc, ← add_assoc d (sub a c), add_comm d (sub a c), add_assoc (sub a c) d, ← add_assoc]
      _ = add a b := by
          rw [add_comm c (sub a c), add_sub_cancel, add_comm d (sub b d), add_sub_cancel]
  have h2 : add (add c d) (sub (add a b) (add c d)) = add a b := by
    rw [add_comm, add_sub_cancel]
  exact add_left_cancel (h2.trans h.symm)

/-- Finite sum over `Fin n` in any `CommField F`. -/
def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => zero
  | n + 1, f => add (f 0) (sumFin n (fun i ↦ f i.succ))

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → F),
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [h 0, sumFin_congr n _ _ (fun i ↦ h i.succ)]

theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ ↦ (zero : F)) = zero
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero n, zero_add]

theorem sumFin_mul_left : ∀ (n : Nat) (c : F) (f : Fin n → F),
    sumFin n (fun i ↦ mul c (f i)) = mul c (sumFin n f)
  | 0, c, _ => by simp only [sumFin, mul_zero]
  | n + 1, c, f => by simp only [sumFin, sumFin_mul_left n c, left_distrib]

theorem sumFin_single : ∀ (n : Nat) (r : Fin n) (f : Fin n → F),
    (∀ j, j ≠ r → f j = zero) → sumFin n f = f r
  | 0, r, _, _ => Fin.elim0 r
  | n + 1, r, f, h => by
    refine Fin.cases ?_ ?_ r h
    · intro h0
      simp only [sumFin]
      have htail : sumFin n (fun i ↦ f i.succ) = zero := by
        rw [← sumFin_zero n]
        apply sumFin_congr
        intro i
        exact h0 i.succ (Fin.succ_ne_zero i)
      rw [htail, add_zero]
    · intro r' hr'
      simp only [sumFin]
      have h0 : f 0 = zero := hr' 0 (Fin.succ_ne_zero r').symm
      rw [h0, zero_add]
      exact sumFin_single n r' (fun i ↦ f i.succ) (fun j hj ↦ hr' j.succ (fun heq ↦ hj (Fin.succ_inj.mp heq)))

/-- Finite product over `Fin n` in any `CommField F`. -/
def prodFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => one
  | n + 1, f => mul (f 0) (prodFin n (fun i ↦ f i.succ))

theorem prodFin_congr : ∀ (n : Nat) (f g : Fin n → F),
    (∀ i, f i = g i) → prodFin n f = prodFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [prodFin]
    rw [h 0, prodFin_congr n _ _ (fun i ↦ h i.succ)]

theorem prodFin_ne_zero : ∀ (n : Nat) (f : Fin n → F),
    (∀ i, f i ≠ zero) → prodFin n f ≠ zero
  | 0, _, _ => zero_ne_one.symm
  | n + 1, f, h => mul_ne_zero (h 0) (prodFin_ne_zero n (fun i ↦ f i.succ) (fun i ↦ h i.succ))

theorem prodFin_eq_zero_of_exists : ∀ (n : Nat) (f : Fin n → F) (r : Fin n),
    f r = zero → prodFin n f = zero
  | 0, _, r, _ => Fin.elim0 r
  | n + 1, f, r, hr => by
    refine Fin.cases ?_ ?_ r hr
    · intro h0; simp only [prodFin, h0, zero_mul]
    · intro r' hr'
      simp only [prodFin]
      have hrec := prodFin_eq_zero_of_exists n (fun i ↦ f i.succ) r' hr'
      rw [hrec, mul_zero]

/-- Product of `f l` over all `l ≠ j` (with `1` inserted at `l = j`). -/
def prodExcept (n : Nat) (j : Fin n) (f : Fin n → F) : F :=
  prodFin n (fun l ↦ if l = j then one else f l)

theorem mul_prodExcept : ∀ (n : Nat) (j : Fin n) (f : Fin n → F),
    mul (f j) (prodExcept n j f) = prodFin n f
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    refine Fin.cases ?_ ?_ j
    · simp only [prodExcept, prodFin, ↓reduceIte, one_mul]
      exact congrArg (mul (f 0)) (prodFin_congr n _ _ (fun i ↦ by simp [Fin.succ_ne_zero i]))
    · intro j'
      simp only [prodExcept, prodFin]
      have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte]
      have hrec : prodFin n (fun i ↦ if i.succ = j'.succ then one else f i.succ) =
          prodExcept n j' (fun i ↦ f i.succ) := by
        unfold prodExcept
        apply prodFin_congr
        intro i
        by_cases hi : i = j'
        · subst hi; simp
        · have hne' : i.succ ≠ j'.succ := fun h ↦ hi (Fin.succ_inj.mp h)
          simp [hi, hne']
      rw [hrec, ← mul_assoc, mul_comm (f j'.succ) (f 0), mul_assoc]
      have hstep := mul_prodExcept n j' (fun i ↦ f i.succ)
      rw [hstep]

-- ==========================================================================
-- Univariate Polynomials over F (ascending coeff list) + Synthetic Division
-- ==========================================================================

/-- Univariate polynomial in ascending degree order: `eval (c :: p) x = c + x * eval p x`. -/
def polyEval : List F → F → F
  | [], _ => zero
  | c :: p, x => add c (mul x (polyEval p x))

def polyAdd : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: polyAdd p q

def polyScale (s : F) : List F → List F
  | [] => []
  | a :: p => mul s a :: polyScale s p

/-- Multiply polynomial `p` by linear factor `(t - a)`. -/
def polyMulLinear (a : F) (p : List F) : List F :=
  polyAdd (polyScale (neg a) p) (zero :: p)

theorem polyAdd_length (p q : List F) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      simp only [polyAdd, List.length_cons]
      have h := ih q
      omega

theorem polyScale_length (s : F) (p : List F) : (polyScale s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [polyScale, ih]

theorem polyMulLinear_length (a : F) (p : List F) : (polyMulLinear a p).length ≤ p.length + 1 := by
  unfold polyMulLinear
  have h := polyAdd_length (polyScale (neg a) p) (zero :: p)
  rw [polyScale_length, List.length_cons] at h
  omega

theorem polyEval_add (p q : List F) (x : F) :
    polyEval (polyAdd p q) x = add (polyEval p x) (polyEval q x) := by
  induction p generalizing q with
  | nil => simp only [polyAdd, polyEval, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [polyAdd, polyEval, add_zero]
    | cons b q =>
      simp only [polyAdd, polyEval, ih q, left_distrib]
      calc add (add a b) (add (mul x (polyEval p x)) (mul x (polyEval q x)))
          = add a (add b (add (mul x (polyEval p x)) (mul x (polyEval q x)))) := add_assoc _ _ _
        _ = add a (add (add b (mul x (polyEval p x))) (mul x (polyEval q x))) := by rw [add_assoc b]
        _ = add a (add (add (mul x (polyEval p x)) b) (mul x (polyEval q x))) := by rw [add_comm b]
        _ = add a (add (mul x (polyEval p x)) (add b (mul x (polyEval q x)))) := by rw [add_assoc]
        _ = add (add a (mul x (polyEval p x))) (add b (mul x (polyEval q x))) := (add_assoc _ _ _).symm

theorem polyEval_scale (s : F) (p : List F) (x : F) :
    polyEval (polyScale s p) x = mul s (polyEval p x) := by
  induction p with
  | nil => simp only [polyScale, polyEval, mul_zero]
  | cons a p ih =>
    simp only [polyScale, polyEval, ih, left_distrib]
    congr 1
    rw [← mul_assoc, mul_comm x s, mul_assoc]

theorem polyEval_mulLinear (a : F) (p : List F) (x : F) :
    polyEval (polyMulLinear a p) x = mul (sub x a) (polyEval p x) := by
  unfold polyMulLinear
  rw [polyEval_add, polyEval_scale]
  simp only [polyEval, zero_add]
  rw [mul_sub_right, add_comm, sub, neg_mul]

/-- 3-line Horner synthetic division of `p` by `(t - a)`. -/
def divLinear (a : F) : List F → List F
  | [] => []
  | _ :: p => polyAdd p (polyScale a (divLinear a p))

theorem divLinear_length (a : F) (p : List F) : (divLinear a p).length ≤ p.length - 1 := by
  induction p with
  | nil => simp [divLinear]
  | cons c p ih =>
    simp only [divLinear, List.length_cons]
    have h := polyAdd_length p (polyScale a (divLinear a p))
    rw [polyScale_length] at h
    omega

/-- Exact Remainder Theorem for `divLinear`:
    `(x - a) * eval (divLinear a p) x = eval p x - eval p a`. -/
theorem polyEval_divLinear (a : F) (p : List F) (x : F) :
    mul (sub x a) (polyEval (divLinear a p) x) = sub (polyEval p x) (polyEval p a) := by
  induction p with
  | nil => simp only [divLinear, polyEval, mul_zero, sub_self]
  | cons c p ih =>
    simp only [divLinear, polyEval_add, polyEval_scale, polyEval]
    rw [left_distrib, ← mul_assoc, mul_comm (sub x a) a, mul_assoc, ih]
    rw [mul_sub_right, mul_sub_left, add_sub_add, sub_self, zero_add]
    exact sub_add_sub (mul x (polyEval p x)) (mul a (polyEval p x)) (mul a (polyEval p a))

/-- **Fundamental Root-Degree Bound (All `k`, Any Field `F`)**:
    A polynomial with `≤ k` coefficients (degree `< k`) vanishing on `k` pairwise distinct
    points is identically zero on `F`. -/
theorem poly_zero_of_more_roots : ∀ (k : Nat) (p : List F) (r : Fin k → F),
    p.length ≤ k →
    (∀ i j : Fin k, i ≠ j → r i ≠ r j) →
    (∀ i : Fin k, polyEval p (r i) = zero) →
    ∀ x : F, polyEval p x = zero
  | 0, p, _, hlen, _, _, x => by
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, p, r, hlen, hdist, hroots, x => by
    have hq_len : (divLinear (r 0) p).length ≤ k := by
      have h := divLinear_length (r 0) p
      omega
    have hfactor : ∀ y : F, polyEval p y = mul (sub y (r 0)) (polyEval (divLinear (r 0) p) y) := by
      intro y
      have hdiv := polyEval_divLinear (r 0) p y
      rw [hroots 0, sub_zero] at hdiv
      exact hdiv.symm
    have hq_roots : ∀ j : Fin k, polyEval (divLinear (r 0) p) (r j.succ) = zero := by
      intro j
      have h0 : mul (sub (r j.succ) (r 0)) (polyEval (divLinear (r 0) p) (r j.succ)) = zero := by
        rw [← hfactor (r j.succ), hroots j.succ]
      have hne : sub (r j.succ) (r 0) ≠ zero :=
        sub_ne_zero (hdist j.succ 0 (Fin.succ_ne_zero j))
      rcases mul_eq_zero_iff.mp h0 with hbad | hok
      · exact False.elim (hne hbad)
      · exact hok
    have hq_zero : ∀ y : F, polyEval (divLinear (r 0) p) y = zero :=
      poly_zero_of_more_roots k (divLinear (r 0) p) (fun j ↦ r j.succ) hq_len
        (fun i j hij ↦ hdist i.succ j.succ (fun heq ↦ hij (Fin.succ_inj.mp heq)))
        hq_roots
    rw [hfactor x, hq_zero x, mul_zero]

/-- Product polynomial `∏_{l ≠ j} (t - β_l)` of length `≤ K`. -/
def lagrangeBasisPoly : (K : Nat) → (j : Fin K) → (Fin K → F) → List F
  | 0, j, _ => Fin.elim0 j
  | K + 1, j, β =>
    Fin.cases
      (prodLinearPoly K (fun l ↦ β l.succ))
      (fun j' ↦ polyMulLinear (β 0) (lagrangeBasisPoly K j' (fun l ↦ β l.succ)))
      j
where
  prodLinearPoly : (m : Nat) → (Fin m → F) → List F
    | 0, _ => [one]
    | m + 1, γ => polyMulLinear (γ 0) (prodLinearPoly m (fun l ↦ γ l.succ))

theorem prodLinearPoly_length : ∀ (m : Nat) (γ : Fin m → F),
    (lagrangeBasisPoly.prodLinearPoly m γ).length ≤ m + 1
  | 0, _ => by simp [lagrangeBasisPoly.prodLinearPoly]
  | m + 1, γ => by
    simp only [lagrangeBasisPoly.prodLinearPoly]
    have h1 := polyMulLinear_length (γ 0) (lagrangeBasisPoly.prodLinearPoly m (fun l ↦ γ l.succ))
    have h2 := prodLinearPoly_length m (fun l ↦ γ l.succ)
    omega

theorem prodLinearPoly_eval : ∀ (m : Nat) (γ : Fin m → F) (x : F),
    polyEval (lagrangeBasisPoly.prodLinearPoly m γ) x = prodFin m (fun l ↦ sub x (γ l))
  | 0, _, x => by simp only [lagrangeBasisPoly.prodLinearPoly, polyEval, prodFin, mul_zero, add_zero]
  | m + 1, γ, x => by
    simp only [lagrangeBasisPoly.prodLinearPoly, polyEval_mulLinear, prodFin]
    rw [prodLinearPoly_eval m (fun l ↦ γ l.succ) x]

theorem lagrangeBasisPoly_length : ∀ (K : Nat) (j : Fin K) (β : Fin K → F),
    (lagrangeBasisPoly K j β).length ≤ K
  | 0, j, _ => Fin.elim0 j
  | K + 1, j, β => by
    refine Fin.cases ?_ ?_ j
    · simp only [lagrangeBasisPoly, Fin.cases_zero]
      exact prodLinearPoly_length K (fun l ↦ β l.succ)
    · intro j'
      simp only [lagrangeBasisPoly, Fin.cases_succ]
      have h1 := polyMulLinear_length (β 0) (lagrangeBasisPoly K j' (fun l ↦ β l.succ))
      have h2 := lagrangeBasisPoly_length K j' (fun l ↦ β l.succ)
      omega

theorem lagrangeBasisPoly_eval : ∀ (K : Nat) (j : Fin K) (β : Fin K → F) (x : F),
    polyEval (lagrangeBasisPoly K j β) x = prodExcept K j (fun l ↦ sub x (β l))
  | 0, j, _, _ => Fin.elim0 j
  | K + 1, j, β, x => by
    refine Fin.cases ?_ ?_ j
    · simp only [lagrangeBasisPoly, Fin.cases_zero, prodLinearPoly_eval, prodExcept, prodFin,
        ↓reduceIte, one_mul]
      apply prodFin_congr
      intro i
      simp [Fin.succ_ne_zero i]
    · intro j'
      simp only [lagrangeBasisPoly, Fin.cases_succ, polyEval_mulLinear, lagrangeBasisPoly_eval K j',
        prodExcept, prodFin]
      have hne : (0 : Fin (K + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte]
      congr 1
      apply prodFin_congr
      intro i
      by_cases hi : i = j'
      · subst hi; simp
      · have hne' : i.succ ≠ j'.succ := fun h ↦ hi (Fin.succ_inj.mp h)
        simp [hi, hne']

/-- Sum polynomial `P(t) = ∑_{j < K} c_j * ∏_{l ≠ j} (t - β_l)` of length `≤ K`. -/
def cauchyNumPoly (K : Nat) (β c : Fin K → F) : List F :=
  go K (fun j ↦ polyScale (c j) (lagrangeBasisPoly K j β))
where
  go : (m : Nat) → (Fin m → List F) → List F
    | 0, _ => []
    | m + 1, ps => polyAdd (ps 0) (go m (fun i ↦ ps i.succ))

theorem go_length : ∀ (m K : Nat) (ps : Fin m → List F),
    (∀ i, (ps i).length ≤ K) → (cauchyNumPoly.go m ps).length ≤ K
  | 0, _, _, _ => by simp [cauchyNumPoly.go]
  | m + 1, K, ps, h => by
    simp only [cauchyNumPoly.go]
    have h1 := polyAdd_length (ps 0) (cauchyNumPoly.go m (fun i ↦ ps i.succ))
    have h2 := h 0
    have h3 := go_length m K (fun i ↦ ps i.succ) (fun i ↦ h i.succ)
    omega

theorem go_eval : ∀ (m : Nat) (ps : Fin m → List F) (x : F),
    polyEval (cauchyNumPoly.go m ps) x = sumFin m (fun i ↦ polyEval (ps i) x)
  | 0, _, _ => rfl
  | m + 1, ps, x => by
    simp only [cauchyNumPoly.go, polyEval_add, sumFin, go_eval m]

/-- **Theorem 3 (All-`K` Cauchy Matrix Injectivity Over Any Field `F`)**:
    For EVERY `K : Nat`, EVERY commutative field `F`, and ANY `2K` pairwise distinct nodes
    `α, β : Fin K → F`, the `K × K` Cauchy matrix `C_{i,j} = (α_i - β_j)⁻¹` is injective. -/
theorem cauchy_injective_all_K (K : Nat) (α β c : Fin K → F)
    (hα : ∀ i j : Fin K, i ≠ j → α i ≠ α j)
    (hβ : ∀ i j : Fin K, i ≠ j → β i ≠ β j)
    (hαβ : ∀ i j : Fin K, α i ≠ β j)
    (hker : ∀ i : Fin K, sumFin K (fun j ↦ mul (inv (sub (α i) (β j))) (c j)) = zero) :
    ∀ r : Fin K, c r = zero := by
  let P := cauchyNumPoly K β c
  have hP_len : P.length ≤ K := by
    apply go_length
    intro j
    rw [polyScale_length]
    exact lagrangeBasisPoly_length K j β
  have hP_eval : ∀ x : F, polyEval P x = sumFin K (fun j ↦ mul (c j) (prodExcept K j (fun l ↦ sub x (β l)))) := by
    intro x
    unfold P cauchyNumPoly
    rw [go_eval]
    apply sumFin_congr
    intro j
    rw [polyEval_scale, lagrangeBasisPoly_eval]
  -- P(α_i) = (∏_l (α_i - β_l)) * ∑_j (α_i - β_j)⁻¹ c_j = 0 for all i : Fin K
  have hP_roots : ∀ i : Fin K, polyEval P (α i) = zero := by
    intro i
    rw [hP_eval (α i)]
    let D := prodFin K (fun l ↦ sub (α i) (β l))
    have hterm : ∀ j : Fin K,
        mul (c j) (prodExcept K j (fun l ↦ sub (α i) (β l))) =
          mul D (mul (inv (sub (α i) (β j))) (c j)) := by
      intro j
      have hne : sub (α i) (β j) ≠ zero := sub_ne_zero (hαβ i j)
      have hD : D = mul (sub (α i) (β j)) (prodExcept K j (fun l ↦ sub (α i) (β l))) :=
        (mul_prodExcept K j (fun l ↦ sub (α i) (β l))).symm
      have hswap (a b c d : F) : mul (mul a b) (mul c d) = mul (mul a d) (mul b c) := by
        calc mul (mul a b) (mul c d)
            = mul a (mul b (mul c d)) := mul_assoc a b _
          _ = mul a (mul (mul b c) d) := by rw [← mul_assoc b c d]
          _ = mul a (mul d (mul b c)) := by rw [mul_comm (mul b c) d]
          _ = mul (mul a d) (mul b c) := (mul_assoc a d _).symm
      calc mul (c j) (prodExcept K j (fun l ↦ sub (α i) (β l)))
          = mul one (mul (c j) (prodExcept K j (fun l ↦ sub (α i) (β l)))) := (one_mul _).symm
        _ = mul (mul (sub (α i) (β j)) (inv (sub (α i) (β j))))
                (mul (c j) (prodExcept K j (fun l ↦ sub (α i) (β l)))) := by rw [mul_inv_cancel _ hne]
        _ = mul (mul (sub (α i) (β j)) (prodExcept K j (fun l ↦ sub (α i) (β l))))
                (mul (inv (sub (α i) (β j))) (c j)) := hswap _ _ _ _
        _ = mul D (mul (inv (sub (α i) (β j))) (c j)) := by rw [← hD]
    rw [sumFin_congr K _ _ hterm, sumFin_mul_left, hker i, mul_zero]
  -- By root-degree bound, P vanishes identically on F
  have hP_zero : ∀ x : F, polyEval P x = zero :=
    poly_zero_of_more_roots K P α hP_len hα hP_roots
  -- Evaluate at x = β_r: every j ≠ r term vanishes, leaving c_r * ∏_{l ≠ r} (β_r - β_l) = 0
  intro r
  have hβr : polyEval P (β r) = zero := hP_zero (β r)
  rw [hP_eval (β r)] at hβr
  have hsingle : sumFin K (fun j ↦ mul (c j) (prodExcept K j (fun l ↦ sub (β r) (β l)))) =
      mul (c r) (prodExcept K r (fun l ↦ sub (β r) (β l))) := by
    apply sumFin_single K r
    intro j hj
    have hpe : prodExcept K j (fun l ↦ sub (β r) (β l)) = zero := by
      unfold prodExcept
      apply prodFin_eq_zero_of_exists K _ r
      have hne : r ≠ j := hj.symm
      simp only [hne, ↓reduceIte, sub_self]
    rw [hpe, mul_zero]
  rw [hsingle] at hβr
  have hprod_ne : prodExcept K r (fun l ↦ sub (β r) (β l)) ≠ zero := by
    unfold prodExcept
    apply prodFin_ne_zero
    intro l
    by_cases hl : l = r
    · subst hl; simp only [↓reduceIte]; exact zero_ne_one.symm
    · simp only [hl, ↓reduceIte]; exact sub_ne_zero (hβ r l (Ne.symm hl))
  rcases mul_eq_zero_iff.mp hβr with hc0 | hbad
  · exact hc0
  · exact False.elim (hprod_ne hbad)

end CommField

-- ==========================================================================
-- All-(K, m) Trace Lifting: F-Injective K×K Matrix => 𝔽₂-Injective (Km)×(Km) Matrix
-- ==========================================================================

/-- A degree-`m` separable `𝔽₂`-field encoding: an isomorphism `BoolVec m ≃ F` with an
    `𝔽₂`-linear non-degenerate trace form `tr : F → Bool` (`∀ y ≠ 0, ∃ x, tr (x * y) = true`). -/
structure GF2mEncoding (F : Type) [CommField F] (m : Nat) where
  decode : BoolVec m → F
  encode : F → BoolVec m
  decode_encode : ∀ x : F, decode (encode x) = x
  encode_decode : ∀ v : BoolVec m, encode (decode v) = v
  decode_zero : decode (zeroVec m) = CommField.zero
  decode_xor : ∀ u v : BoolVec m, decode (xorVec u v) = CommField.add (decode u) (decode v)
  tr : F → Bool
  tr_add : ∀ a b : F, tr (CommField.add a b) = xor (tr a) (tr b)
  tr_zero : tr CommField.zero = false
  tr_nondeg : ∀ y : F, y ≠ CommField.zero → ∃ x : F, tr (CommField.mul x y) = true

/-- **Theorem 4 (All-`(K, m)` Trace-Pairing Non-Degeneracy Lemma)**:
    If `A : Fin K → Fin K → F` is `F`-injective and `enc : GF2mEncoding F m` has non-degenerate
    trace `tr`, then the pairing `(u, w) ↦ tr(∑_a u_a * (A w)_a)` is right non-degenerate:
    if it vanishes for ALL `u : Fin K → F`, then `w = 0`. -/
theorem trace_lift_nondegenerate {F : Type} [CommField F] {K m : Nat}
    (enc : GF2mEncoding F m)
    (A : Fin K → Fin K → F)
    (hA : ∀ w : Fin K → F, (∀ a : Fin K, CommField.sumFin K (fun b ↦ CommField.mul (A a b) (w b)) = CommField.zero) →
      ∀ b : Fin K, w b = CommField.zero)
    (w : Fin K → F)
    (hzero : ∀ u : Fin K → F,
      enc.tr (CommField.sumFin K (fun a ↦ CommField.mul (u a) (CommField.sumFin K (fun b ↦ CommField.mul (A a b) (w b))))) = false) :
    ∀ b : Fin K, w b = CommField.zero := by
  apply hA w
  intro a
  exact Classical.byContradiction fun hne ↦ by
    obtain ⟨x, hx⟩ := enc.tr_nondeg _ hne
    let u : Fin K → F := fun i ↦ if i = a then x else CommField.zero
    have hu := hzero u
    have hsingle : CommField.sumFin K (fun i ↦ CommField.mul (u i) (CommField.sumFin K (fun b ↦ CommField.mul (A i b) (w b)))) =
        CommField.mul x (CommField.sumFin K (fun b ↦ CommField.mul (A a b) (w b))) := by
      have hs := CommField.sumFin_single K a
        (fun i ↦ CommField.mul (u i) (CommField.sumFin K (fun b ↦ CommField.mul (A i b) (w b))))
        (fun j hj ↦ by simp only [u, hj, ↓reduceIte, CommField.zero_mul])
      simpa only [u, ↓reduceIte] using hs
    rw [hsingle, hx] at hu
    exact Bool.noConfusion hu

-- ==========================================================================
-- Concrete Non-Vacuity Witnesses: GF(2^2) (N=16) and GF(2^3) (N=64, 512)
-- ==========================================================================

/-- Concrete finite field `𝔽₄ = 𝔽₂[x]/(x² + x + 1)` represented by `Fin 4`. -/
abbrev GF4 := Fin 4

def gf4Add (a b : GF4) : GF4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def gf4Mul (a b : GF4) : GF4 :=
  match a.val, b.val with
  | 0, _ => 0 | _, 0 => 0
  | 1, _ => b | _, 1 => a
  | 2, 2 => 3 | 2, 3 => 1
  | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

def gf4Inv (a : GF4) : GF4 :=
  match a.val with
  | 1 => 1 | 2 => 3 | 3 => 2 | _ => 0

def gf4Tr (a : GF4) : Bool := (a.val / 2) == 1

instance : CommField GF4 where
  zero := 0
  one := 1
  add := gf4Add
  neg := id
  mul := gf4Mul
  inv := gf4Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

def gf4Encoding : GF2mEncoding GF4 2 where
  decode v := ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩
  encode a := fun i ↦ if i.val == 0 then (a.val % 2 == 1) else (a.val / 2 == 1)
  decode_encode := by decide
  encode_decode := by
    intro v; funext i
    match i with
    | ⟨0, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> simp_all
    | ⟨1, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> simp_all
  decode_zero := rfl
  decode_xor := by
    intro u v
    cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
      simp [xorVec, hu0, hu1, hv0, hv1, CommField.add, gf4Add]
  tr := gf4Tr
  tr_add := by decide
  tr_zero := rfl
  tr_nondeg := by
    intro y hy
    refine ⟨CommField.mul 2 (CommField.inv y), ?_⟩
    rw [CommField.mul_assoc, CommField.inv_mul_cancel hy, CommField.mul_one]
    rfl

/-- Concrete finite field `𝔽₈ = 𝔽₂[x]/(x³ + x + 1)` represented by `Fin 8`. -/
abbrev GF8 := Fin 8

def gf8Add (a b : GF8) : GF8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

private def gf8MulStep (acc cur b : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let acc' := if b % 2 == 1 then acc ^^^ cur else acc
    let cur2 := cur * 2
    let cur' := if cur2 >= 8 then cur2 ^^^ 11 else cur2
    gf8MulStep acc' cur' (b / 2) k'

def gf8Mul (a b : GF8) : GF8 :=
  ⟨(gf8MulStep 0 a.val b.val 3) % 8, Nat.mod_lt _ (by decide)⟩

/-- Absolute trace `Tr_{𝔽₈/𝔽₂}(a) = a + a² + a⁴ ∈ {0, 1}`. -/
def gf8Tr (a : GF8) : Bool :=
  let a2 := gf8Mul a a
  let a4 := gf8Mul a2 a2
  (gf8Add a (gf8Add a2 a4)).val == 1

instance : CommField GF8 where
  zero := 0
  one := 1
  add := gf8Add
  neg := id
  mul := gf8Mul
  inv := fun a ↦
    let a2 := gf8Mul a a
    let a4 := gf8Mul a2 a2
    gf8Mul a2 a4
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

def gf8Encoding : GF2mEncoding GF8 3 where
  decode v :=
    ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) % 8,
      Nat.mod_lt _ (by decide)⟩
  encode a := fun i ↦
    match i.val with
    | 0 => a.val % 2 == 1
    | 1 => (a.val / 2) % 2 == 1
    | _ => (a.val / 4) % 2 == 1
  decode_encode := by decide
  encode_decode := by
    intro v; funext i
    match i with
    | ⟨0, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp_all
    | ⟨1, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp_all
    | ⟨2, _⟩ => cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp_all
  decode_zero := rfl
  decode_xor := by
    intro u v
    cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hu2 : u 2 <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
      simp [xorVec, hu0, hu1, hu2, hv0, hv1, hv2, CommField.add, gf8Add]
  tr := gf8Tr
  tr_add := by decide
  tr_zero := rfl
  tr_nondeg := by
    intro y hy
    refine ⟨CommField.inv y, ?_⟩
    rw [CommField.inv_mul_cancel hy]
    rfl

/-- Non-vacuity witness on `𝔽₄` (`K = 2, N = 16`): the `2 × 2` Cauchy matrix over `GF4`
    satisfies every hypothesis of `CommField.cauchy_injective_all_K`. -/
theorem gf4_cauchy2_injective (c : Fin 2 → GF4)
    (hker : ∀ i : Fin 2,
      CommField.sumFin 2 (fun j ↦
        CommField.mul (CommField.inv (CommField.sub (⟨i.val, by omega⟩ : GF4) (⟨j.val + 2, by omega⟩ : GF4))) (c j)) =
        CommField.zero) :
    ∀ r : Fin 2, c r = CommField.zero :=
  CommField.cauchy_injective_all_K (F := GF4) 2
    (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨j.val + 2, by omega⟩) c
    (by decide) (by decide) (by decide) hker

/-- Non-vacuity witness on `𝔽₈` (`K = 3, N = 512`): the `3 × 3` Cauchy matrix over `GF8`
    satisfies every hypothesis of `CommField.cauchy_injective_all_K`. -/
theorem gf8_cauchy3_injective (c : Fin 3 → GF8)
    (hker : ∀ i : Fin 3,
      CommField.sumFin 3 (fun j ↦
        CommField.mul (CommField.inv (CommField.sub (⟨i.val, by omega⟩ : GF8) (⟨j.val + 3, by omega⟩ : GF8))) (c j)) =
        CommField.zero) :
    ∀ r : Fin 3, c r = CommField.zero :=
  CommField.cauchy_injective_all_K (F := GF8) 3
    (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨j.val + 3, by omega⟩) c
    (by decide) (by decide) (by decide) hker

end GenomicSep
