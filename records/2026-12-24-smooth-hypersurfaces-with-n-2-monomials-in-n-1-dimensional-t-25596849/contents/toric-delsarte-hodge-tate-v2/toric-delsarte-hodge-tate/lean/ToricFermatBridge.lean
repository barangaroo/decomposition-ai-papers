/-
  ToricFermatBridge.lean   (core Lean only, no Mathlib import; checked with Lean 4.37.0)

  WHAT THIS FILE FORMALIZES (and nothing else):

  (A) Proposition 4.1 of the paper, the Delsarte exponent algebra
      (`delsarte_d_dvd_m_and_rowSum`, `delsarte_shift_homogeneous`,
       `delsarte_exponent_identity`, `delsarte_monomial_factorization`).
      These are statements about integer matrices and commutative monoids.
      The monoid statement uses a small custom class `SimpleCommMonoid`.

  (B) A finite-dimensional linear-algebra core of the proof of Theorem 1
      (`injective_of_integer_right_inverse`, `toric_fermat_jacobian_nonsingular`).
      Over a field K (core class `Lean.Grind.Field`):
        * if the integer matrix [1 | C] has an integer right inverse
          (this is the lattice-surjectivity hypothesis of Theorem 1, in matrix form),
          then its transpose is injective over K, in every characteristic;
        * if moreover m is nonzero in K, a vector lam supported on S with
          sum lam = 0 and lam i0 /= 0 cannot have
          m * sum_i lam i * C i l = 0 for all l outside I.
      This is ONLY the linear-algebra step.  Theorem 1 itself (toric varieties,
      charts, scheme-theoretic pullbacks, smoothness, transversality) is NOT
      formalized: the file has no toric variety, no polynomial ring and no
      Jacobian, and does not derive "lam" from a point of a scheme.

  NOT FORMALIZED: Theorems 1-4 as geometric statements, Chow motives, the
  principalization lemma (Lemma 3.2), Manin's formula, Shioda-Katsura, anything about Hodge or
  Tate conjectures.  An earlier version of this file contained an abstract
  "induction wrapper" (`strong_induction_toric_motive`,
  `motivic_closure_transfer`).  It assumed the base case for every object and
  proved nothing about motives; it has been removed.
-/

namespace ToricFermatBridge

/-! ## (A) Proposition 4.1: Delsarte Monomial Shift-Homogeneity and Exact Factorization Identity -/

section DelsarteMonomialAlgebra

def natSum : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => natSum (fun i => f i.castSucc) + f (Fin.last _)

def intSum : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => intSum (fun i => f i.castSucc) + f (Fin.last _)

theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem natSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    natSum (fun i => f i * c) = natSum f * c := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i => f i.castSucc), Nat.add_mul]

theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem intSum_ofNat {n : Nat} (f : Fin n → Nat) :
    intSum (fun i => (f i : Int)) = (natSum f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum, natSum]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem intSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem intSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    intSum (fun i => f i * c) = intSum f * c := by
  induction n with
  | zero => simp [intSum]
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

/--
  Theorem 2a' (Uniform Row Sum & Divisibility `d ∣ m` from `B0 * A = m * I` and `A * 1 = d * 1`):
  If every row of `A` has sum `d`, and `B0 * A = m * I` (left inverse of `A` scaled by `m`),
  then for every row `j`, `d * (∑_k B0 j k) = m`. In particular, for `d > 0`, `d` divides `m`
  and every row of `B0` has the exact same integer sum `m / d`.
-/
theorem intSum_swap {N M : Nat} (f : Fin N → Fin M → Int) :
    intSum (fun i => intSum (fun j => f i j)) =
      intSum (fun j => intSum (fun i => f i j)) := by
  induction N with
  | zero =>
    simp only [intSum]
    induction M with
    | zero => rfl
    | succ k ih =>
      simp only [intSum]
      have h0 : (0 : Int) = intSum (fun _ : Fin k => (0 : Int)) := ih (fun i _ => Fin.elim0 i)
      rw [← h0]; omega
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← intSum_add]

theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction n with
  | zero => simp [intSum]
  | succ k ih =>
    simp only [intSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [intSum]; rw [ih]; omega

theorem intSum_ite_eq {N : Nat} (m : Int) (j : Fin N) :
    intSum (fun l : Fin N => if j = l then m else 0) = m := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [intSum]
    refine Fin.lastCases ?_ ?_ j
    · have hleft : intSum (fun l : Fin n => if Fin.last n = l.castSucc then m else 0) = 0 := by
        have h1 : ∀ l : Fin n, (if Fin.last n = l.castSucc then m else 0) = 0 := by
          intro l
          have hne : Fin.last n ≠ l.castSucc := Fin.ne_of_gt (Fin.is_lt l)
          simp [hne]
        rw [intSum_congr h1]
        exact intSum_zero
      rw [hleft]; simp
    · intro j0
      have hne : j0.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.is_lt j0)
      have hright : (if j0.castSucc = Fin.last n then m else 0) = 0 := by simp [hne]
      rw [hright]
      have hcast : ∀ l : Fin n, (if j0.castSucc = l.castSucc then m else 0) = (if j0 = l then m else 0) := by
        intro l
        by_cases hjl : j0 = l
        · subst hjl; simp
        · have : j0.castSucc ≠ l.castSucc := fun h => hjl (Fin.castSucc_inj.mp h)
          simp [hjl, this]
      rw [intSum_congr hcast, ih j0]; omega

theorem delsarte_B0_rowSum_mul_d
    {N : Nat}
    (A : Fin N → Fin N → Nat)
    (d m : Nat)
    (hRowA : ∀ k, natSum (fun l => A k l) = d)
    (B0 : Fin N → Fin N → Int)
    (hLeftInv : ∀ j l, intSum (fun k => B0 j k * (A k l : Int)) = if j = l then (m : Int) else 0)
    (j : Fin N) :
    intSum (fun k => B0 j k) * (d : Int) = (m : Int) := by
  have h1 : intSum (fun k => B0 j k * (d : Int)) =
      intSum (fun k => intSum (fun l => B0 j k * (A k l : Int))) := by
    apply intSum_congr
    intro k
    rw [intSum_mul_left, intSum_ofNat, hRowA k]
  rw [← intSum_mul_right, h1, intSum_swap]
  rw [intSum_congr (fun l => hLeftInv j l), intSum_ite_eq]

theorem delsarte_d_dvd_m_and_rowSum
    {N : Nat}
    (A : Fin N → Fin N → Nat)
    (d m : Nat) (hd : 0 < d)
    (hRowA : ∀ k, natSum (fun l => A k l) = d)
    (B0 : Fin N → Fin N → Int)
    (hLeftInv : ∀ j l, intSum (fun k => B0 j k * (A k l : Int)) = if j = l then (m : Int) else 0)
    (j : Fin N) :
    (d : Int) ∣ (m : Int) ∧ intSum (fun k => B0 j k) = (m : Int) / (d : Int) := by
  have hmul := delsarte_B0_rowSum_mul_d A d m hRowA B0 hLeftInv j
  constructor
  · exact ⟨intSum (fun k => B0 j k), by rw [Int.mul_comm]; exact hmul.symm⟩
  · have hd0 : (d : Int) ≠ 0 := by omega
    rw [← hmul, Int.mul_ediv_cancel _ hd0]

/--
  Theorem 2a (Delsarte Shift-Homogeneity):
  Given `A * 1 = d * 1` (`d > 0`), `B0 * A = m * I`, and `B j k = B0 j k + mu k`,
  every row of `B` has the exact same degree `D = m / d + ∑_k mu_k`.
-/
theorem delsarte_shift_homogeneous
    {N : Nat}
    (A : Fin N → Fin N → Nat)
    (d m : Nat) (hd : 0 < d)
    (hRowA : ∀ k, natSum (fun l => A k l) = d)
    (B0 : Fin N → Fin N → Int)
    (hLeftInv : ∀ j l, intSum (fun k => B0 j k * (A k l : Int)) = if j = l then (m : Int) else 0)
    (mu : Fin N → Nat)
    (B : Fin N → Fin N → Nat)
    (hShift : ∀ j k, (B j k : Int) = B0 j k + (mu k : Int))
    (j : Fin N) :
    (natSum (fun k => B j k) : Int) = (m : Int) / (d : Int) + (natSum mu : Int) := by
  have hRowB0 := (delsarte_d_dvd_m_and_rowSum A d m hd hRowA B0 hLeftInv j).2
  rw [← intSum_ofNat]
  rw [intSum_congr (fun k => hShift j k)]
  rw [intSum_add, hRowB0, intSum_ofNat]

/--
  Theorem 2b (Delsarte Exponent Factorization Identity):
  Let `A : Fin N → Fin N → Nat` have uniform row sum `d`, and let `B0 : Fin N → Fin N → Int`
  satisfy `A * B0 = m * I_N`. Shifting each column `k` by `mu k` to obtain nonnegative
  `B j k = B0 j k + mu k` yields, for every `(i, k)`,
      ∑_j A(i, j) * B(j, k) = d * mu(k) + (if i = k then m else 0).
  Hence substituting `z_j = ∏_k y_k^{B(j,k)}` pulls back the `i`-th Delsarte monomial
  `∏_j z_j^{A(i,j)}` identically to `(∏_k y_k^{d * mu(k)}) * y_i^m` over EVERY commutative monoid!
-/
theorem delsarte_exponent_identity
    {N : Nat}
    (A : Fin N → Fin N → Nat)
    (d m : Nat)
    (hRowA : ∀ i, natSum (fun j => A i j) = d)
    (B0 : Fin N → Fin N → Int)
    (hInv : ∀ i k, intSum (fun j => (A i j : Int) * B0 j k) = if i = k then (m : Int) else 0)
    (mu : Fin N → Nat)
    (B : Fin N → Fin N → Nat)
    (hShift : ∀ j k, (B j k : Int) = B0 j k + (mu k : Int))
    (i k : Fin N) :
    natSum (fun j => A i j * B j k) = d * mu k + (if i = k then m else 0) := by
  have hInt : (natSum (fun j => A i j * B j k) : Int) =
      ((d * mu k + (if i = k then m else 0) : Nat) : Int) := by
    rw [← intSum_ofNat]
    have h1 : ∀ j, ((A i j * B j k : Nat) : Int) =
        (A i j : Int) * B0 j k + (A i j : Int) * (mu k : Int) := by
      intro j
      have hcast : ((A i j * B j k : Nat) : Int) = (A i j : Int) * (B j k : Int) := by
        exact Int.natCast_mul (A i j) (B j k)
      rw [hcast, hShift j k, Int.mul_add]
    rw [intSum_congr h1, intSum_add, hInv i k, intSum_mul_right, intSum_ofNat, hRowA i]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]
      omega
    · simp only [hik, ↓reduceIte]
      omega
  exact Int.ofNat.inj hInt

/-- Commutative monoid product of monomials verifying the literal polynomial pullback identity. -/
class SimpleCommMonoid (R : Type) where
  one : R
  mul : R → R → R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a

section MonoidPullback

variable {R : Type} [SimpleCommMonoid R]

def mpow (x : R) : Nat → R
  | 0 => SimpleCommMonoid.one
  | n + 1 => SimpleCommMonoid.mul (mpow x n) x

theorem mpow_add (x : R) (a b : Nat) :
    mpow x (a + b) = SimpleCommMonoid.mul (mpow x a) (mpow x b) := by
  induction b with
  | zero =>
    simp [mpow, SimpleCommMonoid.mul_one]
  | succ k ih =>
    change mpow x ((a + k) + 1) = SimpleCommMonoid.mul (mpow x a) (SimpleCommMonoid.mul (mpow x k) x)
    simp only [mpow]
    rw [ih, SimpleCommMonoid.mul_assoc]

theorem mpow_mul (x : R) (a b : Nat) :
    mpow (mpow x a) b = mpow x (a * b) := by
  induction b with
  | zero => simp [mpow]
  | succ k ih =>
    simp only [Nat.mul_succ, mpow]
    rw [ih, mpow_add]

def finProd : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => SimpleCommMonoid.one
  | _ + 1, f => SimpleCommMonoid.mul (finProd (fun i => f i.castSucc)) (f (Fin.last _))

theorem finProd_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finProd_mul {n : Nat} (f g : Fin n → R) :
    finProd (fun i => SimpleCommMonoid.mul (f i) (g i)) =
      SimpleCommMonoid.mul (finProd f) (finProd g) := by
  induction n with
  | zero =>
    simp [finProd, SimpleCommMonoid.one_mul]
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    -- rearrange (A * B) * (c * d) = (A * c) * (B * d)
    rw [SimpleCommMonoid.mul_assoc, ← SimpleCommMonoid.mul_assoc (finProd (fun i => g i.castSucc)),
        SimpleCommMonoid.mul_comm (finProd (fun i => g i.castSucc)),
        SimpleCommMonoid.mul_assoc, ← SimpleCommMonoid.mul_assoc]

theorem finProd_one {n : Nat} :
    finProd (fun _ : Fin n => SimpleCommMonoid.one (R := R)) = SimpleCommMonoid.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finProd]
    rw [ih, SimpleCommMonoid.one_mul]

theorem mpow_one (e : Nat) :
    mpow (SimpleCommMonoid.one (R := R)) e = SimpleCommMonoid.one := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [mpow]
    rw [ih, SimpleCommMonoid.one_mul]

theorem mpow_mul_distrib (a b : R) (e : Nat) :
    mpow (SimpleCommMonoid.mul a b) e = SimpleCommMonoid.mul (mpow a e) (mpow b e) := by
  induction e with
  | zero =>
    simp [mpow, SimpleCommMonoid.one_mul]
  | succ k ih =>
    simp only [mpow]
    rw [ih]
    rw [SimpleCommMonoid.mul_assoc, ← SimpleCommMonoid.mul_assoc (mpow b k),
        SimpleCommMonoid.mul_comm (mpow b k),
        SimpleCommMonoid.mul_assoc, ← SimpleCommMonoid.mul_assoc]

theorem finProd_mpow {n : Nat} (f : Fin n → R) (e : Nat) :
    mpow (finProd f) e = finProd (fun i => mpow (f i) e) := by
  induction n with
  | zero =>
    exact mpow_one e
  | succ k ih =>
    simp only [finProd]
    rw [mpow_mul_distrib, ih (fun i => f i.castSucc)]

theorem finProd_swap {n m : Nat} (f : Fin n → Fin m → R) :
    finProd (fun i => finProd (fun j => f i j)) =
      finProd (fun j => finProd (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finProd]
    exact finProd_one.symm
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finProd_mul]

theorem finProd_mpow_base {n : Nat} (x : R) (e : Fin n → Nat) :
    finProd (fun i => mpow x (e i)) = mpow x (natSum e) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finProd, natSum]
    rw [ih (fun i => e i.castSucc), mpow_add]

theorem finProd_ite_mpow {N : Nat} (y : Fin N → R) (m : Nat) (i : Fin N) :
    finProd (fun k : Fin N => mpow (y k) (if i = k then m else 0)) = mpow (y i) m := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finProd]
    refine Fin.lastCases ?_ ?_ i
    · -- i = Fin.last n
      have hleft : finProd (fun k : Fin n => mpow (y k.castSucc) (if Fin.last n = k.castSucc then m else 0)) =
          SimpleCommMonoid.one := by
        have h1 : ∀ k : Fin n, mpow (y k.castSucc) (if Fin.last n = k.castSucc then m else 0) = SimpleCommMonoid.one := by
          intro k
          have hne : Fin.last n ≠ k.castSucc := Fin.ne_of_gt (Fin.is_lt k)
          simp [hne, mpow]
        rw [finProd_congr h1]
        exact finProd_one
      rw [hleft, SimpleCommMonoid.one_mul]
      simp
    · -- i = j.castSucc
      intro j
      have hne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.is_lt j)
      have hright : mpow (y (Fin.last n)) (if j.castSucc = Fin.last n then m else 0) = SimpleCommMonoid.one := by
        simp [hne, mpow]
      rw [hright, SimpleCommMonoid.mul_one]
      have hcast : ∀ k : Fin n, (if j.castSucc = k.castSucc then m else 0) = (if j = k then m else 0) := by
        intro k
        by_cases hjk : j = k
        · subst hjk; simp
        · have : j.castSucc ≠ k.castSucc := fun h => hjk (Fin.castSucc_inj.mp h)
          simp [hjk, this]
      rw [finProd_congr (fun k => by rw [hcast k])]
      exact ih (fun k => y k.castSucc) j

/--
  Theorem 2c (Exact Symbolic Delsarte Pullback Identity):
  Over ANY commutative monoid (in particular ANY commutative ring or polynomial ring),
  substituting `z_j = ∏_k y_k^{B(j,k)}` into the `i`-th Delsarte monomial `∏_j z_j^{A(i,j)}`
  gives literally `(∏_k y_k^{d * mu(k)}) * y_i^m`.
-/
theorem delsarte_monomial_factorization
    {N : Nat}
    (A : Fin N → Fin N → Nat)
    (d m : Nat)
    (hRowA : ∀ i, natSum (fun j => A i j) = d)
    (B0 : Fin N → Fin N → Int)
    (hInv : ∀ i k, intSum (fun j => (A i j : Int) * B0 j k) = if i = k then (m : Int) else 0)
    (mu : Fin N → Nat)
    (B : Fin N → Fin N → Nat)
    (hShift : ∀ j k, (B j k : Int) = B0 j k + (mu k : Int))
    (y : Fin N → R)
    (i : Fin N) :
    finProd (fun j => mpow (finProd (fun k => mpow (y k) (B j k))) (A i j)) =
      SimpleCommMonoid.mul (finProd (fun k => mpow (y k) (d * mu k))) (mpow (y i) m) := by
  have h1 : ∀ j, mpow (finProd (fun k => mpow (y k) (B j k))) (A i j) =
      finProd (fun k => mpow (y k) (A i j * B j k)) := by
    intro j
    rw [finProd_mpow]
    apply finProd_congr
    intro k
    rw [mpow_mul, Nat.mul_comm]
  rw [finProd_congr h1, finProd_swap]
  have h2 : ∀ k, finProd (fun j => mpow (y k) (A i j * B j k)) =
      SimpleCommMonoid.mul (mpow (y k) (d * mu k)) (mpow (y k) (if i = k then m else 0)) := by
    intro k
    rw [finProd_mpow_base]
    rw [delsarte_exponent_identity A d m hRowA B0 hInv mu B hShift i k]
    rw [mpow_add]
  rw [finProd_congr h2, finProd_mul, finProd_ite_mpow]

end MonoidPullback

end DelsarteMonomialAlgebra


/-! ## (B) Linear-algebra core of Theorem 1 -/

section FieldLinearAlgebra

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {K : Type} [Lean.Grind.Field K]

def finSum : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; grind

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_ite {n : Nat} (f : Fin n → K) (j : Fin n) :
    finSum (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ j
    · have h1 : ∀ i : Fin n, (if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.is_lt i)
        simp [hne]
      rw [finSum_congr h1, finSum_zero]
      simp; grind
    · intro j0
      have hne : Fin.last n ≠ j0.castSucc := Fin.ne_of_gt (Fin.is_lt j0)
      have hr : (if Fin.last n = j0.castSucc then f (Fin.last n) else 0) = 0 := by simp [hne]
      rw [hr]
      have hc : ∀ i : Fin n, (if i.castSucc = j0.castSucc then f i.castSucc else 0)
          = (if i = j0 then f i.castSucc else 0) := by
        intro i
        by_cases hij : i = j0
        · subst hij; simp
        · have : i.castSucc ≠ j0.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, this]
      rw [finSum_congr hc, ih (fun i => f i.castSucc) j0]
      grind

/-- Casting an integer sum into K gives the sum of the casts. -/
theorem intSum_cast {n : Nat} (f : Fin n → Int) :
    (Int.cast (intSum f) : K) = finSum (fun i => (Int.cast (f i) : K)) := by
  induction n with
  | zero => simp only [intSum, finSum]; grind
  | succ k ih =>
    simp only [intSum, finSum]
    rw [← ih (fun i => f i.castSucc)]
    grind

/--
  Lattice surjectivity in matrix form.  Let `[1 | C]` be the `(d+1) × (a+1)` integer
  matrix whose first column is all ones and whose other columns are `C i l`.
  Suppose it has an integer right inverse `[r0 ; R]`:
      `r0 j + ∑_l C i l * R l j = δ_{ij}`.
  Then over EVERY field `K` the transpose is injective: a vector `v` with
  `∑ v i = 0` and `∑_i v i * C i l = 0` for all `l` is zero.
  (The hypothesis `hR` is the content of "surjective over ℤ"; here it is an
  explicit assumption about the matrix, it is not derived from a toric morphism.)
-/
theorem injective_of_integer_right_inverse
    {d a : Nat}
    (C : Fin (d + 1) → Fin a → Nat)
    (r0 : Fin (d + 1) → Int) (R : Fin a → Fin (d + 1) → Int)
    (hR : ∀ i j, r0 j + intSum (fun l => (C i l : Int) * R l j) = if i = j then 1 else 0)
    (v : Fin (d + 1) → K)
    (hv0 : finSum v = 0)
    (hvC : ∀ l : Fin a, finSum (fun i => v i * (Nat.cast (C i l) : K)) = 0)
    (j : Fin (d + 1)) : v j = 0 := by
  have hcast : ∀ i, (if i = j then v i else 0) =
      v i * (Int.cast (if i = j then (1:Int) else 0) : K) := by
    intro i
    by_cases h : i = j
    · simp [h]; grind
    · simp [h]; grind
  have h1 : v j = finSum (fun i => v i * (Int.cast (if i = j then (1:Int) else 0) : K)) := by
    rw [← finSum_ite v j]
    exact finSum_congr hcast
  have h2 : ∀ i, v i * (Int.cast (if i = j then (1:Int) else 0) : K) =
      v i * (Int.cast (r0 j) : K) + finSum (fun l => (v i * (Nat.cast (C i l) : K)) * (Int.cast (R l j) : K)) := by
    intro i
    have hij := congrArg (fun z : Int => (Int.cast z : K)) (hR i j)
    have hadd : (Int.cast (r0 j + intSum (fun l => (C i l : Int) * R l j)) : K)
        = (Int.cast (r0 j) : K) + (Int.cast (intSum (fun l => (C i l : Int) * R l j)) : K) := by grind
    rw [hadd, intSum_cast] at hij
    have hprod : ∀ l, (Int.cast ((C i l : Int) * R l j) : K) = (Nat.cast (C i l) : K) * (Int.cast (R l j) : K) := by
      intro l
      have := Lean.Grind.Ring.intCast_natCast (α := K) (C i l)
      grind
    rw [finSum_congr hprod] at hij
    rw [← hij]
    have hmul : finSum (fun l => (v i * (Nat.cast (C i l) : K)) * (Int.cast (R l j) : K))
        = v i * finSum (fun l => (Nat.cast (C i l) : K) * (Int.cast (R l j) : K)) := by
      rw [← finSum_mul_left]
      apply finSum_congr
      intro l; grind
    rw [hmul]
    grind
  rw [h1, finSum_congr h2, finSum_add]
  have h3 : finSum (fun i => v i * (Int.cast (r0 j) : K)) = 0 := by
    have : ∀ i, v i * (Int.cast (r0 j) : K) = (Int.cast (r0 j) : K) * v i := fun i => by grind
    rw [finSum_congr this, finSum_mul_left, hv0]; grind
  rw [h3, finSum_swap]
  have h4 : ∀ l, finSum (fun i => (v i * (Nat.cast (C i l) : K)) * (Int.cast (R l j) : K)) = 0 := by
    intro l
    have : ∀ i, (v i * (Nat.cast (C i l) : K)) * (Int.cast (R l j) : K) = (Int.cast (R l j) : K) * (v i * (Nat.cast (C i l) : K)) :=
      fun i => by grind
    rw [finSum_congr this, finSum_mul_left, hvC l]; grind
  rw [finSum_congr h4, finSum_zero]; grind

/--
  Linear-algebra core of Theorem 1.  Let `lam : Fin (d+1) → K` be supported on `S`
  with `∑ lam = 0` and `lam i0 ≠ 0`, let `m ≠ 0` in `K`, and assume the integer
  right-inverse hypothesis `hR` of `injective_of_integer_right_inverse`.
  Then `m * ∑_i lam i * C i l` cannot vanish for all `l ∉ I`, provided that `C i l = 0`
  whenever `i ∈ S` and `l ∈ I`.
  The proof shows that vanishing for `l ∉ I` forces `∑_i lam i * C i l = 0` for ALL `l`,
  hence `lam = 0` by injectivity.
-/
theorem toric_fermat_jacobian_nonsingular
    {d a : Nat}
    (C : Fin (d + 1) → Fin a → Nat)
    (m : Nat) (hm : (Nat.cast m : K) ≠ 0)
    (r0 : Fin (d + 1) → Int) (R : Fin a → Fin (d + 1) → Int)
    (hR : ∀ i j, r0 j + intSum (fun l => (C i l : Int) * R l j) = if i = j then 1 else 0)
    (I : Fin a → Prop) [DecidablePred I]
    (S : Fin (d + 1) → Prop)
    (hSurv : ∀ i, S i → ∀ k, I k → C i k = 0)
    (lam : Fin (d + 1) → K)
    (hSupp : ∀ i, ¬ S i → lam i = 0)
    (hEq : finSum lam = 0)
    (i0 : Fin (d + 1)) (hi0 : lam i0 ≠ 0) :
    ¬ (∀ l : Fin a, ¬ I l →
        (Nat.cast m : K) * finSum (fun i => lam i * (Nat.cast (C i l) : K)) = 0) := by
  intro hJac
  have hAll : ∀ l : Fin a, finSum (fun i => lam i * (Nat.cast (C i l) : K)) = 0 := by
    intro l
    by_cases hl : I l
    · have hterm : ∀ i : Fin (d + 1), lam i * (Nat.cast (C i l) : K) = 0 := by
        intro i
        by_cases hSi : S i
        · have hC0 : C i l = 0 := hSurv i hSi l hl
          rw [hC0]; grind
        · rw [hSupp i hSi]; grind
      rw [finSum_congr hterm]
      exact finSum_zero
    · have hml := hJac l hl
      grind
  exact hi0 (injective_of_integer_right_inverse C r0 R hR lam hEq hAll i0)

end FieldLinearAlgebra

end ToricFermatBridge

#print axioms ToricFermatBridge.injective_of_integer_right_inverse
#print axioms ToricFermatBridge.toric_fermat_jacobian_nonsingular
#print axioms ToricFermatBridge.delsarte_d_dvd_m_and_rowSum
#print axioms ToricFermatBridge.delsarte_shift_homogeneous
#print axioms ToricFermatBridge.delsarte_exponent_identity
#print axioms ToricFermatBridge.delsarte_monomial_factorization
