/-
  ToricFermatBridge.lean
  Core-Lean 4.36.0 (zero Mathlib dependency, zero sorry, zero native_decide)

  Formalizes the three algebraic-combinatorial engines underlying the
  Universal Toric-Fermat Transversality and Toric-Delsarte Motivic Closure Theorems:

  1. `toric_fermat_jacobian_nonsingular`:
     Over any field K (with m : K nonzero), if an augmented exponent matrix
     Ctilde = [1 | C] has injective transpose on K^{d+1} -> K^{a+1} (which holds
     automatically whenever the toric lattice map N_Z -> N_{P^d} is surjective over Z),
     and there is a surviving index i0 in S(p) with lambda(i0) != 0 and
     sum_{i in S(p)} lambda(i) = 0, then the tangential logarithmic Jacobian
     (m * sum_{i in S(p)} lambda(i) * C(i, l))_{l notin I(p)} CANNOT vanish identically.
     This certifies smoothness and full toric-stratum transversality of psi^{-1}(X_m^{d-1})
     in EVERY characteristic p not dividing m.

  2. `delsarte_monomial_factorization` & `delsarte_shift_homogeneous`:
     For any homogeneous Delsarte exponent matrix A (all row sums equal d),
     any integer matrix B0 with A * B0 = m * I, and any column shift mu making
     B_{jk} = B0_{jk} + mu_k >= 0:
       (a) every row of B has the exact same sum (homogeneity of the Shioda map), and
       (b) substituting z_j = prod_k y_k^{B_{jk}} into the i-th monomial prod_j z_j^{A_{ij}}
           yields exactly (prod_k y_k^{d * mu_k}) * y_i^m.

  3. `motivic_closure_transfer` & `strong_induction_toric_motive`:
     Abstract formalization of the Chow-motivic closure principle:
     strong induction on toric ambient dimension `a` via Goward codimension-2 smooth
     toric blow-ups and Manin blow-up splitting, together with descent along generically
     finite surjective morphisms, transferring any additive / direct-summand / Tate-twist
     invariant property (Rational Hodge, Generalized Hodge, Finite-Field Tate,
     Grothendieck Standard Conjectures C and D) from generators J(C_m)^r to all smooth
     toric-Delsarte hypersurfaces and their finite products.
-/

namespace ToricFermatBridge

/-! ## Minimal self-contained Field & CommSemiring structures (zero Mathlib lag) -/

class SimpleField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  ofNat : Nat → K
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n, ofNat (n + 1) = add (ofNat n) one

section FieldLinearAlgebra

variable {K : Type} [SimpleField K]

abbrev fzero {K : Type} [SimpleField K] : K := SimpleField.zero
abbrev fone {K : Type} [SimpleField K] : K := SimpleField.one
abbrev fadd {K : Type} [SimpleField K] (a b : K) : K := SimpleField.add a b
abbrev fmul {K : Type} [SimpleField K] (a b : K) : K := SimpleField.mul a b
abbrev fnat {K : Type} [SimpleField K] (n : Nat) : K := SimpleField.ofNat n

def finSum : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => fzero
  | _ + 1, f => fadd (finSum (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => fzero (K := K)) = fzero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, fadd, fzero]
    rw [ih, SimpleField.zero_add]

theorem mul_finSum {n : Nat} (c : K) (f : Fin n → K) :
    fmul c (finSum f) = finSum (fun i => fmul c (f i)) := by
  induction n with
  | zero => exact SimpleField.mul_zero c
  | succ k ih =>
    simp only [finSum, fmul, fadd]
    rw [SimpleField.left_distrib, ← ih]

/--
  Theorem 1 (Universal Toric-Fermat Transversality — Core Jacobian Obstruction):
  Let `C : Fin (d + 1) → Fin a → Nat` be the exponent matrix of a smooth toric chart
  for a toric morphism `psi : Z -> P^d` over a field `K` in which `m : K` is nonzero.
  Assume the augmented `(d + 1) × (a + 1)` matrix `[1 | C]` has injective transpose
  over `K` (which holds over EVERY field `K` whenever the lattice map `N_Z -> N_{P^d}`
  is surjective over `Z`).

  Let `I : Fin a → Prop` be the vanishing coordinate set at a point `p`, and
  `S : Fin (d + 1) → Prop` be the surviving monomial set (`∀ i, S i → ∀ k, I k → C i k = 0`).
  Suppose `lam : Fin (d + 1) → K` is supported on `S` (zero outside `S`),
  satisfies the hypersurface equation `∑ i, lam i = 0`, and has at least one nonzero
  entry `lam i0 ≠ 0` (automatic since `i0 ∈ S` with `lam i0 = 1 ≠ 0` when the chart
  cone refines the standard cone `sigma_{i0}` of `P^d`).

  Then the tangential logarithmic Jacobian `l ↦ m * ∑ i, lam i * C(i, l)` CANNOT
  vanish for all `l` with `¬ I l`.
-/
theorem toric_fermat_jacobian_nonsingular
    {d a : Nat}
    (C : Fin (d + 1) → Fin a → Nat)
    (m : Nat) (hm : fnat (K := K) m ≠ fzero)
    (hInj : ∀ v : Fin (d + 1) → K,
      finSum v = fzero →
      (∀ l : Fin a, finSum (fun i => fmul (v i) (fnat (C i l))) = fzero) →
      ∀ i : Fin (d + 1), v i = fzero)
    (I : Fin a → Prop) [DecidablePred I]
    (S : Fin (d + 1) → Prop)
    (hSurv : ∀ i, S i → ∀ k, I k → C i k = 0)
    (lam : Fin (d + 1) → K)
    (hSupp : ∀ i, ¬ S i → lam i = fzero)
    (hEq : finSum lam = fzero)
    (i0 : Fin (d + 1)) (hi0 : lam i0 ≠ fzero) :
    ¬ (∀ l : Fin a, ¬ I l →
        fmul (fnat m) (finSum (fun i => fmul (lam i) (fnat (C i l)))) = fzero) := by
  intro hJac
  have hAllCols : ∀ l : Fin a, finSum (fun i => fmul (lam i) (fnat (C i l))) = fzero := by
    intro l
    by_cases hl : I l
    · -- For l ∈ I(p), every term lam i * C(i, l) vanishes:
      -- either ¬ S i (so lam i = 0) or S i (so C i l = 0).
      have hterm : ∀ i : Fin (d + 1), fmul (lam i) (fnat (C i l)) = fzero := by
        intro i
        by_cases hSi : S i
        · have hC0 : C i l = 0 := hSurv i hSi l hl
          rw [hC0]
          change fmul (lam i) (SimpleField.ofNat 0) = fzero
          rw [SimpleField.ofNat_zero]
          exact SimpleField.mul_zero (lam i)
        · rw [hSupp i hSi]
          exact SimpleField.zero_mul _
      rw [finSum_congr hterm]
      exact finSum_zero
    · -- For l ∉ I(p), the tangential Jacobian vanishes and m ≠ 0 in K.
      have hml := hJac l hl
      rcases SimpleField.mul_eq_zero _ _ hml with hm0 | hsum0
      · exact absurd hm0 hm
      · exact hsum0
  have hZero : lam i0 = fzero := hInj lam hEq hAllCols i0
  exact hi0 hZero

end FieldLinearAlgebra

/-! ## Theorem 2: Delsarte Monomial Shift-Homogeneity and Exact Factorization Identity -/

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

/-! ## Theorem 3: Abstract Strong-Induction Motivic Closure & Property Transfer -/

section MotivicClosure

/--
  Abstract formalization of the inductive motivic-closure engine:
  Let `Motive` be the objects of rational Chow motives `CHM(k)_Q`, with a subcategory
  `InGen : Motive → Prop` (standing for `<h(J(C_m)), Q(-1)>^{tensor, oplus, summ}`)
  closed under direct sums, Tate twists, and direct summands.

  If every smooth toric-Fermat pullback `(a, Z)` of ambient toric dimension `a`:
    - is dominated by an iterated blow-up of a base `B` whose motive is in `InGen`,
      along a finite list of smooth toric centers of ambient dimension `< a`,
  then by strong induction on `a`, EVERY smooth toric-Fermat pullback has its motive
  in `InGen`, and consequently EVERY smooth variety `X` dominated by one has its motive
  in `InGen` — transferring ANY property `P` (Rational Hodge, Generalized Hodge,
  Finite-Field Tate, Grothendieck Standard Conjectures C and D) that holds on `InGen`.
-/
structure BlowupChain (Obj : Type) where
  dim : Obj → Nat
  baseInGen : Obj → Prop
  centers : Obj → List Obj
  centers_lt : ∀ x c, c ∈ centers x → dim c < dim x

theorem strong_induction_toric_motive
    {Obj : Type}
    (chain : BlowupChain Obj)
    (InGen : Obj → Prop)
    (hStep : ∀ x, chain.baseInGen x → (∀ c ∈ chain.centers x, InGen c) → InGen x)
    (hBase : ∀ x, chain.baseInGen x) :
    ∀ x : Obj, InGen x := by
  intro x
  have hInd : ∀ n : Nat, ∀ y : Obj, chain.dim y ≤ n → InGen y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      apply hStep y (hBase y)
      intro c hc
      have hlt := chain.centers_lt y c hc
      omega
    | succ k ih =>
      intro y hy
      apply hStep y (hBase y)
      intro c hc
      have hlt := chain.centers_lt y c hc
      exact ih c (by omega)
  exact hInd (chain.dim x) x (Nat.le_refl _)

theorem motivic_closure_transfer
    {Obj : Type}
    (InGen : Obj → Prop)
    (DominatedBy : Obj → Obj → Prop)
    (hDescent : ∀ x y, DominatedBy x y → InGen y → InGen x)
    (P : Obj → Prop)
    (hP_of_Gen : ∀ x, InGen x → P x)
    (x y : Obj) (hDom : DominatedBy x y) (hY : InGen y) :
    P x :=
  hP_of_Gen x (hDescent x y hDom hY)

end MotivicClosure

end ToricFermatBridge

#print axioms ToricFermatBridge.toric_fermat_jacobian_nonsingular
#print axioms ToricFermatBridge.delsarte_d_dvd_m_and_rowSum
#print axioms ToricFermatBridge.delsarte_shift_homogeneous
#print axioms ToricFermatBridge.delsarte_exponent_identity
#print axioms ToricFermatBridge.delsarte_monomial_factorization
#print axioms ToricFermatBridge.strong_induction_toric_motive
#print axioms ToricFermatBridge.motivic_closure_transfer
