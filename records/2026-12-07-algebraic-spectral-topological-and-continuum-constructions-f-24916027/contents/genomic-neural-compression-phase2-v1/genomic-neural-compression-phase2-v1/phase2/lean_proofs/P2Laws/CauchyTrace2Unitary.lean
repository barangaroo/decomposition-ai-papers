/-!
# Exact Real Hadamard 2-Unitarity of Cauchy-Trace $W_{2,m}$ (Stream 2 Theorem 3B + Phase 1 Bridge)

Zero-Mathlib Core-Lean 4 (`4.36.0`) formalization unifying Phase 1's Cauchy-Trace rank theorem
with Stream 2's Theorem 3B (Exact Real Hadamard 2-Unitarity / $\mathrm{AME}(4, 2^m)$ perfect
4-leg tensor law):

1. `sym2x2_char2_det_eq_sq` & `sym2x2_char2_injective_iff`: Over ANY characteristic-2 field `F`,
   the $2 \times 2$ symmetric matrix $M(a,b) = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$ has
   $\det M(a,b) = a^2 + b^2 = (a + b)^2$ and is $F$-injective iff $a \neq b$.
2. `char2_quad6_det_sum_zero` & `quad_phase_f2_2unitary_impossible`: For ANY 6-coefficient
   quadratic form $Q(x,y,u,v)$ over ANY characteristic-2 field, the three bipartition determinants
   satisfy the conservation identity $\det B_U + \det B_{\mathrm{Re}} + \det B_{\mathrm{PT}} = 0$.
   Over $\mathbb{F}_2$ ($m = 1$), this makes simultaneous 3-cut nonsingularity strictly impossible
   for every 4-qubit binary quadratic-phase tensor (matching Higuchi & Sudbery 2000).
3. `cauchyW2m_three_bipartitions_iff`: For the 4-leg Cauchy-Trace phase
   $Q_{\alpha,\beta}(x,y,u,v) = xy + uv + \alpha xu + \beta xv + \beta yu + \alpha yv$,
   all three cross-coupling blocks $B_U = M(\alpha,\beta)$, $B_{\mathrm{Re}} = M(1,\beta)$,
   and $B_{\mathrm{PT}} = M(1,\alpha)$ are simultaneously nonsingular iff
   $\alpha \neq 1 \land \beta \neq 1 \land \alpha \neq \beta$.
4. `cauchyW2m_binMats_fullF2Rank`: For EVERY $m$, ANY `Char2Field F`, ANY $\mathbb{F}_2$-linear
   separable `GF2mEncoding F m`, and $\alpha \neq 1, \beta \neq 1, \alpha \neq \beta$, all three
   explicit $(m+m) \times (m+m)$ $\mathbb{F}_2$ trace matrices satisfy `HasFullF2RowRank`.
5. `cauchyW2m_exact_2unitary`: Proves directly that the exact $2^{2m} \times 2^{2m}$ $\{\pm 1\}$
   real Hadamard tensor $W_{\alpha,\beta}(x,y,u,v) = (-1)^{\mathrm{Tr}(Q_{\alpha,\beta}(x,y,u,v))}$
   is simultaneously flat ($\pm 1$), unitary ($W^\top W = 2^{2m} I$), dual / realignment unitary
   ($(W^R)^\top W^R = 2^{2m} I$), and partial-transpose unitary ($(W^\Gamma)^\top W^\Gamma = 2^{2m} I$).
6. Concrete kernel-checked non-vacuity witnesses on $\mathbb{F}_4$ ($m = 2, N = 16$) and
   $\mathbb{F}_8$ ($m = 3, N = 64$) with canonical Cauchy parameters $\alpha = 2^{-1}, \beta = 3^{-1}$.
-/

namespace P2Laws

-- =========================================================================
-- Part 1: Minimal Characteristic-2 Field Algebra (Zero Mathlib)
-- =========================================================================

/-- Self-contained commutative field of characteristic 2 (`add a a = zero`). -/
class Char2Field (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_self : ∀ a : F, add a a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace Char2Field

variable {F : Type} [Char2Field F]

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add a) h
  rw [← add_assoc, ← add_assoc, add_self, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem add_eq_zero_iff (a b : F) : add a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (add a) h
    rw [← add_assoc, add_self, zero_add, add_zero] at h1
    exact h1.symm
  · intro h; subst h; exact add_self a

theorem add_ne_zero {a b : F} (h : a ≠ b) : add a b ≠ zero := by
  intro hz; exact h ((add_eq_zero_iff a b).mp hz)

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

theorem add4 (a b c d : F) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

/-- Finite sum over `Fin n` in any `Char2Field F`. -/
def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => zero
  | n + 1, f => add (f 0) (sumFin n (fun i => f i.succ))

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → F),
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [h 0, sumFin_congr n _ _ (fun i => h i.succ)]

theorem sumFin_mul_left : ∀ (n : Nat) (c : F) (f : Fin n → F),
    sumFin n (fun i => mul c (f i)) = mul c (sumFin n f)
  | 0, c, _ => by simp only [sumFin, mul_zero]
  | n + 1, c, f => by simp only [sumFin, sumFin_mul_left n c, left_distrib]

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → F) (c : F),
    sumFin n (fun i => mul (f i) c) = mul (sumFin n f) c
  | 0, _, c => by simp only [sumFin, zero_mul]
  | n + 1, f, c => by simp only [sumFin, sumFin_mul_right n _ c, right_distrib]

-- =========================================================================
-- Part 2: 2x2 Symmetric Characteristic-2 Determinant & Bipartition Laws
-- =========================================================================

/-- Determinant of the $2 \times 2$ symmetric matrix `M(a, b) = [[a, b], [b, a]]` in char 2. -/
def sym2x2Det (a b : F) : F := add (mul a a) (mul b b)

/-- $F$-injectivity of the $2 \times 2$ symmetric matrix `M(a, b) = [[a, b], [b, a]]`. -/
def Sym2x2Injective (a b : F) : Prop :=
  ∀ x y : F, add (mul a x) (mul b y) = zero → add (mul b x) (mul a y) = zero →
    x = zero ∧ y = zero

/-- **Determinant-Square Law**: Over ANY characteristic-2 field,
    `det [[a, b], [b, a]] = a^2 + b^2 = (a + b)^2`. -/
theorem sym2x2_char2_det_eq_sq (a b : F) :
    sym2x2Det a b = mul (add a b) (add a b) := by
  unfold sym2x2Det
  rw [left_distrib, right_distrib, right_distrib, mul_comm b a]
  rw [add_assoc (mul a a), ← add_assoc (mul a b) (mul a b), add_self, zero_add]

/-- **Nonsingularity Characterization**: `M(a, b)` is $F$-injective iff `a ≠ b`. -/
theorem sym2x2_char2_injective_iff (a b : F) :
    Sym2x2Injective a b ↔ a ≠ b := by
  constructor
  · intro hInj hab
    subst hab
    have h0 : add (mul a one) (mul a one) = zero := add_self (mul a one)
    have ⟨h1, _⟩ := hInj one one h0 h0
    exact zero_ne_one h1.symm
  · intro hab x y h1 h2
    have hdet : mul (add a b) (add a b) ≠ zero :=
      mul_ne_zero (add_ne_zero hab) (add_ne_zero hab)
    have hx_eq : mul (sym2x2Det a b) x = zero := by
      have hcomb : add (mul a (add (mul a x) (mul b y))) (mul b (add (mul b x) (mul a y))) = zero := by
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      rw [left_distrib, left_distrib, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hcomb
      rw [add4 (mul (mul a a) x) (mul (mul a b) y) (mul (mul b b) x) (mul (mul b a) y)] at hcomb
      rw [mul_comm b a, add_self (mul (mul a b) y), add_zero, ← right_distrib] at hcomb
      exact hcomb
    have hy_eq : mul (sym2x2Det a b) y = zero := by
      have hcomb : add (mul b (add (mul a x) (mul b y))) (mul a (add (mul b x) (mul a y))) = zero := by
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      rw [left_distrib, left_distrib, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hcomb
      rw [add4 (mul (mul b a) x) (mul (mul b b) y) (mul (mul a b) x) (mul (mul a a) y)] at hcomb
      rw [mul_comm b a, add_self (mul (mul a b) x), zero_add, add_comm (mul (mul b b) y),
          ← right_distrib] at hcomb
      exact hcomb
    rw [sym2x2_char2_det_eq_sq] at hx_eq hy_eq
    constructor
    · rcases mul_eq_zero_iff.mp hx_eq with h | h
      · exact False.elim (hdet h)
      · exact h
    · rcases mul_eq_zero_iff.mp hy_eq with h | h
      · exact False.elim (hdet h)
      · exact h

/-- **General 4-Leg Characteristic-2 Determinant Conservation Law**:
    For ANY 6-coefficient quadratic form `Q(x,y,u,v) = c_xy xy + c_uv uv + c_xu xu + c_xv xv + c_yu yu + c_yv yv`
    over ANY characteristic-2 field, the three $2 \times 2$ bipartition determinants
    satisfy `det B_U + det B_Re + det B_PT = 0`. -/
theorem char2_quad6_det_sum_zero (cxy cuv cxu cxv cyu cyv : F) :
    let detU  := add (mul cxu cyv) (mul cxv cyu)
    let detRe := add (mul cxy cuv) (mul cxv cyu)
    let detPT := add (mul cxy cuv) (mul cxu cyv)
    add (add detU detRe) detPT = zero := by
  dsimp only
  let p := mul cxy cuv
  let q := mul cxu cyv
  let r := mul cxv cyu
  change add (add (add q r) (add p r)) (add p q) = zero
  have h1 : add (add q r) (add p r) = add q p := by
    rw [add4 q r p r, add_self r, add_zero]
  rw [h1, add_comm q p, add_self]

/-- The 4-leg Cauchy-Trace quadratic phase form of Stream 2 Theorem 3B:
    `Q_{α,β}(x, y, u, v) = x*y + u*v + α*x*u + β*x*v + β*y*u + α*y*v`. -/
def cauchyW2mPhase (α β x y u v : F) : F :=
  add (add (mul x y) (mul u v))
      (add (add (mul α (mul x u)) (mul β (mul x v)))
           (add (mul β (mul y u)) (mul α (mul y v))))

/-- Exact Standard Bipartition Decomposition `{x, y} | {u, v}` with cross-block `B_U = M(α, β)`. -/
theorem cauchyW2mPhase_std_decomp (α β x y u v : F) :
    cauchyW2mPhase α β x y u v =
      add (add (mul x y) (mul u v))
          (add (mul x (add (mul α u) (mul β v)))
               (mul y (add (mul β u) (mul α v)))) := by
  unfold cauchyW2mPhase
  congr 1
  rw [left_distrib x, left_distrib y]
  have h1 : mul α (mul x u) = mul x (mul α u) := by
    rw [← mul_assoc, mul_comm α x, mul_assoc]
  have h2 : mul β (mul x v) = mul x (mul β v) := by
    rw [← mul_assoc, mul_comm β x, mul_assoc]
  have h3 : mul β (mul y u) = mul y (mul β u) := by
    rw [← mul_assoc, mul_comm β y, mul_assoc]
  have h4 : mul α (mul y v) = mul y (mul α v) := by
    rw [← mul_assoc, mul_comm α y, mul_assoc]
  rw [h1, h2, h3, h4]

/-- Exact Realignment / Dual Bipartition Decomposition `{x, u} | {y, v}` with cross-block `B_Re = M(1, β)`. -/
theorem cauchyW2mPhase_realign_decomp (α β x y u v : F) :
    cauchyW2mPhase α β x y u v =
      add (add (mul α (mul x u)) (mul α (mul y v)))
          (add (mul x (add (mul one y) (mul β v)))
               (mul u (add (mul β y) (mul one v)))) := by
  unfold cauchyW2mPhase
  rw [left_distrib x, left_distrib u, one_mul, one_mul]
  have hxv : mul β (mul x v) = mul x (mul β v) := by
    rw [← mul_assoc, mul_comm β x, mul_assoc]
  have hyu : mul β (mul y u) = mul u (mul β y) := by
    rw [mul_comm y u, ← mul_assoc, mul_comm β u, mul_assoc]
  rw [hxv, hyu]
  let t1 := mul x y
  let t2 := mul u v
  let t3 := mul α (mul x u)
  let t4 := mul x (mul β v)
  let t5 := mul u (mul β y)
  let t6 := mul α (mul y v)
  change add (add t1 t2) (add (add t3 t4) (add t5 t6)) =
         add (add t3 t6) (add (add t1 t4) (add t5 t2))
  have hL : add (add t1 t2) (add (add t3 t4) (add t5 t6)) =
      add (add t3 t6) (add (add t1 t2) (add t4 t5)) := by
    have hmid : add (add t3 t4) (add t5 t6) = add (add t3 t6) (add t4 t5) := by
      rw [add_comm t5 t6, add4 t3 t4 t6 t5]
    rw [hmid, ← add_assoc, add_comm (add t1 t2) (add t3 t6), add_assoc]
  have hR : add (add t3 t6) (add (add t1 t4) (add t5 t2)) =
      add (add t3 t6) (add (add t1 t2) (add t4 t5)) := by
    congr 1
    rw [add_comm t5 t2, add4 t1 t4 t2 t5]
  exact hL.trans hR.symm

/-- Exact Partial-Transpose Bipartition Decomposition `{x, v} | {y, u}` with cross-block `B_PT = M(1, α)`. -/
theorem cauchyW2mPhase_pt_decomp (α β x y u v : F) :
    cauchyW2mPhase α β x y u v =
      add (add (mul β (mul x v)) (mul β (mul y u)))
          (add (mul x (add (mul one y) (mul α u)))
               (mul v (add (mul α y) (mul one u)))) := by
  unfold cauchyW2mPhase
  rw [left_distrib x, left_distrib v, one_mul, one_mul]
  have hxu : mul α (mul x u) = mul x (mul α u) := by
    rw [← mul_assoc, mul_comm α x, mul_assoc]
  have hyv : mul α (mul y v) = mul v (mul α y) := by
    rw [mul_comm y v, ← mul_assoc, mul_comm α v, mul_assoc]
  have hvu : mul v u = mul u v := mul_comm v u
  rw [hxu, hyv, hvu]
  let t1 := mul x y
  let t2 := mul u v
  let t3 := mul x (mul α u)
  let t4 := mul β (mul x v)
  let t5 := mul β (mul y u)
  let t6 := mul v (mul α y)
  change add (add t1 t2) (add (add t3 t4) (add t5 t6)) =
         add (add t4 t5) (add (add t1 t3) (add t6 t2))
  have hL : add (add t1 t2) (add (add t3 t4) (add t5 t6)) =
      add (add t4 t5) (add (add t1 t2) (add t3 t6)) := by
    have hmid : add (add t3 t4) (add t5 t6) = add (add t4 t5) (add t3 t6) := by
      rw [add_comm t3 t4, add4 t4 t3 t5 t6]
    rw [hmid, ← add_assoc, add_comm (add t1 t2) (add t4 t5), add_assoc]
  have hR : add (add t4 t5) (add (add t1 t3) (add t6 t2)) =
      add (add t4 t5) (add (add t1 t2) (add t3 t6)) := by
    congr 1
    rw [add_comm t6 t2, add4 t1 t3 t2 t6]
  exact hL.trans hR.symm

/-- **Stream 2 Theorem 3B — Algebraic 3-Cut Nonsingularity Characterization**:
    Over ANY characteristic-2 field `F`, all three bipartition cross-coupling blocks
    `B_U = M(α, β)`, `B_Re = M(1, β)`, and `B_PT = M(1, α)` of `W_{2,m}` are simultaneously
    nonsingular (`Sym2x2Injective`) IF AND ONLY IF `α ≠ 1 ∧ β ≠ 1 ∧ α ≠ β`. -/
theorem cauchyW2m_three_bipartitions_iff (α β : F) :
    (Sym2x2Injective α β ∧ Sym2x2Injective one β ∧ Sym2x2Injective one α) ↔
      (α ≠ one ∧ β ≠ one ∧ α ≠ β) := by
  rw [sym2x2_char2_injective_iff, sym2x2_char2_injective_iff, sym2x2_char2_injective_iff]
  exact ⟨fun ⟨hαβ, h1β, h1α⟩ => ⟨h1α.symm, h1β.symm, hαβ⟩,
         fun ⟨hα1, hβ1, hαβ⟩ => ⟨hαβ, hβ1.symm, hα1.symm⟩⟩

end Char2Field

-- =========================================================================
-- Part 3: Impossibility at m = 1 (𝔽₂ = Bool, Higuchi–Sudbery 4-Qubit Obstruction)
-- =========================================================================

/-- The binary field `𝔽₂ = Bool` as a `Char2Field`. -/
instance : Char2Field Bool where
  zero := false
  one := true
  add := xor
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- **Impossibility at `m = 1` (4-Qubit Quadratic-Phase / Stabilizer Obstruction)**:
    Over `𝔽₂` (`Bool`), NO 6-coefficient quadratic phase form `Q(x,y,u,v)` can have all three
    bipartition determinants (`det B_U`, `det B_Re`, `det B_PT`) simultaneously nonzero.
    Directly follows from `char2_quad6_det_sum_zero` (`1 + 1 + 1 = 1 ≠ 0` in `𝔽₂`). -/
theorem quad_phase_f2_2unitary_impossible (cxy cuv cxu cxv cyu cyv : Bool) :
    let detU  := Char2Field.add (Char2Field.mul cxu cyv) (Char2Field.mul cxv cyu)
    let detRe := Char2Field.add (Char2Field.mul cxy cuv) (Char2Field.mul cxv cyu)
    let detPT := Char2Field.add (Char2Field.mul cxy cuv) (Char2Field.mul cxu cyv)
    ¬ (detU ≠ false ∧ detRe ≠ false ∧ detPT ≠ false) := by
  dsimp only
  rintro ⟨hU, hRe, hPT⟩
  have hsum := Char2Field.char2_quad6_det_sum_zero cxy cuv cxu cxv cyu cyv
  have hEqT : ∀ b : Bool, b ≠ false → b = true := fun b hb => by cases b <;> simp_all
  have h1 := hEqT _ hU
  have h2 := hEqT _ hRe
  have h3 := hEqT _ hPT
  dsimp only at hsum h1 h2 h3
  rw [h1, h2, h3] at hsum
  exact Bool.noConfusion hsum

/-- Special case for `W_{2,1}` (`m = 1, N = 4`): no `(α, β) ∈ 𝔽₂²` makes all three cuts nonsingular. -/
theorem cauchyW2m_f2_impossible (α β : Bool) :
    ¬ (Char2Field.Sym2x2Injective α β ∧
       Char2Field.Sym2x2Injective (Char2Field.one : Bool) β ∧
       Char2Field.Sym2x2Injective (Char2Field.one : Bool) α) := by
  rw [Char2Field.cauchyW2m_three_bipartitions_iff]
  rintro ⟨hα, hβ, hαβ⟩
  cases α <;> cases β <;> simp_all [Char2Field.one]

-- =========================================================================
-- Part 4: Binary Vectors, GF(2^m) Encoding, Full 𝔽₂ Rank & Exact 2-Unitarity
-- =========================================================================

/-- Binary vector of length `n` (`𝔽₂ⁿ`). -/
abbrev BoolVec2U (n : Nat) := Fin n → Bool

/-- Sign map `b ↦ (-1)^b ∈ {+1, -1}` in `ℤ`. -/
def signBool2U (b : Bool) : Int := if b then -1 else 1

theorem signBool2U_xor (a b : Bool) : signBool2U (xor a b) = signBool2U a * signBool2U b := by
  cases a <;> cases b <;> rfl

theorem signBool2U_sq (b : Bool) : signBool2U b * signBool2U b = 1 := by
  cases b <;> rfl

def consBool2U {n : Nat} (b : Bool) (u : BoolVec2U n) : BoolVec2U (n + 1) :=
  fun i => Fin.cases b u i

def tailBool2U {n : Nat} (u : BoolVec2U (n + 1)) : BoolVec2U n :=
  fun i => u i.succ

def xorVec2U {n : Nat} (u v : BoolVec2U n) : BoolVec2U n :=
  fun i => xor (u i) (v i)

def zeroVec2U (n : Nat) : BoolVec2U n := fun _ => false

/-- Decidable check that `c : BoolVec2U n` is identically `false`. -/
def isZeroVec2U : (n : Nat) → BoolVec2U n → Bool
  | 0, _ => true
  | n + 1, c => (!c 0) && isZeroVec2U n (tailBool2U c)

theorem isZeroVec2U_eq_true_iff : ∀ (n : Nat) (c : BoolVec2U n),
    isZeroVec2U n c = true ↔ c = zeroVec2U n
  | 0, c => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, c => by
    simp only [isZeroVec2U, Bool.and_eq_true, Bool.not_eq_true']
    rw [isZeroVec2U_eq_true_iff n (tailBool2U c)]
    constructor
    · rintro ⟨h0, htail⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j; exact congrFun htail j
    · intro h
      refine ⟨congrFun h 0, ?_⟩
      funext j; exact congrFun h j.succ

theorem xorVec2U_eq_zero_iff {n : Nat} (u v : BoolVec2U n) :
    xorVec2U u v = zeroVec2U n ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi : xor (u i) (v i) = false := congrFun h i
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro h; subst h; funext i; simp [xorVec2U, zeroVec2U]

/-- Constructive decidable equality on `BoolVec2U n`. -/
def decEqBoolVec2U (n : Nat) (v w : BoolVec2U n) : Decidable (v = w) :=
  match h : isZeroVec2U n (xorVec2U v w) with
  | true => isTrue ((xorVec2U_eq_zero_iff v w).mp ((isZeroVec2U_eq_true_iff n _).mp h))
  | false => isFalse (fun heq => by
      have h1 : isZeroVec2U n (xorVec2U v w) = true :=
        (isZeroVec2U_eq_true_iff n _).mpr ((xorVec2U_eq_zero_iff v w).mpr heq)
      rw [h] at h1
      exact Bool.false_ne_true h1)

instance (n : Nat) : DecidableEq (BoolVec2U n) := decEqBoolVec2U n

/-- Exact sum over all `2^n` vectors `u ∈ 𝔽₂ⁿ` in `ℤ`. -/
def sumBoolVec2U : (n : Nat) → (BoolVec2U n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    sumBoolVec2U n (fun u => f (consBool2U false u)) +
    sumBoolVec2U n (fun u => f (consBool2U true u))

theorem sumBoolVec2U_congr : ∀ (n : Nat) (f g : BoolVec2U n → Int),
    (∀ u, f u = g u) → sumBoolVec2U n f = sumBoolVec2U n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    simp only [sumBoolVec2U]
    rw [sumBoolVec2U_congr n _ _ (fun u => h (consBool2U false u)),
        sumBoolVec2U_congr n _ _ (fun u => h (consBool2U true u))]

theorem sumBoolVec2U_const : ∀ (n : Nat) (c : Int),
    sumBoolVec2U n (fun _ => c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by simp [sumBoolVec2U]
  | n + 1, c => by
    simp only [sumBoolVec2U, sumBoolVec2U_const n c]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      omega
    rw [hpow, Int.mul_assoc]
    have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
    rw [h2]

theorem sumBoolVec2U_mul_left : ∀ (n : Nat) (c : Int) (f : BoolVec2U n → Int),
    sumBoolVec2U n (fun u => c * f u) = c * sumBoolVec2U n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [sumBoolVec2U, sumBoolVec2U_mul_left n c]
    rw [Int.mul_add]

theorem sumBoolVec2U_mul_right : ∀ (n : Nat) (f : BoolVec2U n → Int) (c : Int),
    sumBoolVec2U n (fun u => f u * c) = sumBoolVec2U n f * c
  | 0, _, _ => rfl
  | n + 1, f, c => by
    simp only [sumBoolVec2U, sumBoolVec2U_mul_right n _ c]
    rw [Int.add_mul]

/-- XOR-translation invariance of `sumBoolVec2U`: `∑_u f(u ⊕ s) = ∑_u f(u)`. -/
theorem sumBoolVec2U_xor_shift : ∀ (n : Nat) (s : BoolVec2U n) (f : BoolVec2U n → Int),
    sumBoolVec2U n (fun u => f (xorVec2U u s)) = sumBoolVec2U n f
  | 0, s, f => by
    simp only [sumBoolVec2U]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, s, f => by
    simp only [sumBoolVec2U]
    have hcons : ∀ (b : Bool) (u : BoolVec2U n),
        xorVec2U (consBool2U b u) s = consBool2U (xor b (s 0)) (xorVec2U u (tailBool2U s)) := by
      intro b u; funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [sumBoolVec2U_congr n _ (fun u => f (consBool2U (xor false (s 0)) (xorVec2U u (tailBool2U s))))
          (fun u => congrArg f (hcons false u)),
        sumBoolVec2U_congr n _ (fun u => f (consBool2U (xor true (s 0)) (xorVec2U u (tailBool2U s))))
          (fun u => congrArg f (hcons true u))]
    cases hs : s 0
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_false]
      rw [sumBoolVec2U_xor_shift n (tailBool2U s) (fun u => f (consBool2U false u)),
          sumBoolVec2U_xor_shift n (tailBool2U s) (fun u => f (consBool2U true u))]
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
      rw [sumBoolVec2U_xor_shift n (tailBool2U s) (fun u => f (consBool2U true u)),
          sumBoolVec2U_xor_shift n (tailBool2U s) (fun u => f (consBool2U false u)),
          Int.add_comm]

/-- Explicit `𝔽₂`-linear separable encoding `𝔽₂ᵐ ≅ F` with non-degenerate `𝔽₂`-linear trace. -/
structure GF2mEncoding2U (F : Type) [Char2Field F] (m : Nat) where
  decode : BoolVec2U m → F
  encode : F → BoolVec2U m
  decode_encode : ∀ a : F, decode (encode a) = a
  encode_decode : ∀ v : BoolVec2U m, encode (decode v) = v
  decode_zero : decode (zeroVec2U m) = Char2Field.zero
  decode_xor : ∀ u v : BoolVec2U m, decode (xorVec2U u v) = Char2Field.add (decode u) (decode v)
  tr : F → Bool
  tr_add : ∀ a b : F, tr (Char2Field.add a b) = xor (tr a) (tr b)
  tr_zero : tr Char2Field.zero = false
  tr_nondeg : ∀ y : F, y ≠ Char2Field.zero → ∃ x : F, tr (Char2Field.mul x y) = true

theorem decode_inj2U {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m)
    {u v : BoolVec2U m} (h : enc.decode u = enc.decode v) : u = v := by
  have h1 := congrArg enc.encode h
  rw [enc.encode_decode, enc.encode_decode] at h1
  exact h1

/-- **Character-Sum Orthogonality over `𝔽_{2^m}`**:
    For ANY `δ : F`, `∑_{x ∈ 𝔽₂ᵐ} (-1)^{Tr(decode(x) · δ)} = 2^m` if `δ = 0`, else `0`. -/
theorem sumBoolVec2U_char_trace {F : Type} [Char2Field F] [DecidableEq F] {m : Nat}
    (enc : GF2mEncoding2U F m) (δ : F) :
    sumBoolVec2U m (fun x => signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ))) =
      if δ = Char2Field.zero then ((2 ^ m : Nat) : Int) else 0 := by
  by_cases hδ : δ = Char2Field.zero
  · subst hδ
    have hconst : ∀ x : BoolVec2U m,
        signBool2U (enc.tr (Char2Field.mul (enc.decode x) Char2Field.zero)) = 1 := by
      intro x
      rw [Char2Field.mul_zero, enc.tr_zero]
      rfl
    rw [sumBoolVec2U_congr m _ _ hconst, sumBoolVec2U_const]
    simp
  · simp only [hδ, ↓reduceIte]
    rcases enc.tr_nondeg δ hδ with ⟨z, hz⟩
    let s : BoolVec2U m := enc.encode z
    let S := sumBoolVec2U m (fun x => signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ)))
    have hshift : S = -S := by
      calc S
          = sumBoolVec2U m (fun x => signBool2U (enc.tr (Char2Field.mul (enc.decode (xorVec2U x s)) δ))) :=
            (sumBoolVec2U_xor_shift m s (fun x => signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ)))).symm
        _ = sumBoolVec2U m (fun x => (-1 : Int) * signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ))) := by
            apply sumBoolVec2U_congr
            intro x
            rw [enc.decode_xor, enc.decode_encode, Char2Field.right_distrib, enc.tr_add, hz,
                signBool2U_xor, Int.mul_comm]
            rfl
        _ = (-1 : Int) * S := sumBoolVec2U_mul_left m (-1) _
        _ = -S := by omega
    omega

/-- Generic `2 × 2` symmetric quadratic-phase orthogonality engine over `𝔽_{2^m} × 𝔽_{2^m}`:
    for ANY diagonal phases `qL, qR` and ANY `a ≠ b`, the `2^{2m} × 2^{2m}` $\{\pm 1\}$ matrix
    `H(x,y,u,v) = (-1)^{Tr(qL(x,y) + qR(u,v) + x(au+bv) + y(bu+av))}` satisfies exact
    column orthogonality `Hᵀ H = 2^{2m} I`. -/
theorem quadPhase2x2_orthogonal {F : Type} [Char2Field F] [DecidableEq F] {m : Nat}
    (enc : GF2mEncoding2U F m) (qL qR : F → F → F) (a b : F) (hab : a ≠ b)
    (u1 v1 u2 v2 : BoolVec2U m) :
    let H := fun (x y u v : BoolVec2U m) =>
      signBool2U (enc.tr (Char2Field.add
        (Char2Field.add (qL (enc.decode x) (enc.decode y)) (qR (enc.decode u) (enc.decode v)))
        (Char2Field.add
          (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul a (enc.decode u)) (Char2Field.mul b (enc.decode v))))
          (Char2Field.mul (enc.decode y) (Char2Field.add (Char2Field.mul b (enc.decode u)) (Char2Field.mul a (enc.decode v)))))))
    sumBoolVec2U m (fun x => sumBoolVec2U m (fun y => H x y u1 v1 * H x y u2 v2)) =
      if u1 = u2 ∧ v1 = v2 then ((2 ^ (2 * m) : Nat) : Int) else 0 := by
  dsimp only
  let du := Char2Field.add (enc.decode u1) (enc.decode u2)
  let dv := Char2Field.add (enc.decode v1) (enc.decode v2)
  let δ1 := Char2Field.add (Char2Field.mul a du) (Char2Field.mul b dv)
  let δ2 := Char2Field.add (Char2Field.mul b du) (Char2Field.mul a dv)
  let cR := signBool2U (enc.tr (Char2Field.add (qR (enc.decode u1) (enc.decode v1))
                                               (qR (enc.decode u2) (enc.decode v2))))
  have hfactor : ∀ x y : BoolVec2U m,
      signBool2U (enc.tr (Char2Field.add
        (Char2Field.add (qL (enc.decode x) (enc.decode y)) (qR (enc.decode u1) (enc.decode v1)))
        (Char2Field.add
          (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul a (enc.decode u1)) (Char2Field.mul b (enc.decode v1))))
          (Char2Field.mul (enc.decode y) (Char2Field.add (Char2Field.mul b (enc.decode u1)) (Char2Field.mul a (enc.decode v1))))))) *
      signBool2U (enc.tr (Char2Field.add
        (Char2Field.add (qL (enc.decode x) (enc.decode y)) (qR (enc.decode u2) (enc.decode v2)))
        (Char2Field.add
          (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul a (enc.decode u2)) (Char2Field.mul b (enc.decode v2))))
          (Char2Field.mul (enc.decode y) (Char2Field.add (Char2Field.mul b (enc.decode u2)) (Char2Field.mul a (enc.decode v2))))))) =
      cR * (signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ1)) *
            signBool2U (enc.tr (Char2Field.mul (enc.decode y) δ2))) := by
    intro x y
    rw [← signBool2U_xor, ← signBool2U_xor, ← signBool2U_xor,
        ← enc.tr_add, ← enc.tr_add, ← enc.tr_add]
    congr 2
    let ql := qL (enc.decode x) (enc.decode y)
    let qr1 := qR (enc.decode u1) (enc.decode v1)
    let qr2 := qR (enc.decode u2) (enc.decode v2)
    let X := enc.decode x
    let Y := enc.decode y
    let U1 := enc.decode u1
    let V1 := enc.decode v1
    let U2 := enc.decode u2
    let V2 := enc.decode v2
    have hLcancel : Char2Field.add (Char2Field.add ql qr1) (Char2Field.add ql qr2) =
        Char2Field.add qr1 qr2 := by
      rw [Char2Field.add4 ql qr1 ql qr2, Char2Field.add_self ql, Char2Field.zero_add]
    have hXsum :
        Char2Field.add
          (Char2Field.mul X (Char2Field.add (Char2Field.mul a U1) (Char2Field.mul b V1)))
          (Char2Field.mul X (Char2Field.add (Char2Field.mul a U2) (Char2Field.mul b V2))) =
        Char2Field.mul X δ1 := by
      rw [← Char2Field.left_distrib X,
          Char2Field.add4 (Char2Field.mul a U1) (Char2Field.mul b V1) (Char2Field.mul a U2) (Char2Field.mul b V2),
          ← Char2Field.left_distrib a, ← Char2Field.left_distrib b]
    have hYsum :
        Char2Field.add
          (Char2Field.mul Y (Char2Field.add (Char2Field.mul b U1) (Char2Field.mul a V1)))
          (Char2Field.mul Y (Char2Field.add (Char2Field.mul b U2) (Char2Field.mul a V2))) =
        Char2Field.mul Y δ2 := by
      rw [← Char2Field.left_distrib Y,
          Char2Field.add4 (Char2Field.mul b U1) (Char2Field.mul a V1) (Char2Field.mul b U2) (Char2Field.mul a V2),
          ← Char2Field.left_distrib b, ← Char2Field.left_distrib a]
    rw [Char2Field.add4 (Char2Field.add ql qr1) _ (Char2Field.add ql qr2) _, hLcancel]
    congr 1
    rw [Char2Field.add4 (Char2Field.mul X _) (Char2Field.mul Y _) (Char2Field.mul X _) (Char2Field.mul Y _),
        hXsum, hYsum]
  have houter :
      sumBoolVec2U m (fun x => sumBoolVec2U m (fun y =>
        cR * (signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ1)) *
              signBool2U (enc.tr (Char2Field.mul (enc.decode y) δ2))))) =
      cR * ((sumBoolVec2U m (fun x => signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ1)))) *
            (sumBoolVec2U m (fun y => signBool2U (enc.tr (Char2Field.mul (enc.decode y) δ2))))) := by
    have hinner : ∀ x : BoolVec2U m,
        sumBoolVec2U m (fun y =>
          cR * (signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ1)) *
                signBool2U (enc.tr (Char2Field.mul (enc.decode y) δ2)))) =
        cR * (signBool2U (enc.tr (Char2Field.mul (enc.decode x) δ1)) *
              sumBoolVec2U m (fun y => signBool2U (enc.tr (Char2Field.mul (enc.decode y) δ2)))) := by
      intro x
      rw [sumBoolVec2U_mul_left m cR, sumBoolVec2U_mul_left m]
    rw [sumBoolVec2U_congr m _ _ hinner, sumBoolVec2U_mul_left m cR, sumBoolVec2U_mul_right m]
  rw [sumBoolVec2U_congr m _ _ (fun x => sumBoolVec2U_congr m _ _ (fun y => hfactor x y)), houter]
  rw [sumBoolVec2U_char_trace enc δ1, sumBoolVec2U_char_trace enc δ2]
  by_cases huv : u1 = u2 ∧ v1 = v2
  · rcases huv with ⟨hu, hv⟩
    subst hu; subst hv
    have hdu : du = Char2Field.zero := Char2Field.add_self _
    have hdv : dv = Char2Field.zero := Char2Field.add_self _
    have hδ1 : δ1 = Char2Field.zero := by
      dsimp only [δ1]; rw [hdu, hdv, Char2Field.mul_zero, Char2Field.mul_zero, Char2Field.add_zero]
    have hδ2 : δ2 = Char2Field.zero := by
      dsimp only [δ2]; rw [hdu, hdv, Char2Field.mul_zero, Char2Field.mul_zero, Char2Field.add_zero]
    have hcR : cR = 1 := by
      dsimp only [cR]; rw [Char2Field.add_self, enc.tr_zero]; rfl
    rw [hδ1, hδ2, hcR]
    simp only [↓reduceIte, Int.one_mul]
    have hpow : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = ((2 ^ (2 * m) : Nat) : Int) := by
      have hnat : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
        rw [← Nat.pow_add, Nat.two_mul]
      omega
    exact hpow
  · simp only [huv, ↓reduceIte]
    have hnotboth : ¬ (δ1 = Char2Field.zero ∧ δ2 = Char2Field.zero) := by
      rintro ⟨h1, h2⟩
      have hInj : Char2Field.Sym2x2Injective a b :=
        (Char2Field.sym2x2_char2_injective_iff a b).mpr hab
      have ⟨hdu0, hdv0⟩ := hInj du dv h1 h2
      have hu : u1 = u2 := decode_inj2U enc ((Char2Field.add_eq_zero_iff _ _).mp hdu0)
      have hv : v1 = v2 := decode_inj2U enc ((Char2Field.add_eq_zero_iff _ _).mp hdv0)
      exact huv ⟨hu, hv⟩
    by_cases h1 : δ1 = Char2Field.zero
    · have h2 : δ2 ≠ Char2Field.zero := fun h2 => hnotboth ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- The exact unnormalized $\{\pm 1\}$ real Hadamard 4-leg Cauchy-Trace tensor $W_{2,m}$:
    `W(x, y, u, v) = (-1)^{Tr(x*y + u*v + α*x*u + β*x*v + β*y*u + α*y*v)} ∈ {+1, -1}`. -/
def cauchyW2mMat {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m)
    (α β : F) (x y u v : BoolVec2U m) : Int :=
  signBool2U (enc.tr (Char2Field.cauchyW2mPhase α β (enc.decode x) (enc.decode y)
                                                    (enc.decode u) (enc.decode v)))

/-- **Stream 2 Theorem 3B — Full Machine-Checked Real Hadamard 2-Unitarity / `AME(4, 2^m)` Theorem**:
    For EVERY `m : Nat`, EVERY characteristic-2 field `F` with `𝔽₂`-linear separable `GF2mEncoding2U F m`,
    and EVERY `α, β ∈ F` satisfying `α ≠ 1`, `β ≠ 1`, `α ≠ β`, the 4-leg tensor `W = cauchyW2mMat enc α β`
    simultaneously satisfies:
    1. **Flat Hadamard entries (`√N · μ = 1`)**: `W(x,y,u,v)^2 = 1` everywhere;
    2. **Standard Unitarity (`Wᵀ W = 2^{2m} I`)**: across cut `{x, y} | {u, v}`;
    3. **Realignment / Dual Unitarity (`(W^R)ᵀ W^R = 2^{2m} I`)**: across cut `{x, u} | {y, v}`;
    4. **Partial-Transpose Unitarity (`(W^Γ)ᵀ W^Γ = 2^{2m} I`)**: across cut `{x, v} | {y, u}`. -/
theorem cauchyW2m_exact_2unitary {F : Type} [Char2Field F] [DecidableEq F] {m : Nat}
    (enc : GF2mEncoding2U F m) (α β : F)
    (hα1 : α ≠ Char2Field.one) (hβ1 : β ≠ Char2Field.one) (hαβ : α ≠ β) :
    (∀ x y u v : BoolVec2U m,
        cauchyW2mMat enc α β x y u v * cauchyW2mMat enc α β x y u v = 1) ∧
    (∀ u1 v1 u2 v2 : BoolVec2U m,
        sumBoolVec2U m (fun x => sumBoolVec2U m (fun y =>
          cauchyW2mMat enc α β x y u1 v1 * cauchyW2mMat enc α β x y u2 v2)) =
          if u1 = u2 ∧ v1 = v2 then ((2 ^ (2 * m) : Nat) : Int) else 0) ∧
    (∀ y1 v1 y2 v2 : BoolVec2U m,
        sumBoolVec2U m (fun x => sumBoolVec2U m (fun u =>
          cauchyW2mMat enc α β x y1 u v1 * cauchyW2mMat enc α β x y2 u v2)) =
          if y1 = y2 ∧ v1 = v2 then ((2 ^ (2 * m) : Nat) : Int) else 0) ∧
    (∀ y1 u1 y2 u2 : BoolVec2U m,
        sumBoolVec2U m (fun x => sumBoolVec2U m (fun v =>
          cauchyW2mMat enc α β x y1 u1 v * cauchyW2mMat enc α β x y2 u2 v)) =
          if y1 = y2 ∧ u1 = u2 then ((2 ^ (2 * m) : Nat) : Int) else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y u v
    exact signBool2U_sq _
  · intro u1 v1 u2 v2
    have hcongr : ∀ x y : BoolVec2U m,
        cauchyW2mMat enc α β x y u1 v1 * cauchyW2mMat enc α β x y u2 v2 =
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul (enc.decode x) (enc.decode y))
                          (Char2Field.mul (enc.decode u1) (enc.decode v1)))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul α (enc.decode u1)) (Char2Field.mul β (enc.decode v1))))
            (Char2Field.mul (enc.decode y) (Char2Field.add (Char2Field.mul β (enc.decode u1)) (Char2Field.mul α (enc.decode v1))))))) *
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul (enc.decode x) (enc.decode y))
                          (Char2Field.mul (enc.decode u2) (enc.decode v2)))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul α (enc.decode u2)) (Char2Field.mul β (enc.decode v2))))
            (Char2Field.mul (enc.decode y) (Char2Field.add (Char2Field.mul β (enc.decode u2)) (Char2Field.mul α (enc.decode v2))))))) := by
      intro x y
      unfold cauchyW2mMat
      rw [Char2Field.cauchyW2mPhase_std_decomp, Char2Field.cauchyW2mPhase_std_decomp]
    rw [sumBoolVec2U_congr m _ _ (fun x => sumBoolVec2U_congr m _ _ (fun y => hcongr x y))]
    exact quadPhase2x2_orthogonal enc Char2Field.mul Char2Field.mul α β hαβ u1 v1 u2 v2
  · intro y1 v1 y2 v2
    have hcongr : ∀ x u : BoolVec2U m,
        cauchyW2mMat enc α β x y1 u v1 * cauchyW2mMat enc α β x y2 u v2 =
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul α (Char2Field.mul (enc.decode x) (enc.decode u)))
                          (Char2Field.mul α (Char2Field.mul (enc.decode y1) (enc.decode v1))))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul Char2Field.one (enc.decode y1)) (Char2Field.mul β (enc.decode v1))))
            (Char2Field.mul (enc.decode u) (Char2Field.add (Char2Field.mul β (enc.decode y1)) (Char2Field.mul Char2Field.one (enc.decode v1))))))) *
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul α (Char2Field.mul (enc.decode x) (enc.decode u)))
                          (Char2Field.mul α (Char2Field.mul (enc.decode y2) (enc.decode v2))))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul Char2Field.one (enc.decode y2)) (Char2Field.mul β (enc.decode v2))))
            (Char2Field.mul (enc.decode u) (Char2Field.add (Char2Field.mul β (enc.decode y2)) (Char2Field.mul Char2Field.one (enc.decode v2))))))) := by
      intro x u
      unfold cauchyW2mMat
      rw [Char2Field.cauchyW2mPhase_realign_decomp, Char2Field.cauchyW2mPhase_realign_decomp]
    rw [sumBoolVec2U_congr m _ _ (fun x => sumBoolVec2U_congr m _ _ (fun u => hcongr x u))]
    exact quadPhase2x2_orthogonal enc (fun p q => Char2Field.mul α (Char2Field.mul p q))
      (fun p q => Char2Field.mul α (Char2Field.mul p q)) Char2Field.one β hβ1.symm y1 v1 y2 v2
  · intro y1 u1 y2 u2
    have hcongr : ∀ x v : BoolVec2U m,
        cauchyW2mMat enc α β x y1 u1 v * cauchyW2mMat enc α β x y2 u2 v =
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul β (Char2Field.mul (enc.decode x) (enc.decode v)))
                          (Char2Field.mul β (Char2Field.mul (enc.decode y1) (enc.decode u1))))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul Char2Field.one (enc.decode y1)) (Char2Field.mul α (enc.decode u1))))
            (Char2Field.mul (enc.decode v) (Char2Field.add (Char2Field.mul α (enc.decode y1)) (Char2Field.mul Char2Field.one (enc.decode u1))))))) *
        signBool2U (enc.tr (Char2Field.add
          (Char2Field.add (Char2Field.mul β (Char2Field.mul (enc.decode x) (enc.decode v)))
                          (Char2Field.mul β (Char2Field.mul (enc.decode y2) (enc.decode u2))))
          (Char2Field.add
            (Char2Field.mul (enc.decode x) (Char2Field.add (Char2Field.mul Char2Field.one (enc.decode y2)) (Char2Field.mul α (enc.decode u2))))
            (Char2Field.mul (enc.decode v) (Char2Field.add (Char2Field.mul α (enc.decode y2)) (Char2Field.mul Char2Field.one (enc.decode u2))))))) := by
      intro x v
      unfold cauchyW2mMat
      rw [Char2Field.cauchyW2mPhase_pt_decomp, Char2Field.cauchyW2mPhase_pt_decomp]
    rw [sumBoolVec2U_congr m _ _ (fun x => sumBoolVec2U_congr m _ _ (fun v => hcongr x v))]
    exact quadPhase2x2_orthogonal enc (fun p q => Char2Field.mul β (Char2Field.mul p q))
      (fun p q => Char2Field.mul β (Char2Field.mul p q)) Char2Field.one α hα1.symm y1 u1 y2 u2

-- =========================================================================
-- Part 5: Explicit (m+m) x (m+m) 𝔽₂ Trace Matrix & Full 𝔽₂ Row Rank Bridge
-- =========================================================================

/-- Finite XOR over `Fin n`. -/
def xorFin2U : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (xorFin2U n (fun i => f i.succ))

theorem xorFin2U_congr : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = g i) → xorFin2U n f = xorFin2U n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [xorFin2U]
    rw [h 0, xorFin2U_congr n _ _ (fun i => h i.succ)]

theorem xorFin2U_false : ∀ (n : Nat), xorFin2U n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp [xorFin2U, xorFin2U_false n]

theorem xorFin2U_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorFin2U n (fun i => xor (f i) (g i)) = xor (xorFin2U n f) (xorFin2U n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [xorFin2U, xorFin2U_xor n]
    cases f 0 <;> cases g 0 <;> cases xorFin2U n (fun i => f i.succ) <;>
      cases xorFin2U n (fun i => g i.succ) <;> rfl

theorem xorFin2U_and_left : ∀ (n : Nat) (c : Bool) (f : Fin n → Bool),
    xorFin2U n (fun i => c && f i) = (c && xorFin2U n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [xorFin2U, xorFin2U_and_left n c]
    cases c <;> cases f 0 <;> cases xorFin2U n (fun i => f i.succ) <;> rfl

theorem xorFin2U_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
    xorFin2U m (fun i => xorFin2U n (fun j => f i j)) =
      xorFin2U n (fun j => xorFin2U m (fun i => f i j))
  | 0, n, _ => by simp [xorFin2U, xorFin2U_false n]
  | m + 1, n, f => by
    simp only [xorFin2U]
    rw [xorFin2U_swap m n (fun i j => f i.succ j), ← xorFin2U_xor]

private theorem xorFin2U_cast {a b : Nat} (hab : a = b) (f : Fin a → Bool) :
    xorFin2U a f = xorFin2U b (fun i => f ⟨i.val, by omega⟩) := by
  subst hab; rfl

theorem xorFin2U_succ_last : ∀ (n : Nat) (f : Fin (n + 1) → Bool),
    xorFin2U (n + 1) f = xor (xorFin2U n (fun i => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)
  | 0, f => by simp [xorFin2U]
  | n + 1, f => by
    change xor (f 0) (xorFin2U (n + 1) (fun i => f i.succ)) =
      xor (xor (f 0) (xorFin2U n (fun i => f ⟨i.val + 1, by omega⟩))) (f ⟨n + 1, by omega⟩)
    rw [xorFin2U_succ_last n (fun i => f i.succ)]
    have h1 : xorFin2U n (fun i => f (⟨i.val, by omega⟩ : Fin (n + 1)).succ) =
        xorFin2U n (fun i => f ⟨i.val + 1, by omega⟩) := by
      apply xorFin2U_congr; intro i; rfl
    rw [h1]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)).succ = (⟨n + 1, by omega⟩ : Fin (n + 2)) := rfl
    rw [hlast]
    cases f 0 <;> cases xorFin2U n (fun i => f ⟨i.val + 1, by omega⟩) <;>
      cases f ⟨n + 1, by omega⟩ <;> rfl

theorem xorFin2U_add (a : Nat) : ∀ (b : Nat) (f : Fin (a + b) → Bool),
    xorFin2U (a + b) f =
      xor (xorFin2U a (fun i => f ⟨i.val, by omega⟩))
          (xorFin2U b (fun j => f ⟨a + j.val, by omega⟩))
  | 0, f => by simp [xorFin2U]
  | b + 1, f => by
    have hstep := xorFin2U_succ_last (a + b) (fun i => f ⟨i.val, by omega⟩)
    have hcast : xorFin2U (a + (b + 1)) f = xorFin2U (a + b + 1) (fun i => f ⟨i.val, by omega⟩) :=
      xorFin2U_cast (Nat.add_assoc a b 1).symm f
    rw [hcast, hstep, xorFin2U_add a b (fun k => f ⟨k.val, by omega⟩)]
    have hright := xorFin2U_succ_last b (fun j => f ⟨a + j.val, by omega⟩)
    rw [hright]
    cases xorFin2U a (fun i => f ⟨i.val, by omega⟩) <;>
      cases xorFin2U b (fun j => f ⟨a + j.val, by omega⟩) <;>
      cases f ⟨a + b, by omega⟩ <;> rfl

/-- `𝔽₂` inner product via `xorFin2U`. -/
def dotF2_2U (n : Nat) (u v : BoolVec2U n) : Bool :=
  xorFin2U n (fun i => u i && v i)

theorem dotF2_2U_zero_right (n : Nat) (u : BoolVec2U n) : dotF2_2U n u (zeroVec2U n) = false := by
  unfold dotF2_2U zeroVec2U
  rw [xorFin2U_congr n _ (fun _ => false) (fun i => Bool.and_false (u i)), xorFin2U_false]

/-- Transpose matrix-vector product `Bᵀ u` over `𝔽₂`. -/
def matTransposeVecF2_2U (n1 n2 : Nat) (B : Fin n1 → BoolVec2U n2) (u : BoolVec2U n1) :
    BoolVec2U n2 :=
  fun j => dotF2_2U n1 u (fun i => B i j)

/-- Full `𝔽₂` row rank predicate: `Bᵀ u = 0 → u = 0` (matching Phase 1's `HasFullF2RowRank`). -/
def HasFullF2RowRank2U (n1 n2 : Nat) (B : Fin n1 → BoolVec2U n2) : Prop :=
  ∀ u : BoolVec2U n1, matTransposeVecF2_2U n1 n2 B u = zeroVec2U n2 → u = zeroVec2U n1

/-- Standard basis vector `e_b ∈ 𝔽₂ᵐ`. -/
def unitBoolVec2U (m : Nat) (b : Fin m) : BoolVec2U m := fun i => i == b

/-- Basis element `e_b = decode(unitBoolVec2U m b) ∈ F`. -/
def basisElem2U {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m) (b : Fin m) : F :=
  enc.decode (unitBoolVec2U m b)

theorem tr_sumFin2U {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m) :
    ∀ (k : Nat) (f : Fin k → F),
      enc.tr (Char2Field.sumFin k f) = xorFin2U k (fun i => enc.tr (f i))
  | 0, _ => enc.tr_zero
  | k + 1, f => by
    simp only [Char2Field.sumFin, xorFin2U, enc.tr_add, tr_sumFin2U enc k]

private def prefixMask2U {m : Nat} (k : Nat) (v : BoolVec2U m) : BoolVec2U m :=
  fun i => if i.val < k then v i else false

private theorem decode_prefixMask2U {F : Type} [Char2Field F] {m : Nat}
    (enc : GF2mEncoding2U F m) (v : BoolVec2U m) :
    ∀ (k : Nat) (hk : k ≤ m),
      enc.decode (prefixMask2U k v) =
        Char2Field.sumFin k (fun i =>
          if v ⟨i.val, by omega⟩ then basisElem2U enc ⟨i.val, by omega⟩ else Char2Field.zero)
  | 0, _ => by
    have hz : prefixMask2U 0 v = zeroVec2U m := by funext i; simp [prefixMask2U, zeroVec2U]
    rw [hz, enc.decode_zero]; rfl
  | k + 1, hk => by
    have hsplit : prefixMask2U (k + 1) v =
        xorVec2U (prefixMask2U k v)
          (if v ⟨k, by omega⟩ then unitBoolVec2U m ⟨k, by omega⟩ else zeroVec2U m) := by
      funext i
      simp only [prefixMask2U, xorVec2U]
      by_cases hi : i.val < k
      · have hlt : i.val < k + 1 := by omega
        have hne : (i == (⟨k, by omega⟩ : Fin m)) = false := by
          cases h : (i == (⟨k, by omega⟩ : Fin m))
          · rfl
          · have heq := eq_of_beq h
            have : i.val = k := congrArg Fin.val heq
            omega
        cases hv : v ⟨k, by omega⟩ <;> simp [hi, hlt, hne, unitBoolVec2U, zeroVec2U]
      · by_cases heq : i.val = k
        · have hlt : i.val < k + 1 := by omega
          have hfin : i = ⟨k, by omega⟩ := Fin.ext heq
          cases hv : v ⟨k, by omega⟩
          · simp [hfin, hv, zeroVec2U]
          · simp [hfin, hv, unitBoolVec2U]
        · have hnot : ¬ (i.val < k + 1) := by omega
          have hne : (i == (⟨k, by omega⟩ : Fin m)) = false := by
            cases h : (i == (⟨k, by omega⟩ : Fin m))
            · rfl
            · have heq' := eq_of_beq h
              exact False.elim (heq (congrArg Fin.val heq'))
          cases hv : v ⟨k, by omega⟩ <;> simp [hi, hnot, hne, unitBoolVec2U, zeroVec2U]
    rw [hsplit, enc.decode_xor, decode_prefixMask2U enc v k (by omega)]
    have hsum_last : ∀ (n : Nat) (f : Fin (n + 1) → F),
        Char2Field.sumFin (n + 1) f =
          Char2Field.add (Char2Field.sumFin n (fun i => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩) := by
      intro n
      induction n with
      | zero => intro f; simp [Char2Field.sumFin, Char2Field.zero_add, Char2Field.add_zero]
      | succ n' ih =>
        intro f
        change Char2Field.add (f 0) (Char2Field.sumFin (n' + 1) (fun i => f i.succ)) =
          Char2Field.add (Char2Field.add (f 0) (Char2Field.sumFin n' (fun i => f ⟨i.val + 1, by omega⟩)))
                         (f ⟨n' + 1, by omega⟩)
        rw [ih (fun i => f i.succ)]
        have hc : Char2Field.sumFin n' (fun i => f (⟨i.val, by omega⟩ : Fin (n' + 1)).succ) =
            Char2Field.sumFin n' (fun i => f ⟨i.val + 1, by omega⟩) := by
          apply Char2Field.sumFin_congr; intro i; rfl
        rw [hc, ← Char2Field.add_assoc]
        rfl
    rw [hsum_last k]
    congr 1
    cases hv : v ⟨k, by omega⟩
    · simp [enc.decode_zero]
    · simp [basisElem2U]

theorem decode_eq_sumFin_basis2U {F : Type} [Char2Field F] {m : Nat}
    (enc : GF2mEncoding2U F m) (v : BoolVec2U m) :
    enc.decode v =
      Char2Field.sumFin m (fun i => if v i then basisElem2U enc i else Char2Field.zero) := by
  have hfull : prefixMask2U m v = v := by
    funext i; simp [prefixMask2U, i.isLt]
  exact (congrArg enc.decode hfull.symm).trans (decode_prefixMask2U enc v m (Nat.le_refl m))

/-- Bilinear trace identity on a single `m × m` block `M_{i,j} = Tr(e_i · c · e_j)`. -/
theorem block_trace_bilinear {F : Type} [Char2Field F] {m : Nat}
    (enc : GF2mEncoding2U F m) (c : F) (u v : BoolVec2U m) :
    xorFin2U m (fun j => v j && xorFin2U m (fun i =>
      u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul c (basisElem2U enc j))))) =
    enc.tr (Char2Field.mul (enc.decode u) (Char2Field.mul c (enc.decode v))) := by
  rw [decode_eq_sumFin_basis2U enc u, decode_eq_sumFin_basis2U enc v]
  rw [← Char2Field.sumFin_mul_right m _ (Char2Field.mul c _), tr_sumFin2U enc m]
  have hLHS : xorFin2U m (fun j => v j && xorFin2U m (fun i =>
      u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul c (basisElem2U enc j))))) =
    xorFin2U m (fun i => xorFin2U m (fun j =>
      v j && (u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul c (basisElem2U enc j)))))) := by
    rw [← xorFin2U_swap]
    apply xorFin2U_congr; intro j
    rw [xorFin2U_and_left]
  rw [hLHS]
  apply xorFin2U_congr; intro i
  cases hui : u i
  · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Char2Field.zero_mul, enc.tr_zero]
    exact xorFin2U_false m
  · simp only [Bool.true_and, ↓reduceIte]
    rw [← Char2Field.sumFin_mul_left m c, ← Char2Field.sumFin_mul_left m (basisElem2U enc i),
        tr_sumFin2U enc m]
    apply xorFin2U_congr; intro j
    cases hvj : v j
    · simp [Char2Field.mul_zero, enc.tr_zero]
    · simp

/-- Explicit `(m + m) × (m + m)` binary trace matrix of `M(a, b) = [[a, b], [b, a]]` over `𝔽₂`. -/
def traceBinMat2x2 {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m) (a b : F) :
    Fin (m + m) → BoolVec2U (m + m) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        enc.tr (Char2Field.mul (basisElem2U enc ⟨i.val, hi⟩) (Char2Field.mul a (basisElem2U enc ⟨j.val, hj⟩)))
      else
        enc.tr (Char2Field.mul (basisElem2U enc ⟨i.val, hi⟩) (Char2Field.mul b (basisElem2U enc ⟨j.val - m, by omega⟩)))
    else
      if hj : j.val < m then
        enc.tr (Char2Field.mul (basisElem2U enc ⟨i.val - m, by omega⟩) (Char2Field.mul b (basisElem2U enc ⟨j.val, hj⟩)))
      else
        enc.tr (Char2Field.mul (basisElem2U enc ⟨i.val - m, by omega⟩) (Char2Field.mul a (basisElem2U enc ⟨j.val - m, by omega⟩)))

/-- Left half of `u : BoolVec2U (m + m)`. -/
def leftHalf2U {m : Nat} (u : BoolVec2U (m + m)) : BoolVec2U m :=
  fun i => u ⟨i.val, by omega⟩

/-- Right half of `u : BoolVec2U (m + m)`. -/
def rightHalf2U {m : Nat} (u : BoolVec2U (m + m)) : BoolVec2U m :=
  fun i => u ⟨m + i.val, by omega⟩

/-- Concatenate two `m`-bit vectors into `BoolVec2U (m + m)`. -/
def concat2U {m : Nat} (uL uR : BoolVec2U m) : BoolVec2U (m + m) :=
  fun i => if h : i.val < m then uL ⟨i.val, h⟩ else uR ⟨i.val - m, by omega⟩

/-- Exact bilinear identity for `traceBinMat2x2 enc a b`:
    `⟨v, (traceBinMat2x2 enc a b)ᵀ u⟩_𝔽₂ = Tr(x(a u' + b v') + y(b u' + a v'))`. -/
theorem dotF2_traceBinMat2x2 {F : Type} [Char2Field F] {m : Nat} (enc : GF2mEncoding2U F m)
    (a b : F) (u v : BoolVec2U (m + m)) :
    dotF2_2U (m + m) v (matTransposeVecF2_2U (m + m) (m + m) (traceBinMat2x2 enc a b) u) =
      enc.tr (Char2Field.add
        (Char2Field.mul (enc.decode (leftHalf2U v))
          (Char2Field.add (Char2Field.mul a (enc.decode (leftHalf2U u)))
                          (Char2Field.mul b (enc.decode (rightHalf2U u)))))
        (Char2Field.mul (enc.decode (rightHalf2U v))
          (Char2Field.add (Char2Field.mul b (enc.decode (leftHalf2U u)))
                          (Char2Field.mul a (enc.decode (rightHalf2U u)))))) := by
  unfold dotF2_2U matTransposeVecF2_2U
  rw [xorFin2U_add m m]
  have h1 : xorFin2U m (fun j => v ⟨j.val, by omega⟩ &&
      dotF2_2U (m + m) u (fun i => traceBinMat2x2 enc a b i ⟨j.val, by omega⟩)) =
      enc.tr (Char2Field.mul (enc.decode (leftHalf2U v))
        (Char2Field.add (Char2Field.mul a (enc.decode (leftHalf2U u)))
                        (Char2Field.mul b (enc.decode (rightHalf2U u))))) := by
    have hstep : ∀ j : Fin m,
        (v ⟨j.val, by omega⟩ && dotF2_2U (m + m) u (fun i => traceBinMat2x2 enc a b i ⟨j.val, by omega⟩)) =
        xor (leftHalf2U v j && xorFin2U m (fun i =>
              leftHalf2U u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul a (basisElem2U enc j)))))
            (leftHalf2U v j && xorFin2U m (fun i =>
              rightHalf2U u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul b (basisElem2U enc j))))) := by
      intro j
      unfold dotF2_2U
      rw [xorFin2U_add m m]
      have hL : xorFin2U m (fun i => u ⟨i.val, by omega⟩ && traceBinMat2x2 enc a b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
          xorFin2U m (fun i => leftHalf2U u i &&
            enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul a (basisElem2U enc j)))) := by
        apply xorFin2U_congr; intro i
        simp [traceBinMat2x2, leftHalf2U, i.isLt, j.isLt]
      have hR : xorFin2U m (fun i => u ⟨m + i.val, by omega⟩ && traceBinMat2x2 enc a b ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩) =
          xorFin2U m (fun i => rightHalf2U u i &&
            enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul b (basisElem2U enc j)))) := by
        apply xorFin2U_congr; intro i
        have hnot : ¬ (m + i.val < m) := by omega
        have hsub : m + i.val - m = i.val := by omega
        simp [traceBinMat2x2, rightHalf2U, hnot, hsub, j.isLt]
      rw [hL, hR]
      change (leftHalf2U v j && xor _ _) = xor (leftHalf2U v j && _) (leftHalf2U v j && _)
      cases leftHalf2U v j <;> simp
    rw [xorFin2U_congr m _ _ hstep, xorFin2U_xor,
        block_trace_bilinear enc a (leftHalf2U u) (leftHalf2U v),
        block_trace_bilinear enc b (rightHalf2U u) (leftHalf2U v),
        ← enc.tr_add, Char2Field.left_distrib]
    congr 1
    have hc1 : Char2Field.mul (enc.decode (leftHalf2U u)) (Char2Field.mul a (enc.decode (leftHalf2U v))) =
        Char2Field.mul (enc.decode (leftHalf2U v)) (Char2Field.mul a (enc.decode (leftHalf2U u))) := by
      rw [Char2Field.mul_comm a, ← Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (leftHalf2U u)),
          Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (leftHalf2U u)) a]
    have hc2 : Char2Field.mul (enc.decode (rightHalf2U u)) (Char2Field.mul b (enc.decode (leftHalf2U v))) =
        Char2Field.mul (enc.decode (leftHalf2U v)) (Char2Field.mul b (enc.decode (rightHalf2U u))) := by
      rw [Char2Field.mul_comm b, ← Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (rightHalf2U u)),
          Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (rightHalf2U u)) b]
    rw [hc1, hc2]
  have h2 : xorFin2U m (fun j => v ⟨m + j.val, by omega⟩ &&
      dotF2_2U (m + m) u (fun i => traceBinMat2x2 enc a b i ⟨m + j.val, by omega⟩)) =
      enc.tr (Char2Field.mul (enc.decode (rightHalf2U v))
        (Char2Field.add (Char2Field.mul b (enc.decode (leftHalf2U u)))
                        (Char2Field.mul a (enc.decode (rightHalf2U u))))) := by
    have hstep : ∀ j : Fin m,
        (v ⟨m + j.val, by omega⟩ && dotF2_2U (m + m) u (fun i => traceBinMat2x2 enc a b i ⟨m + j.val, by omega⟩)) =
        xor (rightHalf2U v j && xorFin2U m (fun i =>
              leftHalf2U u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul b (basisElem2U enc j)))))
            (rightHalf2U v j && xorFin2U m (fun i =>
              rightHalf2U u i && enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul a (basisElem2U enc j))))) := by
      intro j
      unfold dotF2_2U
      rw [xorFin2U_add m m]
      have hnotj : ¬ (m + j.val < m) := by omega
      have hsubj : m + j.val - m = j.val := by omega
      have hL : xorFin2U m (fun i => u ⟨i.val, by omega⟩ && traceBinMat2x2 enc a b ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩) =
          xorFin2U m (fun i => leftHalf2U u i &&
            enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul b (basisElem2U enc j)))) := by
        apply xorFin2U_congr; intro i
        simp [traceBinMat2x2, leftHalf2U, i.isLt, hnotj, hsubj]
      have hR : xorFin2U m (fun i => u ⟨m + i.val, by omega⟩ && traceBinMat2x2 enc a b ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩) =
          xorFin2U m (fun i => rightHalf2U u i &&
            enc.tr (Char2Field.mul (basisElem2U enc i) (Char2Field.mul a (basisElem2U enc j)))) := by
        apply xorFin2U_congr; intro i
        have hnoti : ¬ (m + i.val < m) := by omega
        have hsubi : m + i.val - m = i.val := by omega
        simp [traceBinMat2x2, rightHalf2U, hnoti, hsubi, hnotj, hsubj]
      rw [hL, hR]
      change (rightHalf2U v j && xor _ _) = xor (rightHalf2U v j && _) (rightHalf2U v j && _)
      cases rightHalf2U v j <;> simp
    rw [xorFin2U_congr m _ _ hstep, xorFin2U_xor,
        block_trace_bilinear enc b (leftHalf2U u) (rightHalf2U v),
        block_trace_bilinear enc a (rightHalf2U u) (rightHalf2U v),
        ← enc.tr_add, Char2Field.left_distrib]
    congr 1
    have hc1 : Char2Field.mul (enc.decode (leftHalf2U u)) (Char2Field.mul b (enc.decode (rightHalf2U v))) =
        Char2Field.mul (enc.decode (rightHalf2U v)) (Char2Field.mul b (enc.decode (leftHalf2U u))) := by
      rw [Char2Field.mul_comm b, ← Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (leftHalf2U u)),
          Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (leftHalf2U u)) b]
    have hc2 : Char2Field.mul (enc.decode (rightHalf2U u)) (Char2Field.mul a (enc.decode (rightHalf2U v))) =
        Char2Field.mul (enc.decode (rightHalf2U v)) (Char2Field.mul a (enc.decode (rightHalf2U u))) := by
      rw [Char2Field.mul_comm a, ← Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (rightHalf2U u)),
          Char2Field.mul_assoc, Char2Field.mul_comm (enc.decode (rightHalf2U u)) a]
    rw [hc1, hc2]
  rw [h1, h2, ← enc.tr_add]

/-- Any nonsingular `M(a, b)` (`a ≠ b`) induces a full-`𝔽₂`-row-rank `(m + m) × (m + m)` binary trace matrix. -/
theorem sym2x2_traceBinMat_fullF2RowRank {F : Type} [Char2Field F] {m : Nat}
    (enc : GF2mEncoding2U F m) (a b : F) (hab : a ≠ b) :
    HasFullF2RowRank2U (m + m) (m + m) (traceBinMat2x2 enc a b) := by
  intro u hzero
  let x := enc.decode (leftHalf2U u)
  let y := enc.decode (rightHalf2U u)
  have h1 : Char2Field.add (Char2Field.mul a x) (Char2Field.mul b y) = Char2Field.zero := by
    by_cases hne : Char2Field.add (Char2Field.mul a x) (Char2Field.mul b y) = Char2Field.zero
    · exact hne
    · rcases enc.tr_nondeg _ hne with ⟨z, hz⟩
      let v := concat2U (enc.encode z) (zeroVec2U m)
      have hdot : dotF2_2U (m + m) v (matTransposeVecF2_2U (m + m) (m + m) (traceBinMat2x2 enc a b) u) = false := by
        rw [hzero, dotF2_2U_zero_right]
      rw [dotF2_traceBinMat2x2] at hdot
      have hvL : leftHalf2U v = enc.encode z := by
        funext i; simp [leftHalf2U, v, concat2U, i.isLt]
      have hvR : rightHalf2U v = zeroVec2U m := by
        funext i
        have hnot : ¬ (m + i.val < m) := by omega
        simp [rightHalf2U, v, concat2U, hnot, zeroVec2U]
      rw [hvL, hvR, enc.decode_encode, enc.decode_zero, Char2Field.zero_mul, Char2Field.add_zero] at hdot
      rw [hz] at hdot
      exact False.elim (Bool.noConfusion hdot)
  have h2 : Char2Field.add (Char2Field.mul b x) (Char2Field.mul a y) = Char2Field.zero := by
    by_cases hne : Char2Field.add (Char2Field.mul b x) (Char2Field.mul a y) = Char2Field.zero
    · exact hne
    · rcases enc.tr_nondeg _ hne with ⟨z, hz⟩
      let v := concat2U (zeroVec2U m) (enc.encode z)
      have hdot : dotF2_2U (m + m) v (matTransposeVecF2_2U (m + m) (m + m) (traceBinMat2x2 enc a b) u) = false := by
        rw [hzero, dotF2_2U_zero_right]
      rw [dotF2_traceBinMat2x2] at hdot
      have hvL : leftHalf2U v = zeroVec2U m := by
        funext i; simp [leftHalf2U, v, concat2U, i.isLt, zeroVec2U]
      have hvR : rightHalf2U v = enc.encode z := by
        funext i
        have hnot : ¬ (m + i.val < m) := by omega
        have hsub : m + i.val - m = i.val := by omega
        simp [rightHalf2U, v, concat2U, hnot, hsub]
      rw [hvL, hvR, enc.decode_zero, enc.decode_encode, Char2Field.zero_mul, Char2Field.zero_add] at hdot
      rw [hz] at hdot
      exact False.elim (Bool.noConfusion hdot)
  have hInj := (Char2Field.sym2x2_char2_injective_iff a b).mpr hab
  have ⟨hx0, hy0⟩ := hInj x y h1 h2
  have huL : leftHalf2U u = zeroVec2U m := decode_inj2U enc (hx0.trans enc.decode_zero.symm)
  have huR : rightHalf2U u = zeroVec2U m := decode_inj2U enc (hy0.trans enc.decode_zero.symm)
  funext i
  by_cases hi : i.val < m
  · have := congrFun huL ⟨i.val, hi⟩
    exact this
  · have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (m + m)) = i := Fin.ext (by dsimp only; omega)
    have := congrFun huR ⟨i.val - m, by omega⟩
    dsimp only [rightHalf2U, zeroVec2U] at this
    rw [hidx] at this
    exact this

/-- **All-3-Cut Full `𝔽₂` Row Rank Theorem (Bridge to Phase 1 `cauchyTraceBinMat_hasFullF2RowRank`)**:
    Whenever `α ≠ 1, β ≠ 1, α ≠ β`, all three explicit `(m + m) × (m + m)` binary trace matrices
    for Standard (`B_U = M(α,β)`), Realignment (`B_Re = M(1,β)`), and Partial Transpose (`B_PT = M(1,α)`)
    simultaneously satisfy `HasFullF2RowRank2U (m + m) (m + m)`. -/
theorem cauchyW2m_binMats_fullF2Rank {F : Type} [Char2Field F] {m : Nat}
    (enc : GF2mEncoding2U F m) (α β : F)
    (hα1 : α ≠ Char2Field.one) (hβ1 : β ≠ Char2Field.one) (hαβ : α ≠ β) :
    HasFullF2RowRank2U (m + m) (m + m) (traceBinMat2x2 enc α β) ∧
    HasFullF2RowRank2U (m + m) (m + m) (traceBinMat2x2 enc Char2Field.one β) ∧
    HasFullF2RowRank2U (m + m) (m + m) (traceBinMat2x2 enc Char2Field.one α) :=
  ⟨sym2x2_traceBinMat_fullF2RowRank enc α β hαβ,
   sym2x2_traceBinMat_fullF2RowRank enc Char2Field.one β hβ1.symm,
   sym2x2_traceBinMat_fullF2RowRank enc Char2Field.one α hα1.symm⟩

-- =========================================================================
-- Part 6: Concrete Non-Vacuity Witnesses on 𝔽₄ (N = 16) and 𝔽₈ (N = 64)
-- =========================================================================

/-- Concrete finite field `𝔽₄ = 𝔽₂[x]/(x² + x + 1)` represented by `Fin 4`. -/
abbrev GF4_2U := Fin 4

def gf4Add2U (a b : GF4_2U) : GF4_2U := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def gf4Mul2U (a b : GF4_2U) : GF4_2U :=
  let b0 := if b.val % 2 == 1 then a.val else 0
  let a2 := a.val * 2
  let ax := if a2 >= 4 then a2 ^^^ 7 else a2
  let b1 := if b.val / 2 == 1 then ax else 0
  ⟨(b0 ^^^ b1) % 4, Nat.mod_lt _ (by decide)⟩

def gf4Inv2U (a : GF4_2U) : GF4_2U := gf4Mul2U a a
def gf4Tr2U (a : GF4_2U) : Bool := (a.val / 2) == 1

instance : Char2Field GF4_2U where
  zero := 0
  one := 1
  add := gf4Add2U
  mul := gf4Mul2U
  inv := gf4Inv2U
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

def gf4Encoding2U : GF2mEncoding2U GF4_2U 2 where
  decode v := ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩
  encode a := fun i => if i.val == 0 then (a.val % 2 == 1) else (a.val / 2 == 1)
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
      simp [xorVec2U, hu0, hu1, hv0, hv1, Char2Field.add, gf4Add2U]
  tr := gf4Tr2U
  tr_add := by decide
  tr_zero := rfl
  tr_nondeg := by
    intro y hy
    refine ⟨Char2Field.mul (2 : GF4_2U) (Char2Field.inv y), ?_⟩
    rw [Char2Field.mul_assoc, Char2Field.inv_mul_cancel hy, Char2Field.mul_one]
    rfl

/-- Concrete finite field `𝔽₈ = 𝔽₂[x]/(x³ + x + 1)` represented by `Fin 8`. -/
abbrev GF8_2U := Fin 8

def gf8Add2U (a b : GF8_2U) : GF8_2U := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

private def gf8MulStep2U (acc cur b : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let acc' := if b % 2 == 1 then acc ^^^ cur else acc
    let cur2 := cur * 2
    let cur' := if cur2 >= 8 then cur2 ^^^ 11 else cur2
    gf8MulStep2U acc' cur' (b / 2) k'

def gf8Mul2U (a b : GF8_2U) : GF8_2U :=
  ⟨(gf8MulStep2U 0 a.val b.val 3) % 8, Nat.mod_lt _ (by decide)⟩

def gf8Tr2U (a : GF8_2U) : Bool :=
  let a2 := gf8Mul2U a a
  let a4 := gf8Mul2U a2 a2
  (gf8Add2U a (gf8Add2U a2 a4)).val == 1

instance : Char2Field GF8_2U where
  zero := 0
  one := 1
  add := gf8Add2U
  mul := gf8Mul2U
  inv := fun a =>
    let a2 := gf8Mul2U a a
    let a4 := gf8Mul2U a2 a2
    gf8Mul2U a2 a4
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

def gf8Encoding2U : GF2mEncoding2U GF8_2U 3 where
  decode v :=
    ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) % 8,
      Nat.mod_lt _ (by decide)⟩
  encode a := fun i =>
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
      simp [xorVec2U, hu0, hu1, hu2, hv0, hv1, hv2, Char2Field.add, gf8Add2U]
  tr := gf8Tr2U
  tr_add := by decide
  tr_zero := rfl
  tr_nondeg := by
    intro y hy
    refine ⟨Char2Field.inv y, ?_⟩
    rw [Char2Field.inv_mul_cancel hy]
    rfl

/-- Concrete `N = 16` (`m = 2, 𝔽₄`, canonical Cauchy `α = 2⁻¹ = 3, β = 3⁻¹ = 2`)
    exact real Hadamard 2-unitary witness (`AME(4, 4)`). -/
theorem gf4_cauchyW2m_exact_2unitary :
    let α : GF4_2U := Char2Field.inv (2 : GF4_2U)
    let β : GF4_2U := Char2Field.inv (3 : GF4_2U)
    (∀ x y u v, cauchyW2mMat gf4Encoding2U α β x y u v * cauchyW2mMat gf4Encoding2U α β x y u v = 1) ∧
    (∀ u1 v1 u2 v2, sumBoolVec2U 2 (fun x => sumBoolVec2U 2 (fun y =>
      cauchyW2mMat gf4Encoding2U α β x y u1 v1 * cauchyW2mMat gf4Encoding2U α β x y u2 v2)) =
      if u1 = u2 ∧ v1 = v2 then ((16 : Nat) : Int) else 0) ∧
    (∀ y1 v1 y2 v2, sumBoolVec2U 2 (fun x => sumBoolVec2U 2 (fun u =>
      cauchyW2mMat gf4Encoding2U α β x y1 u v1 * cauchyW2mMat gf4Encoding2U α β x y2 u v2)) =
      if y1 = y2 ∧ v1 = v2 then ((16 : Nat) : Int) else 0) ∧
    (∀ y1 u1 y2 u2, sumBoolVec2U 2 (fun x => sumBoolVec2U 2 (fun v =>
      cauchyW2mMat gf4Encoding2U α β x y1 u1 v * cauchyW2mMat gf4Encoding2U α β x y2 u2 v)) =
      if y1 = y2 ∧ u1 = u2 then ((16 : Nat) : Int) else 0) :=
  cauchyW2m_exact_2unitary gf4Encoding2U (Char2Field.inv (2 : GF4_2U)) (Char2Field.inv (3 : GF4_2U))
    (by decide) (by decide) (by decide)

/-- Concrete `N = 64` (`m = 3, 𝔽₈`, canonical Cauchy `α = 2⁻¹ = 5, β = 3⁻¹ = 6`)
    exact real Hadamard 2-unitary witness (`AME(4, 8)`). -/
theorem gf8_cauchyW2m_exact_2unitary :
    let α : GF8_2U := Char2Field.inv (2 : GF8_2U)
    let β : GF8_2U := Char2Field.inv (3 : GF8_2U)
    (∀ x y u v, cauchyW2mMat gf8Encoding2U α β x y u v * cauchyW2mMat gf8Encoding2U α β x y u v = 1) ∧
    (∀ u1 v1 u2 v2, sumBoolVec2U 3 (fun x => sumBoolVec2U 3 (fun y =>
      cauchyW2mMat gf8Encoding2U α β x y u1 v1 * cauchyW2mMat gf8Encoding2U α β x y u2 v2)) =
      if u1 = u2 ∧ v1 = v2 then ((64 : Nat) : Int) else 0) ∧
    (∀ y1 v1 y2 v2, sumBoolVec2U 3 (fun x => sumBoolVec2U 3 (fun u =>
      cauchyW2mMat gf8Encoding2U α β x y1 u v1 * cauchyW2mMat gf8Encoding2U α β x y2 u v2)) =
      if y1 = y2 ∧ v1 = v2 then ((64 : Nat) : Int) else 0) ∧
    (∀ y1 u1 y2 u2, sumBoolVec2U 3 (fun x => sumBoolVec2U 3 (fun v =>
      cauchyW2mMat gf8Encoding2U α β x y1 u1 v * cauchyW2mMat gf8Encoding2U α β x y2 u2 v)) =
      if y1 = y2 ∧ u1 = u2 then ((64 : Nat) : Int) else 0) :=
  cauchyW2m_exact_2unitary gf8Encoding2U (Char2Field.inv (2 : GF8_2U)) (Char2Field.inv (3 : GF8_2U))
    (by decide) (by decide) (by decide)

end P2Laws
