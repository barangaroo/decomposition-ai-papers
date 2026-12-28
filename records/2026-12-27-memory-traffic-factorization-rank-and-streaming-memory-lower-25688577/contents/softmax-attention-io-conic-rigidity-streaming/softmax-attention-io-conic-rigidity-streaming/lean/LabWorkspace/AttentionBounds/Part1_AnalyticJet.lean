import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Part I: Multivariate $C^2$ Jet Closure, Causal Exit Inversion, and Attention I/O Arithmetic

This module formalizes the self-contained algebraic and arithmetic core of **Part I** of
*Memory-Traffic, Factorization-Rank and Streaming-Memory Lower Bounds for Softmax Attention* (`paper/manuscript.tex`):

1. **Lemma I.1 (`BilinearJet`, `jetSubalgebra`, `taylor2`):**
   Explicit graded `(0,0), (1,0), (0,1), (1,1)` nilpotent jet ring
   $\mathcal{R} = K[X, Y] / ((X)^2 + (Y)^2)$ over any commutative ring `K` (including
   characteristic `2`), with exact nilpotency `a.nilPart ^ 3 = 0`, exact unit inversion in every
   characteristic, subspace-bounded subalgebra
   $\mathcal{A}(U, V, W) = \{z : z_{1,0} \in U,\; z_{0,1} \in V,\; z_{1,1} \in W + U \cdot V\}$,
   and closure under arbitrary $m$-ary second-order Taylor composition
   $f(c + u) = f(c) + \sum_j g_j u_j + \frac{1}{2}\sum_{j,k} H_{jk} u_j u_k$.
2. **Lemma I.2 (`IsStrictlyLowerTriangular`, `strictlyLowerTriangular_pow_eq_zero`,
   `strictlyLowerTriangular_one_sub_mul_neumann`):**
   Unconditional nilpotency $\Gamma^n = 0$ and Neumann-series invertibility
   $(I - \Gamma)\sum_{k=0}^{n-1}\Gamma^k = I$ for any strictly lower-triangular $n \times n$ matrix
   $\Gamma$ over any ring, solving causal acyclic exit-timestamp ping-pong systems.
3. **Theorem I.2 Core (`thm_I2_epoch_amgm`, `thm_I2_io_lower_bound`,
   `thm_I2_integer_vandermonde_det_ne_zero`, `thm_I1_cluster_vandermonde_det_pos`):**
   Optimal $\Lambda = 2M$ epoch AM-GM bound $a_t b_t \le 4M^2$, single- and $P$-processor
   2-simplicial I/O lower bound $Q \ge \frac{N(N-1)\min(N, d^2)}{2M} - 2M$, and exact
   nonsingularity of the integer and rational $2^{c c'}$ Vandermonde matrices.
4. **Theorem I.1 Segment AM-GM and Finite Crossover Arithmetic (`thm_I1_segment_rpow_16M`,
   `thm_I1_crossover_d100_lt`, `thm_I1_crossover_d102_lt`, `thm_I1_crossover_ge_103`):**
   Sharp $\Lambda = 16M$ cubic AM-GM bound $u^2 v \le 864 M^3$, exact $M^{-1/8}$ extraction, and
   exact integer-certified finite crossover verifying $d = 100$ (`< 39762.99 < 40000`) and
   $d = 102$ stay below $4d^2$, while every $d \ge 103$ strictly exceeds $4d^2$.
-/

namespace AttentionBounds

open scoped Matrix

/-! ## Section 1: Lemma I.1 — Multivariate $C^2$ Nilpotent Jet Algebra -/

/-- Elements of the nilpotent bilinear jet ring `K[X_i, Y_j] / ((X)^2 + (Y)^2)` over an arbitrary
commutative ring `K` and index sets `I` and `J`, represented by graded components `(c, u, v, w)`. -/
@[ext]
structure BilinearJet (K : Type*) [CommRing K] (I J : Type*) where
  /-- Constant `(0, 0)` component. -/
  c : K
  /-- Linear `(1, 0)` component in the `X`-variables. -/
  u : I → K
  /-- Linear `(0, 1)` component in the `Y`-variables. -/
  v : J → K
  /-- Bilinear `(1, 1)` component in `X ⊗ Y`. -/
  w : I → J → K

namespace BilinearJet

variable {K : Type*} [CommRing K] {I J : Type*}

instance : Zero (BilinearJet K I J) where
  zero := ⟨0, 0, 0, 0⟩

instance : One (BilinearJet K I J) where
  one := ⟨1, 0, 0, 0⟩

instance : Add (BilinearJet K I J) where
  add a b := ⟨a.c + b.c, a.u + b.u, a.v + b.v, a.w + b.w⟩

instance : Neg (BilinearJet K I J) where
  neg a := ⟨-a.c, -a.u, -a.v, -a.w⟩

instance : Sub (BilinearJet K I J) where
  sub a b := ⟨a.c - b.c, a.u - b.u, a.v - b.v, a.w - b.w⟩

instance : Mul (BilinearJet K I J) where
  mul a b :=
    { c := a.c * b.c
      u := fun i ↦ a.c * b.u i + b.c * a.u i
      v := fun j ↦ a.c * b.v j + b.c * a.v j
      w := fun i j ↦ a.c * b.w i j + b.c * a.w i j + a.u i * b.v j + b.u i * a.v j }

instance : SMul K (BilinearJet K I J) where
  smul r a := ⟨r * a.c, r • a.u, r • a.v, r • a.w⟩

instance : SMul ℕ (BilinearJet K I J) where
  smul n a := ⟨n • a.c, n • a.u, n • a.v, n • a.w⟩

instance : SMul ℤ (BilinearJet K I J) where
  smul n a := ⟨n • a.c, n • a.u, n • a.v, n • a.w⟩

instance : NatCast (BilinearJet K I J) where
  natCast n := ⟨n, 0, 0, 0⟩

instance : IntCast (BilinearJet K I J) where
  intCast n := ⟨n, 0, 0, 0⟩

@[simp] theorem zero_c : (0 : BilinearJet K I J).c = 0 := rfl
@[simp] theorem zero_u : (0 : BilinearJet K I J).u = 0 := rfl
@[simp] theorem zero_v : (0 : BilinearJet K I J).v = 0 := rfl
@[simp] theorem zero_w : (0 : BilinearJet K I J).w = 0 := rfl

@[simp] theorem one_c : (1 : BilinearJet K I J).c = 1 := rfl
@[simp] theorem one_u : (1 : BilinearJet K I J).u = 0 := rfl
@[simp] theorem one_v : (1 : BilinearJet K I J).v = 0 := rfl
@[simp] theorem one_w : (1 : BilinearJet K I J).w = 0 := rfl

@[simp] theorem add_c (a b : BilinearJet K I J) : (a + b).c = a.c + b.c := rfl
@[simp] theorem add_u (a b : BilinearJet K I J) : (a + b).u = a.u + b.u := rfl
@[simp] theorem add_v (a b : BilinearJet K I J) : (a + b).v = a.v + b.v := rfl
@[simp] theorem add_w (a b : BilinearJet K I J) : (a + b).w = a.w + b.w := rfl

@[simp] theorem neg_c (a : BilinearJet K I J) : (-a).c = -a.c := rfl
@[simp] theorem neg_u (a : BilinearJet K I J) : (-a).u = -a.u := rfl
@[simp] theorem neg_v (a : BilinearJet K I J) : (-a).v = -a.v := rfl
@[simp] theorem neg_w (a : BilinearJet K I J) : (-a).w = -a.w := rfl

@[simp] theorem sub_c (a b : BilinearJet K I J) : (a - b).c = a.c - b.c := rfl
@[simp] theorem sub_u (a b : BilinearJet K I J) : (a - b).u = a.u - b.u := rfl
@[simp] theorem sub_v (a b : BilinearJet K I J) : (a - b).v = a.v - b.v := rfl
@[simp] theorem sub_w (a b : BilinearJet K I J) : (a - b).w = a.w - b.w := rfl

@[simp] theorem mul_c (a b : BilinearJet K I J) : (a * b).c = a.c * b.c := rfl
@[simp] theorem mul_u (a b : BilinearJet K I J) (i : I) :
    (a * b).u i = a.c * b.u i + b.c * a.u i := rfl
@[simp] theorem mul_v (a b : BilinearJet K I J) (j : J) :
    (a * b).v j = a.c * b.v j + b.c * a.v j := rfl
@[simp] theorem mul_w (a b : BilinearJet K I J) (i : I) (j : J) :
    (a * b).w i j = a.c * b.w i j + b.c * a.w i j + a.u i * b.v j + b.u i * a.v j := rfl

@[simp] theorem smul_c (r : K) (a : BilinearJet K I J) : (r • a).c = r * a.c := rfl
@[simp] theorem smul_u (r : K) (a : BilinearJet K I J) : (r • a).u = r • a.u := rfl
@[simp] theorem smul_v (r : K) (a : BilinearJet K I J) : (r • a).v = r • a.v := rfl
@[simp] theorem smul_w (r : K) (a : BilinearJet K I J) : (r • a).w = r • a.w := rfl

@[simp] theorem nsmul_c (n : ℕ) (a : BilinearJet K I J) : (n • a).c = n • a.c := rfl
@[simp] theorem nsmul_u (n : ℕ) (a : BilinearJet K I J) : (n • a).u = n • a.u := rfl
@[simp] theorem nsmul_v (n : ℕ) (a : BilinearJet K I J) : (n • a).v = n • a.v := rfl
@[simp] theorem nsmul_w (n : ℕ) (a : BilinearJet K I J) : (n • a).w = n • a.w := rfl

@[simp] theorem zsmul_c (n : ℤ) (a : BilinearJet K I J) : (n • a).c = n • a.c := rfl
@[simp] theorem zsmul_u (n : ℤ) (a : BilinearJet K I J) : (n • a).u = n • a.u := rfl
@[simp] theorem zsmul_v (n : ℤ) (a : BilinearJet K I J) : (n • a).v = n • a.v := rfl
@[simp] theorem zsmul_w (n : ℤ) (a : BilinearJet K I J) : (n • a).w = n • a.w := rfl

@[simp] theorem natCast_c (n : ℕ) : (n : BilinearJet K I J).c = n := rfl
@[simp] theorem natCast_u (n : ℕ) : (n : BilinearJet K I J).u = 0 := rfl
@[simp] theorem natCast_v (n : ℕ) : (n : BilinearJet K I J).v = 0 := rfl
@[simp] theorem natCast_w (n : ℕ) : (n : BilinearJet K I J).w = 0 := rfl

@[simp] theorem intCast_c (n : ℤ) : (n : BilinearJet K I J).c = n := rfl
@[simp] theorem intCast_u (n : ℤ) : (n : BilinearJet K I J).u = 0 := rfl
@[simp] theorem intCast_v (n : ℤ) : (n : BilinearJet K I J).v = 0 := rfl
@[simp] theorem intCast_w (n : ℤ) : (n : BilinearJet K I J).w = 0 := rfl

/-- `BilinearJet K I J` is a commutative ring over any commutative ring `K`, including
characteristic `2`. -/
instance instCommRing : CommRing (BilinearJet K I J) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [Nat.succ_eq_add_one] <;> ring
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

/-- Scalar embedding `K →+* BilinearJet K I J`. -/
def scalarHom : K →+* BilinearJet K I J where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Constant-part projection `BilinearJet K I J →+* K`. -/
def constHom : BilinearJet K I J →+* K where
  toFun a := a.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `BilinearJet K I J` is a `K`-algebra over any commutative ring `K`. -/
instance instAlgebra : Algebra K (BilinearJet K I J) where
  algebraMap := scalarHom
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp [scalarHom]

@[simp] theorem algebraMap_c (r : K) : (algebraMap K (BilinearJet K I J) r).c = r := rfl
@[simp] theorem algebraMap_u (r : K) : (algebraMap K (BilinearJet K I J) r).u = 0 := rfl
@[simp] theorem algebraMap_v (r : K) : (algebraMap K (BilinearJet K I J) r).v = 0 := rfl
@[simp] theorem algebraMap_w (r : K) : (algebraMap K (BilinearJet K I J) r).w = 0 := rfl

/-- Component projection lemmas for finite sums in `BilinearJet K I J`. -/
theorem sum_c {ι : Type*} (s : Finset ι) (f : ι → BilinearJet K I J) :
    (∑ r ∈ s, f r).c = ∑ r ∈ s, (f r).c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_u {ι : Type*} (s : Finset ι) (f : ι → BilinearJet K I J) (i : I) :
    (∑ r ∈ s, f r).u i = ∑ r ∈ s, (f r).u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_v {ι : Type*} (s : Finset ι) (f : ι → BilinearJet K I J) (j : J) :
    (∑ r ∈ s, f r).v j = ∑ r ∈ s, (f r).v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_w {ι : Type*} (s : Finset ι) (f : ι → BilinearJet K I J) (i : I) (j : J) :
    (∑ r ∈ s, f r).w i j = ∑ r ∈ s, (f r).w i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Nilpotent Maximal-Ideal Decomposition (`u^3 = 0`) -/

/-- The nilpotent part `a - a.c` of a jet `a`, obtained by zeroing the `(0, 0)` component. -/
def nilPart (a : BilinearJet K I J) : BilinearJet K I J :=
  ⟨0, a.u, a.v, a.w⟩

@[simp] theorem nilPart_c (a : BilinearJet K I J) : a.nilPart.c = 0 := rfl
@[simp] theorem nilPart_u (a : BilinearJet K I J) : a.nilPart.u = a.u := rfl
@[simp] theorem nilPart_v (a : BilinearJet K I J) : a.nilPart.v = a.v := rfl
@[simp] theorem nilPart_w (a : BilinearJet K I J) : a.nilPart.w = a.w := rfl

/-- Every jet decomposes as `a = c + nilPart a`. -/
theorem eq_scalar_add_nilPart (a : BilinearJet K I J) :
    a = algebraMap K (BilinearJet K I J) a.c + a.nilPart := by
  ext <;> simp

/-- Product of any three elements with zero constant part vanishes identically in
`K[X, Y] / ((X)^2 + (Y)^2)`. -/
theorem mul_mul_eq_zero_of_const_eq_zero {a b d : BilinearJet K I J}
    (ha : a.c = 0) (hb : b.c = 0) (hd : d.c = 0) : a * b * d = 0 := by
  ext <;> simp [ha, hb, hd]

/-- Exact nilpotency of order `3`: `a.nilPart ^ 3 = 0` for every jet `a`. -/
theorem nilPart_cube (a : BilinearJet K I J) : a.nilPart ^ 3 = 0 := by
  rw [pow_succ, pow_two]
  exact mul_mul_eq_zero_of_const_eq_zero rfl rfl rfl

/-! ### Exact Inversion in Every Characteristic -/

/-- Exact truncated geometric-series inverse `(c + ε)⁻¹ = c⁻¹ (1 - c⁻¹ ε + c⁻² ε²)` given a
multiplicative inverse `cInv` of `a.c`. Valid in every characteristic (including `char(K) = 2`). -/
def invOfConst (a : BilinearJet K I J) (cInv : K) : BilinearJet K I J where
  c := cInv
  u := fun i ↦ -(cInv ^ 2) * a.u i
  v := fun j ↦ -(cInv ^ 2) * a.v j
  w := fun i j ↦ -(cInv ^ 2) * a.w i j + 2 * cInv ^ 3 * (a.u i * a.v j)

@[simp] theorem invOfConst_c (a : BilinearJet K I J) (cInv : K) :
    (a.invOfConst cInv).c = cInv := rfl

@[simp] theorem invOfConst_u (a : BilinearJet K I J) (cInv : K) :
    (a.invOfConst cInv).u = -(cInv ^ 2) • a.u := rfl

@[simp] theorem invOfConst_v (a : BilinearJet K I J) (cInv : K) :
    (a.invOfConst cInv).v = -(cInv ^ 2) • a.v := rfl

@[simp] theorem invOfConst_w (a : BilinearJet K I J) (cInv : K) (i : I) (j : J) :
    (a.invOfConst cInv).w i j = -(cInv ^ 2) * a.w i j + 2 * cInv ^ 3 * (a.u i * a.v j) := rfl

/-- Exact right-inverse verification `a * a.invOfConst cInv = 1` in every characteristic. -/
theorem mul_invOfConst (a : BilinearJet K I J) {cInv : K} (hc : a.c * cInv = 1) :
    a * a.invOfConst cInv = 1 := by
  ext
  · exact hc
  · simp only [mul_u, invOfConst_c, invOfConst_u, Pi.smul_apply, smul_eq_mul, one_u, Pi.zero_apply]
    rename_i i
    have h : a.c * (-(cInv ^ 2) * a.u i) + cInv * a.u i = (1 - a.c * cInv) * (cInv * a.u i) := by
      ring
    rw [h, hc, sub_self, zero_mul]
  · simp only [mul_v, invOfConst_c, invOfConst_v, Pi.smul_apply, smul_eq_mul, one_v, Pi.zero_apply]
    rename_i j
    have h : a.c * (-(cInv ^ 2) * a.v j) + cInv * a.v j = (1 - a.c * cInv) * (cInv * a.v j) := by
      ring
    rw [h, hc, sub_self, zero_mul]
  · simp only [mul_w, invOfConst_c, invOfConst_u, invOfConst_v, invOfConst_w,
      Pi.smul_apply, smul_eq_mul, one_w, Pi.zero_apply]
    rename_i i j
    have h :
        a.c * (-(cInv ^ 2) * a.w i j + 2 * cInv ^ 3 * (a.u i * a.v j)) + cInv * a.w i j +
          a.u i * (-(cInv ^ 2) * a.v j) + -(cInv ^ 2) * a.u i * a.v j =
        (1 - a.c * cInv) * (cInv * a.w i j) +
          2 * (a.c * cInv - 1) * (cInv ^ 2 * a.u i * a.v j) := by
      ring
    rw [h, hc, sub_self, zero_mul, mul_zero, zero_mul, add_zero]

/-- Exact left-inverse verification `a.invOfConst cInv * a = 1`. -/
theorem invOfConst_mul (a : BilinearJet K I J) {cInv : K} (hc : a.c * cInv = 1) :
    a.invOfConst cInv * a = 1 := by
  rw [mul_comm]
  exact a.mul_invOfConst hc

/-- Uniqueness of multiplicative inverse in `BilinearJet K I J`. -/
theorem eq_invOfConst_of_mul_eq_one {a b : BilinearJet K I J} (h : a * b = 1) :
    b = a.invOfConst b.c := by
  have hc : a.c * b.c = 1 := congrArg BilinearJet.c h
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a.invOfConst b.c * a) * b := by rw [a.invOfConst_mul hc]
    _ = a.invOfConst b.c * (a * b) := mul_assoc _ _ _
    _ = a.invOfConst b.c := by rw [h, mul_one]

/-- Exact inverse of any jet whose constant part `a.c` is a unit in `K`. -/
noncomputable def inv (a : BilinearJet K I J) (ha : IsUnit a.c) : BilinearJet K I J :=
  a.invOfConst (ha.unit⁻¹ : Kˣ)

theorem mul_inv (a : BilinearJet K I J) (ha : IsUnit a.c) : a * a.inv ha = 1 := by
  refine a.mul_invOfConst ?_
  have h : (ha.unit : K) * (ha.unit⁻¹ : Kˣ) = 1 := by exact_mod_cast Units.mul_inv ha.unit
  rwa [ha.unit_spec] at h

theorem inv_mul (a : BilinearJet K I J) (ha : IsUnit a.c) : a.inv ha * a = 1 := by
  rw [mul_comm]
  exact a.mul_inv ha

/-- A jet is a unit in `BilinearJet K I J` iff its constant component `a.c` is a unit in `K`
(valid in every characteristic, including `char(K) = 2`). -/
theorem isUnit_iff_const_isUnit (a : BilinearJet K I J) : IsUnit a ↔ IsUnit a.c := by
  constructor
  · intro ha
    exact ha.map constHom
  · intro hc
    exact ⟨⟨a, a.inv hc, a.mul_inv hc, a.inv_mul hc⟩, rfl⟩

/-- Over a field `F`, a jet is a unit iff `a.c ≠ 0`. -/
theorem isUnit_iff_const_ne_zero {F : Type*} [Field F] (a : BilinearJet F I J) :
    IsUnit a ↔ a.c ≠ 0 := by
  rw [isUnit_iff_const_isUnit, isUnit_iff_ne_zero]

/-! ### Subspace-Bounded Subalgebra `A(U, V, W)` and Exact $m$-ary $C^2$ Taylor Closure -/

/-- The bilinear product submodule `U · V = span_K {u ⊗ v | u ∈ U, v ∈ V}` inside `I → J → K`. -/
def prodSpan (U : Submodule K (I → K)) (V : Submodule K (J → K)) : Submodule K (I → J → K) :=
  Submodule.span K {f : I → J → K | ∃ u ∈ U, ∃ v ∈ V, f = fun i j ↦ u i * v j}

theorem outer_mem_prodSpan {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {u : I → K} {v : J → K} (hu : u ∈ U) (hv : v ∈ V) :
    (fun i j ↦ u i * v j) ∈ prodSpan U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- Lemma I.1 subspace-bounded subalgebra
`A(U, V, W) = {z : z.u ∈ U ∧ z.v ∈ V ∧ z.w ∈ W + U · V}`. -/
def jetSubalgebra (U : Submodule K (I → K)) (V : Submodule K (J → K))
    (W : Submodule K (I → J → K)) : Subalgebra K (BilinearJet K I J) where
  carrier := {z | z.u ∈ U ∧ z.v ∈ V ∧ z.w ∈ W ⊔ prodSpan U V}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨hau, hav, haw⟩
    rcases hb with ⟨hbu, hbv, hbw⟩
    refine ⟨?_, ?_, ?_⟩
    · change (fun i ↦ a.c * b.u i + b.c * a.u i) ∈ U
      exact U.add_mem (U.smul_mem a.c hbu) (U.smul_mem b.c hau)
    · change (fun j ↦ a.c * b.v j + b.c * a.v j) ∈ V
      exact V.add_mem (V.smul_mem a.c hbv) (V.smul_mem b.c hav)
    · change (fun i j ↦ a.c * b.w i j + b.c * a.w i j + a.u i * b.v j + b.u i * a.v j) ∈
        W ⊔ prodSpan U V
      have h1 : a.c • b.w ∈ W ⊔ prodSpan U V := (W ⊔ prodSpan U V).smul_mem a.c hbw
      have h2 : b.c • a.w ∈ W ⊔ prodSpan U V := (W ⊔ prodSpan U V).smul_mem b.c haw
      have h3 : (fun i j ↦ a.u i * b.v j) ∈ W ⊔ prodSpan U V :=
        Submodule.mem_sup_right (outer_mem_prodSpan hau hbv)
      have h4 : (fun i j ↦ b.u i * a.v j) ∈ W ⊔ prodSpan U V :=
        Submodule.mem_sup_right (outer_mem_prodSpan hbu hav)
      exact (W ⊔ prodSpan U V).add_mem
        ((W ⊔ prodSpan U V).add_mem ((W ⊔ prodSpan U V).add_mem h1 h2) h3) h4
  one_mem' := ⟨U.zero_mem, V.zero_mem, (W ⊔ prodSpan U V).zero_mem⟩
  add_mem' {a b} ha hb :=
    ⟨U.add_mem ha.1 hb.1, V.add_mem ha.2.1 hb.2.1, (W ⊔ prodSpan U V).add_mem ha.2.2 hb.2.2⟩
  zero_mem' := ⟨U.zero_mem, V.zero_mem, (W ⊔ prodSpan U V).zero_mem⟩
  algebraMap_mem' _ := ⟨U.zero_mem, V.zero_mem, (W ⊔ prodSpan U V).zero_mem⟩

@[simp] theorem mem_jetSubalgebra {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} {z : BilinearJet K I J} :
    z ∈ jetSubalgebra U V W ↔ z.u ∈ U ∧ z.v ∈ V ∧ z.w ∈ W ⊔ prodSpan U V :=
  Iff.rfl

theorem nilPart_mem_jetSubalgebra {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} {z : BilinearJet K I J} (hz : z ∈ jetSubalgebra U V W) :
    z.nilPart ∈ jetSubalgebra U V W :=
  hz

/-- `jetSubalgebra U V W` is closed under `invOfConst a cInv` in every characteristic. -/
theorem jetSubalgebra_invOfConst_mem {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} {a : BilinearJet K I J}
    (ha : a ∈ jetSubalgebra U V W) (cInv : K) :
    a.invOfConst cInv ∈ jetSubalgebra U V W := by
  rcases ha with ⟨hau, hav, haw⟩
  refine ⟨U.smul_mem (-(cInv ^ 2)) hau, V.smul_mem (-(cInv ^ 2)) hav, ?_⟩
  change (fun i j ↦ -(cInv ^ 2) * a.w i j + 2 * cInv ^ 3 * (a.u i * a.v j)) ∈ W ⊔ prodSpan U V
  have h1 : (-(cInv ^ 2)) • a.w ∈ W ⊔ prodSpan U V := (W ⊔ prodSpan U V).smul_mem (-(cInv ^ 2)) haw
  have h2 : (2 * cInv ^ 3) • (fun i j ↦ a.u i * a.v j) ∈ W ⊔ prodSpan U V :=
    (W ⊔ prodSpan U V).smul_mem (2 * cInv ^ 3) (Submodule.mem_sup_right (outer_mem_prodSpan hau hav))
  exact (W ⊔ prodSpan U V).add_mem h1 h2

/-- `jetSubalgebra U V W` is closed under exact unit inversion in every characteristic. -/
theorem jetSubalgebra_inv_mem {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} {a : BilinearJet K I J}
    (ha : a ∈ jetSubalgebra U V W) (hu : IsUnit a.c) :
    a.inv hu ∈ jetSubalgebra U V W :=
  jetSubalgebra_invOfConst_mem ha (hu.unit⁻¹ : Kˣ)

/-- `jetSubalgebra U V W` is closed under any multiplicative inverse `a * b = 1`. -/
theorem jetSubalgebra_inv_mem_of_mul_eq_one {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} {a b : BilinearJet K I J}
    (ha : a ∈ jetSubalgebra U V W) (hab : a * b = 1) :
    b ∈ jetSubalgebra U V W := by
  rw [eq_invOfConst_of_mul_eq_one hab]
  exact jetSubalgebra_invOfConst_mem ha b.c

/-- Explicit closure summary for `0, 1, +, -, *, smul`, and unit inversion on `jetSubalgebra`. -/
theorem jetSubalgebra_ops_closed (U : Submodule K (I → K)) (V : Submodule K (J → K))
    (W : Submodule K (I → J → K)) :
    let A := jetSubalgebra U V W
    (0 : BilinearJet K I J) ∈ A ∧
    (1 : BilinearJet K I J) ∈ A ∧
    (∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) ∧
    (∀ a ∈ A, -a ∈ A) ∧
    (∀ a ∈ A, ∀ b ∈ A, a - b ∈ A) ∧
    (∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) ∧
    (∀ (r : K), ∀ a ∈ A, r • a ∈ A) ∧
    (∀ a ∈ A, ∀ hu : IsUnit a.c, a.inv hu ∈ A) := by
  intro A
  exact ⟨A.zero_mem, A.one_mem, fun _ ha _ hb ↦ A.add_mem ha hb, fun _ ha ↦ A.neg_mem ha,
    fun _ ha _ hb ↦ A.sub_mem ha hb, fun _ ha _ hb ↦ A.mul_mem ha hb,
    fun r _ ha ↦ A.smul_mem ha r, fun _ ha hu ↦ jetSubalgebra_inv_mem ha hu⟩

/-- Componentwise second-order $m$-ary chain-rule jet composition (Lemma I.1(1)),
valid over every commutative ring `K` (including characteristic `2`). -/
def jetCompose {m : ℕ} (f0 : K) (g : Fin m → K) (H : Fin m → Fin m → K)
    (z : Fin m → BilinearJet K I J) : BilinearJet K I J where
  c := f0
  u := fun i ↦ ∑ r : Fin m, g r * (z r).u i
  v := fun j ↦ ∑ r : Fin m, g r * (z r).v j
  w := fun i j ↦
    (∑ r : Fin m, g r * (z r).w i j) +
      ∑ r : Fin m, ∑ s : Fin m, H r s * ((z r).u i * (z s).v j)

/-- Lemma I.1(2) (arbitrary commutative ring): `jetCompose` preserves `jetSubalgebra U V W`. -/
theorem jetCompose_mem_jetSubalgebra {m : ℕ} {U : Submodule K (I → K)} {V : Submodule K (J → K)}
    {W : Submodule K (I → J → K)} (f0 : K) (g : Fin m → K) (H : Fin m → Fin m → K)
    {z : Fin m → BilinearJet K I J} (hz : ∀ r, z r ∈ jetSubalgebra U V W) :
    jetCompose f0 g H z ∈ jetSubalgebra U V W := by
  refine ⟨?_, ?_, ?_⟩
  · have hu : (∑ r : Fin m, g r • (z r).u) ∈ U :=
      Submodule.sum_mem U fun r _ ↦ U.smul_mem (g r) (hz r).1
    have heq : (jetCompose f0 g H z).u = ∑ r : Fin m, g r • (z r).u := by
      funext i
      simp [jetCompose, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rwa [heq]
  · have hv : (∑ r : Fin m, g r • (z r).v) ∈ V :=
      Submodule.sum_mem V fun r _ ↦ V.smul_mem (g r) (hz r).2.1
    have heq : (jetCompose f0 g H z).v = ∑ r : Fin m, g r • (z r).v := by
      funext j
      simp [jetCompose, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rwa [heq]
  · have hw1 : (∑ r : Fin m, g r • (z r).w) ∈ W ⊔ prodSpan U V :=
      Submodule.sum_mem _ fun r _ ↦ (W ⊔ prodSpan U V).smul_mem (g r) (hz r).2.2
    have hw2 :
        (∑ r : Fin m, ∑ s : Fin m, H r s • (fun i j ↦ (z r).u i * (z s).v j)) ∈
          W ⊔ prodSpan U V :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun s _ ↦
        (W ⊔ prodSpan U V).smul_mem (H r s)
          (Submodule.mem_sup_right (outer_mem_prodSpan (hz r).1 (hz s).2.1))
    have heq :
        (jetCompose f0 g H z).w =
          (∑ r : Fin m, g r • (z r).w) +
            ∑ r : Fin m, ∑ s : Fin m, H r s • (fun i j ↦ (z r).u i * (z s).v j) := by
      funext i j
      simp [jetCompose, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact (W ⊔ prodSpan U V).add_mem hw1 hw2

/-- Algebraic second-order $m$-ary Taylor expansion in `BilinearJet F I J` over a field `F`:
`f(c + u) = f(c) + ∑_j g_j u_j + (1/2) ∑_{j,k} H_{jk} u_j u_k`, where `u_j = (z j).nilPart`. -/
noncomputable def taylor2 {F : Type*} [Field F] {I J : Type*} {m : ℕ}
    (f0 : F) (g : Fin m → F) (H : Fin m → Fin m → F)
    (z : Fin m → BilinearJet F I J) : BilinearJet F I J :=
  algebraMap F (BilinearJet F I J) f0 +
    (∑ r : Fin m, g r • (z r).nilPart) +
    (2 : F)⁻¹ • ∑ r : Fin m, ∑ s : Fin m, H r s • ((z r).nilPart * (z s).nilPart)

/-- Exact Lemma I.1(1) identity: for any field `F` of characteristic `≠ 2` and any symmetric
Hessian `H` (`H r s = H s r`, Schwarz's theorem for $C^2$ functions), the algebraic second-order
Taylor polynomial `taylor2 f0 g H z` agrees entry-for-entry with `jetCompose f0 g H z`. -/
theorem taylor2_eq_jetCompose {F : Type*} [Field F] {I J : Type*} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (f0 : F) (g : Fin m → F) (H : Fin m → Fin m → F)
    (hH : ∀ r s, H r s = H s r) (z : Fin m → BilinearJet F I J) :
    taylor2 f0 g H z = jetCompose f0 g H z := by
  ext
  · simp [taylor2, jetCompose, sum_c]
  · rename_i i
    simp [taylor2, jetCompose, sum_u]
  · rename_i j
    simp [taylor2, jetCompose, sum_v]
  · rename_i i j
    simp only [taylor2, jetCompose, add_w, Pi.add_apply, algebraMap_w, zero_add,
      sum_w, smul_w, Pi.smul_apply, smul_eq_mul, mul_w, nilPart_c, nilPart_u, nilPart_v,
      nilPart_w, zero_mul, add_zero]
    congr 1
    have hsplit :
        (∑ r : Fin m, ∑ s : Fin m, H r s * ((z r).u i * (z s).v j + (z s).u i * (z r).v j)) =
          (∑ r : Fin m, ∑ s : Fin m, H r s * ((z r).u i * (z s).v j)) +
            ∑ r : Fin m, ∑ s : Fin m, H r s * ((z s).u i * (z r).v j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ r : Fin m, ∑ s : Fin m, H r s * ((z s).u i * (z r).v j)) =
          ∑ r : Fin m, ∑ s : Fin m, H r s * ((z r).u i * (z s).v j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hH s r]
    rw [hsplit, hswap, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Exact Lemma I.1(2): `jetSubalgebra U V W` is closed under arbitrary $m$-ary second-order
Taylor composition `taylor2 f0 g H z` (no symmetry or characteristic hypothesis required). -/
theorem taylor2_mem_jetSubalgebra {F : Type*} [Field F] {I J : Type*} {m : ℕ}
    {U : Submodule F (I → F)} {V : Submodule F (J → F)} {W : Submodule F (I → J → F)}
    (f0 : F) (g : Fin m → F) (H : Fin m → Fin m → F)
    {z : Fin m → BilinearJet F I J} (hz : ∀ r, z r ∈ jetSubalgebra U V W) :
    taylor2 f0 g H z ∈ jetSubalgebra U V W := by
  let A := jetSubalgebra U V W
  have h1 : algebraMap F (BilinearJet F I J) f0 ∈ A := A.algebraMap_mem f0
  have h2 : (∑ r : Fin m, g r • (z r).nilPart) ∈ A :=
    A.sum_mem fun r _ ↦ A.smul_mem (nilPart_mem_jetSubalgebra (hz r)) (g r)
  have h3 :
      (2 : F)⁻¹ • ∑ r : Fin m, ∑ s : Fin m, H r s • ((z r).nilPart * (z s).nilPart) ∈ A := by
    refine A.smul_mem (A.sum_mem fun r _ ↦ A.sum_mem fun s _ ↦ ?_) (2 : F)⁻¹
    exact A.smul_mem
      (A.mul_mem (nilPart_mem_jetSubalgebra (hz r)) (nilPart_mem_jetSubalgebra (hz s))) (H r s)
  exact A.add_mem (A.add_mem h1 h2) h3

/-! ### Canonical Generated Subalgebra `A(I)` of Lemma I.1 -/

/-- Linear `(1, 0)` span `U = span_K {w.u | w ∈ S}`. -/
def genU (S : Set (BilinearJet K I J)) : Submodule K (I → K) :=
  Submodule.span K (BilinearJet.u '' S)

/-- Linear `(0, 1)` span `V = span_K {w.v | w ∈ S}`. -/
def genV (S : Set (BilinearJet K I J)) : Submodule K (J → K) :=
  Submodule.span K (BilinearJet.v '' S)

/-- Bilinear `(1, 1)` span `W = span_K {w.w | w ∈ S}`. -/
def genW (S : Set (BilinearJet K I J)) : Submodule K (I → J → K) :=
  Submodule.span K (BilinearJet.w '' S)

/-- Canonical Lemma I.1 closure `A(S) = jetSubalgebra (genU S) (genV S) (genW S)` generated by
an input set `S`. -/
def generatedJetSubalgebra (S : Set (BilinearJet K I J)) : Subalgebra K (BilinearJet K I J) :=
  jetSubalgebra (genU S) (genV S) (genW S)

/-- Every generator in `S` belongs to `generatedJetSubalgebra S`. -/
theorem subset_generatedJetSubalgebra (S : Set (BilinearJet K I J)) :
    S ⊆ (generatedJetSubalgebra S : Set (BilinearJet K I J)) := by
  intro a ha
  exact ⟨Submodule.subset_span ⟨a, ha, rfl⟩,
    Submodule.subset_span ⟨a, ha, rfl⟩,
    Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, rfl⟩)⟩

/-- `generatedJetSubalgebra S` is closed under exact unit inversion in every characteristic. -/
theorem generatedJetSubalgebra_inv_mem {S : Set (BilinearJet K I J)} {a : BilinearJet K I J}
    (ha : a ∈ generatedJetSubalgebra S) (hu : IsUnit a.c) :
    a.inv hu ∈ generatedJetSubalgebra S :=
  jetSubalgebra_inv_mem ha hu

/-- `generatedJetSubalgebra S` is closed under arbitrary $m$-ary second-order Taylor composition. -/
theorem generatedJetSubalgebra_taylor2_mem {F : Type*} [Field F] {I J : Type*} {m : ℕ}
    {S : Set (BilinearJet F I J)} (f0 : F) (g : Fin m → F) (H : Fin m → Fin m → F)
    {z : Fin m → BilinearJet F I J} (hz : ∀ r, z r ∈ generatedJetSubalgebra S) :
    taylor2 f0 g H z ∈ generatedJetSubalgebra S :=
  taylor2_mem_jetSubalgebra f0 g H hz

end BilinearJet

/-! ## Section 2: Lemma I.2 — Causal Acyclic Exit-Timestamp Inversion -/

/-- A square `n × n` matrix `Γ` is strictly lower-triangular if `Γ i j = 0` whenever `i ≤ j`,
corresponding to an acyclic causal ordering of exit timestamps `τ_w < τ_z`. -/
def IsStrictlyLowerTriangular {R : Type*} [Zero R] {n : ℕ} (Γ : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → Γ i j = 0

/-- Entrywise band-vanishing by induction: if `Γ` is strictly lower-triangular, then `(Γ ^ k) i j = 0`
whenever `i.val < j.val + k`. -/
theorem strictlyLowerTriangular_pow_apply_eq_zero {R : Type*} [Ring R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    ∀ k : ℕ, ∀ i j : Fin n, i.val < j.val + k → (Γ ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l ≤ j
    · rw [hΓ l j hlj, mul_zero]
    · have hjl : j.val + 1 ≤ l.val := by
        have hlt : j < l := not_le.mp hlj
        exact hlt
      have hil : i.val < l.val + k := by omega
      rw [strictlyLowerTriangular_pow_apply_eq_zero hΓ k i l hil, zero_mul]

/-- **Lemma I.2 (Nilpotency of Causal Dependency Matrices):**
Every strictly lower-triangular `n × n` matrix `Γ` over any ring satisfies `Γ ^ n = 0`. -/
theorem strictlyLowerTriangular_pow_eq_zero {R : Type*} [Ring R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    Γ ^ n = 0 := by
  ext i j
  exact strictlyLowerTriangular_pow_apply_eq_zero hΓ n i j (by omega)

private theorem one_sub_mul_geom_sum {α : Type*} [Ring α] (x : α) (n : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range n, x ^ k) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private theorem geom_sum_mul_one_sub {α : Type*} [Ring α] (x : α) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) * (1 - x) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- **Lemma I.2 (Right Neumann-Series Inversion):**
For any strictly lower-triangular `n × n` matrix `Γ` over any ring,
`(1 - Γ) * ∑ k ∈ Finset.range n, Γ ^ k = 1`. -/
theorem strictlyLowerTriangular_one_sub_mul_neumann {R : Type*} [Ring R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    (1 - Γ) * (∑ k ∈ Finset.range n, Γ ^ k) = 1 := by
  rw [one_sub_mul_geom_sum, strictlyLowerTriangular_pow_eq_zero hΓ, sub_zero]

/-- **Lemma I.2 (Left Neumann-Series Inversion):**
For any strictly lower-triangular `n × n` matrix `Γ` over any ring,
`(∑ k ∈ Finset.range n, Γ ^ k) * (1 - Γ) = 1`. -/
theorem strictlyLowerTriangular_neumann_mul_one_sub {R : Type*} [Ring R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    (∑ k ∈ Finset.range n, Γ ^ k) * (1 - Γ) = 1 := by
  rw [geom_sum_mul_one_sub, strictlyLowerTriangular_pow_eq_zero hΓ, sub_zero]

/-- **Lemma I.2 (Unconditional Invertibility of `I - Γ`):**
For any strictly lower-triangular `n × n` matrix `Γ` over any ring, `1 - Γ` is a unit. -/
theorem strictlyLowerTriangular_one_sub_isUnit {R : Type*} [Ring R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ) :
    IsUnit (1 - Γ) :=
  ⟨⟨1 - Γ, ∑ k ∈ Finset.range n, Γ ^ k,
    strictlyLowerTriangular_one_sub_mul_neumann hΓ,
    strictlyLowerTriangular_neumann_mul_one_sub hΓ⟩, rfl⟩

/-- Causal back-substitution for vector exit systems: if `z = Γ *ᵥ z + Δ` with `Γ` strictly
lower-triangular, then `z = (∑ k < n, Γ ^ k) *ᵥ Δ`. -/
theorem strictlyLowerTriangular_solve_vec {R : Type*} [CommRing R] {n : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ)
    {z Δ : Fin n → R} (hz : z = Γ *ᵥ z + Δ) :
    z = (∑ k ∈ Finset.range n, Γ ^ k) *ᵥ Δ := by
  have hsub : (1 - Γ) *ᵥ z = Δ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add' hz
  calc
    z = (1 : Matrix (Fin n) (Fin n) R) *ᵥ z := (Matrix.one_mulVec z).symm
    _ = ((∑ k ∈ Finset.range n, Γ ^ k) * (1 - Γ)) *ᵥ z := by
      rw [strictlyLowerTriangular_neumann_mul_one_sub hΓ]
    _ = (∑ k ∈ Finset.range n, Γ ^ k) *ᵥ ((1 - Γ) *ᵥ z) := by
      rw [Matrix.mulVec_mulVec]
    _ = (∑ k ∈ Finset.range n, Γ ^ k) *ᵥ Δ := by rw [hsub]

/-- Causal back-substitution for matrix-valued exit systems (`Z = Γ * Z + Δ`): expresses all
outgoing `(1, 1)`-jets directly as a linear propagation of per-epoch bilinear innovations `Δ`. -/
theorem strictlyLowerTriangular_solve_matrix {R : Type*} [CommRing R] {n m : ℕ}
    {Γ : Matrix (Fin n) (Fin n) R} (hΓ : IsStrictlyLowerTriangular Γ)
    {Z Δ : Matrix (Fin n) (Fin m) R} (hZ : Z = Γ * Z + Δ) :
    Z = (∑ k ∈ Finset.range n, Γ ^ k) * Δ := by
  have hsub : (1 - Γ) * Z = Δ := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact sub_eq_of_eq_add' hZ
  calc
    Z = (1 : Matrix (Fin n) (Fin n) R) * Z := (Matrix.one_mul Z).symm
    _ = ((∑ k ∈ Finset.range n, Γ ^ k) * (1 - Γ)) * Z := by
      rw [strictlyLowerTriangular_neumann_mul_one_sub hΓ]
    _ = (∑ k ∈ Finset.range n, Γ ^ k) * ((1 - Γ) * Z) := Matrix.mul_assoc _ _ _
    _ = (∑ k ∈ Finset.range n, Γ ^ k) * Δ := by rw [hsub]

/-! ## Section 3: Theorem I.2 Core — 2-Simplicial Epoch AM-GM, I/O Bound, and Vandermonde -/

/-- Exact epoch-budget optimality identity of Theorem I.2 Step 3:
`(2 M + Λ)^2 - 8 M Λ = (Λ - 2 M)^2`, showing `Λ = 2 M` uniquely maximizes `Λ / (2 M + Λ)^2`
and doubles Mausberg's constant from `1/4` to `1/2`. -/
theorem thm_I2_budget_optimality_identity (M Λ : ℝ) :
    (2 * M + Λ) ^ 2 - 8 * M * Λ = (Λ - 2 * M) ^ 2 := by
  ring

/-- **Theorem I.2 Epoch AM-GM Inequality (`Λ = 2 M`):**
For `a = M + L`, `b = M + S` with `0 ≤ M`, `0 ≤ L`, `0 ≤ S`, and `L + S ≤ 2 M`, we have
`a * b ≤ 4 M^2`. -/
theorem thm_I2_epoch_amgm {M L S : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hbudget : L + S ≤ 2 * M) :
    (M + L) * (M + S) ≤ 4 * M ^ 2 := by
  have hsum : (M + L) + (M + S) ≤ 4 * M := by linarith
  have hnonneg : 0 ≤ (M + L) + (M + S) := by linarith
  have hsq : ((M + L) + (M + S)) ^ 2 ≤ (4 * M) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum 2
  have hamgm : 4 * ((M + L) * (M + S)) ≤ ((M + L) + (M + S)) ^ 2 := by
    nlinarith [sq_nonneg ((M + L) - (M + S))]
  linarith

/-- Ceiling epoch-count bound: for `0 ≤ Q` and `0 < M`,
`max 1 ⌈Q / (2 M)⌉ ≤ Q / (2 M) + 1`. -/
theorem thm_I2_epoch_count_le {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 < M) :
    ((max 1 (Nat.ceil (Q / (2 * M))) : ℕ) : ℝ) ≤ Q / (2 * M) + 1 := by
  have hdiv : 0 ≤ Q / (2 * M) := div_nonneg hQ (by linarith)
  have hceil : (Nat.ceil (Q / (2 * M)) : ℝ) < Q / (2 * M) + 1 :=
    Nat.ceil_lt_add_one hdiv
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) hceil.le

/-- **Theorem I.2 Core Arithmetic I/O Lower Bound:**
If `T` epochs satisfy `a_t b_t ≤ 4 M^2`, `∑_t a_t b_t ≥ N(N - 1) min(N, d^2)`, and
`T ≤ Q / (2 M) + 1`, then `Q ≥ N(N - 1) min(N, d^2) / (2 M) - 2 M`. -/
theorem thm_I2_io_lower_bound {N d T : ℕ} {M Q : ℝ} (hM : 0 < M)
    {a b : Fin T → ℝ}
    (hepoch : ∀ t : Fin T, a t * b t ≤ 4 * M ^ 2)
    (hgen : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤ ∑ t : Fin T, a t * b t)
    (hT : (T : ℝ) ≤ Q / (2 * M) + 1) :
    ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) / (2 * M) - 2 * M ≤ Q := by
  have hsum : (∑ t : Fin T, a t * b t) ≤ (T : ℝ) * (4 * M ^ 2) := by
    calc
      (∑ t : Fin T, a t * b t) ≤ ∑ _t : Fin T, (4 * M ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hepoch t
      _ = (T : ℝ) * (4 * M ^ 2) := by simp
  have h4M2 : 0 ≤ 4 * M ^ 2 := by positivity
  have hbound : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤ (Q / (2 * M) + 1) * (4 * M ^ 2) :=
    hgen.trans (hsum.trans (mul_le_mul_of_nonneg_right hT h4M2))
  have hsimp : (Q / (2 * M) + 1) * (4 * M ^ 2) = 2 * M * Q + 4 * M ^ 2 := by
    field_simp
    ring
  rw [hsimp] at hbound
  have h2M : 0 < 2 * M := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ h2M]
  linarith

/-- Theorem I.2 combined lower bound incorporating the compulsory `N d` output writes. -/
theorem thm_I2_io_lower_bound_max {N d T : ℕ} {M Q : ℝ} (hM : 0 < M)
    {a b : Fin T → ℝ}
    (hepoch : ∀ t : Fin T, a t * b t ≤ 4 * M ^ 2)
    (hgen : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤ ∑ t : Fin T, a t * b t)
    (hT : (T : ℝ) ≤ Q / (2 * M) + 1)
    (hout : ((N * d : ℕ) : ℝ) ≤ Q) :
    max ((N * d : ℕ) : ℝ) (((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) / (2 * M) - 2 * M) ≤ Q :=
  max_le hout (thm_I2_io_lower_bound hM hepoch hgen hT)

/-- Theorem I.2 $P$-processor distributed-memory arithmetic I/O lower bound:
`W_tot ≥ N(N - 1) min(N, d^2) / (2 M) - 2 P M`. -/
theorem thm_I2_distributed_io_lower_bound {N d P T : ℕ} {M Wtot : ℝ} (hM : 0 < M)
    {a b : Fin T → ℝ}
    (hepoch : ∀ t : Fin T, a t * b t ≤ 4 * M ^ 2)
    (hgen : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤ ∑ t : Fin T, a t * b t)
    (hT : (T : ℝ) ≤ Wtot / (2 * M) + (P : ℝ)) :
    ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) / (2 * M) - 2 * (P : ℝ) * M ≤ Wtot := by
  have hsum : (∑ t : Fin T, a t * b t) ≤ (T : ℝ) * (4 * M ^ 2) := by
    calc
      (∑ t : Fin T, a t * b t) ≤ ∑ _t : Fin T, (4 * M ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hepoch t
      _ = (T : ℝ) * (4 * M ^ 2) := by simp
  have h4M2 : 0 ≤ 4 * M ^ 2 := by positivity
  have hbound : ((N * (N - 1) * min N (d ^ 2) : ℕ) : ℝ) ≤
      (Wtot / (2 * M) + (P : ℝ)) * (4 * M ^ 2) :=
    hgen.trans (hsum.trans (mul_le_mul_of_nonneg_right hT h4M2))
  have hsimp : (Wtot / (2 * M) + (P : ℝ)) * (4 * M ^ 2) = 2 * M * Wtot + 4 * (P : ℝ) * M ^ 2 := by
    field_simp
    ring
  rw [hsimp] at hbound
  have h2M : 0 < 2 * M := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ h2M]
  linarith

/-! ### Exact Vandermonde Nonsingularity (Theorems I.1 and I.2) -/

/-- Exact Vandermonde positivity for any strictly increasing nodes `x : Fin s → R` over a linearly
ordered commutative ring `R`. -/
theorem vandermonde_det_pos_of_strictMono {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : ℕ} {x : Fin s → R} (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- Exact Vandermonde nonsingularity for any injective nodes `x : Fin s → R` over an integral
domain `R`. -/
theorem vandermonde_det_ne_zero_of_injective {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}
    {x : Fin s → R} (hx : Function.Injective x) :
    (Matrix.vandermonde x).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr hx

/-- **Theorem I.2 Step 2 Exact Integer-Node Vandermonde Nonvanishing:**
For every `s : ℕ` and nonzero `β : R` in a characteristic-zero domain (e.g. `ℚ` or `ℝ`), the
`s × s` matrix `M_{i, j} = β * (i + 1)^j` has nonzero determinant. -/
theorem thm_I2_integer_vandermonde_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {s : ℕ} {β : R} (hβ : β ≠ 0) :
    (β • Matrix.vandermonde (fun i : Fin s ↦ ((i.val + 1 : ℕ) : R))).det ≠ 0 := by
  rw [Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ hβ) ?_
  refine Matrix.det_vandermonde_ne_zero_iff.mpr ?_
  intro i j hij
  have hnat : i.val + 1 = j.val + 1 := Nat.cast_injective hij
  exact Fin.ext (Nat.succ.inj hnat)

/-- **Theorem I.1 Step 1 Exact Rational $m$-Cluster Vandermonde Matrix Invertibility:**
For `d > 0` and positive cluster denominators `Z : Fin m → ℚ`, the `m × m` matrix
`Pbar c c' = (d : ℚ) * 2^(c * c') / Z c` has strictly positive determinant (hence is invertible
over `ℚ` and `ℝ`). -/
theorem thm_I1_cluster_vandermonde_det_pos {m d : ℕ} (hd : 0 < d) {Z : Fin m → ℚ}
    (hZ : ∀ c : Fin m, 0 < Z c) :
    0 < (Matrix.of fun c c' : Fin m ↦ (d : ℚ) * (2 : ℚ) ^ (c.val * c'.val) / Z c).det := by
  have hfac :
      (Matrix.of fun c c' : Fin m ↦ (d : ℚ) * (2 : ℚ) ^ (c.val * c'.val) / Z c) =
        Matrix.diagonal (fun c : Fin m ↦ (d : ℚ) / Z c) *
          Matrix.vandermonde (fun c : Fin m ↦ (2 : ℚ) ^ c.val) := by
    ext c c'
    simp [Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_mul, div_mul_eq_mul_div]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun c _ ↦ div_pos (Nat.cast_pos.mpr hd) (hZ c)
  · refine vandermonde_det_pos_of_strictMono ?_
    intro a b hab
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hab

/-! ## Section 4: Theorem I.1 Segment AM-GM (`Λ = 16 M`) and Finite Crossover Arithmetic -/

/-- Exact Theorem I.1 cubic segment AM-GM inequality at `Λ = 16 M`:
if `0 ≤ u, v` and `u + v ≤ 18 M`, then `u^2 v ≤ 864 M^3`. -/
theorem thm_I1_segment_cubic_amgm {M u v : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : u + v ≤ 18 * M) : u ^ 2 * v ≤ 864 * M ^ 3 := by
  have _ := hM
  have hid : 4 * (u + v) ^ 3 - 27 * (u ^ 2 * v) = (u - 2 * v) ^ 2 * (4 * u + v) := by ring
  have hnonneg : 0 ≤ (u - 2 * v) ^ 2 * (4 * u + v) := by positivity
  have hpow : (u + v) ^ 3 ≤ (18 * M) ^ 3 := pow_le_pow_left₀ (by linarith) hsum 3
  nlinarith

/-- Theorem I.1 per-epoch tripod bound at `Λ = 16 M`:
for `0 ≤ M, L, S` with `L + S ≤ 16 M`,
`(M + L)^(3/4) * (M + S)^(3/8) ≤ 864^(3/8) * M^(9/8)`. -/
theorem thm_I1_segment_rpow_16M {M L S : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hbudget : L + S ≤ 16 * M) :
    (M + L) ^ (3 / 4 : ℝ) * (M + S) ^ (3 / 8 : ℝ) ≤ (864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ) := by
  have hu : 0 ≤ M + L := by linarith
  have hv : 0 ≤ M + S := by linarith
  have hcubic : (M + L) ^ 2 * (M + S) ≤ 864 * M ^ 3 :=
    thm_I1_segment_cubic_amgm hM hu hv (by linarith)
  have hrpow : ((M + L) ^ 2 * (M + S)) ^ (3 / 8 : ℝ) ≤ (864 * M ^ 3) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hcubic (by norm_num)
  have hlhs : ((M + L) ^ 2 * (M + S)) ^ (3 / 8 : ℝ) =
      (M + L) ^ (3 / 4 : ℝ) * (M + S) ^ (3 / 8 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hv, ← Real.rpow_natCast (M + L) 2, ← Real.rpow_mul hu]
    norm_num
  have hrhs : (864 * M ^ 3) ^ (3 / 8 : ℝ) = (864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast M 3, ← Real.rpow_mul hM]
    norm_num
  rwa [hlhs, hrhs] at hrpow

/-- Theorem I.1 algebraic extraction from a `T`-epoch tripod bound at `Λ = 16 M`:
`Φ ≤ T * 864^(3/8) * M^(9/8)` and `T ≤ Q / (16 M) + 1` force
`Q ≥ (16 / 864^(3/8)) * (Φ / M^(1/8)) - 16 M`. -/
theorem thm_I1_io_from_tripod_sum {T : ℕ} {M Q Φ : ℝ} (hM : 0 < M)
    (hΦ : Φ ≤ (T : ℝ) * ((864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ)))
    (hT : (T : ℝ) ≤ Q / (16 * M) + 1) :
    (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * (Φ / M ^ (1 / 8 : ℝ)) - 16 * M ≤ Q := by
  have hc_pos : 0 < (864 : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hM18_pos : 0 < M ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hM _
  have hM98 : M ^ (9 / 8 : ℝ) = M * M ^ (1 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hM, Real.rpow_one]
  have h1 : Φ ≤ (Q / (16 * M) + 1) * ((864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (9 / 8 : ℝ)) :=
    hΦ.trans (mul_le_mul_of_nonneg_right hT (by positivity))
  rw [hM98] at h1
  have h2 : Φ / ((864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (1 / 8 : ℝ)) ≤ (Q / (16 * M) + 1) * M := by
    rw [div_le_iff₀ (mul_pos hc_pos hM18_pos)]
    linarith
  have h3 : (Q / (16 * M) + 1) * M = Q / 16 + M := by
    field_simp
  rw [h3] at h2
  have h4 : (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * (Φ / M ^ (1 / 8 : ℝ)) =
      16 * (Φ / ((864 : ℝ) ^ (3 / 8 : ℝ) * M ^ (1 / 8 : ℝ))) := by
    field_simp
  rw [h4]
  linarith

/-- Theorem I.1 square normalized softmax lower bound at `N = d`, `M = 1`:
`(16 / 864^(3/8)) * (d^2 (d - 1))^(3/4) - 16`. -/
noncomputable def thmI1SquareBound (d : ℝ) : ℝ :=
  (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * (d ^ 2 * (d - 1)) ^ (3 / 4 : ℝ) - 16

private theorem rpow_eighth_power_lhs (x : ℝ) (hx : 0 ≤ x) :
    ((16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * x ^ (3 / 4 : ℝ)) ^ 8 =
      (16 : ℝ) ^ 8 * x ^ 6 / (864 : ℝ) ^ 3 := by
  rw [mul_pow, div_pow, ← Real.rpow_natCast ((864 : ℝ) ^ (3 / 8 : ℝ)) 8,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 864),
    ← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 8, ← Real.rpow_mul hx]
  norm_num
  ring

/-- **Theorem I.1 Finite Crossover (`d = 100`):**
At `N = d = 100, M = 1`, the Theorem I.1 lower bound satisfies
`39762.98 < thmI1SquareBound 100 < 39762.99 < 40000 = 4 * 100^2`. -/
theorem thm_I1_crossover_d100_lt :
    (39762.98 : ℝ) < thmI1SquareBound 100 ∧
    thmI1SquareBound 100 < (39762.99 : ℝ) ∧
    thmI1SquareBound 100 < 4 * (100 : ℝ) ^ 2 := by
  set S : ℝ := (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * ((100 : ℝ) ^ 2 * (100 - 1)) ^ (3 / 4 : ℝ)
  have hS_pos : 0 ≤ S := by positivity
  have hS8 : S ^ 8 = (16 : ℝ) ^ 8 * ((100 : ℝ) ^ 2 * (100 - 1)) ^ 6 / (864 : ℝ) ^ 3 :=
    rpow_eighth_power_lhs _ (by norm_num)
  have hlow : (39778.98 : ℝ) < S := by
    by_contra h
    push Not at h
    have hpow : S ^ 8 ≤ (39778.98 : ℝ) ^ 8 := pow_le_pow_left₀ hS_pos h 8
    rw [hS8] at hpow
    norm_num at hpow
  have hhigh : S < (39778.99 : ℝ) := by
    by_contra h
    push Not at h
    have hpow : (39778.99 : ℝ) ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ (by norm_num) h 8
    rw [hS8] at hpow
    norm_num at hpow
  have hB : thmI1SquareBound 100 = S - 16 := rfl
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem I.1 Finite Crossover (`d = 102`):**
At `N = d = 102, M = 1`, `thmI1SquareBound 102 < 4 * 102^2 = 41616`. -/
theorem thm_I1_crossover_d102_lt : thmI1SquareBound 102 < 4 * (102 : ℝ) ^ 2 := by
  set S : ℝ := (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * ((102 : ℝ) ^ 2 * (102 - 1)) ^ (3 / 4 : ℝ)
  have hS8 : S ^ 8 = (16 : ℝ) ^ 8 * ((102 : ℝ) ^ 2 * (102 - 1)) ^ 6 / (864 : ℝ) ^ 3 :=
    rpow_eighth_power_lhs _ (by norm_num)
  have hlt : S < 4 * (102 : ℝ) ^ 2 + 16 := by
    by_contra h
    push Not at h
    have hpow : (4 * (102 : ℝ) ^ 2 + 16) ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ (by norm_num) h 8
    rw [hS8] at hpow
    norm_num at hpow
  have hB : thmI1SquareBound 102 = S - 16 := rfl
  linarith

/-- **Theorem I.1 Finite Crossover (`d ≥ 103`):**
For every real `d ≥ 103`, the Theorem I.1 square lower bound at `M = 1` strictly exceeds the
trivial `4 d^2` input-plus-output floor: `4 d^2 < thmI1SquareBound d`. -/
theorem thm_I1_crossover_ge_103 {d : ℝ} (hd : 103 ≤ d) :
    4 * d ^ 2 < thmI1SquareBound d := by
  set x : ℝ := d - 103
  have hx : 0 ≤ x := by linarith
  have hd_eq : d = 103 + x := by ring
  set S : ℝ := (16 / (864 : ℝ) ^ (3 / 8 : ℝ)) * (d ^ 2 * (d - 1)) ^ (3 / 4 : ℝ)
  have hS_pos : 0 ≤ S := by
    have : 0 ≤ d ^ 2 * (d - 1) := by nlinarith
    positivity
  have hS8 : S ^ 8 = (16 : ℝ) ^ 8 * (d ^ 2 * (d - 1)) ^ 6 / (864 : ℝ) ^ 3 :=
    rpow_eighth_power_lhs _ (by nlinarith)
  have hpoly_pos : (864 : ℝ) ^ 3 * (d ^ 2 + 4) ^ 8 < (4 : ℝ) ^ 8 * (d ^ 2 * (d - 1)) ^ 6 := by
    rw [hd_eq]
    have hexpand :
        (4 : ℝ) ^ 8 * ((103 + x) ^ 2 * (103 + x - 1)) ^ 6 -
          (864 : ℝ) ^ 3 * ((103 + x) ^ 2 + 4) ^ 8 =
        1415356619429221512350204580209092362240 +
        2329279451136362723550892192964103634944 * x +
        354113677878570371576752244241162043392 * x ^ 2 +
        26206285347257950667246029750028206080 * x ^ 3 +
        1222034997898459408799154581278949376 * x ^ 4 +
        39998584676051979164242895073705984 * x ^ 5 +
        973371673844205257168570111819776 * x ^ 6 +
        18220699879699780113409114374144 * x ^ 7 +
        267858935187280551689959833600 * x ^ 8 +
        3129821451052280196192796672 * x ^ 9 +
        29226776366314844492857344 * x ^ 10 +
        218075714431388180545536 * x ^ 11 +
        1292551568800176537600 * x ^ 12 +
        6010031169680965632 * x ^ 13 +
        21458917999706112 * x ^ 14 +
        56807535149056 * x ^ 15 +
        105044017152 * x ^ 16 +
        121110528 * x ^ 17 +
        65536 * x ^ 18 := by
      ring
    have hgt :
        0 <
        1415356619429221512350204580209092362240 +
        2329279451136362723550892192964103634944 * x +
        354113677878570371576752244241162043392 * x ^ 2 +
        26206285347257950667246029750028206080 * x ^ 3 +
        1222034997898459408799154581278949376 * x ^ 4 +
        39998584676051979164242895073705984 * x ^ 5 +
        973371673844205257168570111819776 * x ^ 6 +
        18220699879699780113409114374144 * x ^ 7 +
        267858935187280551689959833600 * x ^ 8 +
        3129821451052280196192796672 * x ^ 9 +
        29226776366314844492857344 * x ^ 10 +
        218075714431388180545536 * x ^ 11 +
        1292551568800176537600 * x ^ 12 +
        6010031169680965632 * x ^ 13 +
        21458917999706112 * x ^ 14 +
        56807535149056 * x ^ 15 +
        105044017152 * x ^ 16 +
        121110528 * x ^ 17 +
        65536 * x ^ 18 := by
      positivity
    linarith
  have hS8_gt : (4 * d ^ 2 + 16) ^ 8 < S ^ 8 := by
    rw [hS8, lt_div_iff₀ (by norm_num : (0 : ℝ) < (864 : ℝ) ^ 3)]
    have hmul : (4 * d ^ 2 + 16) ^ 8 = (4 : ℝ) ^ 8 * (d ^ 2 + 4) ^ 8 := by ring
    have h16 : (16 : ℝ) ^ 8 = (4 : ℝ) ^ 8 * (4 : ℝ) ^ 8 := by norm_num
    rw [hmul, h16]
    nlinarith
  have hS_gt : 4 * d ^ 2 + 16 < S := by
    by_contra h
    push Not at h
    have hpow : S ^ 8 ≤ (4 * d ^ 2 + 16) ^ 8 := pow_le_pow_left₀ hS_pos h 8
    linarith
  have hB : thmI1SquareBound d = S - 16 := rfl
  linarith

end AttentionBounds
