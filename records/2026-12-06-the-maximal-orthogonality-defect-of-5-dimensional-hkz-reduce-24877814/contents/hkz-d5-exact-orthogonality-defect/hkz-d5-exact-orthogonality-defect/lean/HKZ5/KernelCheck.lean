/-!
# Mathlib-free Kernel-Verified Projected-SVP Checker for 5D HKZ Witnesses

This module imports ONLY Lean 4 core (`Init`) — Mathlib-free, using pure kernel reduction via
`decide +kernel` (zero compiler-trust axioms, complete proofs).
Every boolean certificate is checked inside the Lean kernel via `decide +kernel`, giving a
0-axiom kernel reduction proof of projected-SVP minimality for cleared-denominator integer
witnesses `(dMu, R, U)`, together with compile-checked negative (tamper) tests showing the exact
same predicate returns `false` on infeasible perturbations (including `10⁻¹²` sharp-vertex tampers).
-/

namespace HKZ5

/-- Cleared-denominator integer representation of a 5D GSO/Gram-Schmidt witness:
- `r m = R m / dR` (where the common positive denominator `dR` cancels in `Q_k ≥ dMu² * R k`),
- `μ i j = U i j / dMu` for `j < i`, `μ i i = 1` (i.e. `U i i = dMu`), `μ i j = 0` for `j > i`. -/
structure IntWitness where
  dMu : Int
  r0 : Int
  r1 : Int
  r2 : Int
  r3 : Int
  r4 : Int
  u10 : Int
  u20 : Int
  u21 : Int
  u30 : Int
  u31 : Int
  u32 : Int
  u40 : Int
  u41 : Int
  u42 : Int
  u43 : Int
  deriving Repr, DecidableEq

/-- Indexed access to cleared GSO squared norms `R m`. -/
def IntWitness.R (w : IntWitness) : Fin 5 → Int
  | ⟨0, _⟩ => w.r0
  | ⟨1, _⟩ => w.r1
  | ⟨2, _⟩ => w.r2
  | ⟨3, _⟩ => w.r3
  | ⟨4, _⟩ => w.r4

/-- Indexed access to cleared lower-triangular GSO coefficients `U i j = dMu * μ_{i,j}`. -/
def IntWitness.U (w : IntWitness) : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => w.dMu
  | ⟨1, _⟩, ⟨0, _⟩ => w.u10
  | ⟨1, _⟩, ⟨1, _⟩ => w.dMu
  | ⟨2, _⟩, ⟨0, _⟩ => w.u20
  | ⟨2, _⟩, ⟨1, _⟩ => w.u21
  | ⟨2, _⟩, ⟨2, _⟩ => w.dMu
  | ⟨3, _⟩, ⟨0, _⟩ => w.u30
  | ⟨3, _⟩, ⟨1, _⟩ => w.u31
  | ⟨3, _⟩, ⟨2, _⟩ => w.u32
  | ⟨3, _⟩, ⟨3, _⟩ => w.dMu
  | ⟨4, _⟩, ⟨0, _⟩ => w.u40
  | ⟨4, _⟩, ⟨1, _⟩ => w.u41
  | ⟨4, _⟩, ⟨2, _⟩ => w.u42
  | ⟨4, _⟩, ⟨3, _⟩ => w.u43
  | ⟨4, _⟩, ⟨4, _⟩ => w.dMu
  | _, _ => 0

/-! ### Cleared-denominator integer quadratic forms `Q_k` -/

def s4 (w : IntWitness) (x4 : Int) : Int :=
  w.dMu * x4

def s3 (w : IntWitness) (x3 x4 : Int) : Int :=
  w.dMu * x3 + w.u43 * x4

def s2 (w : IntWitness) (x2 x3 x4 : Int) : Int :=
  w.dMu * x2 + w.u32 * x3 + w.u42 * x4

def s1 (w : IntWitness) (x1 x2 x3 x4 : Int) : Int :=
  w.dMu * x1 + w.u21 * x2 + w.u31 * x3 + w.u41 * x4

def s0 (w : IntWitness) (x0 x1 x2 x3 x4 : Int) : Int :=
  w.dMu * x0 + w.u10 * x1 + w.u20 * x2 + w.u30 * x3 + w.u40 * x4

def term4 (w : IntWitness) (x4 : Int) : Int :=
  w.r4 * s4 w x4 * s4 w x4

def term3 (w : IntWitness) (x3 x4 : Int) : Int :=
  w.r3 * s3 w x3 x4 * s3 w x3 x4

def term2 (w : IntWitness) (x2 x3 x4 : Int) : Int :=
  w.r2 * s2 w x2 x3 x4 * s2 w x2 x3 x4

def term1 (w : IntWitness) (x1 x2 x3 x4 : Int) : Int :=
  w.r1 * s1 w x1 x2 x3 x4 * s1 w x1 x2 x3 x4

def term0 (w : IntWitness) (x0 x1 x2 x3 x4 : Int) : Int :=
  w.r0 * s0 w x0 x1 x2 x3 x4 * s0 w x0 x1 x2 x3 x4

def Q4 (w : IntWitness) (x4 : Int) : Int :=
  term4 w x4

def Q3 (w : IntWitness) (x3 x4 : Int) : Int :=
  term4 w x4 + term3 w x3 x4

def Q2 (w : IntWitness) (x2 x3 x4 : Int) : Int :=
  term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4

def Q1 (w : IntWitness) (x1 x2 x3 x4 : Int) : Int :=
  term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 + term1 w x1 x2 x3 x4

def Q0 (w : IntWitness) (x0 x1 x2 x3 x4 : Int) : Int :=
  term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 + term1 w x1 x2 x3 x4 + term0 w x0 x1 x2 x3 x4

/-- Unified indexed form `Qint w k x = ∑_{m ≥ k} R_m * (dMu * x_m + ∑_{i > m} U_{i,m} * x_i)²`. -/
def Qint (w : IntWitness) (k : Fin 5) (x : Fin 5 → Int) : Int :=
  match k with
  | ⟨0, _⟩ => Q0 w (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩)
  | ⟨1, _⟩ => Q1 w (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩)
  | ⟨2, _⟩ => Q2 w (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨4, by omega⟩)
  | ⟨3, _⟩ => Q3 w (x ⟨3, by omega⟩) (x ⟨4, by omega⟩)
  | ⟨4, _⟩ => Q4 w (x ⟨4, by omega⟩)

/-! ### Structurally recursive kernel-fast integer square-root upper bound -/

/-- Binary-search upper bound `B` satisfying `n < (B + 1) * (B + 1)` using structural recursion
on `fuel` (fast in Lean's kernel with zero well-founded recursion overhead). -/
def isqrtAux (n lo hi : Nat) : Nat → Nat
  | 0 => hi
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if n < (mid + 1) * (mid + 1) then
        isqrtAux n lo mid fuel
      else
        isqrtAux n (mid + 1) hi fuel
    else
      hi

/-- Upper bound on `⌊√n⌋` exact for all `n < 2^100` and sound unconditionally for all `n : Nat`. -/
def isqrt (n : Nat) : Nat :=
  isqrtAux n 0 n 100

theorem isqrtAux_spec (n lo hi fuel : Nat) (hhi : n < (hi + 1) * (hi + 1)) :
    n < (isqrtAux n lo hi fuel + 1) * (isqrtAux n lo hi fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero => exact hhi
  | succ fuel ih =>
    unfold isqrtAux
    split
    · dsimp only
      split
      · rename_i hmid
        exact ih lo ((lo + hi) / 2) hmid
      · exact ih ((lo + hi) / 2 + 1) hi hhi
    · exact hhi

theorem isqrt_spec (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := by
  apply isqrtAux_spec
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have h3 : (n + 1) * 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left (n + 1) h2
  omega

/-- Compute `B : Nat` such that `rem ≤ rm * (B + 1)²` whenever `0 < rm` and `0 < rem`. -/
def boundS (rm rem : Int) : Nat :=
  isqrt ((rem - 1).ediv rm).toNat

private theorem int_mul_self_nonneg (s : Int) : 0 ≤ s * s := by
  by_cases h : 0 ≤ s
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -s := by omega
    have hge : 0 ≤ (-s) * (-s) := Int.mul_nonneg hneg hneg
    have hnn : (-s) * (-s) = s * s := Int.neg_mul_neg s s
    omega

private theorem int_mul_nonneg_of_pos_sq {rm s : Int} (hrm : 0 < rm) : 0 ≤ rm * s * s := by
  have hsq : 0 ≤ s * s := int_mul_self_nonneg s
  have h : 0 ≤ rm * (s * s) := Int.mul_nonneg (Int.le_of_lt hrm) hsq
  have hassoc : rm * s * s = rm * (s * s) := Int.mul_assoc rm s s
  omega

private theorem int_sq_lt_iff_abs_le {s : Int} {B : Nat}
    (h : s * s < ((B + 1 : Nat) : Int) * ((B + 1 : Nat) : Int)) :
    -((B : Nat) : Int) ≤ s ∧ s ≤ ((B : Nat) : Int) := by
  have hB1 : ((B + 1 : Nat) : Int) = (B : Int) + 1 := by omega
  rw [hB1] at h
  constructor
  · apply Decidable.byContradiction
    intro hlt
    have hpos : (B : Int) + 1 ≤ -s := by omega
    have hge : ((B : Int) + 1) * ((B : Int) + 1) ≤ (-s) * (-s) :=
      Int.mul_le_mul hpos hpos (by omega) (by omega)
    have hneg : (-s) * (-s) = s * s := Int.neg_mul_neg s s
    omega
  · apply Decidable.byContradiction
    intro hgt
    have hs : (B : Int) + 1 ≤ s := by omega
    have hge : ((B : Int) + 1) * ((B : Int) + 1) ≤ s * s :=
      Int.mul_le_mul hs hs (by omega) (by omega)
    omega

theorem boundS_spec {rm rem : Int} (hrm : 0 < rm) (hrem : 0 < rem) :
    rem ≤ rm * (((boundS rm rem + 1 : Nat) : Int)) * (((boundS rm rem + 1 : Nat) : Int)) := by
  unfold boundS
  let qInt : Int := (rem - 1).ediv rm
  have hqnn : 0 ≤ qInt := Int.ediv_nonneg (by omega) (Int.le_of_lt hrm)
  let q : Nat := qInt.toNat
  have hqcast : (q : Int) = qInt := Int.toNat_of_nonneg hqnn
  have hdiv : rm * qInt + (rem - 1).emod rm = rem - 1 := Int.mul_ediv_add_emod (rem - 1) rm
  have hmod : (rem - 1).emod rm < rm := Int.emod_lt_of_pos (rem - 1) hrm
  have hrem_le : rem ≤ rm * (qInt + 1) := by
    have hmul : rm * (qInt + 1) = rm * qInt + rm := by rw [Int.mul_add, Int.mul_one]
    omega
  have hsqrt : q < (isqrt q + 1) * (isqrt q + 1) := isqrt_spec q
  have hsqrtInt : qInt + 1 ≤ ((isqrt q + 1 : Nat) : Int) * ((isqrt q + 1 : Nat) : Int) := by
    have hcast : ((q : Int) + 1) ≤ (((isqrt q + 1) * (isqrt q + 1) : Nat) : Int) := by omega
    rw [Int.natCast_mul] at hcast
    omega
  have hmul_le : rm * (qInt + 1) ≤ rm * (((isqrt q + 1 : Nat) : Int) * ((isqrt q + 1 : Nat) : Int)) :=
    Int.mul_le_mul_of_nonneg_left hsqrtInt (Int.le_of_lt hrm)
  have hassoc : rm * ((isqrt q + 1 : Nat) : Int) * ((isqrt q + 1 : Nat) : Int) =
      rm * (((isqrt q + 1 : Nat) : Int) * ((isqrt q + 1 : Nat) : Int)) :=
    Int.mul_assoc rm _ _
  show rem ≤ rm * ((isqrt q + 1 : Nat) : Int) * ((isqrt q + 1 : Nat) : Int)
  omega

private theorem ediv_bounds_of_linear_box {d c B x : Int} (hd : 0 < d)
    (hlo : -B ≤ d * x + c) (hhi : d * x + c ≤ B) :
    (-B - c + d - 1).ediv d ≤ x ∧ x ≤ (B - c).ediv d := by
  constructor
  · let a := -B - c + d - 1
    have hdm : d * a.ediv d + a.emod d = a := Int.mul_ediv_add_emod a d
    have hm0 : 0 ≤ a.emod d := Int.emod_nonneg a (by omega : d ≠ 0)
    have h1 : d * a.ediv d ≤ a := by omega
    have h2 : a < d * (x + 1) := by
      have hmul : d * (x + 1) = d * x + d := by rw [Int.mul_add, Int.mul_one]
      omega
    have h3 : d * a.ediv d < d * (x + 1) := Int.lt_of_le_of_lt h1 h2
    have h4 : a.ediv d < x + 1 := Int.lt_of_mul_lt_mul_left h3 (Int.le_of_lt hd)
    show a.ediv d ≤ x
    omega
  · let b := B - c
    have hdm : d * b.ediv d + b.emod d = b := Int.mul_ediv_add_emod b d
    have hmlt : b.emod d < d := Int.emod_lt_of_pos b hd
    have h1 : b < d * (b.ediv d + 1) := by
      have hmul : d * (b.ediv d + 1) = d * b.ediv d + d := by rw [Int.mul_add, Int.mul_one]
      omega
    have h2 : d * x < d * (b.ediv d + 1) := Int.lt_of_le_of_lt (by omega) h1
    have h3 : x < b.ediv d + 1 := Int.lt_of_mul_lt_mul_left h2 (Int.le_of_lt hd)
    show x ≤ b.ediv d
    omega

/-! ### Finite integer-range universal quantifier and branch-and-prune checker -/

def forallRange (lo : Int) (len : Nat) (p : Int → Bool) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => p lo && forallRange (lo + 1) len' p

def forallIcc (lo hi : Int) (p : Int → Bool) : Bool :=
  if hi < lo then true
  else forallRange lo (hi - lo + 1).toNat p

theorem forallRange_true {lo : Int} {len : Nat} {p : Int → Bool}
    (h : forallRange lo len p = true) {x : Int}
    (hlo : lo ≤ x) (hhi : x < lo + (len : Int)) : p x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len' ih =>
    unfold forallRange at h
    rw [Bool.and_eq_true] at h
    by_cases heq : x = lo
    · rw [heq]; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem forallIcc_true {lo hi : Int} {p : Int → Bool}
    (h : forallIcc lo hi p = true) {x : Int}
    (hlo : lo ≤ x) (hhi : x ≤ hi) : p x = true := by
  unfold forallIcc at h
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ↓reduceIte] at h
  have hlen : ((hi - lo + 1).toNat : Int) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
  exact forallRange_true h hlo (by omega)

/-- One-level exact Fincke–Pohst branch-and-prune step:
if `acc ≥ T`, prunes immediately; otherwise enumerates all `x ∈ [lo, hi]` that can satisfy
`acc + rm * (d * x + c)² < T` and calls `cont x (acc + rm * (d * x + c)²)`. -/
def checkVar (d rm T acc c : Int) (cont : Int → Int → Bool) : Bool :=
  let rem := T - acc
  if rem ≤ 0 then true
  else
    let B : Int := (boundS rm rem : Int)
    let lo := (-B - c + d - 1).ediv d
    let hi := (B - c).ediv d
    forallIcc lo hi fun x =>
      let s := d * x + c
      cont x (acc + rm * s * s)

/-- General box-bound & soundness lemma for a single branch-and-prune level:
any `x` with `acc + rm * (d * x + c)² < T` lies in the finite box `[lo, hi]` and is therefore
tested by `cont`. Contrapositively, any `x` outside `[lo, hi]` already satisfies
`acc + rm * (d * x + c)² ≥ T`. -/
theorem checkVar_sound {d rm T acc c : Int} {cont : Int → Int → Bool}
    (hd : 0 < d) (hrm : 0 < rm)
    (hchk : checkVar d rm T acc c cont = true)
    (x : Int) (hrem : acc + rm * (d * x + c) * (d * x + c) < T) :
    cont x (acc + rm * (d * x + c) * (d * x + c)) = true := by
  have hterm : 0 ≤ rm * (d * x + c) * (d * x + c) := int_mul_nonneg_of_pos_sq hrm
  have hremPos : 0 < T - acc := by omega
  have hnotLe : ¬ T - acc ≤ 0 := by omega
  unfold checkVar at hchk
  simp only [hnotLe, ↓reduceIte] at hchk
  have hB := boundS_spec hrm hremPos
  have hsq_lt : rm * ((d * x + c) * (d * x + c)) <
      rm * (((boundS rm (T - acc) + 1 : Nat) : Int) * ((boundS rm (T - acc) + 1 : Nat) : Int)) := by
    have h1 : rm * (d * x + c) * (d * x + c) = rm * ((d * x + c) * (d * x + c)) := Int.mul_assoc _ _ _
    have h2 : rm * ((boundS rm (T - acc) + 1 : Nat) : Int) * ((boundS rm (T - acc) + 1 : Nat) : Int) =
        rm * (((boundS rm (T - acc) + 1 : Nat) : Int) * ((boundS rm (T - acc) + 1 : Nat) : Int)) :=
      Int.mul_assoc _ _ _
    omega
  have hsq : (d * x + c) * (d * x + c) <
      ((boundS rm (T - acc) + 1 : Nat) : Int) * ((boundS rm (T - acc) + 1 : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left hsq_lt (Int.le_of_lt hrm)
  have habs := int_sq_lt_iff_abs_le hsq
  have hbox := ediv_bounds_of_linear_box hd habs.1 habs.2
  exact forallIcc_true hchk hbox.1 hbox.2

/-! ### Complete 5D HKZ boolean checker -/

def checkPos (w : IntWitness) : Bool :=
  decide (0 < w.dMu) && decide (0 < w.r0) && decide (0 < w.r1) &&
  decide (0 < w.r2) && decide (0 < w.r3) && decide (0 < w.r4)

def checkSizeReduced (w : IntWitness) : Bool :=
  decide (2 * w.u10.natAbs ≤ w.dMu.natAbs) &&
  decide (2 * w.u20.natAbs ≤ w.dMu.natAbs) && decide (2 * w.u21.natAbs ≤ w.dMu.natAbs) &&
  decide (2 * w.u30.natAbs ≤ w.dMu.natAbs) && decide (2 * w.u31.natAbs ≤ w.dMu.natAbs) &&
  decide (2 * w.u32.natAbs ≤ w.dMu.natAbs) &&
  decide (2 * w.u40.natAbs ≤ w.dMu.natAbs) && decide (2 * w.u41.natAbs ≤ w.dMu.natAbs) &&
  decide (2 * w.u42.natAbs ≤ w.dMu.natAbs) && decide (2 * w.u43.natAbs ≤ w.dMu.natAbs)

def checkK3 (w : IntWitness) : Bool :=
  let T := w.dMu * w.dMu * w.r3
  checkVar w.dMu w.r4 T 0 0 fun x4 acc4 =>
  checkVar w.dMu w.r3 T acc4 (w.u43 * x4) fun x3 acc3 =>
    (x3 == 0 && x4 == 0) || decide (T ≤ acc3)

def checkK2 (w : IntWitness) : Bool :=
  let T := w.dMu * w.dMu * w.r2
  checkVar w.dMu w.r4 T 0 0 fun x4 acc4 =>
  checkVar w.dMu w.r3 T acc4 (w.u43 * x4) fun x3 acc3 =>
  checkVar w.dMu w.r2 T acc3 (w.u32 * x3 + w.u42 * x4) fun x2 acc2 =>
    (x2 == 0 && x3 == 0 && x4 == 0) || decide (T ≤ acc2)

def checkK1 (w : IntWitness) : Bool :=
  let T := w.dMu * w.dMu * w.r1
  checkVar w.dMu w.r4 T 0 0 fun x4 acc4 =>
  checkVar w.dMu w.r3 T acc4 (w.u43 * x4) fun x3 acc3 =>
  checkVar w.dMu w.r2 T acc3 (w.u32 * x3 + w.u42 * x4) fun x2 acc2 =>
  checkVar w.dMu w.r1 T acc2 (w.u21 * x2 + w.u31 * x3 + w.u41 * x4) fun x1 acc1 =>
    (x1 == 0 && x2 == 0 && x3 == 0 && x4 == 0) || decide (T ≤ acc1)

def checkK0 (w : IntWitness) : Bool :=
  let T := w.dMu * w.dMu * w.r0
  checkVar w.dMu w.r4 T 0 0 fun x4 acc4 =>
  checkVar w.dMu w.r3 T acc4 (w.u43 * x4) fun x3 acc3 =>
  checkVar w.dMu w.r2 T acc3 (w.u32 * x3 + w.u42 * x4) fun x2 acc2 =>
  checkVar w.dMu w.r1 T acc2 (w.u21 * x2 + w.u31 * x3 + w.u41 * x4) fun x1 acc1 =>
  checkVar w.dMu w.r0 T acc1 (w.u10 * x1 + w.u20 * x2 + w.u30 * x3 + w.u40 * x4) fun x0 acc0 =>
    (x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0 && x4 == 0) || decide (T ≤ acc0)

def checkHKZ (w : IntWitness) : Bool :=
  checkPos w && checkSizeReduced w &&
  checkK3 w && checkK2 w && checkK1 w && checkK0 w

/-! ### Soundness proofs for every projected SVP level -/

theorem checkPos_sound {w : IntWitness} (h : checkPos w = true) :
    0 < w.dMu ∧ 0 < w.r0 ∧ 0 < w.r1 ∧ 0 < w.r2 ∧ 0 < w.r3 ∧ 0 < w.r4 := by
  unfold checkPos at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkSizeReduced_sound {w : IntWitness} (h : checkSizeReduced w = true) :
    ∀ i j : Fin 5, j < i → 2 * (w.U i j).natAbs ≤ w.dMu.natAbs := by
  unfold checkSizeReduced at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro ⟨i, hi⟩ ⟨j, hj⟩ hlt
  match i, j, hi, hj, hlt with
  | 1, 0, _, _, _ => exact h.1.1.1.1.1.1.1.1.1
  | 2, 0, _, _, _ => exact h.1.1.1.1.1.1.1.1.2
  | 2, 1, _, _, _ => exact h.1.1.1.1.1.1.1.2
  | 3, 0, _, _, _ => exact h.1.1.1.1.1.1.2
  | 3, 1, _, _, _ => exact h.1.1.1.1.1.2
  | 3, 2, _, _, _ => exact h.1.1.1.1.2
  | 4, 0, _, _, _ => exact h.1.1.1.2
  | 4, 1, _, _, _ => exact h.1.1.2
  | 4, 2, _, _, _ => exact h.1.2
  | 4, 3, _, _, _ => exact h.2

theorem checkK4_sound {w : IntWitness} (hd : 0 < w.dMu) (hr4 : 0 < w.r4)
    {x4 : Int} (hnz : x4 ≠ 0) :
    w.dMu * w.dMu * w.r4 ≤ Q4 w x4 := by
  unfold Q4 term4 s4
  have hxsq : 1 ≤ x4 * x4 := by
    by_cases hpos : 0 < x4
    · have h1 : (1 : Int) ≤ x4 := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    · have hneg : (1 : Int) ≤ -x4 := by omega
      have hge := Int.mul_le_mul hneg hneg (by omega) (by omega)
      have hnn : (-x4) * (-x4) = x4 * x4 := Int.neg_mul_neg x4 x4
      omega
  have h1 : w.dMu * w.dMu * w.r4 * 1 ≤ w.dMu * w.dMu * w.r4 * (x4 * x4) := by
    have hcoeff : 0 ≤ w.dMu * w.dMu * w.r4 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)) (Int.le_of_lt hr4)
    exact Int.mul_le_mul_of_nonneg_left hxsq hcoeff
  have heq : w.r4 * (w.dMu * x4) * (w.dMu * x4) = w.dMu * w.dMu * w.r4 * (x4 * x4) := by
    have a1 : w.r4 * (w.dMu * x4) * (w.dMu * x4) = w.r4 * ((w.dMu * x4) * (w.dMu * x4)) :=
      Int.mul_assoc _ _ _
    have a2 : (w.dMu * x4) * (w.dMu * x4) = (w.dMu * w.dMu) * (x4 * x4) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x4 w.dMu x4, Int.mul_comm x4 w.dMu,
          Int.mul_assoc w.dMu x4 x4, ← Int.mul_assoc]
    rw [a1, a2, ← Int.mul_assoc, Int.mul_comm w.r4 (w.dMu * w.dMu)]
  omega

theorem checkK3_sound {w : IntWitness} (hd : 0 < w.dMu) (hr3 : 0 < w.r3) (hr4 : 0 < w.r4)
    (hchk : checkK3 w = true) {x3 x4 : Int} (hnz : x3 ≠ 0 ∨ x4 ≠ 0) :
    w.dMu * w.dMu * w.r3 ≤ Q3 w x3 x4 := by
  apply Decidable.byContradiction
  intro hlt
  have hQlt : Q3 w x3 x4 < w.dMu * w.dMu * w.r3 := by omega
  have ht3 : 0 ≤ term3 w x3 x4 := int_mul_nonneg_of_pos_sq hr3
  have h4lt : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) < w.dMu * w.dMu * w.r3 := by
    unfold Q3 term4 s4 at hQlt; simp only [Int.zero_add, Int.add_zero]; omega
  unfold checkK3 at hchk; dsimp only at hchk
  have h1 := checkVar_sound hd hr4 hchk x4 h4lt
  have hacc4 : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) = term4 w x4 := by
    unfold term4 s4; simp only [Int.zero_add, Int.add_zero]
  rw [hacc4] at h1
  have h3lt : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) <
      w.dMu * w.dMu * w.r3 := by
    unfold Q3 term3 s3 at hQlt; exact hQlt
  have h2 := checkVar_sound hd hr3 h1 x3 h3lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  rcases h2 with ⟨rfl, rfl⟩ | hge
  · exact hnz.elim (fun h => h rfl) (fun h => h rfl)
  · unfold Q3 term3 s3 at hQlt; omega

theorem checkK2_sound {w : IntWitness} (hd : 0 < w.dMu) (hr2 : 0 < w.r2) (hr3 : 0 < w.r3)
    (hr4 : 0 < w.r4) (hchk : checkK2 w = true) {x2 x3 x4 : Int}
    (hnz : x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    w.dMu * w.dMu * w.r2 ≤ Q2 w x2 x3 x4 := by
  apply Decidable.byContradiction
  intro hlt
  have hQlt : Q2 w x2 x3 x4 < w.dMu * w.dMu * w.r2 := by omega
  have ht2 : 0 ≤ term2 w x2 x3 x4 := int_mul_nonneg_of_pos_sq hr2
  have ht3 : 0 ≤ term3 w x3 x4 := int_mul_nonneg_of_pos_sq hr3
  have h4lt : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) < w.dMu * w.dMu * w.r2 := by
    unfold Q2 term4 s4 at hQlt; simp only [Int.zero_add, Int.add_zero]; omega
  unfold checkK2 at hchk; dsimp only at hchk
  have h1 := checkVar_sound hd hr4 hchk x4 h4lt
  have hacc4 : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) = term4 w x4 := by
    unfold term4 s4; simp only [Int.zero_add, Int.add_zero]
  rw [hacc4] at h1
  have h3lt : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) <
      w.dMu * w.dMu * w.r2 := by
    unfold Q2 term3 s3 at hQlt; omega
  have h2 := checkVar_sound hd hr3 h1 x3 h3lt
  have hacc3 : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) =
      term4 w x4 + term3 w x3 x4 := rfl
  rw [hacc3] at h2
  have h2lt : (term4 w x4 + term3 w x3 x4) +
      w.r2 * (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) *
        (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) < w.dMu * w.dMu * w.r2 := by
    unfold Q2 term2 s2 at hQlt
    have hs : w.dMu * x2 + (w.u32 * x3 + w.u42 * x4) = w.dMu * x2 + w.u32 * x3 + w.u42 * x4 := by omega
    rw [hs]; exact hQlt
  have h3 := checkVar_sound hd hr2 h2 x2 h2lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩ | hge
  · rcases hnz with h | h | h <;> exact h rfl
  · omega

theorem checkK1_sound {w : IntWitness} (hd : 0 < w.dMu) (hr1 : 0 < w.r1) (hr2 : 0 < w.r2)
    (hr3 : 0 < w.r3) (hr4 : 0 < w.r4) (hchk : checkK1 w = true) {x1 x2 x3 x4 : Int}
    (hnz : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    w.dMu * w.dMu * w.r1 ≤ Q1 w x1 x2 x3 x4 := by
  apply Decidable.byContradiction
  intro hlt
  have hQlt : Q1 w x1 x2 x3 x4 < w.dMu * w.dMu * w.r1 := by omega
  have ht1 : 0 ≤ term1 w x1 x2 x3 x4 := int_mul_nonneg_of_pos_sq hr1
  have ht2 : 0 ≤ term2 w x2 x3 x4 := int_mul_nonneg_of_pos_sq hr2
  have ht3 : 0 ≤ term3 w x3 x4 := int_mul_nonneg_of_pos_sq hr3
  have h4lt : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) < w.dMu * w.dMu * w.r1 := by
    unfold Q1 term4 s4 at hQlt; simp only [Int.zero_add, Int.add_zero]; omega
  unfold checkK1 at hchk; dsimp only at hchk
  have h1 := checkVar_sound hd hr4 hchk x4 h4lt
  have hacc4 : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) = term4 w x4 := by
    unfold term4 s4; simp only [Int.zero_add, Int.add_zero]
  rw [hacc4] at h1
  have h3lt : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) <
      w.dMu * w.dMu * w.r1 := by
    unfold Q1 term3 s3 at hQlt; omega
  have h2 := checkVar_sound hd hr3 h1 x3 h3lt
  have hacc3 : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) =
      term4 w x4 + term3 w x3 x4 := rfl
  rw [hacc3] at h2
  have hs2 : w.dMu * x2 + (w.u32 * x3 + w.u42 * x4) = s2 w x2 x3 x4 := by unfold s2; omega
  have h2lt : (term4 w x4 + term3 w x3 x4) +
      w.r2 * (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) *
        (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) < w.dMu * w.dMu * w.r1 := by
    rw [hs2]; unfold Q1 term2 at hQlt; omega
  have h3 := checkVar_sound hd hr2 h2 x2 h2lt
  have hacc2 : (term4 w x4 + term3 w x3 x4) +
      w.r2 * (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) *
        (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) =
      term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 := by rw [hs2]; rfl
  rw [hacc2] at h3
  have hs1 : w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4) = s1 w x1 x2 x3 x4 := by
    unfold s1; omega
  have h1lt : (term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4) +
      w.r1 * (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) *
        (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) < w.dMu * w.dMu * w.r1 := by
    rw [hs1]; unfold Q1 term1 at hQlt; exact hQlt
  have h4 := checkVar_sound hd hr1 h3 x1 h1lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
  rcases h4 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | hge
  · rcases hnz with h | h | h | h <;> exact h rfl
  · omega

theorem checkK0_sound {w : IntWitness} (hd : 0 < w.dMu) (hr0 : 0 < w.r0) (hr1 : 0 < w.r1)
    (hr2 : 0 < w.r2) (hr3 : 0 < w.r3) (hr4 : 0 < w.r4) (hchk : checkK0 w = true)
    {x0 x1 x2 x3 x4 : Int} (hnz : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    w.dMu * w.dMu * w.r0 ≤ Q0 w x0 x1 x2 x3 x4 := by
  apply Decidable.byContradiction
  intro hlt
  have hQlt : Q0 w x0 x1 x2 x3 x4 < w.dMu * w.dMu * w.r0 := by omega
  have ht0 : 0 ≤ term0 w x0 x1 x2 x3 x4 := int_mul_nonneg_of_pos_sq hr0
  have ht1 : 0 ≤ term1 w x1 x2 x3 x4 := int_mul_nonneg_of_pos_sq hr1
  have ht2 : 0 ≤ term2 w x2 x3 x4 := int_mul_nonneg_of_pos_sq hr2
  have ht3 : 0 ≤ term3 w x3 x4 := int_mul_nonneg_of_pos_sq hr3
  have h4lt : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) < w.dMu * w.dMu * w.r0 := by
    unfold Q0 term4 s4 at hQlt; simp only [Int.zero_add, Int.add_zero]; omega
  unfold checkK0 at hchk; dsimp only at hchk
  have h1 := checkVar_sound hd hr4 hchk x4 h4lt
  have hacc4 : 0 + w.r4 * (w.dMu * x4 + 0) * (w.dMu * x4 + 0) = term4 w x4 := by
    unfold term4 s4; simp only [Int.zero_add, Int.add_zero]
  rw [hacc4] at h1
  have h3lt : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) <
      w.dMu * w.dMu * w.r0 := by
    unfold Q0 term3 s3 at hQlt; omega
  have h2 := checkVar_sound hd hr3 h1 x3 h3lt
  have hacc3 : term4 w x4 + w.r3 * (w.dMu * x3 + w.u43 * x4) * (w.dMu * x3 + w.u43 * x4) =
      term4 w x4 + term3 w x3 x4 := rfl
  rw [hacc3] at h2
  have hs2 : w.dMu * x2 + (w.u32 * x3 + w.u42 * x4) = s2 w x2 x3 x4 := by unfold s2; omega
  have h2lt : (term4 w x4 + term3 w x3 x4) +
      w.r2 * (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) *
        (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) < w.dMu * w.dMu * w.r0 := by
    rw [hs2]; unfold Q0 term2 at hQlt; omega
  have h3 := checkVar_sound hd hr2 h2 x2 h2lt
  have hacc2 : (term4 w x4 + term3 w x3 x4) +
      w.r2 * (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) *
        (w.dMu * x2 + (w.u32 * x3 + w.u42 * x4)) =
      term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 := by rw [hs2]; rfl
  rw [hacc2] at h3
  have hs1 : w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4) = s1 w x1 x2 x3 x4 := by
    unfold s1; omega
  have h1lt : (term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4) +
      w.r1 * (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) *
        (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) < w.dMu * w.dMu * w.r0 := by
    rw [hs1]; unfold Q0 term1 at hQlt; omega
  have h4 := checkVar_sound hd hr1 h3 x1 h1lt
  have hacc1 : (term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4) +
      w.r1 * (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) *
        (w.dMu * x1 + (w.u21 * x2 + w.u31 * x3 + w.u41 * x4)) =
      term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 + term1 w x1 x2 x3 x4 := by rw [hs1]; rfl
  rw [hacc1] at h4
  have hs0 : w.dMu * x0 + (w.u10 * x1 + w.u20 * x2 + w.u30 * x3 + w.u40 * x4) =
      s0 w x0 x1 x2 x3 x4 := by unfold s0; omega
  have h0lt : (term4 w x4 + term3 w x3 x4 + term2 w x2 x3 x4 + term1 w x1 x2 x3 x4) +
      w.r0 * (w.dMu * x0 + (w.u10 * x1 + w.u20 * x2 + w.u30 * x3 + w.u40 * x4)) *
        (w.dMu * x0 + (w.u10 * x1 + w.u20 * x2 + w.u30 * x3 + w.u40 * x4)) <
      w.dMu * w.dMu * w.r0 := by
    rw [hs0]; unfold Q0 term0 at hQlt; exact hQlt
  have h5 := checkVar_sound hd hr0 h4 x0 h0lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h5
  rcases h5 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | hge
  · rcases hnz with h | h | h | h | h <;> exact h rfl
  · omega

/-- Master Mathlib-free soundness theorem: if `checkHKZ w = true`, then `w` has positive parameters,
is size-reduced, and satisfies cleared-denominator projected-SVP minimality at every level
`k : Fin 5` for every integer vector `x : Fin 5 → Int` with a nonzero component at index `≥ k`. -/
theorem checkHKZ_sound {w : IntWitness} (h : checkHKZ w = true) :
    (0 < w.dMu) ∧
    (∀ m : Fin 5, 0 < w.R m) ∧
    (∀ i j : Fin 5, j < i → 2 * (w.U i j).natAbs ≤ w.dMu.natAbs) ∧
    (∀ (k : Fin 5) (x : Fin 5 → Int), (∃ i : Fin 5, k ≤ i ∧ x i ≠ 0) →
      w.dMu * w.dMu * w.R k ≤ Qint w k x) := by
  unfold checkHKZ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpos, hsr⟩, hk3⟩, hk2⟩, hk1⟩, hk0⟩ := h
  obtain ⟨hd, hr0, hr1, hr2, hr3, hr4⟩ := checkPos_sound hpos
  refine ⟨hd, ?_, checkSizeReduced_sound hsr, ?_⟩
  · intro ⟨m, hm⟩
    match m, hm with
    | 0, _ => exact hr0
    | 1, _ => exact hr1
    | 2, _ => exact hr2
    | 3, _ => exact hr3
    | 4, _ => exact hr4
  · intro ⟨k, hk⟩ x ⟨⟨i, hi⟩, hle, hne⟩
    have hleNat : k ≤ i := hle
    match k, hk with
    | 0, _ =>
      have hnz : x ⟨0, by omega⟩ ≠ 0 ∨ x ⟨1, by omega⟩ ≠ 0 ∨ x ⟨2, by omega⟩ ≠ 0 ∨
          x ⟨3, by omega⟩ ≠ 0 ∨ x ⟨4, by omega⟩ ≠ 0 := by
        match i, hi with
        | 0, _ => exact Or.inl hne
        | 1, _ => exact Or.inr (Or.inl hne)
        | 2, _ => exact Or.inr (Or.inr (Or.inl hne))
        | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl hne)))
        | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr hne)))
      exact checkK0_sound hd hr0 hr1 hr2 hr3 hr4 hk0 hnz
    | 1, _ =>
      have hnz : x ⟨1, by omega⟩ ≠ 0 ∨ x ⟨2, by omega⟩ ≠ 0 ∨
          x ⟨3, by omega⟩ ≠ 0 ∨ x ⟨4, by omega⟩ ≠ 0 := by
        match i, hi with
        | 0, _ => omega
        | 1, _ => exact Or.inl hne
        | 2, _ => exact Or.inr (Or.inl hne)
        | 3, _ => exact Or.inr (Or.inr (Or.inl hne))
        | 4, _ => exact Or.inr (Or.inr (Or.inr hne))
      exact checkK1_sound hd hr1 hr2 hr3 hr4 hk1 hnz
    | 2, _ =>
      have hnz : x ⟨2, by omega⟩ ≠ 0 ∨ x ⟨3, by omega⟩ ≠ 0 ∨ x ⟨4, by omega⟩ ≠ 0 := by
        match i, hi with
        | 0, _ => omega
        | 1, _ => omega
        | 2, _ => exact Or.inl hne
        | 3, _ => exact Or.inr (Or.inl hne)
        | 4, _ => exact Or.inr (Or.inr hne)
      exact checkK2_sound hd hr2 hr3 hr4 hk2 hnz
    | 3, _ =>
      have hnz : x ⟨3, by omega⟩ ≠ 0 ∨ x ⟨4, by omega⟩ ≠ 0 := by
        match i, hi with
        | 0, _ => omega
        | 1, _ => omega
        | 2, _ => omega
        | 3, _ => exact Or.inl hne
        | 4, _ => exact Or.inr hne
      exact checkK3_sound hd hr3 hr4 hk3 hnz
    | 4, _ =>
      have hnz : x ⟨4, by omega⟩ ≠ 0 := by
        match i, hi with
        | 0, _ => omega
        | 1, _ => omega
        | 2, _ => omega
        | 3, _ => omega
        | 4, _ => exact hne
      exact checkK4_sound hd hr4 hnz

/-! ### Exact 5D Champion Witness (`Δ = 328125 / 32768`) -/

/-- Exact cleared-denominator integer witness from `theory/witness_d5_exact.json`:
- `r = (1, 4/5, 4/5, 3/5, 8/15)` with `dR = 15`, `R = (15, 12, 12, 9, 8)`,
- `μ_{i,j} = -1/2` for all `j < i` except `μ_{4,3} = -1/3`, with `dMu = 6`. -/
def championWitness : IntWitness where
  dMu := 6
  r0 := 15
  r1 := 12
  r2 := 12
  r3 := 9
  r4 := 8
  u10 := -3
  u20 := -3
  u21 := -3
  u30 := -3
  u31 := -3
  u32 := -3
  u40 := -3
  u41 := -3
  u42 := -3
  u43 := -2

/-- Explicit static finite box-bound lemma for `championWitness`:
any integer tuple `(x0, x1, x2, x3, x4)` with `Q0 championWitness x0 x1 x2 x3 x4 < 540`
lies inside the explicit finite box `|x4| ≤ 1, |x3| ≤ 1, |x2| ≤ 2, |x1| ≤ 3, |x0| ≤ 4`.
Contrapositively, any tuple outside this box already satisfies `Q0 ≥ 540 = 36 * R_0`. -/
theorem champion_static_box_bound {x0 x1 x2 x3 x4 : Int}
    (hlt : Q0 championWitness x0 x1 x2 x3 x4 < 540) :
    (-1 ≤ x4 ∧ x4 ≤ 1) ∧
    (-1 ≤ x3 ∧ x3 ≤ 1) ∧
    (-2 ≤ x2 ∧ x2 ≤ 2) ∧
    (-3 ≤ x1 ∧ x1 ≤ 3) ∧
    (-4 ≤ x0 ∧ x0 ≤ 4) := by
  have ht0 : 0 ≤ term0 championWitness x0 x1 x2 x3 x4 := int_mul_nonneg_of_pos_sq (by decide)
  have ht1 : 0 ≤ term1 championWitness x1 x2 x3 x4 := int_mul_nonneg_of_pos_sq (by decide)
  have ht2 : 0 ≤ term2 championWitness x2 x3 x4 := int_mul_nonneg_of_pos_sq (by decide)
  have ht3 : 0 ≤ term3 championWitness x3 x4 := int_mul_nonneg_of_pos_sq (by decide)
  have ht4 : 0 ≤ term4 championWitness x4 := int_mul_nonneg_of_pos_sq (by decide)
  unfold Q0 at hlt
  have h4 : term4 championWitness x4 < 540 := by omega
  have h3 : term3 championWitness x3 x4 < 540 := by omega
  have h2 : term2 championWitness x2 x3 x4 < 540 := by omega
  have h1 : term1 championWitness x1 x2 x3 x4 < 540 := by omega
  have h0 : term0 championWitness x0 x1 x2 x3 x4 < 540 := by omega
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    unfold term4 s4 championWitness at h4; simp only at h4
    have hsq : (6 * x4) * (6 * x4) < ((8 + 1 : Nat) : Int) * ((8 + 1 : Nat) : Int) := by
      have hassoc : 8 * (6 * x4) * (6 * x4) = 8 * ((6 * x4) * (6 * x4)) := Int.mul_assoc _ _ _
      omega
    have habs := int_sq_lt_iff_abs_le hsq
    omega
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by
    unfold term3 s3 championWitness at h3; simp only at h3
    have hsq : (6 * x3 + -2 * x4) * (6 * x3 + -2 * x4) <
        ((7 + 1 : Nat) : Int) * ((7 + 1 : Nat) : Int) := by
      have hassoc : 9 * (6 * x3 + -2 * x4) * (6 * x3 + -2 * x4) =
          9 * ((6 * x3 + -2 * x4) * (6 * x3 + -2 * x4)) := Int.mul_assoc _ _ _
      omega
    have habs := int_sq_lt_iff_abs_le hsq
    omega
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    unfold term2 s2 championWitness at h2; simp only at h2
    have hsq : (6 * x2 + -3 * x3 + -3 * x4) * (6 * x2 + -3 * x3 + -3 * x4) <
        ((6 + 1 : Nat) : Int) * ((6 + 1 : Nat) : Int) := by
      have hassoc : 12 * (6 * x2 + -3 * x3 + -3 * x4) * (6 * x2 + -3 * x3 + -3 * x4) =
          12 * ((6 * x2 + -3 * x3 + -3 * x4) * (6 * x2 + -3 * x3 + -3 * x4)) := Int.mul_assoc _ _ _
      omega
    have habs := int_sq_lt_iff_abs_le hsq
    omega
  have hx1 : -3 ≤ x1 ∧ x1 ≤ 3 := by
    unfold term1 s1 championWitness at h1; simp only at h1
    have hsq : (6 * x1 + -3 * x2 + -3 * x3 + -3 * x4) * (6 * x1 + -3 * x2 + -3 * x3 + -3 * x4) <
        ((6 + 1 : Nat) : Int) * ((6 + 1 : Nat) : Int) := by
      have hassoc : 12 * (6 * x1 + -3 * x2 + -3 * x3 + -3 * x4) *
          (6 * x1 + -3 * x2 + -3 * x3 + -3 * x4) =
          12 * ((6 * x1 + -3 * x2 + -3 * x3 + -3 * x4) *
            (6 * x1 + -3 * x2 + -3 * x3 + -3 * x4)) := Int.mul_assoc _ _ _
      omega
    have habs := int_sq_lt_iff_abs_le hsq
    omega
  have hx0 : -4 ≤ x0 ∧ x0 ≤ 4 := by
    unfold term0 s0 championWitness at h0; simp only at h0
    have hsq : (6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4) *
        (6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4) <
        ((5 + 1 : Nat) : Int) * ((5 + 1 : Nat) : Int) := by
      have hassoc : 15 * (6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4) *
          (6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4) =
          15 * ((6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4) *
            (6 * x0 + -3 * x1 + -3 * x2 + -3 * x3 + -3 * x4)) := Int.mul_assoc _ _ _
      omega
    have habs := int_sq_lt_iff_abs_le hsq
    omega
  exact ⟨hx4, hx3, hx2, hx1, hx0⟩

/-- Pure kernel-reduced (`decide +kernel`, 0 axioms) HKZ check for `championWitness`. -/
theorem champion_checkHKZ_kernel : checkHKZ championWitness = true := by
  decide +kernel

/-- Integer projected-SVP minimality for `championWitness` at all levels `k : Fin 5`. -/
theorem champion_projected_svp_int (k : Fin 5) (x : Fin 5 → Int)
    (hnz : ∃ i : Fin 5, k ≤ i ∧ x i ≠ 0) :
    36 * championWitness.R k ≤ Qint championWitness k x :=
  (checkHKZ_sound champion_checkHKZ_kernel).2.2.2 k x hnz

/-! ### Compile-checked Negative / Tamper Controls (exact same `checkHKZ` predicate!) -/

/-- Exact `10⁻¹²` tamper from `theory/controls_and_tampers.json` (`D5_champion_tamper_r5_minus_1e12`):
`r₄` decreased from `8/15` to `1599999999997 / 3000000000000` (`dR = 3 * 10¹²`). -/
def tamperR5Minus1e12 : IntWitness where
  dMu := 6
  r0 := 3000000000000
  r1 := 2400000000000
  r2 := 2400000000000
  r3 := 1800000000000
  r4 := 1599999999997
  u10 := -3
  u20 := -3
  u21 := -3
  u30 := -3
  u31 := -3
  u32 := -3
  u40 := -3
  u41 := -3
  u42 := -3
  u43 := -2

/-- Exact `10⁻¹²` tamper from `theory/controls_and_tampers.json` (`D5_champion_tamper_mu54_minus_1e12`):
interior `μ_{4,3}` perturbed from `-1/3` to `-1000000000003 / 3000000000000`. -/
def tamperMu54Minus1e12 : IntWitness where
  dMu := 3000000000000
  r0 := 15
  r1 := 12
  r2 := 12
  r3 := 9
  r4 := 8
  u10 := -1500000000000
  u20 := -1500000000000
  u21 := -1500000000000
  u30 := -1500000000000
  u31 := -1500000000000
  u32 := -1500000000000
  u40 := -1500000000000
  u41 := -1500000000000
  u42 := -1500000000000
  u43 := -1000000000003

/-- All-half corner tamper: setting `μ_{4,3} = -1/2` (instead of `-1/3`) breaks projected SVP. -/
def tamperMu43Half : IntWitness :=
  { championWitness with u43 := -3 }

/-- Size-reduction tamper: setting `μ_{1,0} = -2/3` (`u10 = -4`) breaks `|μ_{1,0}| ≤ 1/2`. -/
def tamperSizeReduced : IntWitness :=
  { championWitness with u10 := -4 }

theorem tamper_r5_minus_1e12_rejected : checkHKZ tamperR5Minus1e12 = false := by
  decide +kernel

theorem tamper_mu54_minus_1e12_rejected : checkHKZ tamperMu54Minus1e12 = false := by
  decide +kernel

theorem tamper_mu43_half_rejected : checkHKZ tamperMu43Half = false := by
  decide +kernel

theorem tamper_size_reduced_rejected : checkHKZ tamperSizeReduced = false := by
  decide +kernel

end HKZ5
