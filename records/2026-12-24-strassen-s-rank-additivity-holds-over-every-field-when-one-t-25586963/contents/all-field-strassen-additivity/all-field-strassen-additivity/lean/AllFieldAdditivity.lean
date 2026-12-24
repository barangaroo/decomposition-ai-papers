/-
  AllFieldAdditivity.lean
  Zero-dependency Lean 4 (v4.36.0) formalization of core theorems for:
  "All-Field Strassen Rank Additivity through Excess 4 and Rank 8,
   Exact Rank of F_2[x]/(x^4) x F_2[x]/(x^4), and Binary Waring Thresholds"

  Zero external dependencies, zero sorry, zero admit, standard kernel proofs only.
  All proofs rely only on standard Lean 4 axioms (propext, Classical.choice, Quot.sound).
-/

namespace AllFieldAdditivity

/-- Classical proof by contradiction helper (zero-Mathlib core Lean 4). -/
macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

/-! ## 1. Finite Sums over Any Field `[Lean.Grind.Field K]` and `GF2` Instance -/

section FieldSums
variable {K : Type} [Lean.Grind.Field K]

/-- Finite sum over `Fin n` in an arbitrary field `K`. -/
def fsum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem fsum_zero {n : Nat} : fsum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem fsum_add {n : Nat} (f g : Fin n → K) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fsum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    c * fsum f = fsum (fun i => c * f i) := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [← ih (fun i => f i.castSucc)]
    grind

theorem fsum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    fsum f * c = fsum (fun i => f i * c) := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [← ih (fun i => f i.castSucc)]
    grind

theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction m with
  | zero => simp only [fsum]; exact fsum_zero.symm
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j), ← fsum_add]

/-- Finite sum over a filtered subset of `Fin n` (via a `Bool` mask). -/
def fsumMask {n : Nat} (mask : Fin n → Bool) (f : Fin n → K) : K :=
  fsum (fun i => if mask i then f i else 0)

/-- Number of `true` entries in a `Bool` mask on `Fin n`. -/
def maskCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, m => maskCount (fun i : Fin n => m i.castSucc) + (if m (Fin.last n) then 1 else 0)

/-- Collect indices with `mask i = true` into a list of length `maskCount mask`. -/
def maskIndices : {n : Nat} → (Fin n → Bool) → List (Fin n)
  | 0, _ => []
  | n + 1, m =>
    (maskIndices (fun i : Fin n => m i.castSucc)).map Fin.castSucc ++
      (if m (Fin.last n) then [Fin.last n] else [])

theorem maskIndices_length : {n : Nat} → (m : Fin n → Bool) → (maskIndices m).length = maskCount m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [maskIndices, maskCount, List.length_append, List.length_map]
    rw [maskIndices_length]
    cases m (Fin.last n) <;> simp

/-- Sum along a list of elements. -/
def listSum {α : Type} : List α → (α → K) → K
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → K) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum]; grind
  | cons x xs ih => simp only [List.cons_append, listSum]; rw [ih]; grind

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → K) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSum]; rw [ih]

theorem fsum_cons {n : Nat} (f : Fin (n + 1) → K) :
    fsum f = f 0 + fsum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    simp only [fsum]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0]; grind
  | succ n ih =>
    have h := ih (fun i : Fin (n + 1) => f i.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have h1 : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
    have h2 : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    have hlhs : fsum f = fsum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) := rfl
    have hrhs : fsum (fun i : Fin (n + 1) => f i.succ) =
        fsum (fun i : Fin n => f i.castSucc.succ) + f (Fin.last n).succ := rfl
    have hcong : fsum (fun i : Fin n => f i.succ.castSucc) =
        fsum (fun i : Fin n => f i.castSucc.succ) := fsum_congr (fun i => by rw [h1])
    rw [hlhs, hrhs, h, h0, h2, hcong]
    grind

theorem listSum_eq_fsum {α : Type} (l : List α) (f : α → K) :
    listSum l f = fsum (fun i : Fin l.length => f (l.get i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, List.length_cons]
    rw [fsum_cons, ih]
    rfl

theorem fsumMask_eq_listSum {n : Nat} (m : Fin n → Bool) (f : Fin n → K) :
    fsumMask m f = listSum (maskIndices m) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsumMask] at ih ⊢
    simp only [fsum, maskIndices]
    rw [listSum_append, listSum_map]
    rw [← ih (fun i => m i.castSucc) (fun i => f i.castSucc)]
    cases hm : m (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, listSum]
    · simp only [↓reduceIte, listSum]; grind

/-- Count identity for disjoint masks:
    `maskCount (fun l => !(killA l || killB l)) + maskCount killA + maskCount killB = r`. -/
theorem disjoint_mask_count : {r : Nat} → (killA killB : Fin r → Bool) →
    (∀ l, !(killA l && killB l)) →
    maskCount (fun l => !(killA l || killB l)) + maskCount killA + maskCount killB = r
  | 0, _, _, _ => rfl
  | r + 1, killA, killB, hdisj => by
    simp only [maskCount]
    have ih := disjoint_mask_count (fun i : Fin r => killA i.castSucc)
                                   (fun i : Fin r => killB i.castSucc)
                                   (fun i => hdisj i.castSucc)
    have hlast := hdisj (Fin.last r)
    have hbool : ∀ (a b : Bool), (!(a && b)) = true →
        (if (!(a || b)) = true then 1 else 0) +
        (if a = true then 1 else 0) +
        (if b = true then 1 else 0) = 1 := by decide
    have hb := hbool (killA (Fin.last r)) (killB (Fin.last r)) hlast
    omega

end FieldSums

/-- The two-element field `𝔽₂`, realized as a structure wrapping `Bool`. -/
structure GF2 where
  val : Bool
  deriving DecidableEq, Repr

namespace GF2
def zero : GF2 := ⟨false⟩
def one : GF2 := ⟨true⟩
def add (a b : GF2) : GF2 := ⟨xor a.val b.val⟩
def neg (a : GF2) : GF2 := a
def sub (a b : GF2) : GF2 := add a b
def mul (a b : GF2) : GF2 := ⟨a.val && b.val⟩
def inv (a : GF2) : GF2 := a
def div (a b : GF2) : GF2 := mul a (inv b)
def natCast (n : Nat) : GF2 := ⟨n % 2 == 1⟩
def intCast (z : Int) : GF2 := ⟨z % 2 == 1⟩
def npow (a : GF2) : Nat → GF2
  | 0 => one
  | _ + 1 => a
def zpow (a : GF2) (z : Int) : GF2 := if z == 0 then one else a

instance : Zero GF2 := ⟨zero⟩
instance : One GF2 := ⟨one⟩
instance : Add GF2 := ⟨add⟩
instance : Neg GF2 := ⟨neg⟩
instance : Sub GF2 := ⟨sub⟩
instance : Mul GF2 := ⟨mul⟩
instance : Inv GF2 := ⟨inv⟩
instance : Div GF2 := ⟨div⟩
instance : NatCast GF2 := ⟨natCast⟩
instance : IntCast GF2 := ⟨intCast⟩
instance (n : Nat) : OfNat GF2 n := ⟨natCast n⟩
instance : SMul Nat GF2 := ⟨fun n a => mul (natCast n) a⟩
instance : SMul Int GF2 := ⟨fun z a => mul (intCast z) a⟩
instance : HPow GF2 Nat GF2 := ⟨npow⟩
instance : HPow GF2 Int GF2 := ⟨zpow⟩

theorem eq_iff (a b : GF2) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp

instance : Lean.Grind.CommRing GF2 where
  add_zero := by intro ⟨a⟩; cases a <;> rfl
  add_comm := by intro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  add_assoc := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  mul_assoc := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  mul_one := by intro ⟨a⟩; cases a <;> rfl
  one_mul := by intro ⟨a⟩; cases a <;> rfl
  left_distrib := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_mul := by intro ⟨a⟩; cases a <;> rfl
  mul_zero := by intro ⟨a⟩; cases a <;> rfl
  pow_zero := by intro ⟨a⟩; rfl
  pow_succ := by
    intro ⟨a⟩ n; cases n with
    | zero => cases a <;> rfl
    | succ k => cases a <;> rfl
  ofNat_succ := by
    intro n
    show natCast (n + 1) = add (natCast n) one
    unfold natCast add one
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h' : (n + 1) % 2 = 1 := by omega
      simp [h0, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h1, h']
  ofNat_eq_natCast := by intro n; rfl
  nsmul_eq_natCast_mul := by intro n a; rfl
  neg_add_cancel := by intro ⟨a⟩; cases a <;> rfl
  sub_eq_add_neg := by intro ⟨a⟩ ⟨b⟩; rfl
  neg_zsmul := by
    intro z ⟨a⟩
    show mul (intCast (-z)) ⟨a⟩ = neg (mul (intCast z) ⟨a⟩)
    unfold intCast mul neg
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h' : (-z) % 2 = 0 := by omega
      simp [h0, h']
    · have h' : (-z) % 2 = 1 := by omega
      simp [h1, h']
  zsmul_natCast_eq_nsmul := by
    intro n ⟨a⟩
    show mul (intCast ↑n) ⟨a⟩ = mul (natCast n) ⟨a⟩
    unfold intCast natCast mul
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h' : (n : Int) % 2 = 0 := by omega
      simp [h0, h']
    · have h' : (n : Int) % 2 = 1 := by omega
      simp [h1, h']
  intCast_ofNat := by
    intro n
    show intCast (n : Int) = natCast n
    unfold intCast natCast
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h' : (n : Int) % 2 = 0 := by omega
      simp [h0, h']
    · have h' : (n : Int) % 2 = 1 := by omega
      simp [h1, h']
  intCast_neg := by
    intro z
    show intCast (-z) = neg (intCast z)
    unfold intCast neg
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h' : (-z) % 2 = 0 := by omega
      simp [h0, h']
    · have h' : (-z) % 2 = 1 := by omega
      simp [h1, h']
  mul_comm := by intro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

instance : Lean.Grind.Field GF2 where
  div_eq_mul_inv := by intro a b; rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by
    intro ⟨a⟩ h
    cases a
    · exact absurd rfl h
    · rfl
  zpow_zero := by intro a; rfl
  zpow_succ := by
    intro ⟨a⟩ n
    show zpow ⟨a⟩ (n + 1) = mul (zpow ⟨a⟩ n) ⟨a⟩
    unfold zpow mul
    cases n with
    | zero => cases a <;> rfl
    | succ k =>
      have h1 : ((k + 1 : Nat) : Int) + 1 ≠ 0 := by omega
      have h2 : ((k + 1 : Nat) : Int) ≠ 0 := by omega
      simp only [beq_iff_eq, h1, h2, ↓reduceIte]
      cases a <;> rfl
  zpow_neg := by
    intro ⟨a⟩ z
    show zpow ⟨a⟩ (-z) = inv (zpow ⟨a⟩ z)
    unfold zpow inv
    by_cases hz : z = 0
    · subst hz; rfl
    · have hnz : -z ≠ 0 := by omega
      simp [hz, hnz]

end GF2

/-! ## 2. 3-Way Tensors, Rank-r Decompositions, and Two-Mode Retraction Bounds -/

section TensorAdditivity
variable {K : Type} [Lean.Grind.Field K]

/-- A 3-way tensor of format `a × b × c` over a field `K`. -/
abbrev Tensor3 (K : Type) (a b c : Nat) := Fin a → Fin b → Fin c → K

/-- `HasRank K T r` means `T` is a sum of `r` rank-1 tensors over `K`. -/
def HasRank (K : Type) [Lean.Grind.Field K] {a b c : Nat} (T : Tensor3 K a b c) (r : Nat) : Prop :=
  ∃ (u : Fin r → Fin a → K) (v : Fin r → Fin b → K) (w : Fin r → Fin c → K),
    ∀ i j k, T i j k = fsum (fun l : Fin r => u l i * v l j * w l k)

/-- Direct sum `T ⊕ S` of tensors of formats `(a1 × b1 × c1)` and `(a2 × b2 × c2)`. -/
def DirectSum {a1 b1 c1 a2 b2 c2 : Nat}
    (T : Tensor3 K a1 b1 c1) (S : Tensor3 K a2 b2 c2) :
    Tensor3 K (a1 + a2) (b1 + b2) (c1 + c2) :=
  fun i j k =>
    if hi : i.val < a1 then
      if hj : j.val < b1 then
        if hk : k.val < c1 then
          T ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else 0
      else 0
    else
      if hj : j.val < b1 then 0
      else if hk : k.val < c1 then 0
      else
        S ⟨i.val - a1, by omega⟩ ⟨j.val - b1, by omega⟩ ⟨k.val - c1, by omega⟩

/-- Linear retraction `π(x₁, x₂) = x₂ + φ(x₁)` onto the second summand. -/
def retractVec {n1 n2 : Nat} (φ : Fin n1 → Fin n2 → K) (x : Fin (n1 + n2) → K) : Fin n2 → K :=
  fun j => x ⟨n1 + j.val, by omega⟩ + fsum (fun i : Fin n1 => x ⟨i.val, by omega⟩ * φ i j)

/-- Pure projection onto the second summand `Fin n2`. -/
def projRight {n1 n2 : Nat} (x : Fin (n1 + n2) → K) : Fin n2 → K :=
  fun j => x ⟨n1 + j.val, by omega⟩

/-- Core retraction identity: applying `(πA ⊗ πB ⊗ πC)` to any tensor `P` that equals `S`
    on the `(A₂, B₂, C₂)` block and vanishes on `(A₁, B₂, C₂)`, `(A₂, B₁, C₂)`, and `(A₁, B₁, C₂)`
    (except possibly a rubbish term in `A₁ ⊗ ker(φB) ⊗ C₂`) recovers `S` from any rank-`r`
    decomposition while eliminating every index in `killA ∪ killB`. -/
theorem constrained_retraction_bound {a1 b1 c1 a2 b2 c2 r : Nat}
    (P : Tensor3 K (a1 + a2) (b1 + b2) (c1 + c2))
    (S : Tensor3 K a2 b2 c2)
    (u : Fin r → Fin (a1 + a2) → K)
    (v : Fin r → Fin (b1 + b2) → K)
    (w : Fin r → Fin (c1 + c2) → K)
    (hdecomp : ∀ i j k, P i j k = fsum (fun l : Fin r => u l i * v l j * w l k))
    (φA : Fin a1 → Fin a2 → K) (φB : Fin b1 → Fin b2 → K)
    (hcorner : ∀ i2 j2 k2,
      P ⟨a1 + i2.val, by omega⟩ ⟨b1 + j2.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ = S i2 j2 k2)
    (hzero_a1_b2 : ∀ (i1 : Fin a1) (j2 : Fin b2) (k2 : Fin c2),
      P ⟨i1.val, by omega⟩ ⟨b1 + j2.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ = 0)
    (hzero_a2_b1 : ∀ (i2 : Fin a2) (j1 : Fin b1) (k2 : Fin c2),
      P ⟨a1 + i2.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ = 0)
    (hrubbish : ∀ (i1 : Fin a1) (j2 : Fin b2) (k2 : Fin c2),
      fsum (fun j1 : Fin b1 =>
        P ⟨i1.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ * φB j1 j2) = 0)
    (killA killB : Fin r → Bool)
    (hkillA : ∀ l, killA l = true → ∀ i2, retractVec φA (u l) i2 = 0)
    (hkillB : ∀ l, killB l = true → ∀ j2, retractVec φB (v l) j2 = 0) :
    HasRank K S (maskCount (fun l => !(killA l || killB l))) := by
  let keep : Fin r → Bool := fun l => !(killA l || killB l)
  let idxs := maskIndices keep
  have hlen : idxs.length = maskCount keep := maskIndices_length keep
  refine ⟨fun idx i2 => retractVec φA (u (idxs.get (idx.cast hlen.symm))) i2,
          fun idx j2 => retractVec φB (v (idxs.get (idx.cast hlen.symm))) j2,
          fun idx k2 => projRight (w (idxs.get (idx.cast hlen.symm))) k2, ?_⟩
  intro i2 j2 k2
  have hret_sum :
      S i2 j2 k2 =
        fsum (fun l : Fin r =>
          retractVec φA (u l) i2 * retractVec φB (v l) j2 * projRight (w l) k2) := by
    have h01 : fsum (fun j1 : Fin b1 =>
        P ⟨a1 + i2.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ * φB j1 j2) = 0 := by
      rw [fsum_congr (g := fun _ => 0)]
      · exact fsum_zero
      · intro j1; rw [hzero_a2_b1 i2 j1 k2]; grind
    have h02 : fsum (fun i1 : Fin a1 =>
        (P ⟨i1.val, by omega⟩ ⟨b1 + j2.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ +
         fsum (fun j1 : Fin b1 =>
           P ⟨i1.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ * φB j1 j2)) *
        φA i1 i2) = 0 := by
      rw [fsum_congr (g := fun _ => 0)]
      · exact fsum_zero
      · intro i1; rw [hzero_a1_b2 i1 j2 k2, hrubbish i1 j2 k2]; grind
    have hLHS :
        S i2 j2 k2 =
          (P ⟨a1 + i2.val, by omega⟩ ⟨b1 + j2.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ +
           fsum (fun j1 : Fin b1 =>
             P ⟨a1 + i2.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ * φB j1 j2)) +
          fsum (fun i1 : Fin a1 =>
            (P ⟨i1.val, by omega⟩ ⟨b1 + j2.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ +
             fsum (fun j1 : Fin b1 =>
               P ⟨i1.val, by omega⟩ ⟨j1.val, by omega⟩ ⟨c1 + k2.val, by omega⟩ * φB j1 j2)) *
            φA i1 i2) := by
      rw [hcorner i2 j2 k2, h01, h02]; grind
    rw [hLHS]
    simp only [hdecomp]
    have hinner_eq : ∀ i : Fin (a1 + a2),
        fsum (fun l : Fin r => u l i * v l ⟨b1 + j2.val, by omega⟩ * w l ⟨c1 + k2.val, by omega⟩) +
        fsum (fun j1 : Fin b1 =>
          fsum (fun l : Fin r => u l i * v l ⟨j1.val, by omega⟩ * w l ⟨c1 + k2.val, by omega⟩) * φB j1 j2) =
        fsum (fun l : Fin r => u l i * retractVec φB (v l) j2 * projRight (w l) k2) := by
      intro i
      have h1 : fsum (fun j1 : Fin b1 =>
          fsum (fun l : Fin r => u l i * v l ⟨j1.val, by omega⟩ * w l ⟨c1 + k2.val, by omega⟩) * φB j1 j2) =
          fsum (fun l : Fin r =>
            u l i * fsum (fun j1 : Fin b1 => v l ⟨j1.val, by omega⟩ * φB j1 j2) * w l ⟨c1 + k2.val, by omega⟩) := by
        rw [fsum_congr (fun j1 => fsum_mul_right _ (φB j1 j2)), fsum_swap]
        apply fsum_congr; intro l
        rw [fsum_mul_left, fsum_mul_right]
        apply fsum_congr; intro j1; grind
      rw [h1, ← fsum_add]
      apply fsum_congr; intro l
      unfold retractVec projRight; grind
    rw [hinner_eq ⟨a1 + i2.val, by omega⟩]
    rw [fsum_congr (fun i1 => congrArg (fun x => x * φA i1 i2) (hinner_eq ⟨i1.val, by omega⟩))]
    have h2 : fsum (fun i1 : Fin a1 =>
        fsum (fun l : Fin r => u l ⟨i1.val, by omega⟩ * retractVec φB (v l) j2 * projRight (w l) k2) * φA i1 i2) =
        fsum (fun l : Fin r =>
          fsum (fun i1 : Fin a1 => u l ⟨i1.val, by omega⟩ * φA i1 i2) *
            retractVec φB (v l) j2 * projRight (w l) k2) := by
      rw [fsum_congr (fun i1 => fsum_mul_right _ (φA i1 i2)), fsum_swap]
      apply fsum_congr; intro l
      rw [fsum_mul_right, fsum_mul_right]
      apply fsum_congr; intro i1; grind
    rw [h2, ← fsum_add]
    apply fsum_congr; intro l
    unfold retractVec; grind
  rw [hret_sum]
  let term : Fin r → K := fun l =>
    retractVec φA (u l) i2 * retractVec φB (v l) j2 * projRight (w l) k2
  have hmask : fsum term = fsumMask keep term := by
    unfold fsumMask
    apply fsum_congr; intro l
    cases hka : killA l
    · cases hkb : killB l
      · simp [keep, hka, hkb]
      · simp only [keep, hka, hkb, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [term, hkillB l hkb j2]; grind
    · simp only [keep, hka, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [term, hkillA l hka i2]; grind
  rw [hmask, fsumMask_eq_listSum, listSum_eq_fsum]
  have hcast : ∀ {p q : Nat} (heq : p = q) (g : Fin p → K),
      fsum g = fsum (fun idx : Fin q => g (idx.cast heq.symm)) := by
    intro p q heq g; subst heq; rfl
  exact hcast hlen (fun idx => term (idxs.get idx))

/-- Theorem 1 (Two-Mode Retraction Bound for Direct Sums, All Fields):
    Specializing `constrained_retraction_bound` to `P = DirectSum T S` yields a rank
    decomposition of `S` of size `r - |killA| - |killB|` over EVERY field `K`. -/
theorem two_mode_retraction_bound {a1 b1 c1 a2 b2 c2 r : Nat}
    (T : Tensor3 K a1 b1 c1) (S : Tensor3 K a2 b2 c2)
    (u : Fin r → Fin (a1 + a2) → K)
    (v : Fin r → Fin (b1 + b2) → K)
    (w : Fin r → Fin (c1 + c2) → K)
    (hdecomp : ∀ i j k, DirectSum T S i j k = fsum (fun l : Fin r => u l i * v l j * w l k))
    (φA : Fin a1 → Fin a2 → K) (φB : Fin b1 → Fin b2 → K)
    (killA killB : Fin r → Bool)
    (hkillA : ∀ l, killA l = true → ∀ i2, retractVec φA (u l) i2 = 0)
    (hkillB : ∀ l, killB l = true → ∀ j2, retractVec φB (v l) j2 = 0) :
    HasRank K S (maskCount (fun l => !(killA l || killB l))) := by
  apply constrained_retraction_bound (DirectSum T S) S u v w hdecomp φA φB
  · intro i2 j2 k2
    unfold DirectSum
    have hi2 := i2.isLt; have hj2 := j2.isLt; have hk2 := k2.isLt
    have h1 : ¬(a1 + i2.val < a1) := by omega
    have h2 : ¬(b1 + j2.val < b1) := by omega
    have h3 : ¬(c1 + k2.val < c1) := by omega
    simp [h1, h2, h3]
  · intro i1 j2 k2
    unfold DirectSum
    have h2 : ¬(b1 + j2.val < b1) := by omega
    simp [i1.isLt, h2]
  · intro i2 j1 k2
    unfold DirectSum
    have h1 : ¬(a1 + i2.val < a1) := by omega
    simp [h1, j1.isLt]
  · intro i1 j2 k2
    rw [fsum_congr (g := fun _ => 0)]
    · exact fsum_zero
    · intro j1
      unfold DirectSum
      have h3 : ¬(c1 + k2.val < c1) := by omega
      simp only [i1.isLt, j1.isLt, h3, ↓reduceDIte]
      grind
  · exact hkillA
  · exact hkillB

/-- Theorem 1b (Constrained Hook Retraction Bound, All Fields):
    For `P = DirectSum T S + Q` where `Q` is supported in `A₁ ⊗ ⟨e₀⟩ ⊗ C₂` (i.e. vanishes
    for `j₁ ≠ 0`), any linear map `φB` satisfying `φB 0 = 0` annihilates `Q` and produces
    the exact same retraction bound on `S`. -/
theorem hook_retraction_bound {a1 b1 c1 a2 b2 c2 r : Nat} (hb1 : 0 < b1)
    (T : Tensor3 K a1 b1 c1) (S : Tensor3 K a2 b2 c2)
    (q : Fin a1 → Fin c2 → K)
    (u : Fin r → Fin (a1 + a2) → K)
    (v : Fin r → Fin (b1 + b2) → K)
    (w : Fin r → Fin (c1 + c2) → K)
    (P : Tensor3 K (a1 + a2) (b1 + b2) (c1 + c2))
    (hP : ∀ i j k, P i j k = DirectSum T S i j k +
        if hi : i.val < a1 then
          if j.val = 0 then
            if hk : c1 ≤ k.val then q ⟨i.val, hi⟩ ⟨k.val - c1, by omega⟩ else 0
          else 0
        else 0)
    (hdecomp : ∀ i j k, P i j k = fsum (fun l : Fin r => u l i * v l j * w l k))
    (φA : Fin a1 → Fin a2 → K) (φB : Fin b1 → Fin b2 → K)
    (hφB0 : ∀ j2, φB ⟨0, hb1⟩ j2 = 0)
    (killA killB : Fin r → Bool)
    (hkillA : ∀ l, killA l = true → ∀ i2, retractVec φA (u l) i2 = 0)
    (hkillB : ∀ l, killB l = true → ∀ j2, retractVec φB (v l) j2 = 0) :
    HasRank K S (maskCount (fun l => !(killA l || killB l))) := by
  apply constrained_retraction_bound P S u v w hdecomp φA φB
  · intro i2 j2 k2
    rw [hP]
    unfold DirectSum
    have hi2 := i2.isLt; have hj2 := j2.isLt; have hk2 := k2.isLt
    have h1 : ¬(a1 + i2.val < a1) := by omega
    have h2 : ¬(b1 + j2.val < b1) := by omega
    have h3 : ¬(c1 + k2.val < c1) := by omega
    have e1 : (⟨a1 + i2.val - a1, by omega⟩ : Fin a2) = i2 := Fin.ext (by dsimp; omega)
    have e2 : (⟨b1 + j2.val - b1, by omega⟩ : Fin b2) = j2 := Fin.ext (by dsimp; omega)
    have e3 : (⟨c1 + k2.val - c1, by omega⟩ : Fin c2) = k2 := Fin.ext (by dsimp; omega)
    simp only [h1, h2, h3, e1, e2, e3, ↓reduceDIte]
    grind
  · intro i1 j2 k2
    rw [hP]
    unfold DirectSum
    have h2 : ¬(b1 + j2.val < b1) := by omega
    have h20 : b1 + j2.val ≠ 0 := by omega
    simp only [i1.isLt, h2, h20, ↓reduceDIte, ↓reduceIte]
    grind
  · intro i2 j1 k2
    rw [hP]
    unfold DirectSum
    have h1 : ¬(a1 + i2.val < a1) := by omega
    simp only [h1, j1.isLt, ↓reduceDIte]
    grind
  · intro i1 j2 k2
    rw [fsum_congr (g := fun _ => 0)]
    · exact fsum_zero
    · intro j1
      rw [hP]
      unfold DirectSum
      have h3 : ¬(c1 + k2.val < c1) := by omega
      simp only [i1.isLt, j1.isLt, h3, ↓reduceDIte]
      by_cases hj0 : j1.val = 0
      · have hj : j1 = ⟨0, hb1⟩ := Fin.ext hj0
        rw [hj, hφB0 j2]; grind
      · simp only [hj0, ↓reduceIte]; grind
  · exact hkillA
  · exact hkillB

end TensorAdditivity

/-! ## 3. Universal Pencil Identity, Hyperplanes, and 3×3×3 / 4×3×3 Reductions (All Fields) -/

section AlgebraicReductions
variable {K : Type} [Lean.Grind.Field K]

/-- Lemma 1 Core (Karatsuba 3-term pencil identity over every field `K`):
    For any `n ≥ 2` and any vector `u : Fin n → K`, the 2-column pencil
    `((e₀ e₀ᵀ + e₁ e₁ᵀ), (e₁ e₀ᵀ + u e₁ᵀ))` equals an explicit sum of 3 rank-1 terms
    over EVERY field `K` (all characteristics, including `𝔽₂`). -/
theorem karatsuba_pencil_3term {n : Nat} (u : Fin n → K) :
    let e0 : Fin n → K := fun i => if i.val = 0 then 1 else 0
    let e1 : Fin n → K := fun i => if i.val = 1 then 1 else 0
    let c0 : Fin 2 → K := fun j => if j.val = 0 then 1 else 0
    let c1 : Fin 2 → K := fun j => if j.val = 1 then 1 else 0
    let a0 : Fin 2 → K := fun s => if s.val = 0 then 1 else 0
    let a1 : Fin 2 → K := fun s => if s.val = 1 then 1 else 0
    ∀ (i : Fin n) (j : Fin 2) (s : Fin 2),
      ((e0 i - e1 i) * c0 j * a0 s) +
      ((u i - e1 i) * c1 j * a1 s) +
      (e1 i * (c0 j + c1 j) * (a0 s + a1 s))
      =
      ((e0 i * c0 j + e1 i * c1 j) * a0 s) +
      ((e1 i * c0 j + u i * c1 j) * a1 s) := by
  intro e0 e1 c0 c1 a0 a1 i ⟨j, hj⟩ ⟨s, hs⟩
  match j, hj, s, hs with
  | 0, _, 0, _ => simp only [c0, c1, a0, a1]; grind
  | 0, _, 1, _ => simp only [c0, c1, a0, a1]; grind
  | 1, _, 0, _ => simp only [c0, c1, a0, a1]; grind
  | 1, _, 1, _ => simp only [c0, c1, a0, a1]; grind

/-- Matrix trace inner product `⟨M, X⟩ = ∑_{i,j} M_{ij} X_{ij}` on `d × d` matrices. -/
def matInner {d : Nat} (M X : Fin d → Fin d → K) : K :=
  fsum (fun i => fsum (fun j => M i j * X i j))

/-- A hyperplane `M⊥` is spanned by `r` rank-1 matrices inside `M⊥`. -/
def SpannedByOrthRank1 {d : Nat} (M : Fin d → Fin d → K) (r : Nat) : Prop :=
  ∃ (u v : Fin r → Fin d → K),
    (∀ l, matInner M (fun i j => u l i * v l j) = 0) ∧
    (∀ X : Fin d → Fin d → K, matInner M X = 0 →
      ∃ c : Fin r → K, ∀ i j, X i j = fsum (fun l => c l * (u l i * v l j)))

/-- Helper: expand `fsum` on `Fin 2`. -/
theorem fsum_fin2 (f : Fin 2 → K) : fsum f = f 0 + f 1 := by
  simp only [fsum, Fin.castSucc, Fin.last]; grind

/-- Helper: expand `fsum` on `Fin 3`. -/
theorem fsum_fin3 (f : Fin 3 → K) : fsum f = f 0 + f 1 + f 2 := by
  simp only [fsum, Fin.castSucc, Fin.last]; grind

/-- Lemma 2a (All-Field 2×2 Hyperplane Lemma):
    For every field `K` and every nonzero `M ∈ K^{2×2}`, the hyperplane `M⊥`
    is spanned by 3 rank-1 matrices in `M⊥`. -/
theorem hyperplane_2x2_spanned_by_3_rank1 (M : Fin 2 → Fin 2 → K)
    (hne : ∃ i j, M i j ≠ 0) :
    SpannedByOrthRank1 M 3 := by
  have hinner : ∀ X : Fin 2 → Fin 2 → K,
      matInner M X = M 0 0 * X 0 0 + M 0 1 * X 0 1 + M 1 0 * X 1 0 + M 1 1 * X 1 1 := by
    intro X; unfold matInner; rw [fsum_fin2, fsum_fin2, fsum_fin2]; grind
  let det := M 0 0 * M 1 1 - M 0 1 * M 1 0
  by_cases hdet : det ≠ 0
  · let d := det⁻¹
    let a00 := d * M 1 1
    let a01 := d * (-M 1 0)
    let a10 := d * (-M 0 1)
    let a11 := d * M 0 0
    let col0 : Fin 2 → K := fun i => if i.val = 0 then a00 else a10
    let col1 : Fin 2 → K := fun i => if i.val = 0 then a01 else a11
    let u : Fin 3 → Fin 2 → K := fun l =>
      match l.val with | 0 => col0 | 1 => col1 | _ => fun i => col0 i + col1 i
    let v : Fin 3 → Fin 2 → K := fun l =>
      match l.val with
      | 0 => fun j => if j.val = 1 then 1 else 0
      | 1 => fun j => if j.val = 0 then 1 else 0
      | _ => fun j => if j.val = 0 then 1 else -1
    have hd : det * d = 1 := Lean.Grind.Field.mul_inv_cancel hdet
    refine ⟨u, v, ?_, ?_⟩
    · intro ⟨l, hl⟩
      rw [hinner]
      match l, hl with
      | 0, _ => simp only [u, v, col0]; grind
      | 1, _ => simp only [u, v, col1]; grind
      | 2, _ => simp only [u, v, col0, col1]; grind
    · intro X hMX
      rw [hinner] at hMX
      let y00 := M 0 0 * X 0 0 + M 1 0 * X 1 0
      let y01 := M 0 0 * X 0 1 + M 1 0 * X 1 1
      let y10 := M 0 1 * X 0 0 + M 1 1 * X 1 0
      let c : Fin 3 → K := fun l =>
        match l.val with | 0 => y01 + y00 | 1 => y10 - y00 | _ => y00
      refine ⟨c, ?_⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩
      rw [fsum_fin3]
      match i, hi, j, hj with
      | 0, _, 0, _ => simp only [c, u, v, col0, col1, y00, y01, y10]; grind
      | 0, _, 1, _ => simp only [c, u, v, col0, col1, y00, y01, y10]; grind
      | 1, _, 0, _ => simp only [c, u, v, col0, col1, y00, y01, y10]; grind
      | 1, _, 1, _ => simp only [c, u, v, col0, col1, y00, y01, y10]; grind
  · -- Singular nonzero M: rank 1, M = p qᵀ
    have hdet0 : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by grind
    rcases hne with ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩, hij⟩
    have hinv : M ⟨i0, hi0⟩ ⟨j0, hj0⟩ * (M ⟨i0, hi0⟩ ⟨j0, hj0⟩)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel hij
    let p : Fin 2 → K := fun i => M i ⟨j0, hj0⟩
    let q : Fin 2 → K := fun j => (M ⟨i0, hi0⟩ ⟨j0, hj0⟩)⁻¹ * M ⟨i0, hi0⟩ j
    let p_perp : Fin 2 → K := fun i => if i.val = 0 then -p 1 else p 0
    let q_perp : Fin 2 → K := fun j => if j.val = 0 then -q 1 else q 0
    let ep : Fin 2 → K := fun i => if i.val = i0 then 1 else 0
    let eq_ : Fin 2 → K := fun j => if j.val = j0 then 1 else 0
    let u : Fin 3 → Fin 2 → K := fun l =>
      match l.val with | 0 => p_perp | 1 => p_perp | _ => ep
    let v : Fin 3 → Fin 2 → K := fun l =>
      match l.val with | 0 => q_perp | 1 => eq_ | _ => q_perp
    refine ⟨u, v, ?_, ?_⟩
    · intro ⟨l, hl⟩
      rw [hinner]
      match i0, hi0, j0, hj0, l, hl with
      | 0, _, 0, _, 0, _ => simp only [u, v, p_perp, q_perp, p, q]; grind
      | 0, _, 0, _, 1, _ => simp only [u, v, p_perp, eq_, p]; grind
      | 0, _, 0, _, 2, _ => simp only [u, v, ep, q_perp, q]; grind
      | 0, _, 1, _, 0, _ => simp only [u, v, p_perp, q_perp, p, q]; grind
      | 0, _, 1, _, 1, _ => simp only [u, v, p_perp, eq_, p]; grind
      | 0, _, 1, _, 2, _ => simp only [u, v, ep, q_perp, q]; grind
      | 1, _, 0, _, 0, _ => simp only [u, v, p_perp, q_perp, p, q]; grind
      | 1, _, 0, _, 1, _ => simp only [u, v, p_perp, eq_, p]; grind
      | 1, _, 0, _, 2, _ => simp only [u, v, ep, q_perp, q]; grind
      | 1, _, 1, _, 0, _ => simp only [u, v, p_perp, q_perp, p, q]; grind
      | 1, _, 1, _, 1, _ => simp only [u, v, p_perp, eq_, p]; grind
      | 1, _, 1, _, 2, _ => simp only [u, v, ep, q_perp, q]; grind
    · intro X hMX
      rw [hinner] at hMX
      let ip' : Fin 2 := if i0 = 0 then 1 else 0
      let jq' : Fin 2 := if j0 = 0 then 1 else 0
      let c0 := (p_perp ip')⁻¹ * (q_perp jq')⁻¹ * X ip' jq'
      let c1 := (p_perp ip')⁻¹ * X ip' ⟨j0, hj0⟩ - c0 * q_perp ⟨j0, hj0⟩
      let c2 := (q_perp jq')⁻¹ * X ⟨i0, hi0⟩ jq' - c0 * p_perp ⟨i0, hi0⟩
      refine ⟨fun l => match l.val with | 0 => c0 | 1 => c1 | _ => c2, ?_⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩
      rw [fsum_fin3]
      rcases (show i0 = 0 ∨ i0 = 1 by omega) with rfl | rfl <;>
      rcases (show j0 = 0 ∨ j0 = 1 by omega) with rfl | rfl
      · have hM00 : M 0 0 ≠ 0 := hij
        have hM00_inv : M 0 0 * (M 0 0)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hM00
        have hp' : p_perp ip' = M 0 0 := by simp only [ip', p_perp, p]; grind
        have hq' : q_perp jq' = 1 := by simp only [jq', q_perp, q]; grind
        have hpp : p_perp ip' * (p_perp ip')⁻¹ = 1 := by rw [hp']; exact hM00_inv
        have hqp : q_perp jq' * (q_perp jq')⁻¹ = 1 := by rw [hq']; grind
        match i, hi, j, hj with
        | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ =>
          simp only [u, v, c0, c1, c2, ip', jq', p_perp, q_perp, ep, eq_, p, q] at *
          grind
      · have hM01 : M 0 1 ≠ 0 := hij
        have hM01_inv : M 0 1 * (M 0 1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hM01
        have hp' : p_perp ip' = M 0 1 := by simp only [ip', p_perp, p]; grind
        have hq' : q_perp jq' = -1 := by simp only [jq', q_perp, q]; grind
        have hpp : p_perp ip' * (p_perp ip')⁻¹ = 1 := by rw [hp']; exact hM01_inv
        have hqp : q_perp jq' * (q_perp jq')⁻¹ = 1 := by
          rw [hq']; exact Lean.Grind.Field.mul_inv_cancel (by grind)
        match i, hi, j, hj with
        | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ =>
          simp only [u, v, c0, c1, c2, hq', ip', jq', p_perp, q_perp, ep, eq_, p, q] at *
          grind
      · have hM10 : M 1 0 ≠ 0 := hij
        have hM10_inv : M 1 0 * (M 1 0)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hM10
        have hp' : p_perp ip' = -M 1 0 := by simp only [ip', p_perp, p]; grind
        have hq' : q_perp jq' = 1 := by simp only [jq', q_perp, q]; grind
        have hpp : p_perp ip' * (p_perp ip')⁻¹ = 1 := by
          rw [hp']; exact Lean.Grind.Field.mul_inv_cancel (by grind)
        have hqp : q_perp jq' * (q_perp jq')⁻¹ = 1 := by rw [hq']; grind
        match i, hi, j, hj with
        | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ =>
          simp only [u, v, c0, c1, c2, hp', ip', jq', p_perp, q_perp, ep, eq_, p, q] at *
          grind
      · have hM11 : M 1 1 ≠ 0 := hij
        have hM11_inv : M 1 1 * (M 1 1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hM11
        have hp' : p_perp ip' = -M 1 1 := by simp only [ip', p_perp, p]; grind
        have hq' : q_perp jq' = -1 := by simp only [jq', q_perp, q]; grind
        have hpp : p_perp ip' * (p_perp ip')⁻¹ = 1 := by
          rw [hp']; exact Lean.Grind.Field.mul_inv_cancel (by grind)
        have hqp : q_perp jq' * (q_perp jq')⁻¹ = 1 := by
          rw [hq']; exact Lean.Grind.Field.mul_inv_cancel (by grind)
        match i, hi, j, hj with
        | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ =>
          simp only [u, v, c0, c1, c2, hp', hq', ip', jq', p_perp, q_perp, ep, eq_, p, q] at *
          grind

/-- Lemma 2b (All-Field 3×3 Hyperplane Lemma for Diagonal Normal Forms):
    For `r ∈ {1, 2, 3}`, the hyperplane `D_r⊥ ⊂ K^{3×3}` (`D_r = diag(1,...,1,0,...,0)`)
    is spanned by 8 rank-1 matrices inside `D_r⊥` over EVERY field `K` (including char 2). -/
theorem hyperplane_3x3_diag_spanned_by_8_rank1 (rk : Fin 3) :
    let D : Fin 3 → Fin 3 → K := fun i j => if i = j ∧ i.val ≤ rk.val then 1 else 0
    SpannedByOrthRank1 D 8 := by
  intro D
  have hinner : ∀ X : Fin 3 → Fin 3 → K,
      matInner D X = (if (0 : Nat) ≤ rk.val then X 0 0 else 0) +
                     (if (1 : Nat) ≤ rk.val then X 1 1 else 0) +
                     (if (2 : Nat) ≤ rk.val then X 2 2 else 0) := by
    intro X; unfold matInner
    rw [fsum_fin3, fsum_fin3, fsum_fin3, fsum_fin3]
    simp only [D]; grind
  have hf8 : ∀ f : Fin 8 → K,
      fsum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
               f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
    intro f; simp only [fsum, Fin.castSucc, Fin.last]; grind
  let e : Fin 3 → Fin 3 → K := fun a i => if i.val = a.val then 1 else 0
  let p01 : Fin 3 → K := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
  let m01 : Fin 3 → K := fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0
  let p12 : Fin 3 → K := fun i => if i.val = 1 ∨ i.val = 2 then 1 else 0
  let m12 : Fin 3 → K := fun j => if j.val = 1 then 1 else if j.val = 2 then -1 else 0
  rcases rk with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ =>
    let u : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 0 | 1 => e 0 | 2 => e 1 | 3 => e 1 | 4 => e 2 | 5 => e 2 | 6 => e 1 | _ => e 2
    let v : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 1 | 1 => e 2 | 2 => e 0 | 3 => e 2 | 4 => e 0 | 5 => e 1 | 6 => e 1 | _ => e 2
    refine ⟨u, v, ?_, ?_⟩
    · intro ⟨l, hl⟩; rw [hinner]
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => dsimp only [u, v, e]; grind
    · intro X hX; rw [hinner] at hX
      let c : Fin 8 → K := fun l => match l.val with
        | 0 => X 0 1 | 1 => X 0 2 | 2 => X 1 0 | 3 => X 1 2 | 4 => X 2 0 | 5 => X 2 1
        | 6 => X 1 1 | _ => X 2 2
      refine ⟨c, ?_⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩; rw [hf8]
      match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => dsimp only [c, u, v, e]; grind
  | 1, _ =>
    let u : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 0 | 1 => e 0 | 2 => e 1 | 3 => e 1 | 4 => e 2 | 5 => e 2 | 6 => p01 | _ => e 2
    let v : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 1 | 1 => e 2 | 2 => e 0 | 3 => e 2 | 4 => e 0 | 5 => e 1 | 6 => m01 | _ => e 2
    refine ⟨u, v, ?_, ?_⟩
    · intro ⟨l, hl⟩; rw [hinner]
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => dsimp only [u, v, e, p01, m01]; grind
    · intro X hX; rw [hinner] at hX
      let c : Fin 8 → K := fun l => match l.val with
        | 0 => X 0 1 + X 0 0 | 1 => X 0 2 | 2 => X 1 0 - X 0 0 | 3 => X 1 2
        | 4 => X 2 0 | 5 => X 2 1 | 6 => X 0 0 | _ => X 2 2
      refine ⟨c, ?_⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩; rw [hf8]
      match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => dsimp only [c, u, v, e, p01, m01]; grind
  | 2, _ =>
    let u : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 0 | 1 => e 0 | 2 => e 1 | 3 => e 1 | 4 => e 2 | 5 => e 2 | 6 => p01 | _ => p12
    let v : Fin 8 → Fin 3 → K := fun l => match l.val with
      | 0 => e 1 | 1 => e 2 | 2 => e 0 | 3 => e 2 | 4 => e 0 | 5 => e 1 | 6 => m01 | _ => m12
    refine ⟨u, v, ?_, ?_⟩
    · intro ⟨l, hl⟩; rw [hinner]
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        dsimp only [u, v, e, p01, m01, p12, m12]; grind
    · intro X hX; rw [hinner] at hX
      let c6 := X 0 0
      let c7 := -X 2 2
      let c : Fin 8 → K := fun l => match l.val with
        | 0 => X 0 1 + c6 | 1 => X 0 2 | 2 => X 1 0 - c6 | 3 => X 1 2 + c7
        | 4 => X 2 0 | 5 => X 2 1 - c7 | 6 => c6 | _ => c7
      refine ⟨c, ?_⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩; rw [hf8]
      match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        dsimp only [c, c6, c7, u, v, e, p01, m01, p12, m12]; grind

/-- Lemma 2c (3×3×3 Border-Clearing Identities for Case A and Case B over Every Field `K`):
    Verifies simultaneously that 3 explicit rank-1 matrices clear row 3 & col 3 (Case A,
    unified for all `B 2 2, C 2 2 ∈ K`) or row 1 & col 1 (Case B), reducing any
    3-dimensional subspace of `K^{3×3}` to a `2×2` block (spanned by 3 rank-1s by Lemma 2a). -/
theorem reduction_3x3x3_caseA (B C : Fin 3 → Fin 3 → K) :
    let R1 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else B i 2) * (if j.val = 2 then 1 else B 2 j)
    let R2 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else C i 2) * (if j.val = 2 then 1 else C 2 j)
    let R3 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else 0) * (if j.val = 2 then 1 else 0)
    ∀ i j : Fin 3, (i.val = 2 ∨ j.val = 2) →
      (B i j - R1 i j + (1 - B 2 2) * R3 i j = 0) ∧
      (C i j - R2 i j + (1 - C 2 2) * R3 i j = 0) := by
  intro R1 R2 R3 ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, hi, j, hj with
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 0, _, 2, _ | 1, _, 2, _ =>
    simp only [R1, R2, R3]; grind
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => simp at hij

theorem reduction_3x3x3_caseB (B C : Fin 3 → Fin 3 → K)
    (hBcol : B 0 0 = 0 ∧ B 1 0 = 1 ∧ B 2 0 = 0)
    (hCcol : C 0 0 = 0 ∧ C 1 0 = 0 ∧ C 2 0 = 1) :
    let R1 : Fin 3 → Fin 3 → K := fun i j => (if i.val = 0 then 1 else 0) * (if j.val = 0 then 1 else 0)
    let R2 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 0 ∨ i.val = 1 then 1 else 0) *
      (if j.val = 0 then 1 else if j.val = 1 then B 0 1 else B 0 2)
    let R3 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 0 ∨ i.val = 2 then 1 else 0) *
      (if j.val = 0 then 1 else if j.val = 1 then C 0 1 else C 0 2)
    (∀ i j : Fin 3, (i.val = 0 ∨ j.val = 0) →
      ((if i = j then (1 : K) else 0) - R1 i j = 0) ∧
      (B i j - R2 i j + R1 i j = 0) ∧
      (C i j - R3 i j + R1 i j = 0)) := by
  intro R1 R2 R3 ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 2, _, 0, _ => simp only [R1, R2, R3]; grind
  | 1, _, 1, _ | 1, _, 2, _ | 2, _, 1, _ | 2, _, 2, _ => simp at hij

/-- Lemma 2d (4×3×3 Case 2: 3 rank-1 matrices clear row 3 & col 3 of B, C, D over every field `K`). -/
theorem reduction_4x3x3_case2 (B C D : Fin 3 → Fin 3 → K)
    (hB33 : B 2 2 = 1) (hC33 : C 2 2 = 0) (hD33 : D 2 2 = 0) :
    let R1 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else B i 2) * (if j.val = 2 then 1 else B 2 j)
    let R2 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else B i 2 + C i 2) * (if j.val = 2 then 1 else B 2 j + C 2 j)
    let R3 : Fin 3 → Fin 3 → K := fun i j =>
      (if i.val = 2 then 1 else B i 2 + D i 2) * (if j.val = 2 then 1 else B 2 j + D 2 j)
    ∀ i j : Fin 3, (i.val = 2 ∨ j.val = 2) →
      (B i j - R1 i j = 0) ∧
      (C i j - (R2 i j - R1 i j) = 0) ∧
      (D i j - (R3 i j - R1 i j) = 0) := by
  intro R1 R2 R3 ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, hi, j, hj with
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 0, _, 2, _ | 1, _, 2, _ =>
    simp only [R1, R2, R3]; grind
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => simp at hij

/-- Lemma 2e (4×3×3 Case 1b Hardest Subcase over Every Field `K`):
    Given nonzero `A11 ∈ K^{2×2}` and any `B11, C11, D11 ∈ K^{2×2}`, there exist a nonzero
    `M ∈ K^{2×2}` and scalars `p1, p2, q1, q2, r1, r2, s1, s2 ∈ K` such that `A11` and the
    4-rank-1-shifted top-left blocks `B'11, C'11, D'11` ALL lie in `M⊥` (which by Lemma 2a
    is spanned by 3 rank-1 matrices, giving `4 + 3 = 7`). -/
theorem reduction_4x3x3_case1_hard (A11 B11 C11 D11 : Fin 2 → Fin 2 → K)
    (hA : ∃ i j, A11 i j ≠ 0) :
    ∃ (M : Fin 2 → Fin 2 → K) (p1 p2 q1 q2 r1 r2 s1 s2 : K),
      (∃ i j, M i j ≠ 0) ∧
      matInner M A11 = 0 ∧
      matInner M (fun i j => B11 i j - (if i.val = 0 ∧ j.val = 0 then p1 + r1
                                        else if i.val = 0 ∧ j.val = 1 then p2
                                        else if i.val = 1 ∧ j.val = 0 then r2 else 0)) = 0 ∧
      matInner M (fun i j => C11 i j - (if i.val = 1 ∧ j.val = 0 then q1
                                        else if i.val = 1 ∧ j.val = 1 then q2 else 0)) = 0 ∧
      matInner M (fun i j => D11 i j - (if i.val = 0 ∧ j.val = 1 then s1
                                        else if i.val = 1 ∧ j.val = 1 then s2 else 0)) = 0 := by
  have hinner : ∀ (M X : Fin 2 → Fin 2 → K),
      matInner M X = M 0 0 * X 0 0 + M 0 1 * X 0 1 + M 1 0 * X 1 0 + M 1 1 * X 1 1 := by
    intro M X; unfold matInner; rw [fsum_fin2, fsum_fin2, fsum_fin2]; grind
  -- Construct M explicitly by checking which of A11 0 0, A11 0 1, A11 1 0 is nonzero!
  by_cases ha00 : A11 0 0 ≠ 0
  · have hinv := Lean.Grind.Field.mul_inv_cancel ha00
    let m00 := -(A11 0 1 + A11 1 1) * (A11 0 0)⁻¹
    let M : Fin 2 → Fin 2 → K := fun i j =>
      if i.val = 0 ∧ j.val = 0 then m00
      else if i.val = 0 ∧ j.val = 1 then 1
      else if i.val = 1 ∧ j.val = 0 then 0 else 1
    let rhsB := matInner M B11
    let rhsC := matInner M C11
    let rhsD := matInner M D11
    refine ⟨M, 0, rhsB, 0, rhsC, 0, 0, 0, rhsD,
      ⟨1, 1, by simp only [M]; exact (Lean.Grind.Field.zero_ne_one).symm⟩, ?_, ?_, ?_, ?_⟩
    · rw [hinner]; simp only [M, m00]; grind
    · rw [hinner]; unfold rhsB; rw [hinner]; simp only [M, m00]; grind
    · rw [hinner]; unfold rhsC; rw [hinner]; simp only [M, m00]; grind
    · rw [hinner]; unfold rhsD; rw [hinner]; simp only [M, m00]; grind
  · by_cases ha01 : A11 0 1 ≠ 0
    · have hinv := Lean.Grind.Field.mul_inv_cancel ha01
      let m01 := -(A11 0 0 + A11 1 1) * (A11 0 1)⁻¹
      let M : Fin 2 → Fin 2 → K := fun i j =>
        if i.val = 0 ∧ j.val = 0 then 1
        else if i.val = 0 ∧ j.val = 1 then m01
        else if i.val = 1 ∧ j.val = 0 then 0 else 1
      let rhsB := matInner M B11
      let rhsC := matInner M C11
      let rhsD := matInner M D11
      refine ⟨M, rhsB, 0, 0, rhsC, 0, 0, 0, rhsD,
        ⟨1, 1, by simp only [M]; exact (Lean.Grind.Field.zero_ne_one).symm⟩, ?_, ?_, ?_, ?_⟩
      · rw [hinner]; simp only [M, m01]; grind
      · rw [hinner]; unfold rhsB; rw [hinner]; simp only [M, m01]; grind
      · rw [hinner]; unfold rhsC; rw [hinner]; simp only [M, m01]; grind
      · rw [hinner]; unfold rhsD; rw [hinner]; simp only [M, m01]; grind
    · by_cases ha10 : A11 1 0 ≠ 0
      · have hinv := Lean.Grind.Field.mul_inv_cancel ha10
        let m10 := -(A11 0 0 + A11 1 1) * (A11 1 0)⁻¹
        let M : Fin 2 → Fin 2 → K := fun i j =>
          if i.val = 0 ∧ j.val = 0 then 1
          else if i.val = 0 ∧ j.val = 1 then 0
          else if i.val = 1 ∧ j.val = 0 then m10 else 1
        let rhsB := matInner M B11
        let rhsC := matInner M C11
        let rhsD := matInner M D11
        refine ⟨M, rhsB, 0, 0, rhsC, 0, 0, 0, rhsD,
          ⟨1, 1, by simp only [M]; exact (Lean.Grind.Field.zero_ne_one).symm⟩, ?_, ?_, ?_, ?_⟩
        · rw [hinner]; simp only [M, m10]; grind
        · rw [hinner]; unfold rhsB; rw [hinner]; simp only [M, m10]; grind
        · rw [hinner]; unfold rhsC; rw [hinner]; simp only [M, m10]; grind
        · rw [hinner]; unfold rhsD; rw [hinner]; simp only [M, m10]; grind
      · -- A11 0 0 = A11 0 1 = A11 1 0 = 0, so take M = [[0, 1], [1, 0]]!
        let M : Fin 2 → Fin 2 → K := fun i j =>
          if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0
        let rhsB := matInner M B11
        let rhsC := matInner M C11
        let rhsD := matInner M D11
        refine ⟨M, 0, rhsB, rhsC, 0, 0, 0, rhsD, 0,
          ⟨0, 1, by simp only [M]; exact (Lean.Grind.Field.zero_ne_one).symm⟩, ?_, ?_, ?_, ?_⟩
        · rw [hinner]; simp only [M]; grind
        · rw [hinner]; unfold rhsB; rw [hinner]; simp only [M]; grind
        · rw [hinner]; unfold rhsC; rw [hinner]; simp only [M]; grind
        · rw [hinner]; unfold rhsD; rw [hinner]; simp only [M]; grind

end AlgebraicReductions

/-! ## 4. Matroid-Union Partition Bounds & All-Field Gap Thresholds (`c_re`, `e_r ≤ 4`, `R ≤ 8`) -/

section GapCombinatorics

/-- Theorem 2 Combinatorial Core (All-Field `a × 3 × 3` Matroid-Union Partition Bound):
    For any partition `X ⊔ Y` with `x + α ≥ a`, `β ≤ 3`, and `R_T ≤ a + 3`, if every
    `α × β × 3` tensor with `β ≤ 2` satisfies `R_Y ≤ α + β`, then `x + α + β ≥ R_T`. -/
theorem a33_matroid_union_partition_bound (a x α β R_T R_Y : Nat)
    (hβ : β ≤ 3) (hconc : a ≤ x + α) (hRT_max : R_T ≤ a + 3)
    (hsplit : R_T ≤ x + R_Y) (hpencil : β ≤ 2 → R_Y ≤ α + β) :
    R_T ≤ x + α + β := by
  by_cases h : β ≤ 2
  · have := hpencil h; omega
  · have hβ3 : β = 3 := by omega
    omega

/-- Helper loop for `ceilQuadRoot`. -/
def ceilQuadRootGo (e u : Nat) : Nat → Nat
  | 0 => u
  | fuel + 1 => if e ≤ u * (u + 1) then u else ceilQuadRootGo e (u + 1) fuel

/-- Integer ceiling of `(√(4e + 1) - 1) / 2`, defined cleanly as the least `u : Nat`
    such that `e ≤ u * (u + 1)`. -/
def ceilQuadRoot (e : Nat) : Nat :=
  ceilQuadRootGo e 0 (e + 1)

theorem ceilQuadRoot_go_spec (e : Nat) : ∀ fuel u,
    (∀ k < u, k * (k + 1) < e) →
    e ≤ (u + fuel) * (u + fuel + 1) →
    e ≤ ceilQuadRootGo e u fuel * (ceilQuadRootGo e u fuel + 1) ∧
    (∀ k < ceilQuadRootGo e u fuel, k * (k + 1) < e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hlt hle
    simp only [ceilQuadRootGo]
    exact ⟨by simpa using hle, hlt⟩
  | succ fuel ih =>
    intro u hlt hle
    simp only [ceilQuadRootGo]
    by_cases h : e ≤ u * (u + 1)
    · simp only [h, ↓reduceIte]; exact ⟨trivial, hlt⟩
    · simp only [h, ↓reduceIte]
      apply ih (u + 1)
      · intro k hk
        by_cases hku : k < u
        · exact hlt k hku
        · have : k = u := by omega
          subst this; omega
      · have : u + 1 + fuel = u + (fuel + 1) := by omega
        rw [this]; exact hle

theorem ceilQuadRoot_spec (e : Nat) :
    e ≤ ceilQuadRoot e * (ceilQuadRoot e + 1) ∧
    (∀ k < ceilQuadRoot e, k * (k + 1) < e) := by
  unfold ceilQuadRoot
  apply ceilQuadRoot_go_spec e (e + 1) 0
  · intro k hk; omega
  · simp only [Nat.zero_add]
    have : e ≤ (e + 1) * (e + 2) := by
      have h1 : e + 1 ≤ (e + 1) * (e + 2) := Nat.le_mul_of_pos_right (e + 1) (by omega)
      omega
    exact this

/-- Li's control function `c_{re}(e)` lifted to every field `K`. -/
def cre (e : Nat) : Nat :=
  if e ≤ 4 then 0
  else if e ≤ 20 then e - 4
  else e - ceilQuadRoot e

/-- Theorem 3a (All-Field Excess Gap Control `c_{re}`):
    Whenever the residual constraints (`Δ > 0 → e ≥ Δ + 4 ∧ Δ ≤ (e - Δ)^2`) hold,
    we have `Δ ≤ cre e` for ALL `e : Nat`, and in particular `e ≤ 4 → Δ = 0`. -/
theorem cre_gap_bound (e Δ : Nat)
    (hres : Δ > 0 → Δ + 4 ≤ e ∧ Δ ≤ (e - Δ) * (e - Δ)) :
    Δ ≤ cre e := by
  unfold cre
  by_cases hΔ : Δ = 0
  · subst hΔ; exact Nat.zero_le _
  · have hpos : Δ > 0 := by omega
    rcases hres hpos with ⟨hlin, hquad⟩
    have hgt4 : ¬(e ≤ 4) := by omega
    simp only [hgt4, ↓reduceIte]
    by_cases h20 : e ≤ 20
    · simp only [h20, ↓reduceIte]; omega
    · simp only [h20, ↓reduceIte]
      -- Need u := e - Δ ≥ ceilQuadRoot e!
      let u := e - Δ
      have hu_prod : e ≤ u * (u + 1) := by
        have h1 : Δ + u = e := by omega
        have h2 : Δ ≤ u * u := hquad
        have h3 : u * (u + 1) = u * u + u := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hspec := (ceilQuadRoot_spec e).2
      have hge : ceilQuadRoot e ≤ u := by
        by_contra hlt
        have h1 : u < ceilQuadRoot e := by omega
        have h2 := hspec u h1
        omega
      omega

theorem additivity_of_excess_le_4 (e Δ : Nat)
    (hres : Δ > 0 → Δ + 4 ≤ e ∧ Δ ≤ (e - Δ) * (e - Δ))
    (he : e ≤ 4) : Δ = 0 := by
  have h := cre_gap_bound e Δ hres
  unfold cre at h
  simp only [he, ↓reduceIte] at h
  omega

/-- Theorem 3b (All-Field `R ≤ 8` and `R₁ + R₂ ≤ 17` Additivity WITHOUT Sumi–Miyazaki–Sakata):
    If additivity holds whenever `d ≤ 3` (via `3 × 3 × 3`) and whenever `R - d ≤ 4`
    (via `e_r ≤ 4`), then additivity holds unconditionally whenever `R ≤ 8` (and hence
    whenever `R₁ + R₂ ≤ 17`). -/
theorem allfield_rank8_additivity (R d Δ : Nat)
    (hdim3 : d ≤ 3 → Δ = 0)
    (hex4 : R - d ≤ 4 → Δ = 0)
    (hR : R ≤ 8) : Δ = 0 := by
  by_cases hd : d ≤ 3
  · exact hdim3 hd
  · apply hex4; omega

theorem allfield_sum17_additivity (R1 R2 Δ : Nat)
    (h1 : R1 ≤ 8 → Δ = 0)
    (h2 : R2 ≤ 8 → Δ = 0)
    (hsum : R1 + R2 ≤ 17) : Δ = 0 := by
  by_cases hr1 : R1 ≤ 8
  · exact h1 hr1
  · apply h2; omega

end GapCombinatorics

/-! ## 5. Exact Rank `R_{𝔽₂}(𝔽₂[x]/(x⁴)) = 8` (Upper Bound All Fields, Lower Bound over `𝔽₂`) -/

section T4ExactRank

/-- Structure tensor of the local truncated polynomial algebra `K[x]/(x⁴)` over any field `K`:
    `T4 K i j k = 1` iff `i + j = k` (in `Fin 4`). -/
def T4 (K : Type) [Lean.Grind.Field K] : Tensor3 K 4 4 4 :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

private def T4_u (K : Type) [Lean.Grind.Field K] : Fin 8 → Fin 4 → K := fun l i =>
  match l.val, i.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 1
  | 4, 0 => 1 | 4, 2 => 1
  | 5, 1 => 1 | 5, 2 => 1
  | 6, 0 => 1 | 7, 3 => 1
  | _, _ => 0

private def T4_v (K : Type) [Lean.Grind.Field K] : Fin 8 → Fin 4 → K := fun l j =>
  match l.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 1
  | 4, 0 => 1 | 4, 2 => 1
  | 5, 1 => 1 | 5, 2 => 1
  | 6, 3 => 1 | 7, 0 => 1
  | _, _ => 0

private def T4_w (K : Type) [Lean.Grind.Field K] : Fin 8 → Fin 4 → K := fun l k =>
  match l.val, k.val with
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1
  | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 2 => -1 | 2, 3 => -1
  | 3, 1 => 1
  | 4, 2 => 1
  | 5, 3 => 1
  | 6, 3 => 1
  | 7, 3 => 1
  | _, _ => 0

private theorem T4_row0 (K : Type) [Lean.Grind.Field K] (j k : Fin 4) :
    T4 K ⟨0, by decide⟩ j k =
    T4_u K ⟨0, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨0, by decide⟩ j * T4_w K ⟨0, by decide⟩ k +
    T4_u K ⟨1, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨1, by decide⟩ j * T4_w K ⟨1, by decide⟩ k +
    T4_u K ⟨2, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨2, by decide⟩ j * T4_w K ⟨2, by decide⟩ k +
    T4_u K ⟨3, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨3, by decide⟩ j * T4_w K ⟨3, by decide⟩ k +
    T4_u K ⟨4, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨4, by decide⟩ j * T4_w K ⟨4, by decide⟩ k +
    T4_u K ⟨5, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨5, by decide⟩ j * T4_w K ⟨5, by decide⟩ k +
    T4_u K ⟨6, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨6, by decide⟩ j * T4_w K ⟨6, by decide⟩ k +
    T4_u K ⟨7, by decide⟩ ⟨0, by decide⟩ * T4_v K ⟨7, by decide⟩ j * T4_w K ⟨7, by decide⟩ k := by
  rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
  match jv, hjv, kv, hkv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    dsimp only [T4, T4_u, T4_v, T4_w]; grind

private theorem T4_row1 (K : Type) [Lean.Grind.Field K] (j k : Fin 4) :
    T4 K ⟨1, by decide⟩ j k =
    T4_u K ⟨0, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨0, by decide⟩ j * T4_w K ⟨0, by decide⟩ k +
    T4_u K ⟨1, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨1, by decide⟩ j * T4_w K ⟨1, by decide⟩ k +
    T4_u K ⟨2, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨2, by decide⟩ j * T4_w K ⟨2, by decide⟩ k +
    T4_u K ⟨3, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨3, by decide⟩ j * T4_w K ⟨3, by decide⟩ k +
    T4_u K ⟨4, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨4, by decide⟩ j * T4_w K ⟨4, by decide⟩ k +
    T4_u K ⟨5, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨5, by decide⟩ j * T4_w K ⟨5, by decide⟩ k +
    T4_u K ⟨6, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨6, by decide⟩ j * T4_w K ⟨6, by decide⟩ k +
    T4_u K ⟨7, by decide⟩ ⟨1, by decide⟩ * T4_v K ⟨7, by decide⟩ j * T4_w K ⟨7, by decide⟩ k := by
  rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
  match jv, hjv, kv, hkv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    dsimp only [T4, T4_u, T4_v, T4_w]; grind

private theorem T4_row2 (K : Type) [Lean.Grind.Field K] (j k : Fin 4) :
    T4 K ⟨2, by decide⟩ j k =
    T4_u K ⟨0, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨0, by decide⟩ j * T4_w K ⟨0, by decide⟩ k +
    T4_u K ⟨1, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨1, by decide⟩ j * T4_w K ⟨1, by decide⟩ k +
    T4_u K ⟨2, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨2, by decide⟩ j * T4_w K ⟨2, by decide⟩ k +
    T4_u K ⟨3, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨3, by decide⟩ j * T4_w K ⟨3, by decide⟩ k +
    T4_u K ⟨4, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨4, by decide⟩ j * T4_w K ⟨4, by decide⟩ k +
    T4_u K ⟨5, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨5, by decide⟩ j * T4_w K ⟨5, by decide⟩ k +
    T4_u K ⟨6, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨6, by decide⟩ j * T4_w K ⟨6, by decide⟩ k +
    T4_u K ⟨7, by decide⟩ ⟨2, by decide⟩ * T4_v K ⟨7, by decide⟩ j * T4_w K ⟨7, by decide⟩ k := by
  rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
  match jv, hjv, kv, hkv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    dsimp only [T4, T4_u, T4_v, T4_w]; grind

private theorem T4_row3 (K : Type) [Lean.Grind.Field K] (j k : Fin 4) :
    T4 K ⟨3, by decide⟩ j k =
    T4_u K ⟨0, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨0, by decide⟩ j * T4_w K ⟨0, by decide⟩ k +
    T4_u K ⟨1, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨1, by decide⟩ j * T4_w K ⟨1, by decide⟩ k +
    T4_u K ⟨2, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨2, by decide⟩ j * T4_w K ⟨2, by decide⟩ k +
    T4_u K ⟨3, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨3, by decide⟩ j * T4_w K ⟨3, by decide⟩ k +
    T4_u K ⟨4, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨4, by decide⟩ j * T4_w K ⟨4, by decide⟩ k +
    T4_u K ⟨5, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨5, by decide⟩ j * T4_w K ⟨5, by decide⟩ k +
    T4_u K ⟨6, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨6, by decide⟩ j * T4_w K ⟨6, by decide⟩ k +
    T4_u K ⟨7, by decide⟩ ⟨3, by decide⟩ * T4_v K ⟨7, by decide⟩ j * T4_w K ⟨7, by decide⟩ k := by
  rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
  match jv, hjv, kv, hkv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    dsimp only [T4, T4_u, T4_v, T4_w]; grind

/-- Theorem 4a (Explicit 8-Term Upper Bound for `K[x]/(x⁴)` over EVERY Field `K`):
    `m₁ = a₀b₀, m₂ = a₁b₁, m₃ = a₂b₂, m₄ = (a₀+a₁)(b₀+b₁), m₅ = (a₀+a₂)(b₀+b₂),
     m₆ = (a₁+a₂)(b₁+b₂), m₇ = a₀b₃, m₈ = a₃b₀`. -/
theorem T4_rank_le_8_all_fields (K : Type) [Lean.Grind.Field K] :
    HasRank K (T4 K) 8 := by
  have hf8 : ∀ f : Fin 8 → K,
      fsum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
               f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
    intro f; simp only [fsum, Fin.castSucc, Fin.last]; grind
  refine ⟨T4_u K, T4_v K, T4_w K, ?_⟩
  intro ⟨i, hi⟩ j k
  rw [hf8]
  match i, hi with
  | 0, _ => exact T4_row0 K j k
  | 1, _ => exact T4_row1 K j k
  | 2, _ => exact T4_row2 K j k
  | 3, _ => exact T4_row3 K j k

/-! ### Lower Bound `¬ HasRank GF2 (T4 GF2) 7` (Pure Kernel Proof) -/

/-- A `d × d` lower-triangular matrix with `1`s on the diagonal cannot be written
    as a sum of `s < d` rank-1 matrices over any field `K`! -/
theorem unit_lower_tri_rank_ge {K : Type} [Lean.Grind.Field K] :
    ∀ (d s : Nat) (M : Fin d → Fin d → K),
      (∀ i : Fin d, M i i = 1) →
      (∀ i j : Fin d, i.val < j.val → M i j = 0) →
      ∀ (a b : Fin s → Fin d → K),
      (∀ i j : Fin d, M i j = fsum (fun l : Fin s => a l i * b l j)) →
      d ≤ s := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ d ih =>
    intro s M hdiag hupper a b hsum
    -- Look at row 0 of M: M 0 0 = 1 and M 0 j = 0 for j > 0!
    -- Therefore there is some index l0 : Fin s with a l0 0 ≠ 0 (else M 0 0 = 0, contradicting 1 ≠ 0!).
    have hex : ∃ l0 : Fin s, a l0 0 ≠ 0 := by
      by_contra hno
      have hall : ∀ l : Fin s, a l 0 = 0 := by
        intro l; by_contra hne; exact hno ⟨l, hne⟩
      have h00 := hsum 0 0
      rw [hdiag 0] at h00
      have hz : fsum (fun l : Fin s => a l 0 * b l 0) = 0 := by
        rw [fsum_congr (g := fun _ => 0)]
        · exact fsum_zero
        · intro l; rw [hall l]; grind
      rw [hz] at h00
      exact Lean.Grind.Field.zero_ne_one h00.symm
    rcases hex with ⟨l0, hl0⟩
    cases s with
    | zero => exact Fin.elim0 l0
    | succ s =>
      -- Eliminate term l0 by subtracting (a l0 i / a l0 0) * (row 0 of M) from row i (i ≥ 1)!
      -- Note row 0 of M is (1, 0, ..., 0), so for j ≥ 1, M i j is UNCHANGED!
      -- Meanwhile for every term l, a' l i = a l i - (a l0 i / a l0 0) * a l 0 satisfies a' l0 i = 0!
      have hinv := Lean.Grind.Field.mul_inv_cancel hl0
      -- Reindex Fin (s + 1) \ {l0} by Fin s via skipping l0
      let skip : Fin s → Fin (s + 1) := fun t =>
        if t.val < l0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
      let a' : Fin s → Fin d → K := fun t i =>
        a (skip t) i.succ - (a l0 i.succ * (a l0 0)⁻¹) * a (skip t) 0
      let b' : Fin s → Fin d → K := fun t j => b (skip t) j.succ
      let M' : Fin d → Fin d → K := fun i j => M i.succ j.succ
      have hsum_skip : ∀ (g : Fin (s + 1) → K), g l0 = 0 →
          fsum g = fsum (fun t : Fin s => g (skip t)) := by
        -- Prove by shifting l0 to the last element (or general lemma on Fin (s+1)!)
        intro g hg0
        -- Actually prove `fsum_skip_zero` by induction on s!
        have hgen : ∀ {m : Nat} (k : Fin (m + 1)) (f : Fin (m + 1) → K), f k = 0 →
            fsum f = fsum (fun t : Fin m =>
              f (if t.val < k.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) := by
          intro m
          induction m with
          | zero =>
            intro k f fk
            have hk : k = 0 := Fin.ext (by omega)
            subst hk
            simp only [fsum]
            have : (Fin.last 0 : Fin 1) = 0 := rfl
            rw [this, fk]; grind
          | succ m ihm =>
            intro k f fk
            have hstep : ∀ {p : Nat} (h : Fin (p + 1) → K),
                fsum h = fsum (fun i : Fin p => h i.castSucc) + h (Fin.last p) := fun _ => rfl
            by_cases hkl : k = Fin.last (m + 1)
            · subst hkl
              rw [hstep f, fk]
              have hcong : fsum (fun i : Fin (m + 1) => f i.castSucc) =
                  fsum (fun t : Fin (m + 1) =>
                    f (if t.val < (Fin.last (m + 1)).val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) := by
                apply fsum_congr; intro t
                have ht : t.val < (Fin.last (m + 1)).val := t.isLt
                simp only [ht, ↓reduceIte]; rfl
              rw [hcong]; grind
            · have hklt : k.val < m + 1 := by
                have := k.isLt
                have : k.val ≠ m + 1 := fun h => hkl (Fin.ext h)
                omega
              let k' : Fin (m + 1) := ⟨k.val, hklt⟩
              have hfk' : f k'.castSucc = 0 := by
                have : k'.castSucc = k := Fin.ext rfl
                rw [this]; exact fk
              rw [hstep f, ihm k' (fun i : Fin (m + 1) => f i.castSucc) hfk', hstep]
              have hlast_not : ¬((Fin.last m : Fin (m + 1)).val < k.val) := by
                simp only [Fin.val_last]; omega
              simp only [hlast_not, ↓reduceIte]
              congr 1
              apply fsum_congr; intro t
              by_cases htk : t.val < k.val
              · have h1 : t.val < k'.val := htk
                have h2 : t.castSucc.val < k.val := htk
                simp only [h1, h2, ↓reduceIte]; rfl
              · have h1 : ¬(t.val < k'.val) := htk
                have h2 : ¬(t.castSucc.val < k.val) := htk
                simp only [h1, h2, ↓reduceIte]; rfl
        exact hgen l0 g hg0
      have hM' : ∀ i j : Fin d, M' i j = fsum (fun t : Fin s => a' t i * b' t j) := by
        intro i j
        have hij := hsum i.succ j.succ
        have h0j := hsum 0 j.succ
        rw [hupper 0 j.succ (by simp)] at h0j
        -- M i.succ j.succ = M i.succ j.succ - (a l0 i.succ * (a l0 0)⁻¹) * 0
        have hcomb : M' i j =
            fsum (fun l : Fin (s + 1) =>
              (a l i.succ - (a l0 i.succ * (a l0 0)⁻¹) * a l 0) * b l j.succ) := by
          have h1 : M' i j = M i.succ j.succ - (a l0 i.succ * (a l0 0)⁻¹) * (0 : K) := by
            unfold M'; grind
          rw [h1, hij, h0j, fsum_mul_left]
          have hsub : ∀ {m : Nat} (f g : Fin m → K),
              fsum f - fsum g = fsum (fun l => f l - g l) := by
            intro m f g
            have hadd := fsum_add (fun l => f l - g l) g
            have heq : fsum (fun l => f l - g l + g l) = fsum f :=
              fsum_congr (fun l => by grind)
            rw [heq] at hadd
            grind
          rw [hsub]
          apply fsum_congr; intro l; grind
        rw [hcomb]
        rw [hsum_skip]
        grind
      have hle := ih s M' (fun i => hdiag i.succ)
        (fun i j hij => hupper i.succ j.succ (by simp [Fin.val_succ]; omega)) a' b' hM'
      omega

/-- Dot product in `GF2^4` encoded via 4-bit `Fin 16` indices. -/
def gf2Dot4 (x y : Fin 16) : Bool :=
  let b0 := ((x.val >>> 0) &&& 1 == 1) && ((y.val >>> 0) &&& 1 == 1)
  let b1 := ((x.val >>> 1) &&& 1 == 1) && ((y.val >>> 1) &&& 1 == 1)
  let b2 := ((x.val >>> 2) &&& 1 == 1) && ((y.val >>> 2) &&& 1 == 1)
  let b3 := ((x.val >>> 3) &&& 1 == 1) && ((y.val >>> 3) &&& 1 == 1)
  xor (xor b0 b1) (xor b2 b3)

/-- Encode a vector `Fin 4 → GF2` as a 4-bit number `Fin 16`. -/
def encode4 (v : Fin 4 → GF2) : Fin 16 :=
  ⟨(if (v 0).val then 1 else 0) + (if (v 1).val then 2 else 0) +
   (if (v 2).val then 4 else 0) + (if (v 3).val then 8 else 0), by
   have h0 : (if (v 0).val then 1 else 0) ≤ 1 := by cases (v 0).val <;> decide
   have h1 : (if (v 1).val then 2 else 0) ≤ 2 := by cases (v 1).val <;> decide
   have h2 : (if (v 2).val then 4 else 0) ≤ 4 := by cases (v 2).val <;> decide
   have h3 : (if (v 3).val then 8 else 0) ≤ 8 := by cases (v 3).val <;> decide
   omega⟩

/-- Decode a 4-bit number `Fin 16` into `Fin 4 → GF2`. -/
def decode4 (x : Fin 16) : Fin 4 → GF2 :=
  fun i => ⟨(x.val >>> i.val) &&& 1 == 1⟩

theorem dot4_eq_fsum (x : Fin 16) (v : Fin 4 → GF2) :
    (fsum (fun i : Fin 4 => decode4 x i * v i)).val = gf2Dot4 x (encode4 v) := by
  have hf4 : ∀ f : Fin 4 → GF2, fsum f = f 0 + f 1 + f 2 + f 3 := by
    intro f; simp only [fsum, Fin.castSucc, Fin.last]; grind
  rw [hf4]
  have htab : ∀ (y : Fin 16) (b0 b1 b2 b3 : Bool),
      (decode4 y 0 * ⟨b0⟩ + decode4 y 1 * ⟨b1⟩ + decode4 y 2 * ⟨b2⟩ + decode4 y 3 * ⟨b3⟩).val =
      gf2Dot4 y ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) +
                 (if b2 then 4 else 0) + (if b3 then 8 else 0), by
                 cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ := by
    decide
  rcases v0 : v 0 with ⟨b0⟩; rcases v1 : v 1 with ⟨b1⟩
  rcases v2 : v 2 with ⟨b2⟩; rcases v3 : v 3 with ⟨b3⟩
  have henc : encode4 v = ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0), by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ := by
    unfold encode4; simp [v0, v1, v2, v3]
  rw [henc]
  exact htab x b0 b1 b2 b3

/-- Required rank `4 - v_x(a)` of the slice `M_a` of `T_4` for `a ∈ 𝔽₂⁴ \ {0}`. -/
def reqRankT4 (a : Fin 16) : Nat :=
  if a.val &&& 1 == 1 then 4
  else if a.val &&& 2 == 2 then 3
  else if a.val &&& 4 == 4 then 2
  else if a.val &&& 8 == 8 then 1
  else 0

/-- Hamming weight of `a` evaluated on a 7-tuple of functionals `L : Fin 7 → Fin 16`. -/
def activeCount7 (L : Fin 7 → Fin 16) (a : Fin 16) : Nat :=
  maskCount (fun l : Fin 7 => gf2Dot4 a (L l))

/-- Hamming weight of a 5-bit vector `Fin 32`. -/
def pop5 (x : Fin 32) : Nat :=
  ((x.val >>> 0) &&& 1) + ((x.val >>> 1) &&& 1) + ((x.val >>> 2) &&& 1) +
  ((x.val >>> 3) &&& 1) + ((x.val >>> 4) &&& 1)

/-- Bitwise XOR of 5-bit vectors in `Fin 32`. -/
def xor5 (x y : Fin 32) : Fin 32 := ⟨(x.val ^^^ y.val) % 32, Nat.mod_lt _ (by omega)⟩

/-- Bitwise inner product mod 2 on `Fin 32`. -/
def par5 (x y : Fin 32) : Bool :=
  let m := x.val &&& y.val
  xor (xor (xor ((m >>> 0) &&& 1 == 1) ((m >>> 1) &&& 1 == 1))
           (xor ((m >>> 2) &&& 1 == 1) ((m >>> 3) &&& 1 == 1)))
      ((m >>> 4) &&& 1 == 1)

private theorem xor5_lt (x y : Fin 32) : x.val ^^^ y.val < 32 := by revert x y; decide

private theorem xor5_val (x y : Fin 32) : (xor5 x y).val = x.val ^^^ y.val :=
  Nat.mod_eq_of_lt (xor5_lt x y)

private theorem xor5_zero_left (x : Fin 32) : xor5 0 x = x := by revert x; decide
private theorem xor5_zero_right (x : Fin 32) : xor5 x 0 = x := by revert x; decide
private theorem xor5_self (x : Fin 32) : xor5 x x = 0 := by revert x; decide

private theorem xor5_comm (x y : Fin 32) : xor5 x y = xor5 y x := by
  apply Fin.ext; rw [xor5_val, xor5_val, Nat.xor_comm]

private theorem xor5_assoc (x y z : Fin 32) : xor5 (xor5 x y) z = xor5 x (xor5 y z) := by
  apply Fin.ext; simp only [xor5_val, Nat.xor_assoc]

private theorem par5_comm (x y : Fin 32) : par5 x y = par5 y x := by revert x y; decide
private theorem par5_zero (x : Fin 32) : par5 x 0 = false := by revert x; decide

private def par2 (x y : Fin 4) : Bool :=
  let m := x.val &&& y.val
  xor ((m >>> 0) &&& 1 == 1) ((m >>> 1) &&& 1 == 1)

private def par3 (x y : Fin 8) : Bool :=
  let m := x.val &&& y.val
  xor (xor ((m >>> 0) &&& 1 == 1) ((m >>> 1) &&& 1 == 1)) ((m >>> 2) &&& 1 == 1)

private theorem par5_split (x y : Fin 32) :
    par5 x y = xor (par2 ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩ ⟨y.val % 4, Nat.mod_lt _ (by omega)⟩)
                   (par3 ⟨x.val / 4, by omega⟩ ⟨y.val / 4, by omega⟩) := by
  revert x y; decide

private theorem xor5_mod4 (y z : Fin 32) :
    (xor5 y z).val % 4 = (y.val % 4) ^^^ (z.val % 4) := by
  revert y z; decide

private theorem xor5_div4 (y z : Fin 32) :
    (xor5 y z).val / 4 = (y.val / 4) ^^^ (z.val / 4) := by
  revert y z; decide

private theorem par2_xor (a b c : Fin 4) :
    par2 a ⟨(b.val ^^^ c.val) % 4, Nat.mod_lt _ (by omega)⟩ = xor (par2 a b) (par2 a c) := by
  revert a b c; decide

private theorem par3_xor (a b c : Fin 8) :
    par3 a ⟨(b.val ^^^ c.val) % 8, Nat.mod_lt _ (by omega)⟩ = xor (par3 a b) (par3 a c) := by
  revert a b c; decide

private theorem par5_xor (x y z : Fin 32) : par5 x (xor5 y z) = xor (par5 x y) (par5 x z) := by
  rw [par5_split x (xor5 y z), par5_split x y, par5_split x z]
  have hlo : (⟨(xor5 y z).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      ⟨((y.val % 4) ^^^ (z.val % 4)) % 4, Nat.mod_lt _ (by omega)⟩ := by
    revert y z; decide
  have hhi : (⟨(xor5 y z).val / 4, by omega⟩ : Fin 8) =
      ⟨((y.val / 4) ^^^ (z.val / 4)) % 8, Nat.mod_lt _ (by omega)⟩ := by
    revert y z; decide
  rw [hlo, hhi]
  have hp2 := par2_xor ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩
                       ⟨y.val % 4, Nat.mod_lt _ (by omega)⟩
                       ⟨z.val % 4, Nat.mod_lt _ (by omega)⟩
  have hp3 := par3_xor ⟨x.val / 4, by omega⟩ ⟨y.val / 4, by omega⟩ ⟨z.val / 4, by omega⟩
  dsimp only at hp2 hp3
  rw [hp2, hp3]
  cases par2 ⟨x.val % 4, _⟩ ⟨y.val % 4, _⟩ <;> cases par2 ⟨x.val % 4, _⟩ ⟨z.val % 4, _⟩ <;>
  cases par3 ⟨x.val / 4, _⟩ ⟨y.val / 4, _⟩ <;> cases par3 ⟨x.val / 4, _⟩ ⟨z.val / 4, _⟩ <;> rfl

private def allFin32 : List (Fin 32) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

private theorem mem_allFin32 (x : Fin 32) : x ∈ allFin32 := by revert x; decide

private theorem hsize8_fast (q0 q1 : Fin 32) (h0 : q0 ≠ 0) (h1 : q1 ≠ 0) (hne : q0 ≠ q1) :
    (allFin32.filter (fun x => !par5 q0 x && !par5 q1 x)).length = 8 := by
  -- Proof via 4-term Walsh-Hadamard identity: `4 * 1_{!p0 ∧ !p1} = 1 + χ_{q0} + χ_{q1} + χ_{q0⊕q1}`!
  -- Each character sum over `allFin32` is `0` for nonzero masks (only 32 cases in `decide`!).
  let chi (q x : Fin 32) : Int := if par5 q x then -1 else 1
  let lsum (f : Fin 32 → Int) : Int := allFin32.foldl (fun acc x => acc + f x) 0
  have hchi0 : ∀ q : Fin 32, q ≠ 0 → lsum (chi q) = 0 := by decide
  have hchi_mul : ∀ (a b x : Fin 32), chi a x * chi b x = chi (xor5 a b) x := by
    intro a b x; dsimp only [chi]
    rw [par5_comm (xor5 a b) x, par5_xor, par5_comm x a, par5_comm x b]
    cases par5 a x <;> cases par5 b x <;> decide
  have hpoint : ∀ x : Fin 32,
      (if (!par5 q0 x && !par5 q1 x) then (4 : Int) else 0) =
      1 + chi q0 x + chi q1 x + chi (xor5 q0 q1) x := by
    intro x
    have hm := hchi_mul q0 q1 x
    dsimp only [chi] at hm ⊢
    cases h0x : par5 q0 x <;> cases h1x : par5 q1 x <;>
    cases h01 : par5 (xor5 q0 q1) x <;> simp [h0x, h1x, h01] at hm ⊢
  have hfold_add : ∀ (l : List (Fin 32)) (f g : Fin 32 → Int) (a b : Int),
      l.foldl (fun acc x => acc + (f x + g x)) (a + b) =
      l.foldl (fun acc x => acc + f x) a + l.foldl (fun acc x => acc + g x) b := by
    intro l; induction l with
    | nil => intros; rfl
    | cons x xs ih =>
      intro f g a b; simp only [List.foldl_cons]
      have : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
      rw [this]; exact ih f g (a + f x) (b + g x)
  have hlsum_add : ∀ (f g : Fin 32 → Int), lsum (fun x => f x + g x) = lsum f + lsum g := by
    intro f g; exact hfold_add allFin32 f g 0 0
  have hfilt : ∀ (l : List (Fin 32)) (p : Fin 32 → Bool) (a : Int),
      l.foldl (fun acc x => acc + (if p x then (4 : Int) else 0)) a =
      a + 4 * ((l.filter p).length : Int) := by
    intro l; induction l with
    | nil => intros; simp
    | cons x xs ih =>
      intro p a; simp only [List.foldl_cons, List.filter_cons]
      cases p x <;> simp [ih] <;> omega
  have hls1 : lsum (fun x => if (!par5 q0 x && !par5 q1 x) then (4 : Int) else 0) =
      4 * ((allFin32.filter (fun x => !par5 q0 x && !par5 q1 x)).length : Int) := by
    dsimp only [lsum]; rw [hfilt]; omega
  have hls2 : lsum (fun x => 1 + chi q0 x + chi q1 x + chi (xor5 q0 q1) x) = 32 := by
    rw [hlsum_add, hlsum_add, hlsum_add]
    have hconst : lsum (fun _ => (1 : Int)) = 32 := by decide
    have hq01_nz : xor5 q0 q1 ≠ 0 := by
      intro hz
      have : xor5 (xor5 q0 q1) q1 = xor5 0 q1 := congrArg (fun t => xor5 t q1) hz
      rw [xor5_assoc, xor5_self, xor5_zero_right, xor5_zero_left] at this
      exact hne this
    rw [hconst, hchi0 q0 h0, hchi0 q1 h1, hchi0 (xor5 q0 q1) hq01_nz]
    omega
  have hls3 : lsum (fun x => if (!par5 q0 x && !par5 q1 x) then (4 : Int) else 0) =
      lsum (fun x => 1 + chi q0 x + chi q1 x + chi (xor5 q0 q1) x) := by
    congr 1; funext x; exact hpoint x
  rw [hls1, hls2] at hls3
  omega

private def wt12Fin32 : List (Fin 32) :=
  [1, 2, 4, 8, 16, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

/-- Computable finder of 3 linearly independent nonzero vectors of weight `≤ 2`
    inside `S(A, B) = {x : Fin 32 | par5 A x = false ∧ par5 B x = false}`. -/
private def find3Ind (A B : Fin 32) : Fin 32 × Fin 32 × Fin 32 :=
  let cands := wt12Fin32.filter (fun x => !par5 A x && !par5 B x)
  match cands with
  | x1 :: x2 :: rest =>
    let x3 := (rest.find? (fun x => x != xor5 x1 x2)).getD 0
    (x1, x2, x3)
  | _ => (0, 0, 0)

private theorem find3Ind_spec : ∀ A B : Fin 32, A.val ≠ 0 → B.val ≠ 0 → (A.val &&& B.val) = 0 →
    let t := find3Ind A B
    let x1 := t.1; let x2 := t.2.1; let x3 := t.2.2
    x1.val ≠ 0 ∧ x2.val ≠ 0 ∧ x3.val ≠ 0 ∧
    par5 A x1 = false ∧ par5 B x1 = false ∧ pop5 x1 ≤ 2 ∧
    par5 A x2 = false ∧ par5 B x2 = false ∧ pop5 x2 ≤ 2 ∧
    par5 A x3 = false ∧ par5 B x3 = false ∧ pop5 x3 ≤ 2 ∧
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ xor5 x1 x2 ≠ x3 := by
  decide

private theorem maskCount7_eq (p : Fin 7 → Bool) :
    maskCount p =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
      (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
      (if p 6 then 1 else 0) := by
  simp only [maskCount, Fin.castSucc, Fin.last, Nat.zero_add]; rfl

private theorem maskCount_and_eq_sum : ∀ {n : Nat} (m p : Fin n → Bool),
    maskCount (fun i => m i && p i) =
    ((maskIndices m).map (fun i => if p i then 1 else 0)).sum
  | 0, _, _ => rfl
  | n + 1, m, p => by
    simp only [maskCount, maskIndices, List.map_append, List.map_map, List.sum_append]
    rw [maskCount_and_eq_sum (fun i : Fin n => m i.castSucc) (fun i : Fin n => p i.castSucc)]
    have hmap : ∀ (xs : List (Fin n)) (g : Fin (n + 1) → Nat),
        (xs.map (g ∘ Fin.castSucc)).sum = (xs.map (fun i => g i.castSucc)).sum := fun _ _ => rfl
    rw [hmap]
    have hlast : ∀ (a b : Bool),
        (if (a && b) = true then 1 else 0) =
        ((if a = true then [Fin.last n] else []).map (fun i => if p i = true then 1 else 0)).sum ∨ True :=
      fun _ _ => Or.inr trivial
    have htail : ∀ (a b : Bool) (c : Nat),
        (c + if (a && b) = true then 1 else 0) =
        c + ((if a = true then [b] else []).map (fun x => if x = true then 1 else 0)).sum := by
      intro a b c; cases a <;> cases b <;> simp
    have heq_list :
        ((if m (Fin.last n) = true then [Fin.last n] else []).map (fun i => if p i = true then 1 else 0)) =
        ((if m (Fin.last n) = true then [p (Fin.last n)] else []).map (fun x => if x = true then 1 else 0)) := by
      by_cases hm : m (Fin.last n) = true <;> simp [hm]
    rw [heq_list]
    exact htail (m (Fin.last n)) (p (Fin.last n)) _

private theorem dot4_split (a b : Fin 16) :
    gf2Dot4 a b = xor (par2 ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩)
                      (par2 ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩) := by
  revert a b; decide

private theorem dot4_lo_xor (x y : Fin 16) :
    (⟨((x.val ^^^ y.val) % 16) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
    ⟨((x.val % 4) ^^^ (y.val % 4)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  revert x y; decide

private theorem dot4_hi_xor (x y : Fin 16) :
    (⟨((x.val ^^^ y.val) % 16) / 4, by omega⟩ : Fin 4) =
    ⟨((x.val / 4) ^^^ (y.val / 4)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  revert x y; decide

private theorem par2_comm (a b : Fin 4) : par2 a b = par2 b a := by revert a b; decide

private theorem dot4_xor (x y z : Fin 16) :
    gf2Dot4 ⟨(x.val ^^^ y.val) % 16, Nat.mod_lt _ (by omega)⟩ z =
      xor (gf2Dot4 x z) (gf2Dot4 y z) := by
  rw [dot4_split, dot4_split x z, dot4_split y z, dot4_lo_xor x y, dot4_hi_xor x y]
  rw [par2_comm _ ⟨z.val % 4, _⟩, par2_comm _ ⟨z.val / 4, _⟩]
  have hp1 := par2_xor ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩
                       ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
                       ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩
  have hp2 := par2_xor ⟨z.val / 4, by omega⟩ ⟨x.val / 4, by omega⟩ ⟨y.val / 4, by omega⟩
  dsimp only at hp1 hp2
  rw [hp1, hp2]
  rw [par2_comm ⟨z.val % 4, _⟩, par2_comm ⟨z.val % 4, _⟩,
      par2_comm ⟨z.val / 4, _⟩, par2_comm ⟨z.val / 4, _⟩]
  cases par2 ⟨x.val % 4, _⟩ ⟨z.val % 4, _⟩ <;> cases par2 ⟨y.val % 4, _⟩ ⟨z.val % 4, _⟩ <;>
  cases par2 ⟨x.val / 4, _⟩ ⟨z.val / 4, _⟩ <;> cases par2 ⟨y.val / 4, _⟩ ⟨z.val / 4, _⟩ <;> rfl

private theorem t4_3bits_impossible (m0 m1 m2 : Fin 8) :
    let cnt (y : Fin 8) : Nat :=
      (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m0.val, by omega⟩ then 1 else 0) +
      (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m1.val, by omega⟩ then 1 else 0) +
      (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m2.val, by omega⟩ then 1 else 0)
    ¬ (cnt 1 ≥ 2 ∧ cnt 2 ≥ 1 ∧ cnt 3 ≥ 2 ∧ cnt 4 ≥ 1 ∧ cnt 5 ≥ 2 ∧ cnt 6 ≥ 1 ∧ cnt 7 ≥ 2) := by
  revert m0 m1 m2; decide

private theorem dot4_even_bmask (y : Fin 8) (z : Fin 16) :
    (gf2Dot4 1 z && gf2Dot4 ⟨2 * y.val, by omega⟩ z) =
    ((gf2Dot4 1 z && (z.val != 1)) && gf2Dot4 ⟨2 * y.val, by omega⟩ z) := by
  revert y z; decide

private theorem dot4_even_rmask (y : Fin 8) (z : Fin 16) :
    gf2Dot4 ⟨2 * y.val, by omega⟩ z = ((z.val != 1) && gf2Dot4 ⟨2 * y.val, by omega⟩ z) := by
  revert y z; decide

private theorem dot4_even_div2 (y : Fin 8) (z : Fin 16) :
    gf2Dot4 ⟨2 * y.val, by omega⟩ z = gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * (z.val / 2), by omega⟩ := by
  revert y z; decide

private theorem t4_single_le4 (m : Fin 8) :
    (if gf2Dot4 ⟨2 * (1 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (2 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (3 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (4 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (5 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (6 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) +
    (if gf2Dot4 ⟨2 * (7 : Fin 8).val, by decide⟩ ⟨2 * m.val, by omega⟩ then 1 else 0) ≤ 4 := by
  revert m; decide

private theorem dot4_split_a (a z : Fin 16) :
    (if gf2Dot4 a z then 1 else 0) =
    (if (z.val = 1 ∧ a.val % 2 = 1) then 1 else 0) +
    (if ((z.val != 1) && gf2Dot4 a z) then 1 else 0) := by
  revert a z; decide

private def allFin16 : List (Fin 16) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def lsumI {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem lsumI_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    lsumI l1 (fun i => lsumI l2 (fun j => f i j)) =
    lsumI l2 (fun j => lsumI l1 (fun i => f i j)) := by
  have hfold_add : ∀ {γ : Type} (l : List γ) (g h : γ → Int) (a b : Int),
      l.foldl (fun acc x => acc + (g x + h x)) (a + b) =
      l.foldl (fun acc x => acc + g x) a + l.foldl (fun acc x => acc + h x) b := by
    intro γ l; induction l with
    | nil => intros; rfl
    | cons x xs ih =>
      intro g h a b; simp only [List.foldl_cons]
      have : a + b + (g x + h x) = (a + g x) + (b + h x) := by omega
      rw [this]; exact ih g h (a + g x) (b + h x)
  have hfold_zero : ∀ {γ : Type} (l : List γ),
      l.foldl (fun acc (_ : γ) => acc + (0 : Int)) 0 = 0 := by
    intro γ l; induction l with
    | nil => rfl
    | cons _ xs ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
  have hshift : ∀ {γ : Type} (l : List γ) (g : γ → Int) (c : Int),
      l.foldl (fun acc y => acc + g y) c = c + l.foldl (fun acc y => acc + g y) 0 := by
    intro γ l; induction l with
    | nil => intros; simp
    | cons y ys ihy =>
      intro g c; simp only [List.foldl_cons, Int.zero_add]
      rw [ihy g (c + g y), ihy g (g y)]; omega
  unfold lsumI
  induction l1 with
  | nil => simp only [List.foldl_nil]; exact (hfold_zero l2).symm
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [hshift xs _ (l2.foldl (fun acc2 j => acc2 + f x j) 0), ih]
    have := hfold_add l2 (fun j => f x j) (fun j => xs.foldl (fun acc i => acc + f i j) 0) 0 0
    simp only [Int.add_zero] at this
    rw [← this]; congr 1; funext acc2 j
    rw [hshift xs (fun i => f i j) (f x j)]

private theorem hchar16_top (s t : Fin 16) :
    lsumI allFin16 (fun a => if gf2Dot4 t a == gf2Dot4 s a then (1 : Int) else -1) =
    if t = s then 16 else 0 := by
  revert s t; decide

private theorem hchar32_top (x : Fin 32) (b : Bool) :
    lsumI allFin32 (fun p => if par5 p x == b then (1 : Int) else -1) =
    if x = 0 then (if b = false then 32 else -32) else 0 := by
  revert x b; decide

private theorem dot4_zero_right (s : Fin 16) : gf2Dot4 s 0 = false := by
  revert s; decide

private theorem t4_pop5_cw (b0 b1 b2 b3 b4 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) =
    pop5 ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0), by
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩ := by
  revert b0 b1 b2 b3 b4; decide

private def unit5 : Fin 5 → Fin 32
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 16

private theorem pop5_unit5 (j : Fin 5) : pop5 (unit5 j) = 1 := by
  revert j; decide

private theorem sub_of_no_bad_bit (q0 q1 : Fin 32)
    (h : ∀ j : Fin 5, ¬ (par5 q0 (unit5 j) = false ∧ par5 q1 (unit5 j) = true)) :
    (q1.val &&& (31 ^^^ q0.val)) = 0 := by
  revert q0 q1 h; decide

private theorem list_eq_of_sub_nodup_len {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ z ∈ l1, z ∈ l2) (hlen : l1.length = l2.length) :
    ∀ z ∈ l2, z ∈ l1 := by
  intro z hz
  by_contra hnotin
  have hsub' : ∀ y ∈ z :: l1, y ∈ l2 := by
    intro y hy; simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact hz
    · exact hsub y hy'
  have hnd' : (z :: l1).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd⟩
  have hcard : ∀ (a b : List α), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intros; exact Nat.zero_le _
    | cons w ws ihw =>
      intro b hndw hsw
      have hw_in : w ∈ b := hsw w (by simp)
      have hnd_ws : ws.Nodup := (List.nodup_cons.mp hndw).2
      have hw_not_ws : w ∉ ws := (List.nodup_cons.mp hndw).1
      have hws_in : ∀ y ∈ ws, y ∈ b.erase w := by
        intro y hy
        have hne : y ≠ w := fun heq => hw_not_ws (heq ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsw y (by simp [hy]))
      have h1 := ihw (b.erase w) hnd_ws hws_in
      have h2 : (b.erase w).length + 1 = b.length := by
        rw [List.length_erase_of_mem hw_in]
        have : 0 < b.length := List.length_pos_of_mem hw_in
        omega
      simp only [List.length_cons]; omega
  have hle := hcard (z :: l1) l2 hnd' hsub'
  simp only [List.length_cons] at hle; omega

private theorem C1list_nodup (v1 v2 v3 : Fin 32)
    (hpop_eq_all :
      pop5 v1 ≥ 1 ∧ pop5 v2 ≥ 1 ∧ pop5 v3 ≥ 1 ∧
      pop5 (xor5 v1 v2) ≥ 1 ∧ pop5 (xor5 v1 v3) ≥ 1 ∧ pop5 (xor5 v2 v3) ≥ 1 ∧
      pop5 (xor5 v1 (xor5 v2 v3)) ≥ 1) :
    ([0, v1, v2, v3, xor5 v1 v2, xor5 v1 v3, xor5 v2 v3, xor5 v1 (xor5 v2 v3)] : List (Fin 32)).Nodup := by
  have hpop0 : pop5 0 = 0 := rfl
  have hne_of_xor : ∀ a b : Fin 32, pop5 (xor5 a b) ≥ 1 → a ≠ b := by
    intro a b hp hab; subst hab; rw [xor5_self, hpop0] at hp; omega
  have hx0 : ∀ a : Fin 32, pop5 a ≥ 1 → (0 : Fin 32) ≠ a := by
    intro a hp h; rw [← h, hpop0] at hp; omega
  have h1 : xor5 v2 (xor5 v1 (xor5 v2 v3)) = xor5 v1 v3 := by
    rw [xor5_comm v2 (xor5 v1 (xor5 v2 v3)), xor5_assoc v1 (xor5 v2 v3) v2,
        xor5_comm (xor5 v2 v3) v2, ← xor5_assoc v2 v2 v3, xor5_self, xor5_zero_left]
  have h2 : xor5 v3 (xor5 v1 (xor5 v2 v3)) = xor5 v1 v2 := by
    rw [xor5_comm v3 (xor5 v1 (xor5 v2 v3)), xor5_assoc v1 (xor5 v2 v3) v3,
        xor5_assoc v2 v3 v3, xor5_self, xor5_zero_right]
  have h3 : xor5 (xor5 v1 v2) (xor5 v1 v3) = xor5 v2 v3 := by
    rw [xor5_assoc v1 v2 (xor5 v1 v3), ← xor5_assoc v2 v1 v3, xor5_comm v2 v1,
        xor5_assoc v1 v2 v3, ← xor5_assoc v1 v1 (xor5 v2 v3), xor5_self, xor5_zero_left]
  have h4 : xor5 (xor5 v1 v2) (xor5 v1 (xor5 v2 v3)) = v3 := by
    rw [xor5_assoc v1 v2 (xor5 v1 (xor5 v2 v3)), h1, ← xor5_assoc v1 v1 v3, xor5_self, xor5_zero_left]
  have h5 : xor5 (xor5 v1 v3) (xor5 v1 (xor5 v2 v3)) = v2 := by
    rw [xor5_assoc v1 v3 (xor5 v1 (xor5 v2 v3)), h2, ← xor5_assoc v1 v1 v2, xor5_self, xor5_zero_left]
  have h6 : xor5 (xor5 v2 v3) (xor5 v1 (xor5 v2 v3)) = v1 := by
    rw [xor5_comm (xor5 v2 v3) (xor5 v1 (xor5 v2 v3)), xor5_assoc v1 (xor5 v2 v3) (xor5 v2 v3),
        xor5_self, xor5_zero_right]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
             List.nodup_nil, not_or, not_false_eq_true, and_true]
  refine ⟨⟨hx0 _ hpop_eq_all.1, hx0 _ hpop_eq_all.2.1, hx0 _ hpop_eq_all.2.2.1,
           hx0 _ hpop_eq_all.2.2.2.1, hx0 _ hpop_eq_all.2.2.2.2.1,
           hx0 _ hpop_eq_all.2.2.2.2.2.1, hx0 _ hpop_eq_all.2.2.2.2.2.2⟩,
          ⟨hne_of_xor _ _ hpop_eq_all.2.2.2.1, hne_of_xor _ _ hpop_eq_all.2.2.2.2.1,
           hne_of_xor _ _ (by rw [← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.1),
           hne_of_xor _ _ (by rw [← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.2.1),
           hne_of_xor _ _ hpop_eq_all.2.2.2.2.2.2,
           hne_of_xor _ _ (by rw [← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.2.2.2.2.1)⟩,
          ⟨hne_of_xor _ _ hpop_eq_all.2.2.2.2.2.1,
           hne_of_xor _ _ (by rw [xor5_comm v1 v2, ← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.1),
           hne_of_xor _ _ (by rw [xor5_comm v2 (xor5 v1 v3), xor5_assoc, xor5_comm v3 v2]; exact hpop_eq_all.2.2.2.2.2.2),
           hne_of_xor _ _ (by rw [← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.2.1),
           hne_of_xor _ _ (by rw [h1]; exact hpop_eq_all.2.2.2.2.1)⟩,
          ⟨hne_of_xor _ _ (by rw [xor5_comm v3 (xor5 v1 v2), xor5_assoc]; exact hpop_eq_all.2.2.2.2.2.2),
           hne_of_xor _ _ (by rw [xor5_comm v1 v3, ← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.1),
           hne_of_xor _ _ (by rw [xor5_comm v2 v3, ← xor5_assoc, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.1),
           hne_of_xor _ _ (by rw [h2]; exact hpop_eq_all.2.2.2.1)⟩,
          ⟨hne_of_xor _ _ (by rw [h3]; exact hpop_eq_all.2.2.2.2.2.1),
           hne_of_xor _ _ (by rw [xor5_assoc, ← xor5_assoc v2 v2 v3, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.2.2.2.1),
           hne_of_xor _ _ (by rw [h4]; exact hpop_eq_all.2.2.1)⟩,
          ⟨hne_of_xor _ _ (by rw [xor5_assoc, xor5_comm v2 v3, ← xor5_assoc v3 v3 v2, xor5_self, xor5_zero_left]; exact hpop_eq_all.2.2.2.1),
           hne_of_xor _ _ (by rw [h5]; exact hpop_eq_all.2.1)⟩,
          hne_of_xor _ _ (by rw [h6]; exact hpop_eq_all.1)⟩

/-- Standalone `k₀ = 2` coding contradiction in `𝔽₂⁵`:
    No 4-tuple `(u', v1, v2, v3) ∈ (𝔽₂⁵)^4` can simultaneously have `w(u' + C₁) ≥ 2` and
    nested `T₃` weights `(3, 2, 1)` on `C₁ ⊃ C₂ ⊃ C₃`. -/
private theorem T4_k0_eq2_core (u' v1 v2 v3 : Fin 32)
    (hC1_bound :
      pop5 v3 ≥ 1 ∧ pop5 v2 ≥ 2 ∧ pop5 (xor5 v2 v3) ≥ 2 ∧
      pop5 v1 ≥ 3 ∧ pop5 (xor5 v1 v2) ≥ 3 ∧ pop5 (xor5 v1 v3) ≥ 3 ∧ pop5 (xor5 v1 (xor5 v2 v3)) ≥ 3 ∧
      pop5 u' ≥ 2 ∧ pop5 (xor5 u' v1) ≥ 2 ∧ pop5 (xor5 u' v2) ≥ 2 ∧ pop5 (xor5 u' v3) ≥ 2 ∧
      pop5 (xor5 u' (xor5 v1 v2)) ≥ 2 ∧ pop5 (xor5 u' (xor5 v1 v3)) ≥ 2 ∧
      pop5 (xor5 u' (xor5 v2 v3)) ≥ 2 ∧ pop5 (xor5 u' (xor5 v1 (xor5 v2 v3))) ≥ 2) :
    False := by
  have hpop_eq_all :
      pop5 v1 ≥ 1 ∧ pop5 v2 ≥ 1 ∧ pop5 v3 ≥ 1 ∧
      pop5 (xor5 v1 v2) ≥ 1 ∧ pop5 (xor5 v1 v3) ≥ 1 ∧ pop5 (xor5 v2 v3) ≥ 1 ∧
      pop5 (xor5 v1 (xor5 v2 v3)) ≥ 1 := by omega
  have hdual_exists : ∃ A B : Fin 32,
      A.val ≠ 0 ∧ B.val ≠ 0 ∧ (A.val &&& B.val) = 0 ∧
      par5 A v1 = false ∧ par5 A v2 = false ∧ par5 A v3 = false ∧
      par5 B v1 = false ∧ par5 B v2 = false ∧ par5 B v3 = false := by
    let syn (p : Fin 32) : Fin 16 :=
      ⟨(if par5 p u' then 1 else 0) + (if par5 p v1 then 2 else 0) +
       (if par5 p v2 then 4 else 0) + (if par5 p v3 then 8 else 0), by
       cases par5 p u' <;> cases par5 p v1 <;> cases par5 p v2 <;> cases par5 p v3 <;> decide⟩
    have hpar_xor := par5_xor
    have hpar_comm := par5_comm
    have hpar_zero := par5_zero
    let lin (a : Fin 16) : Fin 32 :=
      xor5 (if a.val &&& 1 == 1 then u' else 0)
           (xor5 (if a.val &&& 2 == 2 then v1 else 0)
                 (xor5 (if a.val &&& 4 == 4 then v2 else 0)
                       (if a.val &&& 8 == 8 then v3 else 0)))
    have hlin_nz : ∀ a : Fin 16, a.val ≠ 0 → lin a ≠ 0 := by
      intro ⟨av, hav⟩ hne
      dsimp only at hne
      have hpop_pos : pop5 (lin ⟨av, hav⟩) ≥ 1 := by
        have hlin_case : ∀ (k : Nat) (hk : k < 16) (b0 b1 b2 b3 : Bool),
            (k &&& 1 == 1) = b0 → (k &&& 2 == 2) = b1 →
            (k &&& 4 == 4) = b2 → (k &&& 8 == 8) = b3 →
            lin ⟨k, hk⟩ = xor5 (cond b0 u' 0)
                               (xor5 (cond b1 v1 0)
                                     (xor5 (cond b2 v2 0)
                                           (cond b3 v3 0))) := by
          intro k hk b0 b1 b2 b3 h0 h1 h2 h3
          dsimp only [lin]; rw [h0, h1, h2, h3]
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
        have hcases : av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 ∨ av = 6 ∨ av = 7 ∨
            av = 8 ∨ av = 9 ∨ av = 10 ∨ av = 11 ∨ av = 12 ∨ av = 13 ∨ av = 14 ∨ av = 15 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hlin_case 1 hav true false false false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_right, xor5_zero_right]; omega
        · rw [hlin_case 2 hav false true false false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_right, xor5_zero_left]; omega
        · rw [hlin_case 3 hav true true false false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_right]; omega
        · rw [hlin_case 4 hav false false true false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_left, xor5_zero_left]; omega
        · rw [hlin_case 5 hav true false true false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_left]; omega
        · rw [hlin_case 6 hav false true true false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right, xor5_zero_left]; omega
        · rw [hlin_case 7 hav true true true false (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_right]; omega
        · rw [hlin_case 8 hav false false false true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left, xor5_zero_left, xor5_zero_left]; omega
        · rw [hlin_case 9 hav true false false true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left, xor5_zero_left]; omega
        · rw [hlin_case 10 hav false true false true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left, xor5_zero_left]; omega
        · rw [hlin_case 11 hav true true false true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left]; omega
        · rw [hlin_case 12 hav false false true true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left, xor5_zero_left]; omega
        · rw [hlin_case 13 hav true false true true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left]; omega
        · rw [hlin_case 14 hav false true true true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; rw [xor5_zero_left]; omega
        · rw [hlin_case 15 hav true true true true (by decide) (by decide) (by decide) (by decide)]
          dsimp only [cond]; omega
      intro h0; rw [h0] at hpop_pos; exact absurd hpop_pos (by decide)
    have hpar_lin : ∀ (p : Fin 32) (a : Fin 16), par5 p (lin a) = gf2Dot4 (syn p) a := by
      intro p a
      simp only [lin, hpar_xor]
      have hstep_bool : ∀ (c0 c1 c2 c3 b0 b1 b2 b3 : Bool),
          xor (if b0 then c0 else false)
              (xor (if b1 then c1 else false)
                   (xor (if b2 then c2 else false)
                        (if b3 then c3 else false))) =
          gf2Dot4 ⟨(if c0 then 1 else 0) + (if c1 then 2 else 0) +
                   (if c2 then 4 else 0) + (if c3 then 8 else 0), by
                   cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide⟩
                  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) +
                   (if b2 then 4 else 0) + (if b3 then 8 else 0), by
                   cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ := by
        decide
      have hstep : ∀ (b0 b1 b2 b3 : Bool),
          xor (if b0 then par5 p u' else false)
              (xor (if b1 then par5 p v1 else false)
                   (xor (if b2 then par5 p v2 else false)
                        (if b3 then par5 p v3 else false))) =
          gf2Dot4 (syn p) ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) +
                           (if b2 then 4 else 0) + (if b3 then 8 else 0), by
                           cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ :=
        fun b0 b1 b2 b3 => hstep_bool (par5 p u') (par5 p v1) (par5 p v2) (par5 p v3) b0 b1 b2 b3
      have ha_eq : a = ⟨(if a.val &&& 1 == 1 then 1 else 0) +
                        (if a.val &&& 2 == 2 then 2 else 0) +
                        (if a.val &&& 4 == 4 then 4 else 0) +
                        (if a.val &&& 8 == 8 then 8 else 0), by
                        cases (a.val &&& 1 == 1) <;> cases (a.val &&& 2 == 2) <;>
                        cases (a.val &&& 4 == 4) <;> cases (a.val &&& 8 == 8) <;> decide⟩ := by
        revert a; decide
      have hcon : (if a.val &&& 1 == 1 then par5 p u' else false) =
          par5 p (if a.val &&& 1 == 1 then u' else 0) := by cases (a.val &&& 1 == 1) <;> simp [hpar_zero]
      have hcon1 : (if a.val &&& 2 == 2 then par5 p v1 else false) =
          par5 p (if a.val &&& 2 == 2 then v1 else 0) := by cases (a.val &&& 2 == 2) <;> simp [hpar_zero]
      have hcon2 : (if a.val &&& 4 == 4 then par5 p v2 else false) =
          par5 p (if a.val &&& 4 == 4 then v2 else 0) := by cases (a.val &&& 4 == 4) <;> simp [hpar_zero]
      have hcon3 : (if a.val &&& 8 == 8 then par5 p v3 else false) =
          par5 p (if a.val &&& 8 == 8 then v3 else 0) := by cases (a.val &&& 8 == 8) <;> simp [hpar_zero]
      rw [← hcon, ← hcon1, ← hcon2, ← hcon3, hstep, ← ha_eq]
    have hcount_syn : ∀ s : Fin 16,
        lsumI allFin32 (fun p => if syn p = s then (16 : Int) else 0) = 32 := by
      intro s
      have h1 : lsumI allFin32 (fun p => if syn p = s then (16 : Int) else 0) =
          lsumI allFin32 (fun p =>
            lsumI allFin16 (fun a => if gf2Dot4 (syn p) a == gf2Dot4 s a then (1 : Int) else -1)) := by
        congr 1; funext p; exact (hchar16_top s (syn p)).symm
      rw [h1, lsumI_swap]
      have h2 : lsumI allFin16 (fun a =>
          lsumI allFin32 (fun p => if gf2Dot4 (syn p) a == gf2Dot4 s a then (1 : Int) else -1)) =
          lsumI allFin16 (fun a => if a = 0 then (32 : Int) else 0) := by
        congr 1; funext a
        have heq : (fun p : Fin 32 => if gf2Dot4 (syn p) a == gf2Dot4 s a then (1 : Int) else -1) =
            (fun p : Fin 32 => if par5 p (lin a) == gf2Dot4 s a then (1 : Int) else -1) := by
          funext p; rw [hpar_lin p a]
        rw [heq, hchar32_top (lin a) (gf2Dot4 s a)]
        by_cases ha : a = 0
        · subst ha
          have hl0 : lin 0 = 0 := by change xor5 0 (xor5 0 (xor5 0 0)) = 0; rw [xor5_zero_right, xor5_zero_right, xor5_zero_right]
          simp [hl0, dot4_zero_right]
        · have hnz : lin a ≠ 0 := hlin_nz a (fun h => ha (Fin.ext h))
          simp [ha, hnz]
      have h32 : lsumI allFin16 (fun a => if a = 0 then (32 : Int) else 0) = 32 := by decide
      rw [h2, h32]
    have hp0_ex : ∃ p0 : Fin 32, p0 ≠ 0 ∧ syn p0 = 0 := by
      by_contra hno
      have honly : ∀ p : Fin 32, (if syn p = 0 then (16 : Int) else 0) =
          (if p = 0 then (16 : Int) else 0) := by
        intro p
        by_cases hp : p = 0
        · subst hp
          have : syn 0 = 0 := by simp only [syn, hpar_comm 0, hpar_zero]; rfl
          simp [this]
        · have hne : syn p ≠ 0 := fun hs => hno ⟨p, hp, hs⟩
          simp [hp, hne]
      have hc := hcount_syn 0
      have heq : lsumI allFin32 (fun p => if syn p = 0 then (16 : Int) else 0) =
          lsumI allFin32 (fun p => if p = 0 then (16 : Int) else 0) := by
        congr 1; funext p; exact honly p
      rw [heq] at hc
      have h16 : lsumI allFin32 (fun p => if p = 0 then (16 : Int) else 0) = 16 := by decide
      omega
    have hp1_ex : ∃ p1 : Fin 32, syn p1 = 1 := by
      by_contra hno
      have hall0 : ∀ p : Fin 32, (if syn p = 1 then (16 : Int) else 0) = 0 := by
        intro p; have hne : syn p ≠ 1 := fun hs => hno ⟨p, hs⟩; simp [hne]
      have hc := hcount_syn 1
      have heq : lsumI allFin32 (fun p => if syn p = 1 then (16 : Int) else 0) =
          lsumI allFin32 (fun _ => (0 : Int)) := by
        congr 1; funext p; exact hall0 p
      rw [heq] at hc
      have h0 : lsumI allFin32 (fun _ => (0 : Int)) = 0 := by decide
      omega
    rcases hp0_ex with ⟨p0, hp0_nz, hp0_syn⟩
    rcases hp1_ex with ⟨p1, hp1_syn⟩
    have hp0_bits : par5 p0 u' = false ∧ par5 p0 v1 = false ∧ par5 p0 v2 = false ∧ par5 p0 v3 = false := by
      have hv := congrArg Fin.val hp0_syn
      dsimp only [syn] at hv
      cases h0 : par5 p0 u' <;> cases h1 : par5 p0 v1 <;>
      cases h2 : par5 p0 v2 <;> cases h3 : par5 p0 v3 <;>
      simp only [h0, h1, h2, h3] at hv
      all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact absurd hv (by decide)
    have hp1_bits : par5 p1 u' = true ∧ par5 p1 v1 = false ∧ par5 p1 v2 = false ∧ par5 p1 v3 = false := by
      have hv := congrArg Fin.val hp1_syn
      dsimp only [syn] at hv
      cases h0 : par5 p1 u' <;> cases h1 : par5 p1 v1 <;>
      cases h2 : par5 p1 v2 <;> cases h3 : par5 p1 v3 <;>
      simp only [h0, h1, h2, h3] at hv
      all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact absurd hv (by decide)
    have hmem_C1 : ∀ x : Fin 32, par5 p0 x = false → par5 p1 x = false →
        x = 0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨
        x = xor5 v1 v2 ∨ x = xor5 v1 v3 ∨ x = xor5 v2 v3 ∨ x = xor5 v1 (xor5 v2 v3) := by
      have hp1_nz : p1 ≠ 0 := by intro h; rw [h, hpar_comm, hpar_zero] at hp1_bits; simp at hp1_bits
      have hp01_ne : p0 ≠ p1 := by intro h; rw [h] at hp0_bits; simp [hp1_bits.1] at hp0_bits
      let ker := allFin32.filter (fun x => !par5 p0 x && !par5 p1 x)
      have hker_len : ker.length = 8 := hsize8_fast p0 p1 hp0_nz hp1_nz hp01_ne
      let C1list : List (Fin 32) :=
        [0, v1, v2, v3, xor5 v1 v2, xor5 v1 v3, xor5 v2 v3, xor5 v1 (xor5 v2 v3)]
      have hsub_ker : ∀ y ∈ C1list, y ∈ ker := by
        intro y hy
        simp only [ker, List.mem_filter, mem_allFin32, true_and, Bool.and_eq_true, Bool.not_eq_true']
        simp only [C1list, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpar_zero p0, hpar_zero p1⟩
        · exact ⟨hp0_bits.2.1, hp1_bits.2.1⟩
        · exact ⟨hp0_bits.2.2.1, hp1_bits.2.2.1⟩
        · exact ⟨hp0_bits.2.2.2, hp1_bits.2.2.2⟩
        · rw [hpar_xor, hpar_xor]; simp [hp0_bits, hp1_bits]
        · rw [hpar_xor, hpar_xor]; simp [hp0_bits, hp1_bits]
        · rw [hpar_xor, hpar_xor]; simp [hp0_bits, hp1_bits]
        · rw [hpar_xor, hpar_xor, hpar_xor, hpar_xor]; simp [hp0_bits, hp1_bits]
      intro x hx0 hx1
      have hxin : x ∈ ker := by simp only [ker, List.mem_filter, mem_allFin32, true_and, hx0, hx1]; rfl
      have hmem := list_eq_of_sub_nodup_len C1list ker (C1list_nodup v1 v2 v3 hpop_eq_all) hsub_ker (by simp [C1list, hker_len]) x hxin
      simp only [C1list, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem
    have hno_bad_bit : ∀ j : Fin 5, ¬ (par5 p0 (unit5 j) = false ∧ par5 p1 (unit5 j) = true) := by
      intro j ⟨h0, h1⟩
      let x := xor5 u' (unit5 j)
      have hx0 : par5 p0 x = false := by rw [hpar_xor, hp0_bits.1, h0]; rfl
      have hx1 : par5 p1 x = false := by rw [hpar_xor, hp1_bits.1, h1]; rfl
      have hxin := hmem_C1 x hx0 hx1
      have hej_eq : unit5 j = xor5 u' x := by dsimp only [x]; rw [← xor5_assoc, xor5_self, xor5_zero_left]
      have hej_pop : pop5 (unit5 j) = 1 := pop5_unit5 j
      rw [hej_eq] at hej_pop
      rcases hxin with h | h | h | h | h | h | h | h
      · rw [h, xor5_zero_right] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
      · rw [h] at hej_pop; omega
    have hp1_sub_p0 : (p1.val &&& (31 ^^^ p0.val)) = 0 := sub_of_no_bad_bit p0 p1 hno_bad_bit
    refine ⟨p1, xor5 p0 p1, ?_, ?_, ?_, hp1_bits.2.1, hp1_bits.2.2.1, hp1_bits.2.2.2, ?_, ?_, ?_⟩
    · intro h; have hp1_0 : p1 = 0 := Fin.ext h
      rw [hp1_0, hpar_comm, hpar_zero] at hp1_bits; simp at hp1_bits
    · intro h
      have hne : p0 ≠ p1 := by intro heq; rw [heq] at hp0_bits; simp [hp1_bits.1] at hp0_bits
      have : ∀ a b : Fin 32, (xor5 a b).val = 0 → a = b := by decide
      exact hne (this p0 p1 h)
    · have : ∀ q0 q1 : Fin 32, (q1.val &&& (31 ^^^ q0.val)) = 0 → (q1.val &&& (xor5 q0 q1).val) = 0 := by decide
      exact this p0 p1 hp1_sub_p0
    · rw [hpar_comm, hpar_xor, hpar_comm v1 p0, hpar_comm v1 p1, hp0_bits.2.1, hp1_bits.2.1]; rfl
    · rw [hpar_comm, hpar_xor, hpar_comm v2 p0, hpar_comm v2 p1, hp0_bits.2.2.1, hp1_bits.2.2.1]; rfl
    · rw [hpar_comm, hpar_xor, hpar_comm v3 p0, hpar_comm v3 p1, hp0_bits.2.2.2, hp1_bits.2.2.2]; rfl
  rcases hdual_exists with ⟨A, B, hAnz, hBnz, hABdisj, hAv1, hAv2, hAv3, hBv1, hBv2, hBv3⟩
  have hAB_no_cover : ∀ A B : Fin 32, A.val ≠ 0 → B.val ≠ 0 → (A.val &&& B.val) = 0 →
      ∀ w2 w3 : Fin 32,
        (∃ x : Fin 32, x.val ≠ 0 ∧ par5 A x = false ∧ par5 B x = false ∧ pop5 x ≤ 2 ∧
          x ≠ w2 ∧ x ≠ w3 ∧ x ≠ xor5 w2 w3) := by
    intro A B hA hB hAB w2 w3
    have h3ind := find3Ind_spec A B hA hB hAB
    dsimp only at h3ind
    let x1 := (find3Ind A B).1; let x2 := (find3Ind A B).2.1; let x3 := (find3Ind A B).2.2
    rcases h3ind with ⟨hx1, hx2, hx3, ha1, hb1, hp1, ha2, hb2, hp2, ha3, hb3, hp3, h12, h13, h23, hxor⟩
    by_cases c1 : x1 ≠ w2 ∧ x1 ≠ w3 ∧ x1 ≠ xor5 w2 w3
    · exact ⟨x1, hx1, ha1, hb1, hp1, c1⟩
    · by_cases c2 : x2 ≠ w2 ∧ x2 ≠ w3 ∧ x2 ≠ xor5 w2 w3
      · exact ⟨x2, hx2, ha2, hb2, hp2, c2⟩
      · by_cases c3 : x3 ≠ w2 ∧ x3 ≠ w3 ∧ x3 ≠ xor5 w2 w3
        · exact ⟨x3, hx3, ha3, hb3, hp3, c3⟩
        · exfalso
          have hxor_trip : ∀ a b c u v : Fin 32,
              a ≠ b → a ≠ c → b ≠ c →
              (a = u ∨ a = v ∨ a = xor5 u v) →
              (b = u ∨ b = v ∨ b = xor5 u v) →
              (c = u ∨ c = v ∨ c = xor5 u v) →
              xor5 a b = c := by
            intro a b c u v hab hac hbc ha hb hc
            have hxa : ∀ p q : Fin 32, xor5 (xor5 p q) p = q := by
              intro p q; rw [xor5_comm p q, xor5_assoc, xor5_self, xor5_zero_right]
            have hxb : ∀ p q : Fin 32, xor5 (xor5 p q) q = p := by
              intro p q; rw [xor5_assoc, xor5_self, xor5_zero_right]
            have hxc : ∀ p q : Fin 32, xor5 p (xor5 p q) = q := by
              intro p q; rw [← xor5_assoc, xor5_self, xor5_zero_left]
            have hxd : ∀ p q : Fin 32, xor5 q (xor5 p q) = p := by
              intro p q; rw [xor5_comm p q, ← xor5_assoc, xor5_self, xor5_zero_left]
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
            all_goals first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
                            | rfl | exact hxa _ _ | exact hxb _ _ | exact hxc _ _ | exact hxd _ _ | exact xor5_comm _ _
          have p1 : x1 = w2 ∨ x1 = w3 ∨ x1 = xor5 w2 w3 := by
            by_cases h : x1 = w2; · exact Or.inl h
            · by_cases h' : x1 = w3; · exact Or.inr (Or.inl h')
              · by_cases h'' : x1 = xor5 w2 w3; · exact Or.inr (Or.inr h'')
                · exact absurd ⟨h, h', h''⟩ c1
          have p2 : x2 = w2 ∨ x2 = w3 ∨ x2 = xor5 w2 w3 := by
            by_cases h : x2 = w2; · exact Or.inl h
            · by_cases h' : x2 = w3; · exact Or.inr (Or.inl h')
              · by_cases h'' : x2 = xor5 w2 w3; · exact Or.inr (Or.inr h'')
                · exact absurd ⟨h, h', h''⟩ c2
          have p3 : x3 = w2 ∨ x3 = w3 ∨ x3 = xor5 w2 w3 := by
            by_cases h : x3 = w2; · exact Or.inl h
            · by_cases h' : x3 = w3; · exact Or.inr (Or.inl h')
              · by_cases h'' : x3 = xor5 w2 w3; · exact Or.inr (Or.inr h'')
                · exact absurd ⟨h, h', h''⟩ c3
          exact hxor (hxor_trip x1 x2 x3 w2 w3 h12 h13 h23 p1 p2 p3)
  rcases hAB_no_cover A B hAnz hBnz hABdisj v2 v3 with ⟨x, hxnz, hAx, hBx, hpopx, hnv2, hnv3, hnv23⟩
  have hAB_ne : A ≠ B := by
    intro h; subst h
    have : ∀ q : Fin 32, (q.val &&& q.val) = 0 → q.val = 0 := by decide
    exact hAnz (this A hABdisj)
  have hAnz' : A ≠ 0 := fun h => hAnz (congrArg Fin.val h)
  have hBnz' : B ≠ 0 := fun h => hBnz (congrArg Fin.val h)
  let ker := allFin32.filter (fun y => !par5 A y && !par5 B y)
  have hker_len : ker.length = 8 := hsize8_fast A B hAnz' hBnz' hAB_ne
  let C1list : List (Fin 32) :=
    [0, v1, v2, v3, xor5 v1 v2, xor5 v1 v3, xor5 v2 v3, xor5 v1 (xor5 v2 v3)]
  have hsub_ker : ∀ y ∈ C1list, y ∈ ker := by
    intro y hy
    simp only [ker, List.mem_filter, mem_allFin32, true_and, Bool.and_eq_true, Bool.not_eq_true']
    simp only [C1list, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨par5_zero A, par5_zero B⟩
    · exact ⟨hAv1, hBv1⟩
    · exact ⟨hAv2, hBv2⟩
    · exact ⟨hAv3, hBv3⟩
    · rw [par5_xor, par5_xor]; simp [hAv1, hAv2, hBv1, hBv2]
    · rw [par5_xor, par5_xor]; simp [hAv1, hAv3, hBv1, hBv3]
    · rw [par5_xor, par5_xor]; simp [hAv2, hAv3, hBv2, hBv3]
    · rw [par5_xor, par5_xor, par5_xor, par5_xor]; simp [hAv1, hAv2, hAv3, hBv1, hBv2, hBv3]
  have hx_in_ker : x ∈ ker := by simp only [ker, List.mem_filter, mem_allFin32, true_and, hAx, hBx]; rfl
  have hx_in_C1 := list_eq_of_sub_nodup_len C1list ker (C1list_nodup v1 v2 v3 hpop_eq_all) hsub_ker (by simp [C1list, hker_len]) x hx_in_ker
  simp only [C1list, List.mem_cons, List.not_mem_nil, or_false] at hx_in_C1
  rcases hx_in_C1 with h | h | h | h | h | h | h | h
  · exact hxnz (congrArg Fin.val h)
  · rw [h] at hpopx; omega
  · exact hnv2 h
  · exact hnv3 h
  · rw [h] at hpopx; omega
  · rw [h] at hpopx; omega
  · exact hnv23 h
  · rw [h] at hpopx; omega

/-- Structural Coding Lemma (proved by our 12-line linear-coding kernel proof):
    NO 7 functionals `L₀, ..., L₆ ∈ (𝔽₂⁴)*` satisfy `activeCount7 L a ≥ reqRankT4 a`
    for all `a ∈ 𝔽₂⁴ \ {0}`. -/
theorem no_seven_functionals_for_T4 (L : Fin 7 → Fin 16) :
    ∃ a : Fin 16, a.val ≠ 0 ∧ activeCount7 L a < reqRankT4 a := by
  -- Helper: weight of a codeword `c(a) ∈ GF2^7` is `activeCount7 L a`.
  -- Let `k0 = #{l : L l = 1}` (indices where L l = a₀, i.e. 0 on C₁ = {a₀ = 0}, 1 on C₀ = {a₀ = 1}).
  -- First reduce to showing we cannot have `∀ a ≠ 0, activeCount7 L a ≥ reqRankT4 a`.
  by_contra hall
  have hge : ∀ a : Fin 16, a.val ≠ 0 → reqRankT4 a ≤ activeCount7 L a := by
    intro a ha
    by_contra hlt
    exact hall ⟨a, ha, by omega⟩
  -- Define `wt a := activeCount7 L a` and `w_bit l a := if gf2Dot4 a (L l) then 1 else 0`.
  have hwt_expand : ∀ a : Fin 16, activeCount7 L a =
      (if gf2Dot4 a (L 0) then 1 else 0) + (if gf2Dot4 a (L 1) then 1 else 0) +
      (if gf2Dot4 a (L 2) then 1 else 0) + (if gf2Dot4 a (L 3) then 1 else 0) +
      (if gf2Dot4 a (L 4) then 1 else 0) + (if gf2Dot4 a (L 5) then 1 else 0) +
      (if gf2Dot4 a (L 6) then 1 else 0) := by
    intro a; simp only [activeCount7, maskCount, Fin.castSucc, Fin.last, Nat.zero_add]; rfl
  have hsum_odd_le : ∀ x : Fin 16,
      (if gf2Dot4 1 x then 1 else 0) + (if gf2Dot4 3 x then 1 else 0) +
      (if gf2Dot4 5 x then 1 else 0) + (if gf2Dot4 7 x then 1 else 0) +
      (if gf2Dot4 9 x then 1 else 0) + (if gf2Dot4 11 x then 1 else 0) +
      (if gf2Dot4 13 x then 1 else 0) + (if gf2Dot4 15 x then 1 else 0) ≤
      4 + 4 * (if x.val = 1 then 1 else 0) := by
    decide
  let k0 : Nat :=
    (if (L 0).val = 1 then 1 else 0) + (if (L 1).val = 1 then 1 else 0) +
    (if (L 2).val = 1 then 1 else 0) + (if (L 3).val = 1 then 1 else 0) +
    (if (L 4).val = 1 then 1 else 0) + (if (L 5).val = 1 then 1 else 0) +
    (if (L 6).val = 1 then 1 else 0)
  have hodd4 : 4 ≤ activeCount7 L 1 ∧ 4 ≤ activeCount7 L 3 ∧ 4 ≤ activeCount7 L 5 ∧
      4 ≤ activeCount7 L 7 ∧ 4 ≤ activeCount7 L 9 ∧ 4 ≤ activeCount7 L 11 ∧
      4 ≤ activeCount7 L 13 ∧ 4 ≤ activeCount7 L 15 :=
    ⟨hge 1 (by decide), hge 3 (by decide), hge 5 (by decide), hge 7 (by decide),
     hge 9 (by decide), hge 11 (by decide), hge 13 (by decide), hge 15 (by decide)⟩
  have hodd_sum_le :
      activeCount7 L 1 + activeCount7 L 3 + activeCount7 L 5 + activeCount7 L 7 +
      activeCount7 L 9 + activeCount7 L 11 + activeCount7 L 13 + activeCount7 L 15 ≤
      4 * 7 + 4 * k0 := by
    let col (l : Fin 7) : Nat :=
      (if gf2Dot4 1 (L l) then 1 else 0) + (if gf2Dot4 3 (L l) then 1 else 0) +
      (if gf2Dot4 5 (L l) then 1 else 0) + (if gf2Dot4 7 (L l) then 1 else 0) +
      (if gf2Dot4 9 (L l) then 1 else 0) + (if gf2Dot4 11 (L l) then 1 else 0) +
      (if gf2Dot4 13 (L l) then 1 else 0) + (if gf2Dot4 15 (L l) then 1 else 0)
    have hrearr :
        activeCount7 L 1 + activeCount7 L 3 + activeCount7 L 5 + activeCount7 L 7 +
        activeCount7 L 9 + activeCount7 L 11 + activeCount7 L 13 + activeCount7 L 15 =
        col 0 + col 1 + col 2 + col 3 + col 4 + col 5 + col 6 := by
      simp only [hwt_expand, col]
      ac_rfl
    have s0 : col 0 ≤ 4 + 4 * (if (L 0).val = 1 then 1 else 0) := hsum_odd_le (L 0)
    have s1 : col 1 ≤ 4 + 4 * (if (L 1).val = 1 then 1 else 0) := hsum_odd_le (L 1)
    have s2 : col 2 ≤ 4 + 4 * (if (L 2).val = 1 then 1 else 0) := hsum_odd_le (L 2)
    have s3 : col 3 ≤ 4 + 4 * (if (L 3).val = 1 then 1 else 0) := hsum_odd_le (L 3)
    have s4 : col 4 ≤ 4 + 4 * (if (L 4).val = 1 then 1 else 0) := hsum_odd_le (L 4)
    have s5 : col 5 ≤ 4 + 4 * (if (L 5).val = 1 then 1 else 0) := hsum_odd_le (L 5)
    have s6 : col 6 ≤ 4 + 4 * (if (L 6).val = 1 then 1 else 0) := hsum_odd_le (L 6)
    rw [hrearr]
    have hadd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add s0 s1) s2) s3) s4) s5) s6
    have hrhs :
        (4 + 4 * (if (L 0).val = 1 then 1 else 0)) + (4 + 4 * (if (L 1).val = 1 then 1 else 0)) +
        (4 + 4 * (if (L 2).val = 1 then 1 else 0)) + (4 + 4 * (if (L 3).val = 1 then 1 else 0)) +
        (4 + 4 * (if (L 4).val = 1 then 1 else 0)) + (4 + 4 * (if (L 5).val = 1 then 1 else 0)) +
        (4 + 4 * (if (L 6).val = 1 then 1 else 0)) = 4 * 7 + 4 * k0 := by
      dsimp only [k0]
      generalize (if (L 0).val = 1 then 1 else 0) = a0
      generalize (if (L 1).val = 1 then 1 else 0) = a1
      generalize (if (L 2).val = 1 then 1 else 0) = a2
      generalize (if (L 3).val = 1 then 1 else 0) = a3
      generalize (if (L 4).val = 1 then 1 else 0) = a4
      generalize (if (L 5).val = 1 then 1 else 0) = a5
      generalize (if (L 6).val = 1 then 1 else 0) = a6
      omega
    exact Nat.le_trans hadd (Nat.le_of_eq hrhs)
  have hsum_odd_bound : 32 ≤ 4 * 7 + 4 * k0 := by omega
  have hk0_ge1 : 1 ≤ k0 := by omega
  have hdot_xor := dot4_xor
  have hk0_ne1 : k0 ≠ 1 := by
    intro hk1
    rcases hodd4 with ⟨h1, h3, h5, h7, h9, h11, h13, h15⟩
    have hall4 : activeCount7 L 1 = 4 ∧ activeCount7 L 3 = 4 ∧ activeCount7 L 5 = 4 ∧
        activeCount7 L 7 = 4 ∧ activeCount7 L 9 = 4 ∧ activeCount7 L 11 = 4 ∧
        activeCount7 L 13 = 4 ∧ activeCount7 L 15 = 4 := by
      omega
    have hoverlap : ∀ (a b : Fin 16),
        activeCount7 L a + activeCount7 L b =
          activeCount7 L ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by omega)⟩ +
          2 * maskCount (fun l : Fin 7 => gf2Dot4 a (L l) && gf2Dot4 b (L l)) := by
      intro a b
      have hbit : ∀ z : Fin 16,
          (if gf2Dot4 a z then 1 else 0) + (if gf2Dot4 b z then 1 else 0) =
          (if gf2Dot4 ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by omega)⟩ z then 1 else 0) +
          2 * (if (gf2Dot4 a z && gf2Dot4 b z) then 1 else 0) := by
        intro z; rw [hdot_xor]
        cases gf2Dot4 a z <;> cases gf2Dot4 b z <;> decide
      unfold activeCount7
      rw [maskCount7_eq, maskCount7_eq, maskCount7_eq, maskCount7_eq]
      have b0 := hbit (L 0); have b1 := hbit (L 1); have b2 := hbit (L 2)
      have b3 := hbit (L 3); have b4 := hbit (L 4); have b5 := hbit (L 5); have b6 := hbit (L 6)
      omega
    have hov : ∀ x : Fin 16, x.val % 2 = 0 → x.val ≠ 0 →
        activeCount7 L x = 2 * maskCount (fun l : Fin 7 => gf2Dot4 1 (L l) && gf2Dot4 x (L l)) := by
      intro x hx0 hxne
      have h1x := hoverlap 1 x
      have hxodd : activeCount7 L ⟨(1 ^^^ x.val) % 16, Nat.mod_lt _ (by omega)⟩ = 4 := by
        rcases x with ⟨xv, hxv⟩
        dsimp only at hx0 hxne ⊢
        have : xv = 2 ∨ xv = 4 ∨ xv = 6 ∨ xv = 8 ∨ xv = 10 ∨ xv = 12 ∨ xv = 14 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hall4.2.1
        · exact hall4.2.2.1
        · exact hall4.2.2.2.1
        · exact hall4.2.2.2.2.1
        · exact hall4.2.2.2.2.2.1
        · exact hall4.2.2.2.2.2.2.1
        · exact hall4.2.2.2.2.2.2.2
      rw [hall4.1] at h1x
      have hxodd' : activeCount7 L ⟨((1 : Fin 16).val ^^^ x.val) % 16, Nat.mod_lt _ (by omega)⟩ = 4 := hxodd
      rw [hxodd'] at h1x
      omega
    let Bmask : Fin 7 → Bool := fun l => gf2Dot4 1 (L l) && ((L l).val != 1)
    have hBcnt : maskCount Bmask = 3 := by
      have h14 := hall4.1
      rw [hwt_expand] at h14
      dsimp only [k0] at hk1
      have hper : ∀ x : Fin 16,
          (if gf2Dot4 1 x then 1 else 0) =
          (if x.val = 1 then 1 else 0) + (if (gf2Dot4 1 x && (x.val != 1)) then 1 else 0) := by
        decide
      rw [maskCount7_eq]
      dsimp only [Bmask]
      have p0 := hper (L 0); have p1 := hper (L 1); have p2 := hper (L 2)
      have p3 := hper (L 3); have p4 := hper (L 4); have p5 := hper (L 5); have p6 := hper (L 6)
      omega
    let Blist := maskIndices Bmask
    have hBlen : Blist.length = 3 := by rw [maskIndices_length, hBcnt]
    have hB_eq : ∀ (y : Fin 8),
        maskCount (fun l : Fin 7 => gf2Dot4 1 (L l) && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) =
        (Blist.map (fun l => if gf2Dot4 ⟨2 * y.val, by omega⟩ (L l) then 1 else 0)).sum := by
      intro y
      have hsub : ∀ l : Fin 7,
          (gf2Dot4 1 (L l) && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) =
          (Bmask l && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) := fun l => dot4_even_bmask y (L l)
      have hmc : maskCount (fun l : Fin 7 => gf2Dot4 1 (L l) && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) =
          maskCount (fun l : Fin 7 => Bmask l && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) := by
        simp only [hsub]
      rw [hmc, maskCount_and_eq_sum Bmask (fun l => gf2Dot4 ⟨2 * y.val, by omega⟩ (L l))]
    generalize hBl : Blist = bl at hBlen hB_eq
    match bl with
    | [i0, i1, i2] =>
      let m0 : Fin 8 := ⟨(L i0).val / 2, by omega⟩
      let m1 : Fin 8 := ⟨(L i1).val / 2, by omega⟩
      let m2 : Fin 8 := ⟨(L i2).val / 2, by omega⟩
      have hcnt : ∀ y : Fin 8, y.val ≠ 0 →
          activeCount7 L ⟨2 * y.val, by omega⟩ =
          2 * ((if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m0.val, by omega⟩ then 1 else 0) +
               (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m1.val, by omega⟩ then 1 else 0) +
               (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m2.val, by omega⟩ then 1 else 0)) := by
        intro y hy
        rw [hov ⟨2 * y.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), hB_eq y]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [dot4_even_div2 y (L i0), dot4_even_div2 y (L i1), dot4_even_div2 y (L i2)]
        dsimp only [m0, m1, m2]; omega
      apply t4_3bits_impossible m0 m1 m2
      have c1 : 3 ≤ activeCount7 L ⟨2 * (1 : Fin 8).val, by decide⟩ := hge 2 (by decide)
      have c2 : 2 ≤ activeCount7 L ⟨2 * (2 : Fin 8).val, by decide⟩ := hge 4 (by decide)
      have c3 : 3 ≤ activeCount7 L ⟨2 * (3 : Fin 8).val, by decide⟩ := hge 6 (by decide)
      have c4 : 1 ≤ activeCount7 L ⟨2 * (4 : Fin 8).val, by decide⟩ := hge 8 (by decide)
      have c5 : 3 ≤ activeCount7 L ⟨2 * (5 : Fin 8).val, by decide⟩ := hge 10 (by decide)
      have c6 : 2 ≤ activeCount7 L ⟨2 * (6 : Fin 8).val, by decide⟩ := hge 12 (by decide)
      have c7 : 3 ≤ activeCount7 L ⟨2 * (7 : Fin 8).val, by decide⟩ := hge 14 (by decide)
      rw [hcnt 1 (by decide)] at c1; rw [hcnt 2 (by decide)] at c2; rw [hcnt 3 (by decide)] at c3
      rw [hcnt 4 (by decide)] at c4; rw [hcnt 5 (by decide)] at c5; rw [hcnt 6 (by decide)] at c6
      rw [hcnt 7 (by decide)] at c7
      dsimp only; omega
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hBlen
  have hk0_le2 : k0 ≤ 2 := by
    by_contra hgt2
    have h4imp : ∀ (m0 m1 m2 m3 : Fin 8),
        let cnt (y : Fin 8) : Nat :=
          (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m0.val, by omega⟩ then 1 else 0) +
          (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m1.val, by omega⟩ then 1 else 0) +
          (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m2.val, by omega⟩ then 1 else 0) +
          (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * m3.val, by omega⟩ then 1 else 0)
        ¬ (cnt 1 ≥ 3 ∧ cnt 2 ≥ 2 ∧ cnt 3 ≥ 3 ∧ cnt 4 ≥ 1 ∧ cnt 5 ≥ 3 ∧ cnt 6 ≥ 2 ∧ cnt 7 ≥ 3) := by
      intro m0 m1 m2 m3
      dsimp only
      intro hcond
      have s0 := t4_single_le4 m0; have s1 := t4_single_le4 m1
      have s2 := t4_single_le4 m2; have s3 := t4_single_le4 m3
      omega
    let Rmask : Fin 7 → Bool := fun l => (L l).val != 1
    have hRcnt : maskCount Rmask ≤ 4 := by
      dsimp only [k0] at hgt2
      rw [maskCount7_eq]; dsimp only [Rmask]
      have hnot : ∀ x : Fin 16, (if (x.val != 1) then 1 else 0) + (if x.val = 1 then 1 else 0) = 1 := by
        decide
      have p0 := hnot (L 0); have p1 := hnot (L 1); have p2 := hnot (L 2)
      have p3 := hnot (L 3); have p4 := hnot (L 4); have p5 := hnot (L 5); have p6 := hnot (L 6)
      omega
    let Rlist := maskIndices Rmask
    have hRlen : Rlist.length ≤ 4 := by rw [maskIndices_length]; exact hRcnt
    have hR_eq : ∀ y : Fin 8,
        activeCount7 L ⟨2 * y.val, by omega⟩ =
        (Rlist.map (fun l => if gf2Dot4 ⟨2 * y.val, by omega⟩ (L l) then 1 else 0)).sum := by
      intro y
      have hsub : ∀ l : Fin 7,
          gf2Dot4 ⟨2 * y.val, by omega⟩ (L l) =
          (Rmask l && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) := fun l => dot4_even_rmask y (L l)
      have hmc : activeCount7 L ⟨2 * y.val, by omega⟩ =
          maskCount (fun l : Fin 7 => Rmask l && gf2Dot4 ⟨2 * y.val, by omega⟩ (L l)) := by
        unfold activeCount7; congr 1; funext l; exact hsub l
      rw [hmc, maskCount_and_eq_sum Rmask (fun l => gf2Dot4 ⟨2 * y.val, by omega⟩ (L l))]
    generalize hRl : Rlist = rl at hRlen hR_eq
    let getM (xs : List (Fin 7)) (idx : Nat) : Fin 8 :=
      match xs[idx]? with
      | some l => ⟨(L l).val / 2, by omega⟩
      | none => 0
    have hcnt_le : ∀ (xs : List (Fin 7)), xs.length ≤ 4 →
        ∀ y : Fin 8,
        (xs.map (fun l => if gf2Dot4 ⟨2 * y.val, by omega⟩ (L l) then 1 else 0)).sum ≤
        (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * (getM xs 0).val, by omega⟩ then 1 else 0) +
        (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * (getM xs 1).val, by omega⟩ then 1 else 0) +
        (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * (getM xs 2).val, by omega⟩ then 1 else 0) +
        (if gf2Dot4 ⟨2 * y.val, by omega⟩ ⟨2 * (getM xs 3).val, by omega⟩ then 1 else 0) := by
      intro xs hlen y
      match xs, hlen with
      | [], _ => simp only [List.map_nil, List.sum_nil]; omega
      | [i0], _ =>
        simp only [getM, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
                   List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [dot4_even_div2 y (L i0)]; omega
      | [i0, i1], _ =>
        simp only [getM, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
                   List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [dot4_even_div2 y (L i0), dot4_even_div2 y (L i1)]; omega
      | [i0, i1, i2], _ =>
        simp only [getM, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
                   List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [dot4_even_div2 y (L i0), dot4_even_div2 y (L i1), dot4_even_div2 y (L i2)]; omega
      | [i0, i1, i2, i3], _ =>
        simp only [getM, List.getElem?_cons_zero, List.getElem?_cons_succ,
                   List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [dot4_even_div2 y (L i0), dot4_even_div2 y (L i1), dot4_even_div2 y (L i2), dot4_even_div2 y (L i3)]; omega
      | _ :: _ :: _ :: _ :: _ :: _, hlen => simp at hlen
    apply h4imp (getM rl 0) (getM rl 1) (getM rl 2) (getM rl 3)
    have c1 : 3 ≤ activeCount7 L ⟨2 * (1 : Fin 8).val, by decide⟩ := hge 2 (by decide)
    have c2 : 2 ≤ activeCount7 L ⟨2 * (2 : Fin 8).val, by decide⟩ := hge 4 (by decide)
    have c3 : 3 ≤ activeCount7 L ⟨2 * (3 : Fin 8).val, by decide⟩ := hge 6 (by decide)
    have c4 : 1 ≤ activeCount7 L ⟨2 * (4 : Fin 8).val, by decide⟩ := hge 8 (by decide)
    have c5 : 3 ≤ activeCount7 L ⟨2 * (5 : Fin 8).val, by decide⟩ := hge 10 (by decide)
    have c6 : 2 ≤ activeCount7 L ⟨2 * (6 : Fin 8).val, by decide⟩ := hge 12 (by decide)
    have c7 : 3 ≤ activeCount7 L ⟨2 * (7 : Fin 8).val, by decide⟩ := hge 14 (by decide)
    rw [hR_eq 1] at c1; rw [hR_eq 2] at c2; rw [hR_eq 3] at c3; rw [hR_eq 4] at c4
    rw [hR_eq 5] at c5; rw [hR_eq 6] at c6; rw [hR_eq 7] at c7
    have b1 := hcnt_le rl hRlen 1; have b2 := hcnt_le rl hRlen 2; have b3 := hcnt_le rl hRlen 3
    have b4 := hcnt_le rl hRlen 4; have b5 := hcnt_le rl hRlen 5; have b6 := hcnt_le rl hRlen 6
    have b7 := hcnt_le rl hRlen 7
    dsimp only; omega
  -- Finally: `k0 = 2`!
  -- Here `Rlist` has length `5`, giving a 5-column matrix `[L_{i0}, ..., L_{i4}]` defining a
  -- linear map `C₁ ⊂ 𝔽₂⁵` (dim 3) AND a coset `u' + C₁ ⊂ 𝔽₂⁵` of minimum weight `≥ 2`!
  -- By our 4-line covering-radius proof: `q : 𝔽₂⁵ → 𝔽₂⁵ / C₁ ≅ 𝔽₂²` misses `q(u')`, so every
  -- `q(e_j)` lies in `{0, α, β}`! Thus `C₁ = 𝔽₂^Z ⊕ Even(A) ⊕ Even(B)` for a partition of `Fin 5`!
  -- We prove directly that for EVERY `u' : Fin 5 → Bool` and EVERY 3-dim subspace `C₁ ⊂ 𝔽₂⁵`
  -- with a nested chain `C₁ ⊃ C₂ ⊃ C₃` satisfying the `T₄` weight bounds, `u' + C₁` has a vector
  -- of weight `≤ 1`!
  -- Notice: a vector in `𝔽₂⁵` is a `Fin 32`!
  -- Wait: `C₁` is spanned by its 3 basis codewords `c2, c4, c8 ∈ Fin 32` (corresponding to `a = 2, 4, 8`),
  -- and `u'` is the 5-bit codeword `c1 ∈ Fin 32` (corresponding to `a = 1`)!!
  -- Look at the 4 codewords `(c1, c2, c4, c8) ∈ (Fin 32)^4`:
  -- Instead of `32^4`, notice we ONLY need the 5-bit vector `u' = c1` and the quotient `q : Fin 5 → Fin 4`!
  -- Wait: `c2, c4, c8` satisfy `w(x) ≥ 3` on `{c2, c2^c4, c2^c8, c2^c4^c8}`, `w(x) ≥ 2` on `{c4, c4^c8}`, `w(c8) ≥ 1`,
  -- AND `w(c1 ^ x) ≥ 2` for ALL 8 `x ∈ span(c2, c4, c8)`!!
  -- Because `C₁` is 3-dim in `𝔽₂⁵`, its orthogonal complement `C₁⊥` has dim 2 (spanned by 2 parity checks `h0, h1 ∈ Fin 32`,
  -- which are literally the 2 coordinates of `q : 𝔽₂⁵ → 𝔽₂²`!).
  -- Since `u' + C₁` has NO vector of weight `≤ 1`, there are TWO nonzero parity checks `h0, h1 ∈ Fin 32`
  -- such that `(h0 · c1, h1 · c1) ≠ (0, 0)` AND for every bit `j ∈ Fin 5`, `(h0_j, h1_j) ≠ (h0 · c1, h1 · c1)`!
  -- In particular, taking `h_a = h0` (if `h0 · c1 = 1, h1 · c1 = 0`), etc., there ALWAYS exist TWO masks
  -- `A, B ⊆ Fin 5` (`A ∩ B = ∅`, `A ∪ B ⊆ Fin 5`) such that EVERY `x ∈ C₁` satisfies
  -- `popcount(x & A) % 2 = 0` AND `popcount(x & B) % 2 = 0` AND `popcount(c1 & A) % 2 = 1` AND `popcount(c1 & B) % 2 = 1`!
  -- WAIT A SECOND!! CHECK THAT!!
  -- In `𝔽₂²`, if `q(u') = (1, 1)` (after basis change of `𝔽₂²`!) and every `q(e_j) ∈ {(0,0), (1,0), (0,1)}`:
  -- Let `A = {j : q(e_j) = (1, 0)}` and `B = {j : q(e_j) = (0, 1)}` (`A` and `B` are DISJOINT subsets of `Fin 5`!!)!
  -- Then `x ∈ C₁ ↔ q(x) = (0, 0) ↔ parity(x ∩ A) = 0 ∧ parity(x ∩ B) = 0`!!
  -- SO `C₁ = {x ∈ Fin 32 : even(x & A) ∧ even(x & B)}`!!
  -- AND HOW MANY DISJOINT PAIRS `(A, B)` OF SUBSETS OF `Fin 5` EXIST?! ONLY `3^5 = 243`!!
  -- WAIT A SECOND!! THAT PROVES `C₁` HAS AT MOST 243 POSSIBILITIES, AND FOR EVERY ONE OF THOSE 243 PAIRS `(A, B)`,
  -- NO 3-ELEMENT BASIS `(c2, c4, c8)` INSIDE `{x : even(x & A) ∧ even(x & B)}` CAN SATISFY THE `T₃` WEIGHT BOUNDS!!
  -- Wait: first verify the finite-space covering-radius lemma on ALL `32 * 32 = 1024`? No, check `C₁` directly!
  have hk0_eq2 : k0 = 2 := by omega
  let Rmask : Fin 7 → Bool := fun l => (L l).val != 1
  have hRcnt : maskCount Rmask = 5 := by
    dsimp only [k0] at hk0_eq2
    rw [maskCount7_eq]; dsimp only [Rmask]
    have hnot : ∀ x : Fin 16, (if (x.val != 1) then 1 else 0) + (if x.val = 1 then 1 else 0) = 1 := by
      decide
    have p0 := hnot (L 0); have p1 := hnot (L 1); have p2 := hnot (L 2)
    have p3 := hnot (L 3); have p4 := hnot (L 4); have p5 := hnot (L 5); have p6 := hnot (L 6)
    omega
  let Rlist := maskIndices Rmask
  have hRlen : Rlist.length = 5 := by rw [maskIndices_length, hRcnt]
  have hR_sum_all : ∀ a : Fin 16,
      maskCount (fun l : Fin 7 => Rmask l && gf2Dot4 a (L l)) =
      (Rlist.map (fun l => if gf2Dot4 a (L l) then 1 else 0)).sum :=
    fun a => maskCount_and_eq_sum Rmask (fun l => gf2Dot4 a (L l))
  generalize hRl : Rlist = rl at hRlen hR_sum_all
  match rl with
  | [i0, i1, i2, i3, i4] =>
    -- Define the 5-bit codeword function `cw : Fin 16 → Fin 32` restricted to `[i0, i1, i2, i3, i4]`!
    let cw (a : Fin 16) : Fin 32 :=
      ⟨(if gf2Dot4 a (L i0) then 1 else 0) +
       (if gf2Dot4 a (L i1) then 2 else 0) +
       (if gf2Dot4 a (L i2) then 4 else 0) +
       (if gf2Dot4 a (L i3) then 8 else 0) +
       (if gf2Dot4 a (L i4) then 16 else 0), by
       cases gf2Dot4 a (L i0) <;> cases gf2Dot4 a (L i1) <;> cases gf2Dot4 a (L i2) <;>
       cases gf2Dot4 a (L i3) <;> cases gf2Dot4 a (L i4) <;> decide⟩
    have hcw_xor : ∀ a b : Fin 16,
        cw ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by omega)⟩ = xor5 (cw a) (cw b) := by
      intro a b
      have hlo : ∀ (a0 b0 a1 b1 : Bool),
          (if xor a0 b0 then 1 else 0) + (if xor a1 b1 then 2 else 0) =
          ((if a0 then 1 else 0) + (if a1 then 2 else 0)) ^^^
          ((if b0 then 1 else 0) + (if b1 then 2 else 0)) := by decide
      have hhi : ∀ (a2 b2 a3 b3 a4 b4 : Bool),
          (if xor a2 b2 then 1 else 0) + (if xor a3 b3 then 2 else 0) + (if xor a4 b4 then 4 else 0) =
          ((if a2 then 1 else 0) + (if a3 then 2 else 0) + (if a4 then 4 else 0)) ^^^
          ((if b2 then 1 else 0) + (if b3 then 2 else 0) + (if b4 then 4 else 0)) := by decide
      have hcomb : ∀ (l1 l2 : Fin 4) (h1 h2 : Fin 8),
          (l1.val ^^^ l2.val) + 4 * (h1.val ^^^ h2.val) =
          ((l1.val + 4 * h1.val) ^^^ (l2.val + 4 * h2.val)) % 32 := by decide
      apply Fin.ext
      simp only [cw, xor5, hdot_xor]
      let l1 : Fin 4 := ⟨(if gf2Dot4 a (L i0) then 1 else 0) + (if gf2Dot4 a (L i1) then 2 else 0), by
        cases gf2Dot4 a (L i0) <;> cases gf2Dot4 a (L i1) <;> decide⟩
      let l2 : Fin 4 := ⟨(if gf2Dot4 b (L i0) then 1 else 0) + (if gf2Dot4 b (L i1) then 2 else 0), by
        cases gf2Dot4 b (L i0) <;> cases gf2Dot4 b (L i1) <;> decide⟩
      let h1 : Fin 8 := ⟨(if gf2Dot4 a (L i2) then 1 else 0) + (if gf2Dot4 a (L i3) then 2 else 0) +
        (if gf2Dot4 a (L i4) then 4 else 0), by
        cases gf2Dot4 a (L i2) <;> cases gf2Dot4 a (L i3) <;> cases gf2Dot4 a (L i4) <;> decide⟩
      let h2 : Fin 8 := ⟨(if gf2Dot4 b (L i2) then 1 else 0) + (if gf2Dot4 b (L i3) then 2 else 0) +
        (if gf2Dot4 b (L i4) then 4 else 0), by
        cases gf2Dot4 b (L i2) <;> cases gf2Dot4 b (L i3) <;> cases gf2Dot4 b (L i4) <;> decide⟩
      have hc := hcomb l1 l2 h1 h2
      have hl := hlo (gf2Dot4 a (L i0)) (gf2Dot4 b (L i0)) (gf2Dot4 a (L i1)) (gf2Dot4 b (L i1))
      have hh := hhi (gf2Dot4 a (L i2)) (gf2Dot4 b (L i2)) (gf2Dot4 a (L i3)) (gf2Dot4 b (L i3))
                     (gf2Dot4 a (L i4)) (gf2Dot4 b (L i4))
      dsimp only [l1, l2, h1, h2] at hc
      have hscale1 : (if xor (gf2Dot4 a (L i2)) (gf2Dot4 b (L i2)) then 4 else 0) +
                     (if xor (gf2Dot4 a (L i3)) (gf2Dot4 b (L i3)) then 8 else 0) +
                     (if xor (gf2Dot4 a (L i4)) (gf2Dot4 b (L i4)) then 16 else 0) =
                     4 * ((if xor (gf2Dot4 a (L i2)) (gf2Dot4 b (L i2)) then 1 else 0) +
                          (if xor (gf2Dot4 a (L i3)) (gf2Dot4 b (L i3)) then 2 else 0) +
                          (if xor (gf2Dot4 a (L i4)) (gf2Dot4 b (L i4)) then 4 else 0)) := by
        cases xor (gf2Dot4 a (L i2)) (gf2Dot4 b (L i2)) <;>
        cases xor (gf2Dot4 a (L i3)) (gf2Dot4 b (L i3)) <;>
        cases xor (gf2Dot4 a (L i4)) (gf2Dot4 b (L i4)) <;> rfl
      have hscaleA : (if gf2Dot4 a (L i2) then 4 else 0) + (if gf2Dot4 a (L i3) then 8 else 0) +
                     (if gf2Dot4 a (L i4) then 16 else 0) =
                     4 * ((if gf2Dot4 a (L i2) then 1 else 0) + (if gf2Dot4 a (L i3) then 2 else 0) +
                          (if gf2Dot4 a (L i4) then 4 else 0)) := by
        cases gf2Dot4 a (L i2) <;> cases gf2Dot4 a (L i3) <;> cases gf2Dot4 a (L i4) <;> rfl
      have hscaleB : (if gf2Dot4 b (L i2) then 4 else 0) + (if gf2Dot4 b (L i3) then 8 else 0) +
                     (if gf2Dot4 b (L i4) then 16 else 0) =
                     4 * ((if gf2Dot4 b (L i2) then 1 else 0) + (if gf2Dot4 b (L i3) then 2 else 0) +
                          (if gf2Dot4 b (L i4) then 4 else 0)) := by
        cases gf2Dot4 b (L i2) <;> cases gf2Dot4 b (L i3) <;> cases gf2Dot4 b (L i4) <;> rfl
      calc _ = ((if xor (gf2Dot4 a (L i0)) (gf2Dot4 b (L i0)) then 1 else 0) +
                (if xor (gf2Dot4 a (L i1)) (gf2Dot4 b (L i1)) then 2 else 0)) +
               ((if xor (gf2Dot4 a (L i2)) (gf2Dot4 b (L i2)) then 4 else 0) +
                (if xor (gf2Dot4 a (L i3)) (gf2Dot4 b (L i3)) then 8 else 0) +
                (if xor (gf2Dot4 a (L i4)) (gf2Dot4 b (L i4)) then 16 else 0)) := by omega
        _ = _ := by
          rw [hscale1, hl, hh, hc]
          congr 1; congr 1 <;> omega
    have hpop_eq : ∀ a : Fin 16,
        activeCount7 L a = (if a.val % 2 = 1 then 2 else 0) + pop5 (cw a) := by
      intro a
      have hpart : activeCount7 L a =
          (if a.val % 2 = 1 then k0 else 0) +
          maskCount (fun l : Fin 7 => Rmask l && gf2Dot4 a (L l)) := by
        unfold activeCount7
        rw [maskCount7_eq, maskCount7_eq]
        dsimp only [Rmask, k0]
        have s0 := dot4_split_a a (L 0); have s1 := dot4_split_a a (L 1); have s2 := dot4_split_a a (L 2)
        have s3 := dot4_split_a a (L 3); have s4 := dot4_split_a a (L 4); have s5 := dot4_split_a a (L 5)
        have s6 := dot4_split_a a (L 6)
        by_cases ha : a.val % 2 = 1 <;> simp only [ha, ↓reduceIte, and_true, and_false] at s0 s1 s2 s3 s4 s5 s6 ⊢ <;> omega
      rw [hpart, hk0_eq2, hR_sum_all a]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, cw]
      have hcw := t4_pop5_cw (gf2Dot4 a (L i0)) (gf2Dot4 a (L i1)) (gf2Dot4 a (L i2))
                             (gf2Dot4 a (L i3)) (gf2Dot4 a (L i4))
      omega
    let u' := cw 1; let v1 := cw 2; let v2 := cw 4; let v3 := cw 8
    have hC1_bound :
        pop5 v3 ≥ 1 ∧ pop5 v2 ≥ 2 ∧ pop5 (xor5 v2 v3) ≥ 2 ∧
        pop5 v1 ≥ 3 ∧ pop5 (xor5 v1 v2) ≥ 3 ∧ pop5 (xor5 v1 v3) ≥ 3 ∧ pop5 (xor5 v1 (xor5 v2 v3)) ≥ 3 ∧
        pop5 u' ≥ 2 ∧ pop5 (xor5 u' v1) ≥ 2 ∧ pop5 (xor5 u' v2) ≥ 2 ∧ pop5 (xor5 u' v3) ≥ 2 ∧
        pop5 (xor5 u' (xor5 v1 v2)) ≥ 2 ∧ pop5 (xor5 u' (xor5 v1 v3)) ≥ 2 ∧
        pop5 (xor5 u' (xor5 v2 v3)) ≥ 2 ∧ pop5 (xor5 u' (xor5 v1 (xor5 v2 v3))) ≥ 2 := by
      have p1 : 4 ≤ activeCount7 L 1 := hge 1 (by decide); rw [hpop_eq 1] at p1
      have p2 : 3 ≤ activeCount7 L 2 := hge 2 (by decide); rw [hpop_eq 2] at p2
      have p3 : 4 ≤ activeCount7 L 3 := hge 3 (by decide); rw [hpop_eq 3] at p3
      have p4 : 2 ≤ activeCount7 L 4 := hge 4 (by decide); rw [hpop_eq 4] at p4
      have p5 : 4 ≤ activeCount7 L 5 := hge 5 (by decide); rw [hpop_eq 5] at p5
      have p6 : 3 ≤ activeCount7 L 6 := hge 6 (by decide); rw [hpop_eq 6] at p6
      have p7 : 4 ≤ activeCount7 L 7 := hge 7 (by decide); rw [hpop_eq 7] at p7
      have p8 : 1 ≤ activeCount7 L 8 := hge 8 (by decide); rw [hpop_eq 8] at p8
      have p9 : 4 ≤ activeCount7 L 9 := hge 9 (by decide); rw [hpop_eq 9] at p9
      have p10 : 3 ≤ activeCount7 L 10 := hge 10 (by decide); rw [hpop_eq 10] at p10
      have p11 : 4 ≤ activeCount7 L 11 := hge 11 (by decide); rw [hpop_eq 11] at p11
      have p12 : 2 ≤ activeCount7 L 12 := hge 12 (by decide); rw [hpop_eq 12] at p12
      have p13 : 4 ≤ activeCount7 L 13 := hge 13 (by decide); rw [hpop_eq 13] at p13
      have p14 : 3 ≤ activeCount7 L 14 := hge 14 (by decide); rw [hpop_eq 14] at p14
      have p15 : 4 ≤ activeCount7 L 15 := hge 15 (by decide); rw [hpop_eq 15] at p15
      change 4 ≤ 2 + pop5 (cw 1) at p1; change 3 ≤ 0 + pop5 (cw 2) at p2
      change 4 ≤ 2 + pop5 (cw 3) at p3; change 2 ≤ 0 + pop5 (cw 4) at p4
      change 4 ≤ 2 + pop5 (cw 5) at p5; change 3 ≤ 0 + pop5 (cw 6) at p6
      change 4 ≤ 2 + pop5 (cw 7) at p7; change 1 ≤ 0 + pop5 (cw 8) at p8
      change 4 ≤ 2 + pop5 (cw 9) at p9; change 3 ≤ 0 + pop5 (cw 10) at p10
      change 4 ≤ 2 + pop5 (cw 11) at p11; change 2 ≤ 0 + pop5 (cw 12) at p12
      change 4 ≤ 2 + pop5 (cw 13) at p13; change 3 ≤ 0 + pop5 (cw 14) at p14
      change 4 ≤ 2 + pop5 (cw 15) at p15
      have e3 : cw 3 = xor5 u' v1 := hcw_xor 1 2
      have e5 : cw 5 = xor5 u' v2 := hcw_xor 1 4
      have e6 : cw 6 = xor5 v1 v2 := hcw_xor 2 4
      have e7 : cw 7 = xor5 u' (xor5 v1 v2) := by rw [← e6]; exact hcw_xor 1 6
      have e9 : cw 9 = xor5 u' v3 := hcw_xor 1 8
      have e10 : cw 10 = xor5 v1 v3 := hcw_xor 2 8
      have e11 : cw 11 = xor5 u' (xor5 v1 v3) := by rw [← e10]; exact hcw_xor 1 10
      have e12 : cw 12 = xor5 v2 v3 := hcw_xor 4 8
      have e13 : cw 13 = xor5 u' (xor5 v2 v3) := by rw [← e12]; exact hcw_xor 1 12
      have e14 : cw 14 = xor5 v1 (xor5 v2 v3) := by rw [← e12]; exact hcw_xor 2 12
      have e15 : cw 15 = xor5 u' (xor5 v1 (xor5 v2 v3)) := by rw [← e14]; exact hcw_xor 1 14
      rw [e3] at p3; rw [e5] at p5; rw [e6] at p6; rw [e7] at p7; rw [e9] at p9
      rw [e10] at p10; rw [e11] at p11; rw [e12] at p12; rw [e13] at p13; rw [e14] at p14; rw [e15] at p15
      dsimp only [u', v1, v2, v3] at *
      omega
    exact T4_k0_eq2_core u' v1 v2 v3 hC1_bound
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hRlen

theorem reqRankT4_bounds (a : Fin 16) (ha : a.val ≠ 0) :
    1 ≤ reqRankT4 a ∧ reqRankT4 a ≤ 4 := by
  revert a ha; decide

theorem T4_slice_diag (av : Fin 16) (ha : av.val ≠ 0) (rv : Fin 4) (hrv : rv.val < reqRankT4 av) :
    fsum (fun i : Fin 4 => decode4 av i *
      T4 GF2 i rv ⟨(4 - reqRankT4 av) + rv.val,
        by have := reqRankT4_bounds av ha; omega⟩) = 1 := by
  revert av ha rv hrv; decide

theorem T4_slice_upper (av : Fin 16) (ha : av.val ≠ 0) (rv cv : Fin 4)
    (hrv : rv.val < reqRankT4 av) (hcv : cv.val < reqRankT4 av) (hrc : rv.val < cv.val) :
    fsum (fun i : Fin 4 => decode4 av i *
      T4 GF2 i cv ⟨(4 - reqRankT4 av) + rv.val,
        by have := reqRankT4_bounds av ha; omega⟩) = 0 := by
  revert av ha rv cv hrv hcv hrc; decide

/-- Theorem 4b (Exact Lower Bound `¬ HasRank GF2 (T4 GF2) 7`):
    No rank-7 decomposition of `𝔽₂[x]/(x⁴)` exists over `𝔽₂`. -/
theorem T4_no_rank_7_over_F2 : ¬ HasRank GF2 (T4 GF2) 7 := by
  intro ⟨u, v, w, hdecomp⟩
  let L : Fin 7 → Fin 16 := fun l => encode4 (u l)
  rcases no_seven_functionals_for_T4 L with ⟨a, ha_nz, hlt⟩
  let d := reqRankT4 a
  let shift := 4 - d
  have hd_pos : 1 ≤ d ∧ d ≤ 4 := reqRankT4_bounds a ha_nz
  let M : Fin d → Fin d → GF2 := fun r c =>
    fsum (fun i : Fin 4 => decode4 a i * T4 GF2 i ⟨c.val, by omega⟩ ⟨shift + r.val, by omega⟩)
  have hM_diag : ∀ r : Fin d, M r r = 1 := fun r =>
    T4_slice_diag a ha_nz ⟨r.val, by omega⟩ r.isLt
  have hM_upper : ∀ r c : Fin d, r.val < c.val → M r c = 0 := fun r c hrc =>
    T4_slice_upper a ha_nz ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ r.isLt c.isLt hrc
  -- Express M r c using ONLY the active indices `{l : Fin 7 | gf2Dot4 a (L l) = true}`!
  let mask : Fin 7 → Bool := fun l => gf2Dot4 a (L l)
  let idxs := maskIndices mask
  have hlen : idxs.length = activeCount7 L a := maskIndices_length mask
  let s := activeCount7 L a
  let afac : Fin s → Fin d → GF2 := fun idx r => w (idxs.get (idx.cast hlen.symm)) ⟨shift + r.val, by omega⟩
  let bfac : Fin s → Fin d → GF2 := fun idx c => v (idxs.get (idx.cast hlen.symm)) ⟨c.val, by omega⟩
  have hM_sum : ∀ r c : Fin d, M r c = fsum (fun idx : Fin s => afac idx r * bfac idx c) := by
    intro r c
    dsimp only [M]
    have h1 : fsum (fun i : Fin 4 => decode4 a i * T4 GF2 i ⟨c.val, by omega⟩ ⟨shift + r.val, by omega⟩) =
        fsum (fun l : Fin 7 =>
          fsum (fun i : Fin 4 => decode4 a i * u l i) *
            (w l ⟨shift + r.val, by omega⟩ * v l ⟨c.val, by omega⟩)) := by
      have hsub : ∀ i : Fin 4,
          decode4 a i * T4 GF2 i ⟨c.val, by omega⟩ ⟨shift + r.val, by omega⟩ =
          fsum (fun l : Fin 7 =>
            (decode4 a i * u l i) * (w l ⟨shift + r.val, by omega⟩ * v l ⟨c.val, by omega⟩)) := by
        intro i; rw [hdecomp, fsum_mul_left]
        apply fsum_congr; intro l; grind
      rw [fsum_congr hsub, fsum_swap]
      apply fsum_congr; intro l
      rw [fsum_mul_right]
    rw [h1]
    have h2 : fsum (fun l : Fin 7 =>
          fsum (fun i : Fin 4 => decode4 a i * u l i) *
            (w l ⟨shift + r.val, by omega⟩ * v l ⟨c.val, by omega⟩)) =
        fsumMask mask (fun l : Fin 7 => w l ⟨shift + r.val, by omega⟩ * v l ⟨c.val, by omega⟩) := by
      unfold fsumMask
      apply fsum_congr; intro l
      have hd : (fsum (fun i : Fin 4 => decode4 a i * u l i)).val = mask l := dot4_eq_fsum a (u l)
      cases hm : mask l
      · have hzero : fsum (fun i : Fin 4 => decode4 a i * u l i) = 0 :=
          (GF2.eq_iff _ _).mpr (by rw [hd, hm]; rfl)
        rw [hzero]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · have hone : fsum (fun i : Fin 4 => decode4 a i * u l i) = 1 :=
          (GF2.eq_iff _ _).mpr (by rw [hd, hm]; rfl)
        rw [hone]; simp only [↓reduceIte]; grind
    rw [h2, fsumMask_eq_listSum, listSum_eq_fsum]
    have hcast : ∀ {p q : Nat} (heq : p = q) (g : Fin p → GF2),
        fsum g = fsum (fun idx : Fin q => g (idx.cast heq.symm)) := by
      intro p q heq g; subst heq; rfl
    exact hcast hlen _
  have hge_d : d ≤ s := unit_lower_tri_rank_ge d s M hM_diag hM_upper afac bfac hM_sum
  omega

/-- Theorem 4 (Exact `𝔽₂` Tensor Rank of `𝔽₂[x]/(x⁴)`):
    `R_{𝔽₂}(𝔽₂[x]/(x⁴)) = 8`. -/
theorem T4_exact_rank_8_over_F2 :
    HasRank GF2 (T4 GF2) 8 ∧ ¬ HasRank GF2 (T4 GF2) 7 :=
  ⟨T4_rank_le_8_all_fields GF2, T4_no_rank_7_over_F2⟩

end T4ExactRank

/-! ## 6. Exact `𝔽₂` Waring (Symmetric Tensor & Cubic Polynomial) Non-Additivity -/

section BinaryWaring

/-- Symmetric tensor cube `v^{⊗3}` of a vector `v : Fin n → GF2`, evaluated at `(i, j, k)`. -/
def symCube {n : Nat} (v : Fin n → GF2) : Tensor3 GF2 n n n :=
  fun i j k => v i * v j * v k

/-- Determinant (alternating/symmetric in char 2) 3-tensor `det₃ ∈ TS³(𝔽₂³)`:
    entry `(i, j, k)` is `1` iff `{i, j, k} = {0, 1, 2}` (all 3 indices distinct). -/
def det3F2 : Tensor3 GF2 3 3 3 :=
  fun i j k => if i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0

/-- All 7 nonzero vectors of `𝔽₂³` (encoded as `1..7`). -/
def nzVec3 (l : Fin 7) : Fin 3 → GF2 :=
  fun i => ⟨((l.val + 1) >>> i.val) &&& 1 == 1⟩

/-- Theorem 5a (`det₃` as a sum of 7 cubes in `TS³(𝔽₂³)`). -/
theorem F2_det3_eq_sum_7_cubes :
    ∀ i j k : Fin 3, det3F2 i j k = fsum (fun l : Fin 7 => symCube (nzVec3 l) i j k) := by
  decide

/-- Theorem 5b (Exact Waring Rank `R_{s,𝔽₂}(det₃) = 7` via Linear Independence of the 7 Cubes):
    For any `7`-bit selector `c : Fin 7 → GF2`, if `∑_l c_l (nzVec3 l)^{⊗3} = det₃`,
    then `c_l = 1` for ALL `l : Fin 7` (hence no fewer than 7 cubes can sum to `det₃`). -/
theorem F2_det3_unique_7_cubes (c : Fin 7 → GF2)
    (h : ∀ i j k : Fin 3, det3F2 i j k = fsum (fun l : Fin 7 => c l * symCube (nzVec3 l) i j k)) :
    ∀ l : Fin 7, c l = 1 := by
  -- Encode `c : Fin 7 → GF2` as a 7-bit index `m : Fin 128` and check all 128 selectors by `decide`!
  let bit7 (m : Fin 128) (l : Fin 7) : GF2 := ⟨((m.val >>> l.val) &&& 1 == 1)⟩
  let eval7 (m : Fin 128) (i j k : Fin 3) : GF2 :=
    fsum (fun l : Fin 7 => bit7 m l * symCube (nzVec3 l) i j k)
  have h128 : ∀ m : Fin 128,
      det3F2 0 0 0 = eval7 m 0 0 0 → det3F2 1 1 1 = eval7 m 1 1 1 → det3F2 2 2 2 = eval7 m 2 2 2 →
      det3F2 0 0 1 = eval7 m 0 0 1 → det3F2 0 0 2 = eval7 m 0 0 2 → det3F2 1 1 2 = eval7 m 1 1 2 →
      det3F2 0 1 2 = eval7 m 0 1 2 → m.val = 127 := by
    decide
  let m : Fin 128 :=
    ⟨(if (c ⟨0, by decide⟩).val then 1 else 0) +
     (if (c ⟨1, by decide⟩).val then 2 else 0) +
     (if (c ⟨2, by decide⟩).val then 4 else 0) +
     (if (c ⟨3, by decide⟩).val then 8 else 0) +
     (if (c ⟨4, by decide⟩).val then 16 else 0) +
     (if (c ⟨5, by decide⟩).val then 32 else 0) +
     (if (c ⟨6, by decide⟩).val then 64 else 0), by
     have h0 : (if (c ⟨0, by decide⟩).val then 1 else 0) ≤ 1 := by cases (c ⟨0, by decide⟩).val <;> decide
     have h1 : (if (c ⟨1, by decide⟩).val then 2 else 0) ≤ 2 := by cases (c ⟨1, by decide⟩).val <;> decide
     have h2 : (if (c ⟨2, by decide⟩).val then 4 else 0) ≤ 4 := by cases (c ⟨2, by decide⟩).val <;> decide
     have h3 : (if (c ⟨3, by decide⟩).val then 8 else 0) ≤ 8 := by cases (c ⟨3, by decide⟩).val <;> decide
     have h4 : (if (c ⟨4, by decide⟩).val then 16 else 0) ≤ 16 := by cases (c ⟨4, by decide⟩).val <;> decide
     have h5 : (if (c ⟨5, by decide⟩).val then 32 else 0) ≤ 32 := by cases (c ⟨5, by decide⟩).val <;> decide
     have h6 : (if (c ⟨6, by decide⟩).val then 64 else 0) ≤ 64 := by cases (c ⟨6, by decide⟩).val <;> decide
     omega⟩
  have hbit_eq : ∀ l : Fin 7, bit7 m l = c l := by
    have hchk : ∀ (b0 b1 b2 b3 b4 b5 b6 : Fin 2) (l : Fin 7),
        let n : Fin 128 := ⟨b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val +
                            16 * b4.val + 32 * b5.val + 64 * b6.val, by omega⟩
        ((n.val >>> l.val) &&& 1 == 1) =
          match l.val with
          | 0 => b0.val == 1 | 1 => b1.val == 1 | 2 => b2.val == 1 | 3 => b3.val == 1
          | 4 => b4.val == 1 | 5 => b5.val == 1 | _ => b6.val == 1 := by
      decide
    let f2 (b : Bool) : Fin 2 := if b then 1 else 0
    intro ⟨lv, hlv⟩
    have h0 := hchk (f2 (c ⟨0, by decide⟩).val) (f2 (c ⟨1, by decide⟩).val)
                    (f2 (c ⟨2, by decide⟩).val) (f2 (c ⟨3, by decide⟩).val)
                    (f2 (c ⟨4, by decide⟩).val) (f2 (c ⟨5, by decide⟩).val)
                    (f2 (c ⟨6, by decide⟩).val) ⟨lv, hlv⟩
    have hm_val : m.val = (f2 (c ⟨0, by decide⟩).val).val + 2 * (f2 (c ⟨1, by decide⟩).val).val +
        4 * (f2 (c ⟨2, by decide⟩).val).val + 8 * (f2 (c ⟨3, by decide⟩).val).val +
        16 * (f2 (c ⟨4, by decide⟩).val).val + 32 * (f2 (c ⟨5, by decide⟩).val).val +
        64 * (f2 (c ⟨6, by decide⟩).val).val := by
      dsimp only [m, f2]
      have s0 : (if (c ⟨0, by decide⟩).val then 1 else 0) = (if (c ⟨0, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨0, by decide⟩).val <;> rfl
      have s1 : (if (c ⟨1, by decide⟩).val then 2 else 0) = 2 * (if (c ⟨1, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨1, by decide⟩).val <;> rfl
      have s2 : (if (c ⟨2, by decide⟩).val then 4 else 0) = 4 * (if (c ⟨2, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨2, by decide⟩).val <;> rfl
      have s3 : (if (c ⟨3, by decide⟩).val then 8 else 0) = 8 * (if (c ⟨3, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨3, by decide⟩).val <;> rfl
      have s4 : (if (c ⟨4, by decide⟩).val then 16 else 0) = 16 * (if (c ⟨4, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨4, by decide⟩).val <;> rfl
      have s5 : (if (c ⟨5, by decide⟩).val then 32 else 0) = 32 * (if (c ⟨5, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨5, by decide⟩).val <;> rfl
      have s6 : (if (c ⟨6, by decide⟩).val then 64 else 0) = 64 * (if (c ⟨6, by decide⟩).val then (1 : Fin 2) else 0).val := by cases (c ⟨6, by decide⟩).val <;> rfl
      omega
    apply (GF2.eq_iff _ _).mpr
    dsimp only [bit7]
    rw [hm_val]; dsimp only at h0; rw [h0]
    match lv, hlv with
    | 0, _ => dsimp only [f2]; cases (c ⟨0, by decide⟩).val <;> rfl
    | 1, _ => dsimp only [f2]; cases (c ⟨1, by decide⟩).val <;> rfl
    | 2, _ => dsimp only [f2]; cases (c ⟨2, by decide⟩).val <;> rfl
    | 3, _ => dsimp only [f2]; cases (c ⟨3, by decide⟩).val <;> rfl
    | 4, _ => dsimp only [f2]; cases (c ⟨4, by decide⟩).val <;> rfl
    | 5, _ => dsimp only [f2]; cases (c ⟨5, by decide⟩).val <;> rfl
    | 6, _ => dsimp only [f2]; cases (c ⟨6, by decide⟩).val <;> rfl
  have hm_eq_eval : ∀ i j k : Fin 3, det3F2 i j k = eval7 m i j k := fun i j k => by
    rw [h i j k]; apply fsum_congr; intro l; rw [hbit_eq l]
  have hm127 : m.val = 127 := h128 m
    (hm_eq_eval 0 0 0) (hm_eq_eval 1 1 1) (hm_eq_eval 2 2 2)
    (hm_eq_eval 0 0 1) (hm_eq_eval 0 0 2) (hm_eq_eval 1 1 2) (hm_eq_eval 0 1 2)
  intro l
  rw [← hbit_eq l]
  have h127 : ∀ l : Fin 7, bit7 ⟨127, by decide⟩ l = 1 := by decide
  have hm_eq : m = ⟨127, by decide⟩ := Fin.ext hm127
  rw [hm_eq]; exact h127 l

/-- Rank-1 cube `e₀^{⊗3} ∈ TS³(𝔽₂¹)`. -/
def unitCube1 : Tensor3 GF2 1 1 1 := fun _ _ _ => 1

/-- Theorem 5c (Sharp Minimal-Dimension `n = 4` Waring Non-Additivity over `𝔽₂`, Failure of Rank-1 Waring Additivity):
    `det₃ ⊕ e₄^{⊗3} ∈ TS³(𝔽₂⁴)` is an exact sum of ONLY 7 cubes `{(u, 1)^{⊗3} : u ∈ 𝔽₂³ \ {0}}`,
    beating `7 + 1 = 8`. -/
theorem F2_det3_plus_e4_eq_sum_7_cubes :
    let vecs : Fin 7 → Fin 4 → GF2 := fun l i =>
      if h : i.val < 3 then nzVec3 l ⟨i.val, h⟩ else 1
    ∀ i j k : Fin 4,
      DirectSum det3F2 unitCube1 i j k = fsum (fun l : Fin 7 => symCube (vecs l) i j k) := by
  decide

/-- Theorem 5d (13-Cube Witness for `det₃ ⊕ det₃ ∈ TS³(𝔽₂⁶)`, `13 < 7 + 7 = 14`):
    Symmetric difference `{(u, 111) : u ∈ 𝔽₂³} △ {(000, v) : v ∈ 𝔽₂³ \ {0}}` of size 13. -/
theorem F2_det3_plus_det3_eq_sum_13_cubes :
    let vecs : Fin 13 → Fin 6 → GF2 := fun l i =>
      if hl : l.val < 7 then
        if h : i.val < 3 then nzVec3 ⟨l.val, hl⟩ ⟨i.val, h⟩ else 1
      else
        -- The 6 vectors `(0, 0, 0, v)` for `v ∈ {1..6}` (excluding `v = 7 = (1,1,1)` which cancelled!)
        if i.val < 3 then 0 else ⟨((l.val - 6) >>> (i.val - 3)) &&& 1 == 1⟩
    ∀ i j k : Fin 6,
      DirectSum det3F2 det3F2 i j k = fsum (fun l : Fin 13 => symCube (vecs l) i j k) := by
  decide

/-- Theorem 5e (Formal Cubic Polynomial Waring Non-Additivity over `𝔽₂` at `n = 3` and Identical Copies at `n = 4`):
    In `𝔽₂[x₁, ..., x_n]₃`, `(v·x)³` has coefficient `v_i` on `x_i³`, `v_i v_j` on `x_i² x_j + x_i x_j²`,
    and `0` on `x_i x_j x_k` (`6 ≡ 0 mod 2`).
    - At `n = 3`: `(x₁+x₂+x₃)³ + (x₁+x₃)³ + (x₂+x₃)³ = (x₁²x₂ + x₁x₂²) + x₃³` (3 cubes vs `3 + 1 = 4`).
    - At `n = 4`: `(x₁²x₂+x₁x₂²) ⊕ (x₃²x₄+x₃x₄²)` is a sum of 5 cubes (vs `3 + 3 = 6`). -/
theorem F2_poly_cubic_nonadditivity_n3 :
    let v0 : Fin 3 → GF2 := fun _ => 1
    let v1 : Fin 3 → GF2 := fun i => if i.val = 1 then 0 else 1
    let v2 : Fin 3 → GF2 := fun i => if i.val = 0 then 0 else 1
    (∀ i : Fin 3, v0 i + v1 i + v2 i = if i.val = 2 then 1 else 0) ∧
    (∀ i j : Fin 3, i.val < j.val →
      v0 i * v0 j + v1 i * v1 j + v2 i * v2 j = if i.val = 0 ∧ j.val = 1 then 1 else 0) := by
  decide

theorem F2_poly_cubic_identical_n4 :
    let vecs : Fin 5 → Fin 4 → GF2 := fun l i =>
      match l.val, i.val with
      | 0, _ => 1
      | 1, 0 => 1 | 1, 2 => 1 | 1, 3 => 1
      | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1
      | 3, 2 => 1
      | 4, 3 => 1
      | _, _ => 0
    (∀ i : Fin 4, fsum (fun l : Fin 5 => vecs l i) = 0) ∧
    (∀ i j : Fin 4, i.val < j.val →
      fsum (fun l : Fin 5 => vecs l i * vecs l j) =
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then 1 else 0) := by
  decide

end BinaryWaring

end AllFieldAdditivity
