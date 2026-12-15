import GenomicSep.CauchyInvertible

/-!
# Bridge (a): Explicit `(s * m) × (t * m)` Cauchy-Trace Binary Matrix & Full `𝔽₂` Row Rank

Closes §5.2 Bridge (a) completely inside Core-Lean 4 (zero Mathlib):
1. Proves basis expansion `decode_eq_sumFin_basis` from `GF2mEncoding.decode_xor`.
2. Defines the explicit `(s * m) × (t * m)` binary matrix `traceBinMat enc A` over `𝔽₂`
   with entries `B_{(a,ba),(b,bb)} = tr(e_{ba} * A_{a,b} * e_{bb})`.
3. Proves the exact bilinear identity `dotF2_traceBinMat` linking `dotF2` on `BoolVec (t * m)`
   to `enc.tr (∑_a ∑_b u_a * A_{a,b} * v_b)`.
4. Wires `CommField.cauchy_injective_all_K` + `trace_lift_nondegenerate` directly into
   `HasFullF2RowRank (s * m) (t * m) (traceBinMat hm enc (rectCauchyMat α β))`,
   directly proving `cauchy_trace_rect_orthogonal` for ALL `s ≤ t`, ALL `m ≥ 1`, and ANY
   `𝔽₂`-linear separable `GF2mEncoding F m`.
-/

namespace GenomicSep

/-- Finite XOR over `Fin n`. -/
def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (xorFin n (fun i ↦ f i.succ))

theorem xorFin_congr : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = g i) → xorFin n f = xorFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [xorFin]
    rw [h 0, xorFin_congr n _ _ (fun i ↦ h i.succ)]

theorem xorFin_false : ∀ (n : Nat), xorFin n (fun _ ↦ false) = false
  | 0 => rfl
  | n + 1 => by simp [xorFin, xorFin_false n]

theorem xorFin_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorFin n (fun i ↦ xor (f i) (g i)) = xor (xorFin n f) (xorFin n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [xorFin, xorFin_xor n]
    cases f 0 <;> cases g 0 <;> cases xorFin n (fun i ↦ f i.succ) <;>
      cases xorFin n (fun i ↦ g i.succ) <;> rfl

theorem xorFin_and_left : ∀ (n : Nat) (c : Bool) (f : Fin n → Bool),
    xorFin n (fun i ↦ c && f i) = (c && xorFin n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [xorFin, xorFin_and_left n c]
    cases c <;> cases f 0 <;> cases xorFin n (fun i ↦ f i.succ) <;> rfl

theorem xorFin_and_right : ∀ (n : Nat) (f : Fin n → Bool) (c : Bool),
    xorFin n (fun i ↦ f i && c) = (xorFin n f && c) := by
  intro n f c
  rw [xorFin_congr n _ (fun i ↦ c && f i) (fun i ↦ Bool.and_comm _ _), xorFin_and_left, Bool.and_comm]

theorem xorFin_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
    xorFin m (fun i ↦ xorFin n (fun j ↦ f i j)) =
      xorFin n (fun j ↦ xorFin m (fun i ↦ f i j))
  | 0, n, _ => by simp [xorFin, xorFin_false n]
  | m + 1, n, f => by
    simp only [xorFin]
    rw [xorFin_swap m n (fun i j ↦ f i.succ j), ← xorFin_xor]

private theorem div_lt_of_lt_mul_right {x k m : Nat} (h : x < k * m) : x / m < k :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm k m))

private theorem xorFin_cast {a b : Nat} (hab : a = b) (f : Fin a → Bool) :
    xorFin a f = xorFin b (fun i ↦ f ⟨i.val, by omega⟩) := by
  subst hab; rfl

theorem xorFin_succ_last : ∀ (n : Nat) (f : Fin (n + 1) → Bool),
    xorFin (n + 1) f = xor (xorFin n (fun i ↦ f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)
  | 0, f => by simp [xorFin]
  | n + 1, f => by
    change xor (f 0) (xorFin (n + 1) (fun i ↦ f i.succ)) =
      xor (xor (f 0) (xorFin n (fun i ↦ f ⟨i.val + 1, by omega⟩))) (f ⟨n + 1, by omega⟩)
    rw [xorFin_succ_last n (fun i ↦ f i.succ)]
    have h1 : xorFin n (fun i ↦ f (⟨i.val, by omega⟩ : Fin (n + 1)).succ) =
        xorFin n (fun i ↦ f ⟨i.val + 1, by omega⟩) := by
      apply xorFin_congr; intro i; rfl
    rw [h1]
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)).succ = (⟨n + 1, by omega⟩ : Fin (n + 2)) := rfl
    rw [hlast]
    cases f 0 <;> cases xorFin n (fun i ↦ f ⟨i.val + 1, by omega⟩) <;>
      cases f ⟨n + 1, by omega⟩ <;> rfl

theorem xorFin_add (a : Nat) : ∀ (b : Nat) (f : Fin (a + b) → Bool),
    xorFin (a + b) f =
      xor (xorFin a (fun i ↦ f ⟨i.val, by omega⟩))
          (xorFin b (fun j ↦ f ⟨a + j.val, by omega⟩))
  | 0, f => by simp [xorFin]
  | b + 1, f => by
    have hstep := xorFin_succ_last (a + b) (fun i ↦ f ⟨i.val, by omega⟩)
    have hcast : xorFin (a + (b + 1)) f = xorFin (a + b + 1) (fun i ↦ f ⟨i.val, by omega⟩) :=
      xorFin_cast (Nat.add_assoc a b 1).symm f
    rw [hcast, hstep, xorFin_add a b (fun k ↦ f ⟨k.val, by omega⟩)]
    have hright := xorFin_succ_last b (fun j ↦ f ⟨a + j.val, by omega⟩)
    rw [hright]
    cases xorFin a (fun i ↦ f ⟨i.val, by omega⟩) <;>
      cases xorFin b (fun j ↦ f ⟨a + j.val, by omega⟩) <;>
      cases f ⟨a + b, by omega⟩ <;> rfl

theorem xorFin_mul : ∀ (k m : Nat) (f : Fin (k * m) → Bool),
    xorFin (k * m) f =
      xorFin k (fun a ↦ xorFin m (fun b ↦ f ⟨a.val * m + b.val, by
        have ha := a.isLt; have hb := b.isLt
        have : a.val * m + m ≤ k * m := by
          have hle : a.val + 1 ≤ k := ha
          calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ k * m := Nat.mul_le_mul_right m hle
        omega⟩))
  | 0, m, f => by
    rw [xorFin_cast (Nat.zero_mul m) f]; rfl
  | k + 1, m, f => by
    have hmul : (k + 1) * m = k * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [xorFin_cast hmul f, xorFin_add (k * m) m]
    have hlast := xorFin_succ_last k (fun a ↦ xorFin m (fun b ↦ f ⟨a.val * m + b.val, by
      have ha := a.isLt; have hb := b.isLt
      have : a.val * m + m ≤ (k + 1) * m := by
        have hle : a.val + 1 ≤ k + 1 := ha
        calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (k + 1) * m := Nat.mul_le_mul_right m hle
      omega⟩))
    rw [hlast, xorFin_mul k m (fun x ↦ f ⟨x.val, by omega⟩)]

theorem dotF2_eq_xorFin : ∀ (n : Nat) (u v : BoolVec n),
    dotF2 n u v = xorFin n (fun i ↦ u i && v i)
  | 0, _, _ => rfl
  | n + 1, u, v => by
    simp only [dotF2, xorFin]
    exact congrArg (xor (u 0 && v 0)) (dotF2_eq_xorFin n (tailBool u) (tailBool v))

/-- Standard basis vector `e_b ∈ 𝔽₂ᵐ`. -/
def unitBoolVec (m : Nat) (b : Fin m) : BoolVec m :=
  fun i ↦ i == b

/-- Basis element `e_b = decode(unitBoolVec m b) ∈ F`. -/
def basisElem {F : Type} [CommField F] {m : Nat} (enc : GF2mEncoding F m) (b : Fin m) : F :=
  enc.decode (unitBoolVec m b)

theorem tr_sumFin {F : Type} [CommField F] {m : Nat} (enc : GF2mEncoding F m) :
    ∀ (k : Nat) (f : Fin k → F),
      enc.tr (CommField.sumFin k f) = xorFin k (fun i ↦ enc.tr (f i))
  | 0, _ => enc.tr_zero
  | k + 1, f => by
    simp only [CommField.sumFin, xorFin, enc.tr_add, tr_sumFin enc k]

/-- Prefix mask keeping only bits `< k` of `v : BoolVec m`. -/
private def prefixMask {m : Nat} (k : Nat) (v : BoolVec m) : BoolVec m :=
  fun i ↦ if i.val < k then v i else false

private theorem decode_prefixMask {F : Type} [CommField F] {m : Nat}
    (enc : GF2mEncoding F m) (v : BoolVec m) :
    ∀ (k : Nat) (hk : k ≤ m),
      enc.decode (prefixMask k v) =
        CommField.sumFin k (fun i ↦
          if v ⟨i.val, by omega⟩ then basisElem enc ⟨i.val, by omega⟩ else CommField.zero)
  | 0, _ => by
    have hz : prefixMask 0 v = zeroVec m := by
      funext i; simp [prefixMask, zeroVec]
    rw [hz, enc.decode_zero]
    rfl
  | k + 1, hk => by
    have hsplit : prefixMask (k + 1) v =
        xorVec (prefixMask k v)
          (if v ⟨k, by omega⟩ then unitBoolVec m ⟨k, by omega⟩ else zeroVec m) := by
      funext i
      simp only [prefixMask, xorVec]
      by_cases hi : i.val < k
      · have hlt : i.val < k + 1 := by omega
        have hne : (i == ⟨k, by omega⟩) = false := by
          cases h : (i == ⟨k, by omega⟩)
          · rfl
          · have heq := eq_of_beq h; have : i.val = k := congrArg Fin.val heq; omega
        cases v ⟨k, by omega⟩ <;> simp [hi, hlt, hne, unitBoolVec, zeroVec]
      · by_cases heqk : i.val = k
        · have hlt : i.val < k + 1 := by omega
          have heq : (i == ⟨k, by omega⟩) = true := by
            have hfin : i = ⟨k, by omega⟩ := Fin.ext heqk
            simp [hfin]
          have hvi : v i = v ⟨k, by omega⟩ := congrArg v (Fin.ext heqk)
          cases hv : v ⟨k, by omega⟩ <;> simp [hi, hlt, heq, hvi, hv, unitBoolVec, zeroVec]
        · have hge : ¬ i.val < k + 1 := by omega
          have hne : (i == ⟨k, by omega⟩) = false := by
            cases h : (i == ⟨k, by omega⟩)
            · rfl
            · have heq := eq_of_beq h; have : i.val = k := congrArg Fin.val heq; omega
          cases v ⟨k, by omega⟩ <;> simp [hi, hge, hne, unitBoolVec, zeroVec]
    rw [hsplit, enc.decode_xor, decode_prefixMask enc v k (by omega)]
    have hlast : enc.decode (if v ⟨k, by omega⟩ then unitBoolVec m ⟨k, by omega⟩ else zeroVec m) =
        if v ⟨k, by omega⟩ then basisElem enc ⟨k, by omega⟩ else CommField.zero := by
      cases v ⟨k, by omega⟩
      · exact enc.decode_zero
      · rfl
    rw [hlast]
    have hsum_last : ∀ (n : Nat) (g : Fin (n + 1) → F),
        CommField.sumFin (n + 1) g =
          CommField.add (CommField.sumFin n (fun i ↦ g ⟨i.val, by omega⟩)) (g ⟨n, by omega⟩) := by
      intro n
      induction n with
      | zero => intro g; simp [CommField.sumFin, CommField.zero_add, CommField.add_zero]
      | succ n' ih =>
        intro g
        change CommField.add (g 0) (CommField.sumFin (n' + 1) (fun i ↦ g i.succ)) =
          CommField.add (CommField.add (g 0) (CommField.sumFin n' (fun i ↦ g ⟨i.val + 1, by omega⟩))) (g ⟨n' + 1, by omega⟩)
        rw [ih (fun i ↦ g i.succ), ← CommField.add_assoc]
        rfl
    exact (hsum_last k (fun i ↦
      if v ⟨i.val, by omega⟩ then basisElem enc ⟨i.val, by omega⟩ else CommField.zero)).symm

/-- **Exact `𝔽₂`-Basis Expansion**:
    Every `v : BoolVec m` decodes as `∑_{b < m} v_b · e_b` in `F`. -/
theorem decode_eq_sumFin_basis {F : Type} [CommField F] {m : Nat}
    (enc : GF2mEncoding F m) (v : BoolVec m) :
    enc.decode v =
      CommField.sumFin m (fun b ↦ if v b then basisElem enc b else CommField.zero) := by
  have hall : prefixMask m v = v := by
    funext i; simp [prefixMask, i.isLt]
  have h := decode_prefixMask enc v m (Nat.le_refl m)
  rw [hall] at h
  exact h

theorem decode_eq_zero_iff {F : Type} [CommField F] {m : Nat}
    (enc : GF2mEncoding F m) (v : BoolVec m) :
    enc.decode v = CommField.zero ↔ v = zeroVec m := by
  constructor
  · intro h
    have h1 := congrArg enc.encode h
    rw [enc.encode_decode, ← enc.decode_zero, enc.encode_decode] at h1
    exact h1
  · intro h; subst h; exact enc.decode_zero

/-- Extract the `a`-th `m`-bit field digit from `u : BoolVec (k * m)` and decode it into `F`. -/
def blockDecode {F : Type} [CommField F] {k m : Nat}
    (enc : GF2mEncoding F m) (u : BoolVec (k * m)) (a : Fin k) : F :=
  enc.decode (fun ba : Fin m ↦ u ⟨a.val * m + ba.val, by
    have ha := a.isLt; have hb := ba.isLt
    have : a.val * m + m ≤ k * m := by
      calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ k * m := Nat.mul_le_mul_right m ha
    omega⟩)

/-- Encode a field vector `U : Fin k → F` back into `BoolVec (k * m)` (requires `m > 0`). -/
def blockEncode {F : Type} [CommField F] {k m : Nat} (hm : 0 < m)
    (enc : GF2mEncoding F m) (U : Fin k → F) : BoolVec (k * m) :=
  fun idx ↦
    enc.encode (U ⟨idx.val / m, div_lt_of_lt_mul_right idx.isLt⟩)
      ⟨idx.val % m, Nat.mod_lt idx.val hm⟩

theorem blockDecode_blockEncode {F : Type} [CommField F] {k m : Nat} (hm : 0 < m)
    (enc : GF2mEncoding F m) (U : Fin k → F) (a : Fin k) :
    blockDecode enc (blockEncode hm enc U) a = U a := by
  unfold blockDecode blockEncode
  have hvec : (fun ba : Fin m ↦
      enc.encode (U ⟨(a.val * m + ba.val) / m,
        div_lt_of_lt_mul_right (by
          have ha := a.isLt; have hb := ba.isLt
          have : a.val * m + m ≤ k * m := by
            calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ k * m := Nat.mul_le_mul_right m ha
          omega)⟩)
        ⟨(a.val * m + ba.val) % m, Nat.mod_lt _ hm⟩) = enc.encode (U a) := by
    funext ba
    have hdiv : (a.val * m + ba.val) / m = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ba.isLt, Nat.add_zero]
    have hmod : (a.val * m + ba.val) % m = ba.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ba.isLt]
    have ha_eq : (⟨(a.val * m + ba.val) / m, by omega⟩ : Fin k) = a := Fin.ext hdiv
    have hb_eq : (⟨(a.val * m + ba.val) % m, by omega⟩ : Fin m) = ba := Fin.ext hmod
    rw [ha_eq, hb_eq]
  rw [hvec, enc.decode_encode]

/-- **Explicit `(s * m) × (t * m)` Binary Matrix `B` Induced by `A : Fin s → Fin t → F`**:
    `B_{(a, ba), (b, bb)} = tr(e_{ba} * A_{a, b} * e_{bb}) ∈ Bool`. -/
def traceBinMat {F : Type} [CommField F] {s t m : Nat} (hm : 0 < m)
    (enc : GF2mEncoding F m) (A : Fin s → Fin t → F) :
    Fin (s * m) → BoolVec (t * m) :=
  fun row col ↦
    let a : Fin s := ⟨row.val / m, div_lt_of_lt_mul_right row.isLt⟩
    let ba : Fin m := ⟨row.val % m, Nat.mod_lt row.val hm⟩
    let b : Fin t := ⟨col.val / m, div_lt_of_lt_mul_right col.isLt⟩
    let bb : Fin m := ⟨col.val % m, Nat.mod_lt col.val hm⟩
    enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb)))

theorem sumFin_mul_right {F : Type} [CommField F] : ∀ (n : Nat) (f : Fin n → F) (c : F),
    CommField.sumFin n (fun i ↦ CommField.mul (f i) c) = CommField.mul (CommField.sumFin n f) c
  | 0, _, c => by simp [CommField.sumFin, CommField.zero_mul]
  | n + 1, f, c => by
    simp only [CommField.sumFin, sumFin_mul_right n _ c, CommField.right_distrib]

/-- **Exact Bilinear Trace Identity**:
    `⟨v, Bᵀ u⟩_𝔽₂ = tr(∑_{a < s} ∑_{b < t} blockDecode(u)_a * A_{a, b} * blockDecode(v)_b)`. -/
theorem dotF2_traceBinMat {F : Type} [CommField F] {s t m : Nat} (hm : 0 < m)
    (enc : GF2mEncoding F m) (A : Fin s → Fin t → F)
    (u : BoolVec (s * m)) (v : BoolVec (t * m)) :
    dotF2 (t * m) v (matTransposeVecF2 (s * m) (t * m) (traceBinMat hm enc A) u) =
      enc.tr (CommField.sumFin s (fun a ↦
        CommField.sumFin t (fun b ↦
          CommField.mul (blockDecode enc u a) (CommField.mul (A a b) (blockDecode enc v b))))) := by
  rw [dotF2_eq_xorFin, xorFin_mul]
  -- Expand LHS into 4-way XOR over (b, bb, a, ba)
  have hlhs : xorFin t (fun b ↦ xorFin m (fun bb ↦
      v ⟨b.val * m + bb.val, by
        have hb := b.isLt; have hbb := bb.isLt
        have : b.val * m + m ≤ t * m := by
          calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ t * m := Nat.mul_le_mul_right m hb
        omega⟩ &&
      matTransposeVecF2 (s * m) (t * m) (traceBinMat hm enc A) u ⟨b.val * m + bb.val, by
        have hb := b.isLt; have hbb := bb.isLt
        have : b.val * m + m ≤ t * m := by
          calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ t * m := Nat.mul_le_mul_right m hb
        omega⟩)) =
      xorFin s (fun a ↦ xorFin t (fun b ↦ xorFin m (fun ba ↦ xorFin m (fun bb ↦
        (u ⟨a.val * m + ba.val, by
          have ha := a.isLt; have hba := ba.isLt
          have : a.val * m + m ≤ s * m := by
            calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ s * m := Nat.mul_le_mul_right m ha
          omega⟩ &&
         v ⟨b.val * m + bb.val, by
          have hb := b.isLt; have hbb := bb.isLt
          have : b.val * m + m ≤ t * m := by
            calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ t * m := Nat.mul_le_mul_right m hb
          omega⟩) &&
        enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb))))))) := by
    have hstep1 : ∀ b : Fin t, ∀ bb : Fin m,
        (v ⟨b.val * m + bb.val, by
          have hb := b.isLt; have hbb := bb.isLt
          have : b.val * m + m ≤ t * m := by
            calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ t * m := Nat.mul_le_mul_right m hb
          omega⟩ &&
        matTransposeVecF2 (s * m) (t * m) (traceBinMat hm enc A) u ⟨b.val * m + bb.val, by
          have hb := b.isLt; have hbb := bb.isLt
          have : b.val * m + m ≤ t * m := by
            calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ t * m := Nat.mul_le_mul_right m hb
          omega⟩) =
        xorFin s (fun a ↦ xorFin m (fun ba ↦
          (u ⟨a.val * m + ba.val, by
            have ha := a.isLt; have hba := ba.isLt
            have : a.val * m + m ≤ s * m := by
              calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ s * m := Nat.mul_le_mul_right m ha
            omega⟩ &&
           v ⟨b.val * m + bb.val, by
            have hb := b.isLt; have hbb := bb.isLt
            have : b.val * m + m ≤ t * m := by
              calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ t * m := Nat.mul_le_mul_right m hb
            omega⟩) &&
          enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb))))) := by
      intro b bb
      unfold matTransposeVecF2
      rw [dotF2_eq_xorFin, xorFin_mul, ← xorFin_and_left]
      apply xorFin_congr; intro a
      rw [← xorFin_and_left]
      apply xorFin_congr; intro ba
      unfold traceBinMat
      have ha_div : (a.val * m + ba.val) / m = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ba.isLt, Nat.add_zero]
      have ha_mod : (a.val * m + ba.val) % m = ba.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ba.isLt]
      have hb_div : (b.val * m + bb.val) / m = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt bb.isLt, Nat.add_zero]
      have hb_mod : (b.val * m + bb.val) % m = bb.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bb.isLt]
      have hA_eq : (⟨(a.val * m + ba.val) / m, by omega⟩ : Fin s) = a := Fin.ext ha_div
      have hba_eq : (⟨(a.val * m + ba.val) % m, by omega⟩ : Fin m) = ba := Fin.ext ha_mod
      have hB_eq : (⟨(b.val * m + bb.val) / m, by omega⟩ : Fin t) = b := Fin.ext hb_div
      have hbb_eq : (⟨(b.val * m + bb.val) % m, by omega⟩ : Fin m) = bb := Fin.ext hb_mod
      dsimp only
      rw [hA_eq, hba_eq, hB_eq, hbb_eq]
      cases u ⟨a.val * m + ba.val, _⟩ <;> cases v ⟨b.val * m + bb.val, _⟩ <;>
        cases enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb))) <;> rfl
    rw [xorFin_congr t _ _ (fun b ↦ xorFin_congr m _ _ (fun bb ↦ hstep1 b bb))]
    -- Swap (b, bb, a, ba) -> (a, b, ba, bb)
    have hsw1 : ∀ b : Fin t,
        xorFin m (fun bb ↦ xorFin s (fun a ↦ xorFin m (fun ba ↦
          (u ⟨a.val * m + ba.val, by
            have ha := a.isLt; have hba := ba.isLt
            have : a.val * m + m ≤ s * m := by
              calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ s * m := Nat.mul_le_mul_right m ha
            omega⟩ &&
           v ⟨b.val * m + bb.val, by
            have hb := b.isLt; have hbb := bb.isLt
            have : b.val * m + m ≤ t * m := by
              calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ t * m := Nat.mul_le_mul_right m hb
            omega⟩) &&
          enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb)))))) =
        xorFin s (fun a ↦ xorFin m (fun ba ↦ xorFin m (fun bb ↦
          (u ⟨a.val * m + ba.val, by
            have ha := a.isLt; have hba := ba.isLt
            have : a.val * m + m ≤ s * m := by
              calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ s * m := Nat.mul_le_mul_right m ha
            omega⟩ &&
           v ⟨b.val * m + bb.val, by
            have hb := b.isLt; have hbb := bb.isLt
            have : b.val * m + m ≤ t * m := by
              calc b.val * m + m = (b.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ t * m := Nat.mul_le_mul_right m hb
            omega⟩) &&
          enc.tr (CommField.mul (basisElem enc ba) (CommField.mul (A a b) (basisElem enc bb)))))) := by
      intro b
      rw [xorFin_swap m s]
      apply xorFin_congr; intro a
      exact xorFin_swap m m _
    rw [xorFin_congr t _ _ hsw1, xorFin_swap t s]
  rw [hlhs, tr_sumFin]
  apply xorFin_congr; intro a
  rw [tr_sumFin]
  apply xorFin_congr; intro b
  -- Match inner double sum for fixed (a, b)
  unfold blockDecode
  rw [decode_eq_sumFin_basis enc, decode_eq_sumFin_basis enc]
  rw [← sumFin_mul_right, tr_sumFin]
  apply xorFin_congr; intro ba
  rw [← CommField.sumFin_mul_left, ← CommField.sumFin_mul_left, tr_sumFin]
  apply xorFin_congr; intro bb
  cases hu : u ⟨a.val * m + ba.val, _⟩ <;> cases hv : v ⟨b.val * m + bb.val, _⟩ <;>
    simp [CommField.zero_mul, CommField.mul_zero, enc.tr_zero]

/-- Explicit `s × t` rectangular Cauchy matrix `A_{a,b} = (α_a - β_b)⁻¹` over any `CommField F`. -/
def rectCauchyMat {F : Type} [CommField F] {s t : Nat}
    (α : Fin s → F) (β : Fin t → F) : Fin s → Fin t → F :=
  fun a b ↦ CommField.inv (CommField.sub (α a) (β b))

private theorem sumFin_trunc {F : Type} [CommField F] (s : Nat) :
    ∀ (t : Nat) (hst : s ≤ t) (g : Fin t → F),
      (∀ b : Fin t, ¬ b.val < s → g b = CommField.zero) →
      CommField.sumFin t g = CommField.sumFin s (fun j ↦ g ⟨j.val, by omega⟩)
  | 0, hst, g, _ => by
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | t' + 1, hst, g, hg => by
    by_cases hst' : s ≤ t'
    · have hsum_last : ∀ (n : Nat) (f : Fin (n + 1) → F),
          CommField.sumFin (n + 1) f =
            CommField.add (CommField.sumFin n (fun i ↦ f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩) := by
        intro n; induction n with
        | zero => intro f; simp [CommField.sumFin, CommField.zero_add, CommField.add_zero]
        | succ n' ihn =>
          intro f
          change CommField.add (f 0) (CommField.sumFin (n' + 1) (fun i ↦ f i.succ)) =
            CommField.add (CommField.add (f 0) (CommField.sumFin n' (fun i ↦ f ⟨i.val + 1, by omega⟩))) (f ⟨n' + 1, by omega⟩)
          rw [ihn (fun i ↦ f i.succ), ← CommField.add_assoc]; rfl
      have hlast0 : g ⟨t', by omega⟩ = CommField.zero := hg ⟨t', by omega⟩ (by dsimp only; omega)
      rw [hsum_last t' g, hlast0, CommField.add_zero]
      exact sumFin_trunc s t' hst' (fun i ↦ g ⟨i.val, by omega⟩)
        (fun b hb ↦ hg ⟨b.val, by omega⟩ hb)
    · have heq : s = t' + 1 := by omega
      subst heq
      exact CommField.sumFin_congr _ _ _ (fun _ ↦ rfl)

/-- **Bridge (a) Main Theorem (`cauchyTraceBinMat_hasFullF2RowRank`)**:
    For EVERY commutative field `F`, EVERY `m > 0`, EVERY `s ≤ t`, EVERY `𝔽₂`-linear
    separable `enc : GF2mEncoding F m`, and ANY `s + t` pairwise distinct nodes
    `α : Fin s → F`, `β : Fin t → F`, the explicit `(s * m) × (t * m)` binary matrix
    `traceBinMat hm enc (rectCauchyMat α β)` has **EXACT FULL `𝔽₂` ROW RANK**
    (`HasFullF2RowRank (s * m) (t * m)`)! -/
theorem cauchyTraceBinMat_hasFullF2RowRank {F : Type} [CommField F] {s t m : Nat}
    (hm : 0 < m) (hst : s ≤ t)
    (enc : GF2mEncoding F m)
    (α : Fin s → F) (β : Fin t → F)
    (hα : ∀ i j : Fin s, i ≠ j → α i ≠ α j)
    (hβ : ∀ i j : Fin t, i ≠ j → β i ≠ β j)
    (hαβ : ∀ (i : Fin s) (j : Fin t), α i ≠ β j) :
    HasFullF2RowRank (s * m) (t * m) (traceBinMat hm enc (rectCauchyMat α β)) := by
  intro u hzero
  -- Define s x s transposed Cauchy matrix A_T(j, a) = (β_j - α_a)⁻¹ (so -A_T(j,a) = (α_a - β_j)⁻¹)
  -- Actually even simpler: for each j < s, A_sub(j, a) = rectCauchyMat α β a ⟨j, _⟩ = (α_a - β_j)⁻¹
  -- Note (α_a - β_j) = -(β_j - α_a), so inv(α_a - β_j) = neg(inv(β_j - α_a))!
  let β_sub : Fin s → F := fun j ↦ β ⟨j.val, by omega⟩
  let A_T : Fin s → Fin s → F := fun j a ↦ CommField.inv (CommField.sub (β_sub j) (α a))
  have hAT_inj : ∀ w : Fin s → F,
      (∀ j : Fin s, CommField.sumFin s (fun a ↦ CommField.mul (A_T j a) (w a)) = CommField.zero) →
      ∀ a : Fin s, w a = CommField.zero := by
    intro w hw
    exact CommField.cauchy_injective_all_K s β_sub α w
      (fun i j hij ↦ hβ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (fun heq ↦ hij (Fin.ext (congrArg (@Fin.val t) heq))))
      hα
      (fun i j ↦ (hαβ j ⟨i.val, by omega⟩).symm)
      hw
  -- Note: -(A_T j a) = rectCauchyMat α β a ⟨j, _⟩
  have hneg_inv : ∀ (x y : F), x ≠ y →
      CommField.inv (CommField.sub x y) = CommField.neg (CommField.inv (CommField.sub y x)) := by
    intro x y hxy
    have h1 : CommField.sub x y ≠ CommField.zero := CommField.sub_ne_zero hxy
    have h2 : CommField.sub y x ≠ CommField.zero := CommField.sub_ne_zero hxy.symm
    have hneg_sub : CommField.neg (CommField.sub y x) = CommField.sub x y := by
      apply CommField.neg_eq_of_add_eq_zero
      rw [CommField.sub_add_sub, CommField.sub_self]
    have hprod : CommField.mul (CommField.sub x y) (CommField.neg (CommField.inv (CommField.sub y x))) =
        CommField.one := by
      rw [CommField.mul_neg, ← hneg_sub, CommField.neg_mul, CommField.mul_inv_cancel _ h2]
      apply CommField.neg_eq_of_add_eq_zero
      rw [CommField.neg_add]
    have hcancel := congrArg (CommField.mul (CommField.inv (CommField.sub x y))) hprod
    rw [← CommField.mul_assoc, CommField.inv_mul_cancel h1, CommField.one_mul, CommField.mul_one] at hcancel
    exact hcancel.symm
  -- Apply trace_lift_nondegenerate to w_a = blockDecode enc u a
  have hw_zero : ∀ a : Fin s, blockDecode enc u a = CommField.zero := by
    apply trace_lift_nondegenerate enc A_T hAT_inj (fun a ↦ blockDecode enc u a)
    intro v_sub
    -- Lift v_sub : Fin s → F to V : Fin t → F via neg (so neg cancels neg in hneg_inv!)
    let V : Fin t → F := fun b ↦
      if hb : b.val < s then CommField.neg (v_sub ⟨b.val, hb⟩) else CommField.zero
    let v_bin : BoolVec (t * m) := blockEncode hm enc V
    have hdot0 : dotF2 (t * m) v_bin
        (matTransposeVecF2 (s * m) (t * m) (traceBinMat hm enc (rectCauchyMat α β)) u) = false := by
      rw [hzero, dotF2_zero_right]
    rw [dotF2_traceBinMat hm enc (rectCauchyMat α β) u v_bin] at hdot0
    -- Show the sum over s, t equals ∑_{j < s} v_sub j * ∑_{a < s} A_T j a * blockDecode u a
    have hsum_eq :
        CommField.sumFin s (fun a ↦
          CommField.sumFin t (fun b ↦
            CommField.mul (blockDecode enc u a) (CommField.mul (rectCauchyMat α β a b) (blockDecode enc v_bin b)))) =
        CommField.sumFin s (fun j ↦
          CommField.mul (v_sub j) (CommField.sumFin s (fun a ↦ CommField.mul (A_T j a) (blockDecode enc u a)))) := by
      have hinner : ∀ a : Fin s,
          CommField.sumFin t (fun b ↦
            CommField.mul (blockDecode enc u a) (CommField.mul (rectCauchyMat α β a b) (blockDecode enc v_bin b))) =
          CommField.sumFin s (fun j ↦
            CommField.mul (v_sub j) (CommField.mul (A_T j a) (blockDecode enc u a))) := by
        intro a
        rw [sumFin_trunc s t hst]
        · apply CommField.sumFin_congr; intro j
          rw [blockDecode_blockEncode hm enc V ⟨j.val, by omega⟩]
          dsimp only [V, rectCauchyMat, A_T, β_sub]
          simp only [j.isLt, ↓reduceDIte]
          rw [hneg_inv (α a) (β ⟨j.val, by omega⟩) (hαβ a ⟨j.val, by omega⟩)]
          have hneg_neg : ∀ (x : F), CommField.neg (CommField.neg x) = x := fun x ↦
            CommField.neg_eq_of_add_eq_zero (CommField.neg_add x)
          rw [CommField.neg_mul, CommField.mul_neg, CommField.mul_neg, CommField.mul_neg, hneg_neg]
          have hjeq : (⟨j.val, j.isLt⟩ : Fin s) = j := rfl
          rw [hjeq, CommField.mul_comm (blockDecode enc u a), CommField.mul_assoc,
              CommField.mul_comm (v_sub j) (blockDecode enc u a),
              ← CommField.mul_assoc, CommField.mul_comm _ (v_sub j)]
        · intro b hb
          rw [blockDecode_blockEncode hm enc V b]
          dsimp only [V]
          simp only [hb, ↓reduceDIte, CommField.mul_zero]
      rw [CommField.sumFin_congr s _ _ hinner]
      -- Swap sumFin s (fun a => sumFin s (fun j => ...)) -> sumFin s (fun j => sumFin s (fun a => ...))
      have hswap_sum : ∀ (p q : Nat) (f : Fin p → Fin q → F),
          CommField.sumFin p (fun a ↦ CommField.sumFin q (fun j ↦ f a j)) =
            CommField.sumFin q (fun j ↦ CommField.sumFin p (fun a ↦ f a j)) := by
        intro p; induction p with
        | zero => intro q _; simp [CommField.sumFin, CommField.sumFin_zero]
        | succ p' ihp =>
          intro q f
          simp only [CommField.sumFin, ihp q (fun a j ↦ f a.succ j)]
          have hadd : ∀ (n : Nat) (g1 g2 : Fin n → F),
              CommField.add (CommField.sumFin n g1) (CommField.sumFin n g2) =
                CommField.sumFin n (fun i ↦ CommField.add (g1 i) (g2 i)) := by
            intro n; induction n with
            | zero => intro _ _; simp [CommField.sumFin, CommField.zero_add]
            | succ n' ihn =>
              intro g1 g2
              simp only [CommField.sumFin, ← ihn]
              rw [CommField.add_assoc, ← CommField.add_assoc (CommField.sumFin n' _) (g2 0),
                  CommField.add_comm (CommField.sumFin n' _) (g2 0), CommField.add_assoc (g2 0),
                  ← CommField.add_assoc]
          exact hadd q _ _
      rw [hswap_sum s s]
      apply CommField.sumFin_congr; intro j
      exact CommField.sumFin_mul_left s (v_sub j) _
    rw [← hsum_eq]
    exact hdot0
  -- Recover u = zeroVec (s * m) from blockDecode enc u a = 0 for all a
  funext idx
  let a : Fin s := ⟨idx.val / m, div_lt_of_lt_mul_right idx.isLt⟩
  let ba : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
  have hblock0 : (fun bit : Fin m ↦ u ⟨a.val * m + bit.val, by
    have ha := a.isLt; have hb := bit.isLt
    have : a.val * m + m ≤ s * m := by
      calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ s * m := Nat.mul_le_mul_right m ha
    omega⟩) = zeroVec m :=
    (decode_eq_zero_iff enc _).mp (hw_zero a)
  have hidx_eq : a.val * m + ba.val = idx.val := by
    dsimp only [a, ba]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val m
  have hbit := congrFun hblock0 ba
  have hfin : (⟨a.val * m + ba.val, by
    have ha := a.isLt; have hb := ba.isLt
    have : a.val * m + m ≤ s * m := by
      calc a.val * m + m = (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ s * m := Nat.mul_le_mul_right m ha
    omega⟩ : Fin (s * m)) = idx := Fin.ext hidx_eq
  rw [hfin] at hbit
  exact hbit

/-- **Bridge (a) Direct Orthogonality Corollary**:
    For EVERY `s ≤ t`, `m > 0`, `𝔽₂`-linear separable `enc : GF2mEncoding F m`, and `s + t`
    pairwise distinct nodes `α, β`, the `(2^{s*m}) × (2^{t*m})` Cauchy-Trace quadratic-phase
    unfolding matrix `rectQuadPhaseMat (s*m) (t*m) qL qR (traceBinMat hm enc (rectCauchyMat α β))`
    satisfies **EXACT ROW ORTHOGONALITY** `M Mᵀ = 2^{t*m} I_{2^{s*m}}`! -/
theorem cauchy_trace_rect_orthogonal {F : Type} [CommField F] {s t m : Nat}
    (hm : 0 < m) (hst : s ≤ t)
    (enc : GF2mEncoding F m)
    (α : Fin s → F) (β : Fin t → F)
    (hα : ∀ i j : Fin s, i ≠ j → α i ≠ α j)
    (hβ : ∀ i j : Fin t, i ≠ j → β i ≠ β j)
    (hαβ : ∀ (i : Fin s) (j : Fin t), α i ≠ β j)
    (qL : BoolVec (s * m) → Bool) (qR : BoolVec (t * m) → Bool)
    (u1 u2 : BoolVec (s * m)) :
    sumBoolVec (t * m) (fun v ↦
      rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β)) u1 v *
      rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β)) u2 v) =
      if u1 = u2 then ((2 ^ (t * m) : Nat) : Int) else 0 :=
  rectangular_quadPhase_row_orthogonal (s * m) (t * m) qL qR
    (traceBinMat hm enc (rectCauchyMat α β))
    (cauchyTraceBinMat_hasFullF2RowRank hm hst enc α β hα hβ hαβ) u1 u2

end GenomicSep
