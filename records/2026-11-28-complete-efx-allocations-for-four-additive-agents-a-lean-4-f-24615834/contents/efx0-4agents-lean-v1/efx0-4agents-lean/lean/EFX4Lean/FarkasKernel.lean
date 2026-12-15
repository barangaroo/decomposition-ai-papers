import EFX4Lean.Basic

/-!
# Zero-Mathlib `BTree` Motzkin–Farkas Polyhedral Cone & Chamber Certifier (`D-051` Pattern)

Pure Core-Lean (`v4.34.1`) boolean kernel checker (`decide +kernel`, **0 `native_decide`**)
and soundness theorem for certifying complete `EFX_0` existence on arbitrary polyhedral valuation
cones `P · V < 0, Q · V ≤ 0, V ≥ 0`:

1. **`BTree` $O(\log R)$ Linear-Form Table:** Stores homogeneous integer linear forms `row : List Int`
   of length `n * m`, avoiding `List` $O(R)$ lookup overhead in `decide +kernel`.
2. **Motzkin–Farkas Cone Emptiness (`farkas`):** Certifies that no `V ≥ 0` satisfies
   `∀ rId ∈ activeP, evalForm V r < 0` and `∀ rId ∈ activeQ, evalForm V r ≤ 0` via sparse
   nonnegative integer multipliers `strictTerms` (`∑ λ_a > 0`) and `weakTerms` (`μ_b ≥ 0`)
   whose linear combination has `≥ 0` coefficient on every `(i, g) ∈ Fin n × Fin m`.
3. **Direct `EFX_0` Allocation Certificate (`witness`):** Certifies that a complete allocation
   `A : Alloc n m` satisfies `IsEFX0 V A` across the entire cone `activeQ` by exhibiting, for every
   `i ≠ j` and `g ∈ A_j`, a nonnegative integer combination `weakTerms` of `activeQ` proving
   `bundleVal (V i) A i - bundleValWithout (V i) A j g ≥ 0`.
4. **Binary Hyperplane Case-Split (`split`):** Splits any cone along `r · V < 0` (`left`) vs
   `(-r) · V ≤ 0` (`right`), with a composable `checkConeProof_split` lemma enabling sharded
   parallel `decide +kernel` compilation across files (`D-051`).
-/

namespace EFX4Lean

/-! ### 1. Inductive Binary Trie `BTree` for $O(\log N)$ Kernel Lookups -/

inductive BTree (α : Type) where
  | empty : BTree α
  | node  : Option α → BTree α → BTree α → BTree α

def btreeGet? {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, k + 1 =>
      if k % 2 == 0 then btreeGet? l (k / 2) else btreeGet? r (k / 2)

/-! ### 2. Integer Vector Accessors & Homogeneous Linear Forms on `Val n m` -/

def getZ : Nat → List Int → Int
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: xs => getZ k xs

def getNat : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: xs => getNat k xs

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => (x == y) || memNat x ys

theorem memNat_iff (x : Nat) (ys : List Nat) : memNat x ys = true ↔ x ∈ ys := by
  induction ys with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]

def forallRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => forallRange k p && p k

theorem forallRange_spec : ∀ (n : Nat) (p : Nat → Bool),
    forallRange n p = true → ∀ i : Fin n, p i.val = true
  | 0, _, _, i => i.elim0
  | n + 1, p, h, i => by
    simp only [forallRange, Bool.and_eq_true] at h
    by_cases hi : i.val < n
    · exact forallRange_spec n p h.1 ⟨i.val, hi⟩
    · have hval : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi)
      rw [hval]; exact h.2

def getRowB (rows : BTree (List Int)) (rId : Nat) : List Int :=
  match btreeGet? rows rId with
  | some r => r
  | none => []

def getCoeff (m : Nat) (row : List Int) (i g : Nat) : Int :=
  getZ (i * m + g) row

def evalForm {n m : Nat} (V : Val n m) (row : List Int) : Int :=
  sumFin n fun i ↦ sumFin m fun g ↦ getCoeff m row i.val g.val * V i g

theorem evalForm_nonneg_of_coeffs {n m : Nat} {V : Val n m} (hV : NonnegVal V)
    (c : Nat → Nat → Int) (hc : ∀ (i : Fin n) (g : Fin m), 0 ≤ c i.val g.val) :
    0 ≤ sumFin n (fun i ↦ sumFin m (fun g ↦ c i.val g.val * V i g)) := by
  apply sumFin_nonneg
  intro i
  apply sumFin_nonneg
  intro g
  exact Int.mul_nonneg (hc i g) (hV i g)

def checkNegRow (n m : Nat) (r1 r2 : List Int) : Bool :=
  forallRange n fun i ↦
    forallRange m fun g ↦
      getCoeff m r2 i g == -(getCoeff m r1 i g)

theorem evalForm_neg_of_checkNegRow {n m : Nat} (V : Val n m) {r1 r2 : List Int}
    (h : checkNegRow n m r1 r2 = true) :
    evalForm V r2 = - evalForm V r1 := by
  unfold evalForm
  have h1 : ∀ i : Fin n,
      sumFin m (fun g ↦ getCoeff m r2 i.val g.val * V i g) =
        (-1 : Int) * sumFin m (fun g ↦ getCoeff m r1 i.val g.val * V i g) := by
    intro i
    rw [← sumFin_const_mul]
    apply sumFin_congr
    intro g
    have hi := forallRange_spec n _ h i
    have hig := beq_iff_eq.mp (forallRange_spec m _ hi g)
    rw [hig, Int.neg_mul]
    omega
  rw [sumFin_congr h1, sumFin_const_mul]
  omega

/-! ### 3. Sparse Nonnegative Multiplier Combinations & Motzkin–Farkas Soundness -/

def validTerms (active : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (rId, _) :: rest => memNat rId active && validTerms active rest

def hasPosWeight : List (Nat × Nat) → Bool
  | [] => false
  | (_, w) :: rest => decide (0 < w) || hasPosWeight rest

def termsCoeff (m : Nat) (rows : BTree (List Int)) : List (Nat × Nat) → Nat → Nat → Int
  | [], _, _ => 0
  | (rId, w) :: rest, i, g =>
      (w : Int) * getCoeff m (getRowB rows rId) i g + termsCoeff m rows rest i g

def evalTerms {n m : Nat} (V : Val n m) (rows : BTree (List Int)) : List (Nat × Nat) → Int
  | [] => 0
  | (rId, w) :: rest => (w : Int) * evalForm V (getRowB rows rId) + evalTerms V rows rest

theorem evalTerms_eq_sumFin {n m : Nat} (V : Val n m) (rows : BTree (List Int)) :
    ∀ (ts : List (Nat × Nat)),
      evalTerms V rows ts =
        sumFin n (fun i ↦ sumFin m (fun g ↦ termsCoeff m rows ts i.val g.val * V i g))
  | [] => by
    simp only [evalTerms, termsCoeff, Int.zero_mul]
    have h0 : ∀ i : Fin n, sumFin m (fun _ : Fin m ↦ (0 : Int)) = 0 := fun _ ↦ sumFin_zero m
    rw [sumFin_congr h0, sumFin_zero]
  | (rId, w) :: rest => by
    simp only [evalTerms, evalTerms_eq_sumFin V rows rest]
    unfold evalForm
    rw [← sumFin_const_mul]
    have hinner : ∀ i : Fin n,
        (w : Int) * sumFin m (fun g ↦ getCoeff m (getRowB rows rId) i.val g.val * V i g) =
          sumFin m (fun g ↦ ((w : Int) * getCoeff m (getRowB rows rId) i.val g.val) * V i g) := by
      intro i
      rw [← sumFin_const_mul]
      apply sumFin_congr
      intro g
      exact (Int.mul_assoc _ _ _).symm
    rw [sumFin_congr hinner, ← sumFin_add]
    apply sumFin_congr
    intro i
    rw [← sumFin_add]
    apply sumFin_congr
    intro g
    simp [termsCoeff, Int.add_mul]

def ConeHolds {n m : Nat} (V : Val n m) (rows : BTree (List Int))
    (activeP activeQ : List Nat) : Prop :=
  (∀ rId ∈ activeP, evalForm V (getRowB rows rId) < 0) ∧
  (∀ rId ∈ activeQ, evalForm V (getRowB rows rId) ≤ 0)

theorem evalTerms_weak_nonpos {n m : Nat} {V : Val n m} {rows : BTree (List Int)}
    {activeQ : List Nat} (hQ : ∀ rId ∈ activeQ, evalForm V (getRowB rows rId) ≤ 0) :
    ∀ {ts : List (Nat × Nat)}, validTerms activeQ ts = true → evalTerms V rows ts ≤ 0
  | [], _ => Int.le_refl 0
  | (rId, w) :: rest, hv => by
    simp only [validTerms, Bool.and_eq_true, memNat_iff] at hv
    simp only [evalTerms]
    have hr := hQ rId hv.1
    have hw : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
    have h1 : (w : Int) * evalForm V (getRowB rows rId) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hw hr
    have h2 := evalTerms_weak_nonpos hQ hv.2
    omega

theorem evalTerms_strict_neg {n m : Nat} {V : Val n m} {rows : BTree (List Int)}
    {activeP : List Nat} (hP : ∀ rId ∈ activeP, evalForm V (getRowB rows rId) < 0) :
    ∀ {ts : List (Nat × Nat)},
      validTerms activeP ts = true → hasPosWeight ts = true → evalTerms V rows ts < 0
  | [], _, hpos => Bool.noConfusion hpos
  | (rId, w) :: rest, hv, hpos => by
    simp only [validTerms, Bool.and_eq_true, memNat_iff] at hv
    simp only [hasPosWeight, Bool.or_eq_true, decide_eq_true_eq] at hpos
    simp only [evalTerms]
    have hr : evalForm V (getRowB rows rId) < 0 := hP rId hv.1
    rcases hpos with hw_pos | hrest_pos
    · have hw1 : (1 : Int) ≤ (w : Int) := by omega
      have hneg1 : evalForm V (getRowB rows rId) ≤ -1 := by omega
      have h1 : (w : Int) * evalForm V (getRowB rows rId) ≤ -1 := by
        have hm := Int.mul_le_mul_of_nonneg_left hneg1 (by omega : (0 : Int) ≤ (w : Int))
        omega
      have hP_weak : ∀ x ∈ activeP, evalForm V (getRowB rows x) ≤ 0 :=
        fun x hx ↦ Int.le_of_lt (hP x hx)
      have h2 := evalTerms_weak_nonpos hP_weak hv.2
      omega
    · have hw0 : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
      have h1 : (w : Int) * evalForm V (getRowB rows rId) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hw0 (Int.le_of_lt hr)
      have h2 := evalTerms_strict_neg hP hv.2 hrest_pos
      omega

def checkFarkasEmpty (n m : Nat) (rows : BTree (List Int))
    (activeP activeQ : List Nat) (strictTerms weakTerms : List (Nat × Nat)) : Bool :=
  hasPosWeight strictTerms &&
  validTerms activeP strictTerms &&
  validTerms activeQ weakTerms &&
  (forallRange n fun i ↦
    forallRange m fun g ↦
      decide (0 ≤ termsCoeff m rows strictTerms i g + termsCoeff m rows weakTerms i g))

/-- **Exact Integer Motzkin–Farkas Cone Emptiness Theorem (`0 native_decide`):** -/
theorem farkas_empty_sound {n m : Nat} {V : Val n m} (hV : NonnegVal V)
    {rows : BTree (List Int)} {activeP activeQ : List Nat}
    (hCone : ConeHolds V rows activeP activeQ)
    {strictTerms weakTerms : List (Nat × Nat)}
    (hCert : checkFarkasEmpty n m rows activeP activeQ strictTerms weakTerms = true) :
    False := by
  simp only [checkFarkasEmpty, Bool.and_eq_true] at hCert
  obtain ⟨⟨⟨hPos, hValP⟩, hValQ⟩, hNonneg⟩ := hCert
  have hlt : evalTerms V rows strictTerms < 0 :=
    evalTerms_strict_neg hCone.1 hValP hPos
  have hle : evalTerms V rows weakTerms ≤ 0 :=
    evalTerms_weak_nonpos hCone.2 hValQ
  have hsum_neg : evalTerms V rows strictTerms + evalTerms V rows weakTerms < 0 := by omega
  rw [evalTerms_eq_sumFin, evalTerms_eq_sumFin, ← sumFin_add] at hsum_neg
  have hcomb : ∀ i : Fin n,
      sumFin m (fun g ↦ termsCoeff m rows strictTerms i.val g.val * V i g) +
      sumFin m (fun g ↦ termsCoeff m rows weakTerms i.val g.val * V i g) =
      sumFin m (fun g ↦
        (termsCoeff m rows strictTerms i.val g.val +
         termsCoeff m rows weakTerms i.val g.val) * V i g) := by
    intro i
    rw [← sumFin_add]
    apply sumFin_congr
    intro g
    exact (Int.add_mul _ _ _).symm
  rw [sumFin_congr hcomb] at hsum_neg
  have hsum_nonneg : 0 ≤ sumFin n (fun i ↦ sumFin m (fun g ↦
      (termsCoeff m rows strictTerms i.val g.val +
       termsCoeff m rows weakTerms i.val g.val) * V i g)) := by
    apply evalForm_nonneg_of_coeffs hV
      (fun i g ↦ termsCoeff m rows strictTerms i g + termsCoeff m rows weakTerms i g)
    intro i g
    exact of_decide_eq_true (forallRange_spec m _ (forallRange_spec n _ hNonneg i) g)
  omega

/-! ### 4. Allocation Witness & Inductive Polyhedral Proof Tree `ConeProof` -/

def decodeAlloc (n : Nat) (hn : 0 < n) {m : Nat} (allocList : List Nat) : Alloc n m :=
  fun g ↦
    let a := getNat g.val allocList
    if h : a < n then ⟨a, h⟩ else ⟨0, hn⟩

def checkAllocBounds (n m : Nat) (allocList : List Nat) : Bool :=
  (allocList.length == m) && forallRange m fun g ↦ decide (getNat g allocList < n)

def efxSlackCoeff (_m : Nat) (allocList : List Nat) (i j g i' g' : Nat) : Int :=
  if i' == i then
    let owner := getNat g' allocList
    (if owner == i then (1 : Int) else 0) -
      (if (owner == j) && (g' != g) then (1 : Int) else 0)
  else 0

theorem eval_efxSlackCoeff {n m : Nat} (hn : 0 < n) (V : Val n m) (allocList : List Nat)
    (hBnd : checkAllocBounds n m allocList = true) (i j : Fin n) (g : Fin m) :
    sumFin n (fun i' ↦ sumFin m (fun g' ↦
        efxSlackCoeff m allocList i.val j.val g.val i'.val g'.val * V i' g')) =
      bundleVal (V i) (decodeAlloc n hn allocList) i -
        bundleValWithout (V i) (decodeAlloc n hn allocList) j g := by
  simp only [checkAllocBounds, Bool.and_eq_true] at hBnd
  have hOwner : ∀ g' : Fin m, (decodeAlloc n hn allocList g').val = getNat g'.val allocList := by
    intro g'
    have hlt := of_decide_eq_true (forallRange_spec m _ hBnd.2 g')
    simp [decodeAlloc, hlt]
  have hOuter : ∀ i' : Fin n,
      sumFin m (fun g' ↦
        efxSlackCoeff m allocList i.val j.val g.val i'.val g'.val * V i' g') =
      if i' == i then
        bundleVal (V i) (decodeAlloc n hn allocList) i -
          bundleValWithout (V i) (decodeAlloc n hn allocList) j g
      else 0 := by
    intro i'
    by_cases hii : i' = i
    · subst hii
      simp only [beq_self_eq_true, ↓reduceIte, bundleVal, bundleValWithout, ← sumFin_sub]
      apply sumFin_congr
      intro g'
      have ho := hOwner g'
      have hbeq_i : (decodeAlloc n hn allocList g' == i') = (getNat g'.val allocList == i'.val) := by
        cases h1 : (decodeAlloc n hn allocList g' == i') <;>
        cases h2 : (getNat g'.val allocList == i'.val)
        · rfl
        · exfalso
          have e2 := beq_iff_eq.mp h2
          exact (beq_eq_false_iff_ne.mp h1) (Fin.ext (ho.trans e2))
        · exfalso
          have e1 := congrArg Fin.val (beq_iff_eq.mp h1)
          exact (beq_eq_false_iff_ne.mp h2) (ho.symm.trans e1)
        · rfl
      have hbeq_j : (decodeAlloc n hn allocList g' == j) = (getNat g'.val allocList == j.val) := by
        cases h1 : (decodeAlloc n hn allocList g' == j) <;>
        cases h2 : (getNat g'.val allocList == j.val)
        · rfl
        · exfalso
          have e2 := beq_iff_eq.mp h2
          exact (beq_eq_false_iff_ne.mp h1) (Fin.ext (ho.trans e2))
        · exfalso
          have e1 := congrArg Fin.val (beq_iff_eq.mp h1)
          exact (beq_eq_false_iff_ne.mp h2) (ho.symm.trans e1)
        · rfl
      have hbne_g : (g' != g) = (g'.val != g.val) := by
        cases h1 : (g' == g) <;> cases h2 : (g'.val == g.val)
        · simp [bne, h1, h2]
        · exfalso; exact (beq_eq_false_iff_ne.mp h1) (Fin.ext (beq_iff_eq.mp h2))
        · exfalso; exact (beq_eq_false_iff_ne.mp h2) (congrArg Fin.val (beq_iff_eq.mp h1))
        · simp [bne, h1, h2]
      unfold efxSlackCoeff
      simp only [beq_self_eq_true, ↓reduceIte, hbeq_i, hbeq_j, hbne_g]
      cases (getNat g'.val allocList == i'.val) <;>
      cases ((getNat g'.val allocList == j.val) && (g'.val != g.val)) <;>
      simp <;> omega
    · have hne_val : (i'.val == i.val) = false :=
        beq_eq_false_iff_ne.mpr (fun e ↦ hii (Fin.ext e))
      have hne_fin : (i' == i) = false := beq_eq_false_iff_ne.mpr hii
      rw [hne_fin]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_congr (g := fun _ ↦ 0)]
      · exact sumFin_zero m
      · intro g'
        simp [efxSlackCoeff, hne_val]
  rw [sumFin_congr hOuter, sumFin_single _ i]

def findTripleWitness (i j g : Nat) :
    List (Nat × Nat × Nat × List (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | (i', j', g', wt) :: rest =>
      if (i' == i) && (j' == j) && (g' == g) then wt
      else findTripleWitness i j g rest

def checkAllocWitness (n m : Nat) (rows : BTree (List Int)) (activeQ : List Nat)
    (allocList : List Nat) (wits : List (Nat × Nat × Nat × List (Nat × Nat))) : Bool :=
  checkAllocBounds n m allocList &&
  (forallRange n fun i ↦
    forallRange n fun j ↦
      forallRange m fun g ↦
        if (i != j) && (getNat g allocList == j) then
          let wt := findTripleWitness i j g wits
          validTerms activeQ wt &&
          (forallRange n fun i' ↦
            forallRange m fun g' ↦
              decide (0 ≤ efxSlackCoeff m allocList i j g i' g' + termsCoeff m rows wt i' g'))
        else true)

theorem allocWitness_sound {n m : Nat} (hn : 0 < n) {V : Val n m} (hV : NonnegVal V)
    {rows : BTree (List Int)} {activeQ : List Nat}
    (hQ : ∀ rId ∈ activeQ, evalForm V (getRowB rows rId) ≤ 0)
    {allocList : List Nat} {wits : List (Nat × Nat × Nat × List (Nat × Nat))}
    (hChk : checkAllocWitness n m rows activeQ allocList wits = true) :
    IsEFX0 V (decodeAlloc n hn allocList) := by
  simp only [checkAllocWitness, Bool.and_eq_true] at hChk
  obtain ⟨hBnd, hAll⟩ := hChk
  intro i j g hij hAg
  have hBnd_copy := hBnd
  simp only [checkAllocBounds, Bool.and_eq_true] at hBnd_copy
  have hlt := of_decide_eq_true (forallRange_spec m _ hBnd_copy.2 g)
  have hOwner : getNat g.val allocList = j.val := by
    have := congrArg Fin.val hAg
    simpa [decodeAlloc, hlt] using this
  have hcell := forallRange_spec m _ (forallRange_spec n _ (forallRange_spec n _ hAll i) j) g
  have hijB : (i.val != j.val) = true := by
    simp [bne, beq_eq_false_iff_ne.mpr (fun e ↦ hij (Fin.ext e))]
  have hAgB : (getNat g.val allocList == j.val) = true := beq_iff_eq.mpr hOwner
  simp only [hijB, hAgB, and_self, ↓reduceIte, Bool.and_eq_true] at hcell
  let wt := findTripleWitness i.val j.val g.val wits
  have hwt_val : validTerms activeQ wt = true := hcell.1
  have hwt_le : evalTerms V rows wt ≤ 0 := evalTerms_weak_nonpos hQ hwt_val
  rw [evalTerms_eq_sumFin] at hwt_le
  have hnonneg : 0 ≤ sumFin n (fun i' ↦ sumFin m (fun g' ↦
      (efxSlackCoeff m allocList i.val j.val g.val i'.val g'.val +
       termsCoeff m rows wt i'.val g'.val) * V i' g')) := by
    apply evalForm_nonneg_of_coeffs hV
      (fun i' g' ↦ efxSlackCoeff m allocList i.val j.val g.val i' g' + termsCoeff m rows wt i' g')
    intro i' g'
    exact of_decide_eq_true (forallRange_spec m _ (forallRange_spec n _ hcell.2 i') g')
  have hsplit : ∀ i' : Fin n,
      sumFin m (fun g' ↦
        (efxSlackCoeff m allocList i.val j.val g.val i'.val g'.val +
         termsCoeff m rows wt i'.val g'.val) * V i' g') =
      sumFin m (fun g' ↦
        efxSlackCoeff m allocList i.val j.val g.val i'.val g'.val * V i' g') +
      sumFin m (fun g' ↦ termsCoeff m rows wt i'.val g'.val * V i' g') := by
    intro i'
    rw [← sumFin_add]
    apply sumFin_congr
    intro g'
    exact Int.add_mul _ _ _
  rw [sumFin_congr hsplit, sumFin_add, eval_efxSlackCoeff hn V allocList hBnd i j g] at hnonneg
  omega

/-- Inductive Polyhedral Proof Certificate:
- `farkas`: current cone `(activeP, activeQ)` is empty via integer Motzkin–Farkas multipliers
- `witness`: explicit complete allocation `allocList` is `EFX_0` on the entire cone `activeQ`
- `split`: binary hyperplane split `r · V < 0` (`left`) vs `(-r) · V ≤ 0` (`right`) -/
inductive ConeProof where
  | farkas  (strictTerms weakTerms : List (Nat × Nat)) : ConeProof
  | witness (allocList : List Nat) (wits : List (Nat × Nat × Nat × List (Nat × Nat))) : ConeProof
  | split   (rId negRId : Nat) (left right : ConeProof) : ConeProof

def checkConeProof (n m : Nat) (rows : BTree (List Int))
    (activeP activeQ : List Nat) : ConeProof → Bool
  | .farkas sTerms wTerms =>
      checkFarkasEmpty n m rows activeP activeQ sTerms wTerms
  | .witness allocList wits =>
      checkAllocWitness n m rows activeQ allocList wits
  | .split rId negRId left right =>
      checkNegRow n m (getRowB rows rId) (getRowB rows negRId) &&
      checkConeProof n m rows (rId :: activeP) activeQ left &&
      checkConeProof n m rows activeP (negRId :: activeQ) right

/-- Sharding composition lemma (`D-051`): allows left and right subtrees to be checked in
separate `.lean` shard files by `decide +kernel` and stitched in $O(1)$ kernel time. -/
theorem checkConeProof_split_stitch (n m : Nat) (rows : BTree (List Int))
    (activeP activeQ : List Nat) (rId negRId : Nat) (left right : ConeProof)
    (hNeg : checkNegRow n m (getRowB rows rId) (getRowB rows negRId) = true)
    (hL : checkConeProof n m rows (rId :: activeP) activeQ left = true)
    (hR : checkConeProof n m rows activeP (negRId :: activeQ) right = true) :
    checkConeProof n m rows activeP activeQ (.split rId negRId left right) = true := by
  simp [checkConeProof, hNeg, hL, hR]

/-- **Main Polyhedral Chamber Soundness Theorem (`0 sorryAx`, `0 native_decide`):**
Whenever `checkConeProof n m rows activeP activeQ pf = true`, every nonnegative integer valuation
`V : Val n m` in the cone `(activeP, activeQ)` admits a complete `EFX_0` allocation! -/
theorem exists_efx0_of_coneProof {n m : Nat} (hn : 0 < n) (rows : BTree (List Int)) :
    ∀ (pf : ConeProof) (activeP activeQ : List Nat) (V : Val n m),
      NonnegVal V →
      ConeHolds V rows activeP activeQ →
      checkConeProof n m rows activeP activeQ pf = true →
      ∃ A : Alloc n m, IsEFX0 V A
  | .farkas sTerms wTerms, activeP, activeQ, V, hV, hCone, hChk =>
      False.elim (farkas_empty_sound hV hCone hChk)
  | .witness allocList wits, _, activeQ, V, hV, hCone, hChk =>
      ⟨decodeAlloc n hn allocList, allocWitness_sound hn hV hCone.2 hChk⟩
  | .split rId negRId left right, activeP, activeQ, V, hV, hCone, hChk => by
      simp only [checkConeProof, Bool.and_eq_true] at hChk
      obtain ⟨⟨hNeg, hL⟩, hR⟩ := hChk
      by_cases hlt : evalForm V (getRowB rows rId) < 0
      · have hConeL : ConeHolds V rows (rId :: activeP) activeQ := by
          refine ⟨?_, hCone.2⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hlt
          · exact hCone.1 x hmem
        exact exists_efx0_of_coneProof hn rows left (rId :: activeP) activeQ V hV hConeL hL
      · have hge : 0 ≤ evalForm V (getRowB rows rId) := Int.not_lt.mp hlt
        have hnegEq := evalForm_neg_of_checkNegRow V hNeg
        have hle : evalForm V (getRowB rows negRId) ≤ 0 := by omega
        have hConeR : ConeHolds V rows activeP (negRId :: activeQ) := by
          refine ⟨hCone.1, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hle
          · exact hCone.2 x hmem
        exact exists_efx0_of_coneProof hn rows right activeP (negRId :: activeQ) V hV hConeR hR

end EFX4Lean
