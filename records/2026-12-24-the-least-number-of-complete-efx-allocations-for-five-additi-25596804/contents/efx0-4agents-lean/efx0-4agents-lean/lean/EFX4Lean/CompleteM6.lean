import EFX4Lean.Basic
import EFX4Lean.Reductions

/-!
# Partial `EFX` Champion-Graph Engine & Unconditional Complete `EFX_0` for `n = 4, m ≤ 6`

Zero-Mathlib Core-Lean (`v4.34.1`) formalization (`0 sorryAx`, `0 native_decide`) of:
1. Boolean bundle masks `Mask m := Fin m → Bool`, `countFin`, `maskVal`, `SafeSet`, and partial
   allocations `PAlloc m := Fin m → Option (Fin 4)`.
2. Minimum preferred sets (`mpsOpt`), `kappa`, most envious agents (`isMEA`), `g`-champions
   (`isChamp`), Mahara's decomposition lemma (`champ_decompose_bounds`, `champ_1agent_envies`),
   and single-`g` / pure-envy Pareto-improvable cycle rotation (`step_pure_envy_cycle`,
   `step_single_champ_cycle`).
3. Kernel-verified 4-vertex directed cycle extractor `extractCycle4` (`decide +kernel` over all
   $4^4 = 256$ endomaps `Fin 4 → Fin 4`).
4. Bounded integer lexicographic potential `lexScore` (`0 ≤ lexScore W X < B^4`) and unconditional
   proof of `exists_complete_efx0_4agents_m_le_6` (`∀ m ≤ 6, ∀ V : Val 4 m, NonnegVal V → ∃ A, IsEFX0 V A`).
-/

namespace EFX4Lean

def ag0 : Fin 4 := ⟨0, by decide⟩
def ag1 : Fin 4 := ⟨1, by decide⟩
def ag2 : Fin 4 := ⟨2, by decide⟩
def ag3 : Fin 4 := ⟨3, by decide⟩

@[simp] theorem ag0_val : ag0.val = 0 := rfl
@[simp] theorem ag1_val : ag1.val = 1 := rfl
@[simp] theorem ag2_val : ag2.val = 2 := rfl
@[simp] theorem ag3_val : ag3.val = 3 := rfl

theorem fin4_cases (k : Fin 4) : k = ag0 ∨ k = ag1 ∨ k = ag2 ∨ k = ag3 := by
  match k with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; left; rfl
  | ⟨3, _⟩ => right; right; right; rfl

/-! ### 1. Boolean Bundle Masks, Cardinality `countFin`, and `maskVal` -/

abbrev Mask (m : Nat) : Type := Fin m → Bool

def maskVal {m : Nat} (w : Fin m → Int) (S : Mask m) : Int :=
  sumFin m (fun x ↦ if S x then w x else 0)

def countFin : (m : Nat) → Mask m → Nat
  | 0, _ => 0
  | m + 1, S =>
      countFin m (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        if S ⟨m, Nat.lt_succ_self m⟩ then 1 else 0

def dropGood {m : Nat} (S : Mask m) (h : Fin m) : Mask m :=
  fun x ↦ S x && (x != h)

def addGood {m : Nat} (S : Mask m) (g : Fin m) : Mask m :=
  fun x ↦ S x || (x == g)

def subMask {m : Nat} (T S : Mask m) : Bool :=
  forallFin m (fun x ↦ !T x || S x)

theorem countFin_congr {m : Nat} {S T : Mask m} (h : ∀ x, S x = T x) :
    countFin m S = countFin m T := by
  rw [funext h]

theorem subMask_iff {m : Nat} (T S : Mask m) :
    subMask T S = true ↔ ∀ x : Fin m, T x = true → S x = true := by
  unfold subMask
  rw [forallFin_iff]
  constructor
  · intro h x hTx
    have hx := h x
    simp [hTx] at hx
    exact hx
  · intro h x
    cases hTx : T x
    · simp
    · simp [h x hTx]

theorem countFin_zero_iff : ∀ {m : Nat} (S : Mask m),
    countFin m S = 0 ↔ ∀ x : Fin m, S x = false
  | 0, _ => ⟨fun _ x ↦ x.elim0, fun _ ↦ rfl⟩
  | m + 1, S => by
    simp only [countFin]
    constructor
    · intro h0 x
      have hlastF : S ⟨m, Nat.lt_succ_self m⟩ = false := by
        cases hs : S ⟨m, Nat.lt_succ_self m⟩
        · rfl
        · rw [hs] at h0; simp at h0
      rw [hlastF] at h0
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0
      have hpre := (countFin_zero_iff _).mp h0
      by_cases hxm : x.val < m
      · have hx_eq : x = ⟨x.val, Nat.lt_succ_of_lt hxm⟩ := Fin.ext rfl
        rw [hx_eq]; exact hpre ⟨x.val, hxm⟩
      · have hx_eq : x = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
        rw [hx_eq]; exact hlastF
    · intro hall
      have hpre : countFin m (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 :=
        (countFin_zero_iff _).mpr (fun i ↦ hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [hpre, hall ⟨m, Nat.lt_succ_self m⟩]
      rfl

theorem maskVal_zero_of_countFin_zero {m : Nat} (w : Fin m → Int) {S : Mask m}
    (h0 : countFin m S = 0) : maskVal w S = 0 := by
  have hall := (countFin_zero_iff S).mp h0
  unfold maskVal
  rw [sumFin_congr (g := fun _ ↦ 0)]
  · exact sumFin_zero m
  · intro x; rw [hall x]; rfl

theorem maskVal_single {m : Nat} (w : Fin m → Int) (g : Fin m) :
    maskVal w (fun x ↦ x == g) = w g := by
  unfold maskVal
  have hcongr : ∀ x : Fin m,
      (if (x == g) = true then w x else 0) = (if x == g then w g else 0) := by
    intro x
    by_cases hxg : x = g
    · subst hxg; simp
    · have hb : (x == g) = false := beq_eq_false_iff_ne.mpr hxg
      simp [hb]
  rw [sumFin_congr hcongr, sumFin_single (w g) g]

theorem maskVal_nonneg_of_pos {n m : Nat} {W : Val n m} (hW : PosVal W)
    (i : Fin n) (S : Mask m) : 0 ≤ maskVal (W i) S := by
  unfold maskVal
  apply sumFin_nonneg
  intro x
  cases S x
  · exact Int.le_refl 0
  · exact Int.le_of_lt (hW i x)

theorem maskVal_le_of_subMask {n m : Nat} {W : Val n m} (hW : PosVal W)
    (i : Fin n) {T S : Mask m} (hsub : subMask T S = true) :
    maskVal (W i) T ≤ maskVal (W i) S := by
  have hs := (subMask_iff T S).mp hsub
  unfold maskVal
  apply sumFin_le_sumFin
  intro x
  cases hTx : T x
  · cases S x
    · exact Int.le_refl 0
    · exact Int.le_of_lt (hW i x)
  · rw [hs x hTx]
    exact Int.le_refl _

theorem countFin_le_and_eq : ∀ {m : Nat} {T S : Mask m},
    (∀ x : Fin m, T x = true → S x = true) →
    countFin m T ≤ countFin m S ∧ (countFin m T = countFin m S → T = S)
  | 0, _, _, _ => ⟨Nat.le_refl 0, fun _ ↦ funext fun x ↦ x.elim0⟩
  | m + 1, T, S, hsub => by
    let T' : Mask m := fun i ↦ T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let S' : Mask m := fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih := countFin_le_and_eq (T := T') (S := S')
      (fun i hTi ↦ hsub ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hTi)
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have htop_le : (if T top then 1 else 0) ≤ (if S top then 1 else 0) := by
      cases hTt : T top
      · simp
      · simp [hsub top hTt]
    constructor
    · change countFin m T' + (if T top then 1 else 0) ≤ countFin m S' + (if S top then 1 else 0)
      have h1 := ih.1
      omega
    · intro heq
      change countFin m T' + (if T top then 1 else 0) = countFin m S' + (if S top then 1 else 0) at heq
      have h1 := ih.1
      have heqPre : countFin m T' = countFin m S' := by omega
      have heqTop : (if T top then 1 else 0) = (if S top then 1 else 0) := by omega
      have hPreEq := ih.2 heqPre
      have hTopB : T top = S top := by
        cases hTt : T top <;> cases hSt : S top
        · rfl
        · rw [hTt, hSt] at heqTop; simp at heqTop
        · exfalso; rw [hsub top hTt] at hSt; exact Bool.noConfusion hSt
        · rfl
      funext x
      by_cases hxm : x.val < m
      · have hx_eq : x = ⟨x.val, Nat.lt_succ_of_lt hxm⟩ := Fin.ext rfl
        rw [hx_eq]
        exact congrFun hPreEq ⟨x.val, hxm⟩
      · have hx_eq : x = top :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
        rw [hx_eq, hTopB]

theorem countFin_single : ∀ {m : Nat} (g : Fin m),
    countFin m (fun x ↦ x == g) = 1
  | 0, g => g.elim0
  | m + 1, g => by
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    change countFin m (fun i ↦ (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == g) +
      (if (top == g) = true then 1 else 0) = 1
    by_cases hgm : g.val = m
    · have hg_eq : g = top := Fin.ext hgm
      rw [hg_eq]
      have h0 : countFin m (fun i : Fin m ↦ (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == top) = 0 := by
        rw [countFin_zero_iff]
        intro i
        exact beq_eq_false_iff_ne.mpr (fun e ↦ by
          have hv := congrArg Fin.val e; dsimp [top] at hv; omega)
      rw [h0]
      simp
    · have hlt : g.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) hgm
      have hlast : (top == g) = false :=
        beq_eq_false_iff_ne.mpr (fun e ↦ hgm (congrArg Fin.val e).symm)
      have hcongr : countFin m (fun i : Fin m ↦ (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == g) =
          countFin m (fun i : Fin m ↦ i == ⟨g.val, hlt⟩) := by
        apply countFin_congr
        intro i
        by_cases hi : i.val = g.val
        · rw [beq_iff_eq.mpr (Fin.ext hi : (⟨i.val, _⟩ : Fin (m + 1)) = g),
              beq_iff_eq.mpr (Fin.ext hi : i = ⟨g.val, hlt⟩)]
        · rw [beq_eq_false_iff_ne.mpr (fun e ↦ hi (congrArg Fin.val e)),
              beq_eq_false_iff_ne.mpr (fun e ↦ hi (congrArg Fin.val e))]
      rw [hcongr, countFin_single ⟨g.val, hlt⟩, hlast]
      simp

theorem countFin_disjoint_or : ∀ {m : Nat} (A B : Mask m),
    (∀ x : Fin m, ¬ (A x = true ∧ B x = true)) →
    countFin m (fun x ↦ A x || B x) = countFin m A + countFin m B
  | 0, _, _, _ => rfl
  | m + 1, A, B, hdisj => by
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let A' : Mask m := fun i ↦ A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let B' : Mask m := fun i ↦ B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    change countFin m (fun i ↦ A' i || B' i) + (if (A top || B top) = true then 1 else 0) =
      (countFin m A' + if A top = true then 1 else 0) +
      (countFin m B' + if B top = true then 1 else 0)
    have ih := countFin_disjoint_or A' B' (fun i h ↦ hdisj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ h)
    rw [ih]
    have htop := hdisj top
    cases hAt : A top <;> cases hBt : B top
    · simp
    · simp; omega
    · simp; omega
    · exfalso; exact htop ⟨hAt, hBt⟩

theorem countFin_addGood {m : Nat} {S : Mask m} {g : Fin m} (hSg : S g = false) :
    countFin m (addGood S g) = countFin m S + 1 := by
  unfold addGood
  rw [countFin_disjoint_or S (fun x ↦ x == g)]
  · rw [countFin_single g]
  · intro x ⟨hSx, hxg⟩
    rw [beq_iff_eq.mp hxg, hSg] at hSx
    exact Bool.noConfusion hSx

theorem countFin_dropGood {m : Nat} {S : Mask m} {h : Fin m} (hSh : S h = true) :
    countFin m (dropGood S h) + 1 = countFin m S := by
  have heq : S = addGood (dropGood S h) h := by
    funext x
    unfold addGood dropGood
    by_cases hxh : x = h
    · subst hxh; simp [hSh]
    · have hb : (x == h) = false := beq_eq_false_iff_ne.mpr hxh
      have hbn : (x != h) = true := by simp [bne, hb]
      simp [hb, hbn]
  have hfalse : dropGood S h h = false := by simp [dropGood]
  conv => rhs; rw [heq]
  rw [countFin_addGood hfalse]

theorem maskVal_addGood {m : Nat} (w : Fin m → Int) {S : Mask m} {g : Fin m}
    (hSg : S g = false) :
    maskVal w (addGood S g) = maskVal w S + w g := by
  unfold maskVal addGood
  have hsplit : ∀ x : Fin m,
      (if S x || (x == g) then w x else 0) =
        (if S x then w x else 0) + (if x == g then w g else 0) := by
    intro x
    by_cases hxg : x = g
    · subst hxg; simp [hSg]
    · have hb : (x == g) = false := beq_eq_false_iff_ne.mpr hxg
      simp [hb]
  rw [sumFin_congr hsplit, sumFin_add, sumFin_single (w g) g]

/-! ### 2. Partial Allocations `PAlloc m := Fin m → Option (Fin 4)` & `IsPEFX` -/

abbrev PAlloc (m : Nat) : Type := Fin m → Option (Fin 4)

def bMask {m : Nat} (X : PAlloc m) (i : Fin 4) : Mask m :=
  fun x ↦ X x == some i

def unallocMask {m : Nat} (X : PAlloc m) : Mask m :=
  fun x ↦ X x == none

theorem countFin_palloc_partition : ∀ {m : Nat} (X : PAlloc m),
    countFin m (bMask X ag0) +
    countFin m (bMask X ag1) +
    countFin m (bMask X ag2) +
    countFin m (bMask X ag3) +
    countFin m (unallocMask X) = m
  | 0, _ => rfl
  | m + 1, X => by
    let X' : PAlloc m := fun i ↦ X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have ih := countFin_palloc_partition X'
    change (countFin m (bMask X' ag0) + if (X top == some ag0) = true then 1 else 0) +
           (countFin m (bMask X' ag1) + if (X top == some ag1) = true then 1 else 0) +
           (countFin m (bMask X' ag2) + if (X top == some ag2) = true then 1 else 0) +
           (countFin m (bMask X' ag3) + if (X top == some ag3) = true then 1 else 0) +
           (countFin m (unallocMask X') + if (X top == none) = true then 1 else 0) = m + 1
    cases hXt : X top with
    | none =>
      have e0 : (none == some ag0) = false := rfl
      have e1 : (none == some ag1) = false := rfl
      have e2 : (none == some ag2) = false := rfl
      have e3 : (none == some ag3) = false := rfl
      have eu : ((none : Option (Fin 4)) == none) = true := rfl
      rw [e0, e1, e2, e3, eu]; simp; omega
    | some a =>
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · have e0 : (some ag0 == some ag0) = true := rfl
        have e1 : (some ag0 == some ag1) = false := rfl
        have e2 : (some ag0 == some ag2) = false := rfl
        have e3 : (some ag0 == some ag3) = false := rfl
        have eu : (some ag0 == none) = false := rfl
        rw [e0, e1, e2, e3, eu]; simp; omega
      · have e0 : (some ag1 == some ag0) = false := rfl
        have e1 : (some ag1 == some ag1) = true := rfl
        have e2 : (some ag1 == some ag2) = false := rfl
        have e3 : (some ag1 == some ag3) = false := rfl
        have eu : (some ag1 == none) = false := rfl
        rw [e0, e1, e2, e3, eu]; simp; omega
      · have e0 : (some ag2 == some ag0) = false := rfl
        have e1 : (some ag2 == some ag1) = false := rfl
        have e2 : (some ag2 == some ag2) = true := rfl
        have e3 : (some ag2 == some ag3) = false := rfl
        have eu : (some ag2 == none) = false := rfl
        rw [e0, e1, e2, e3, eu]; simp; omega
      · have e0 : (some ag3 == some ag0) = false := rfl
        have e1 : (some ag3 == some ag1) = false := rfl
        have e2 : (some ag3 == some ag2) = false := rfl
        have e3 : (some ag3 == some ag3) = true := rfl
        have eu : (some ag3 == none) = false := rfl
        rw [e0, e1, e2, e3, eu]; simp; omega

def SafeSet {m : Nat} (W : Val 4 m) (X : PAlloc m) (S : Mask m) : Prop :=
  ∀ (k : Fin 4) (h : Fin m), S h = true →
    maskVal (W k) (dropGood S h) ≤ maskVal (W k) (bMask X k)

def IsPEFX {m : Nat} (W : Val 4 m) (X : PAlloc m) : Prop :=
  ∀ j : Fin 4, SafeSet W X (bMask X j)

theorem safeSet_mono {m : Nat} {W : Val 4 m} {X Y : PAlloc m} {S : Mask m}
    (hS : SafeSet W X S)
    (hge : ∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k)) :
    SafeSet W Y S := by
  intro k h hSh
  exact Int.le_trans (hS k h hSh) (hge k)

theorem safeSet_of_countFin_le_one {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (X : PAlloc m) {S : Mask m} (hle : countFin m S ≤ 1) :
    SafeSet W X S := by
  intro k h hSh
  have hcnt := countFin_dropGood hSh
  have h0 : countFin m (dropGood S h) = 0 := by omega
  rw [maskVal_zero_of_countFin_zero (W k) h0]
  exact maskVal_nonneg_of_pos hW k (bMask X k)

theorem emptyPAlloc_isPEFX {m : Nat} {W : Val 4 m} (hW : PosVal W) :
    IsPEFX W (fun _ : Fin m ↦ none) := by
  intro j
  apply safeSet_of_countFin_le_one hW
  have h0 : countFin m (bMask (fun _ : Fin m ↦ none) j) = 0 :=
    (countFin_zero_iff _).mpr (fun _ ↦ rfl)
  omega

def toComplete {m : Nat} (X : PAlloc m) : Alloc 4 m :=
  fun g ↦ match X g with
    | some i => i
    | none => ag0

theorem toComplete_isEFX0 {m : Nat} {W : Val 4 m} {X : PAlloc m}
    (hComp : ∀ g : Fin m, X g ≠ none) (hEFX : IsPEFX W X) :
    IsEFX0 W (toComplete X) := by
  have hbEq : ∀ (j : Fin 4) (x : Fin m),
      (toComplete X x == j) = bMask X j x := by
    intro j x
    cases hXx : X x with
    | none => exact False.elim (hComp x hXx)
    | some a => simp [toComplete, bMask, hXx]
  intro i j g _ hAg
  have hXg : bMask X j g = true := by
    rw [← hbEq j g]
    exact beq_iff_eq.mpr hAg
  have h1 := hEFX j i g hXg
  have hL : bundleValWithout (W i) (toComplete X) j g = maskVal (W i) (dropGood (bMask X j) g) := by
    unfold bundleValWithout maskVal dropGood
    apply sumFin_congr
    intro x
    rw [hbEq j x]
  have hR : bundleVal (W i) (toComplete X) i = maskVal (W i) (bMask X i) := by
    unfold bundleVal maskVal
    apply sumFin_congr
    intro x
    rw [hbEq i x]
  rw [hL, hR]
  exact h1

/-! ### 3. Minimum Preferred Set (`mpsOpt`), `kappa`, Most Envious Agent (`isMEA`), & Champions -/

def extendMask {m : Nat} (b : Bool) (S : Mask m) : Mask (m + 1) :=
  fun x ↦ if h : x.val < m then S ⟨x.val, h⟩ else b

def allMasks : (m : Nat) → List (Mask m)
  | 0 => [fun x ↦ x.elim0]
  | m + 1 =>
      (allMasks m).map (extendMask false) ++ (allMasks m).map (extendMask true)

theorem mem_allMasks : ∀ (m : Nat) (S : Mask m), S ∈ allMasks m
  | 0, S => by
    have heq : S = (fun x : Fin 0 ↦ x.elim0) := funext fun x ↦ x.elim0
    rw [heq]; simp [allMasks]
  | m + 1, S => by
    let S' : Mask m := fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih := mem_allMasks m S'
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have heq : S = extendMask (S top) S' := by
      funext x
      unfold extendMask S'
      by_cases hxm : x.val < m
      · simp [hxm]
      · have hx : x = top :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
        rw [hx]; simp [top]
    rw [heq]
    simp only [allMasks, List.mem_append, List.mem_map]
    cases S top
    · left; exact ⟨S', ih, rfl⟩
    · right; exact ⟨S', ih, rfl⟩

def isPrefSub {m : Nat} (W : Val 4 m) (X : PAlloc m) (i : Fin 4) (S T : Mask m) : Bool :=
  subMask T S && decide (maskVal (W i) (bMask X i) < maskVal (W i) T)

def pickMinCard {m : Nat} (p : Mask m → Bool) : List (Mask m) → Option (Mask m)
  | [] => none
  | T :: rest =>
      match pickMinCard p rest with
      | none => if p T then some T else none
      | some B =>
          if p T && decide (countFin m T < countFin m B) then some T else some B

theorem pickMinCard_none {m : Nat} (p : Mask m → Bool) :
    ∀ (xs : List (Mask m)), (∀ T ∈ xs, p T = false) → pickMinCard p xs = none
  | [], _ => rfl
  | T :: rest, hall => by
    have hrest := pickMinCard_none p rest (fun x hx ↦ hall x (List.mem_cons_of_mem T hx))
    have hT := hall T List.mem_cons_self
    unfold pickMinCard
    rw [hrest, hT]
    rfl

theorem pickMinCard_spec {m : Nat} (p : Mask m → Bool) :
    ∀ (xs : List (Mask m)), (∃ T ∈ xs, p T = true) →
      ∃ B : Mask m, pickMinCard p xs = some B ∧ p B = true ∧
        ∀ T ∈ xs, p T = true → countFin m B ≤ countFin m T
  | [], ⟨_, hmem, _⟩ => False.elim (List.not_mem_nil hmem)
  | T :: rest, hex => by
    by_cases hRest : ∃ Q ∈ rest, p Q = true
    · obtain ⟨B, hB_eq, hB_p, hB_min⟩ := pickMinCard_spec p rest hRest
      unfold pickMinCard
      rw [hB_eq]
      dsimp only
      by_cases hBetter : (p T && decide (countFin m T < countFin m B)) = true
      · rw [hBetter]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hBetter
        refine ⟨T, rfl, hBetter.1, ?_⟩
        intro Q hQ hQp
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact Nat.le_refl _
        · have := hB_min Q hQr hQp; omega
      · have hBetterF : (p T && decide (countFin m T < countFin m B)) = false :=
          Bool.eq_false_iff.mpr hBetter
        rw [hBetterF]
        refine ⟨B, rfl, hB_p, ?_⟩
        intro Q hQ hQp
        rcases List.mem_cons.mp hQ with rfl | hQr
        · have hnotlt : ¬ (countFin m Q < countFin m B) := by
            intro hlt; apply hBetter; simp [hQp, hlt]
          omega
        · exact hB_min Q hQr hQp
    · have hallF : ∀ Q ∈ rest, p Q = false := by
        intro Q hQ
        cases hpQ : p Q
        · rfl
        · exfalso; exact hRest ⟨Q, hQ, hpQ⟩
      have hnone := pickMinCard_none p rest hallF
      obtain ⟨Q, hQmem, hQp⟩ := hex
      have hQT : Q = T := by
        rcases List.mem_cons.mp hQmem with rfl | hQr
        · rfl
        · rw [hallF Q hQr] at hQp; exact Bool.noConfusion hQp
      subst hQT
      unfold pickMinCard
      rw [hnone]
      dsimp only
      change ∃ B : Mask m, (if p Q = true then some Q else none) = some B ∧ _
      simp only [hQp, ↓reduceIte]
      refine ⟨Q, rfl, hQp, ?_⟩
      intro R hR hRp
      rcases List.mem_cons.mp hR with rfl | hRr
      · exact Nat.le_refl _
      · rw [hallF R hRr] at hRp; exact Bool.noConfusion hRp

def mpsOpt {m : Nat} (W : Val 4 m) (X : PAlloc m) (i : Fin 4) (S : Mask m) : Option (Mask m) :=
  pickMinCard (isPrefSub W X i S) (allMasks m)

def kappa {m : Nat} (W : Val 4 m) (X : PAlloc m) (i : Fin 4) (S : Mask m) : Nat :=
  match mpsOpt W X i S with
  | some P => countFin m P
  | none => m + 1

theorem mpsOpt_of_envy {m : Nat} {W : Val 4 m} {X : PAlloc m} {i : Fin 4} {S : Mask m}
    (henv : maskVal (W i) (bMask X i) < maskVal (W i) S) :
    ∃ P : Mask m, mpsOpt W X i S = some P ∧
      subMask P S = true ∧
      maskVal (W i) (bMask X i) < maskVal (W i) P ∧
      kappa W X i S = countFin m P ∧
      (∀ T : Mask m, subMask T S = true →
        maskVal (W i) (bMask X i) < maskVal (W i) T → countFin m P ≤ countFin m T) := by
  have hSelf : isPrefSub W X i S S = true := by
    unfold isPrefSub
    have hsub : subMask S S = true := (subMask_iff S S).mpr (fun _ h ↦ h)
    simp [hsub, henv]
  obtain ⟨P, hP_eq, hP_pref, hP_min⟩ :=
    pickMinCard_spec (isPrefSub W X i S) (allMasks m) ⟨S, mem_allMasks m S, hSelf⟩
  have hP_copy := hP_pref
  simp only [isPrefSub, Bool.and_eq_true, decide_eq_true_eq] at hP_copy
  refine ⟨P, hP_eq, hP_copy.1, hP_copy.2, ?_, ?_⟩
  · simp [kappa, mpsOpt, hP_eq]
  · intro T hTsub hTlt
    apply hP_min T (mem_allMasks m T)
    simp [isPrefSub, hTsub, hTlt]

theorem kappa_eq_top_of_not_envy {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X : PAlloc m} {i : Fin 4} {S : Mask m}
    (hnenv : ¬ (maskVal (W i) (bMask X i) < maskVal (W i) S)) :
    kappa W X i S = m + 1 := by
  have hnone : mpsOpt W X i S = none := by
    apply pickMinCard_none
    intro T _
    unfold isPrefSub
    by_cases hsub : subMask T S = true
    · have hle := maskVal_le_of_subMask hW i hsub
      have hnot : ¬ (maskVal (W i) (bMask X i) < maskVal (W i) T) := by omega
      simp [hsub, hnot]
    · have hsubF : subMask T S = false := Bool.eq_false_iff.mpr hsub
      rw [hsubF]; rfl
  simp [kappa, hnone]

theorem kappa_pos {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (X : PAlloc m) (i : Fin 4) (S : Mask m) :
    1 ≤ kappa W X i S := by
  by_cases henv : maskVal (W i) (bMask X i) < maskVal (W i) S
  · obtain ⟨P, _, _, hlt, hkap, _⟩ := mpsOpt_of_envy henv
    rw [hkap]
    by_cases h0 : countFin m P = 0
    · exfalso
      rw [maskVal_zero_of_countFin_zero (W i) h0] at hlt
      have hnn := maskVal_nonneg_of_pos hW i (bMask X i)
      omega
    · omega
  · rw [kappa_eq_top_of_not_envy hW henv]
    omega

def minFin4 (f : Fin 4 → Nat) : Fin 4 :=
  let b01 := if f ag1 < f ag0 then ag1 else ag0
  let b012 := if f ag2 < f b01 then ag2 else b01
  if f ag3 < f b012 then ag3 else b012

theorem minFin4_le (f : Fin 4 → Nat) (k : Fin 4) :
    f (minFin4 f) ≤ f k := by
  unfold minFin4
  have h1 : ∀ (a b : Fin 4), f (if f b < f a then b else a) ≤ f a ∧
                             f (if f b < f a then b else a) ≤ f b := by
    intro a b
    by_cases h : f b < f a <;> simp [h] <;> omega
  have s01 := h1 ag0 ag1
  have s012 := h1 (if f ag1 < f ag0 then ag1 else ag0) ag2
  have s0123 := h1 (if f ag2 < f (if f ag1 < f ag0 then ag1 else ag0) then ag2
                    else (if f ag1 < f ag0 then ag1 else ag0)) ag3
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact Nat.le_trans s0123.1 (Nat.le_trans s012.1 s01.1)
  · exact Nat.le_trans s0123.1 (Nat.le_trans s012.1 s01.2)
  · exact Nat.le_trans s0123.1 s012.2
  · exact s0123.2

def isMEA {m : Nat} (W : Val 4 m) (X : PAlloc m) (i : Fin 4) (S : Mask m) : Prop :=
  maskVal (W i) (bMask X i) < maskVal (W i) S ∧
  ∀ k : Fin 4, kappa W X i S ≤ kappa W X k S

theorem countFin_le_m : ∀ {m : Nat} (P : Mask m), countFin m P ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, P => by
    simp only [countFin]
    have ih := countFin_le_m (fun i ↦ P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases P ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

theorem exists_mea {m : Nat} {W : Val 4 m} (hW : PosVal W) {X : PAlloc m} {S : Mask m}
    (hex : ∃ r : Fin 4, maskVal (W r) (bMask X r) < maskVal (W r) S) :
    ∃ i : Fin 4, isMEA W X i S := by
  let f := fun k : Fin 4 ↦ kappa W X k S
  let best := minFin4 f
  obtain ⟨r, hr⟩ := hex
  obtain ⟨P, _, _, _, hPr, _⟩ := mpsOpt_of_envy hr
  have hP_le_m := countFin_le_m P
  have hbest_le_r : kappa W X best S ≤ kappa W X r S := minFin4_le f r
  have hbest_le_m : kappa W X best S ≤ m := by omega
  have henv_best : maskVal (W best) (bMask X best) < maskVal (W best) S := by
    apply Classical.byContradiction
    intro hnenv
    have htop := kappa_eq_top_of_not_envy hW hnenv
    omega
  exact ⟨best, henv_best, minFin4_le f⟩

/-- **Fundamental Safety of Minimum Preferred Set (`mps_safeSet`):** -/
theorem mps_safeSet {m : Nat} {W : Val 4 m} {X : PAlloc m} {i : Fin 4} {S P : Mask m}
    (hMEA : isMEA W X i S) (hP : mpsOpt W X i S = some P) :
    SafeSet W X P := by
  obtain ⟨P', hP', hPsub, _, hkap_i, _⟩ := mpsOpt_of_envy hMEA.1
  rw [hP] at hP'
  injection hP' with hEq
  subst hEq
  intro k h hPh
  let T := dropGood P h
  have hT_sub_P : ∀ x, T x = true → P x = true := by
    intro x hx
    simp only [T, dropGood, Bool.and_eq_true] at hx
    exact hx.1
  have hT_sub_S : subMask T S = true :=
    (subMask_iff T S).mpr (fun x hx ↦ (subMask_iff P S).mp hPsub x (hT_sub_P x hx))
  have hT_card : countFin m T + 1 = countFin m P := countFin_dropGood hPh
  have hle_kap : countFin m P ≤ kappa W X k S := by
    rw [← hkap_i]; exact hMEA.2 k
  apply Classical.byContradiction
  intro hnot
  have hlt_T : maskVal (W k) (bMask X k) < maskVal (W k) T := by dsimp [T]; omega
  have hPrefT : isPrefSub W X k S T = true := by simp [isPrefSub, hT_sub_S, hlt_T]
  obtain ⟨Q, hQ_eq, _, hQ_min⟩ :=
    pickMinCard_spec (isPrefSub W X k S) (allMasks m) ⟨T, mem_allMasks m T, hPrefT⟩
  have hkap_k : kappa W X k S = countFin m Q := by simp [kappa, mpsOpt, hQ_eq]
  have hQ_le_T := hQ_min T (mem_allMasks m T) hPrefT
  omega

def augBundle {m : Nat} (X : PAlloc m) (j : Fin 4) (g : Fin m) : Mask m :=
  addGood (bMask X j) g

def isChamp {m : Nat} (W : Val 4 m) (X : PAlloc m) (g : Fin m) (i j : Fin 4) : Prop :=
  isMEA W X i (augBundle X j g)

def envies {m : Nat} (W : Val 4 m) (X : PAlloc m) (i j : Fin 4) : Prop :=
  maskVal (W i) (bMask X i) < maskVal (W i) (bMask X j)

instance {m : Nat} (W : Val 4 m) (X : PAlloc m) (i j : Fin 4) : Decidable (envies W X i j) :=
  inferInstanceAs (Decidable (maskVal (W i) (bMask X i) < maskVal (W i) (bMask X j)))

theorem exists_champ {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (X : PAlloc m) {g : Fin m} (hUn : X g = none) (j : Fin 4) :
    ∃ i : Fin 4, isChamp W X g i j := by
  apply exists_mea hW
  refine ⟨j, ?_⟩
  have hFalse : bMask X j g = false := by simp [bMask, hUn]
  unfold augBundle
  rw [maskVal_addGood (W j) hFalse]
  have hpos := hW j g
  omega

/-- If no agent is a self-`g`-champion, every agent holds at least 1 good! -/
theorem nonempty_of_no_selfChamp {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X : PAlloc m} {g : Fin m} (hUn : X g = none)
    (hNoSelf : ∀ k : Fin 4, ¬ isChamp W X g k k) (j : Fin 4) :
    1 ≤ countFin m (bMask X j) := by
  apply Classical.byContradiction
  intro hnot
  have h0 : countFin m (bMask X j) = 0 := by omega
  have hFalse : bMask X j g = false := by simp [bMask, hUn]
  have hAug1 : countFin m (augBundle X j g) = 1 := by
    unfold augBundle; rw [countFin_addGood hFalse, h0]
  have henv : maskVal (W j) (bMask X j) < maskVal (W j) (augBundle X j g) := by
    unfold augBundle; rw [maskVal_addGood (W j) hFalse]; have := hW j g; omega
  obtain ⟨P, _, hPsub, _, hkap, _⟩ := mpsOpt_of_envy henv
  have hP_le1 : countFin m P ≤ 1 := by
    have := (countFin_le_and_eq ((subMask_iff P _).mp hPsub)).1
    omega
  have hkap_pos := kappa_pos hW X j (augBundle X j g)
  have hkap1 : kappa W X j (augBundle X j g) = 1 := by omega
  have hSelf : isChamp W X g j j := by
    refine ⟨henv, fun k ↦ ?_⟩
    rw [hkap1]
    exact kappa_pos hW X k (augBundle X j g)
  exact hNoSelf j hSelf

/-- Mahara's Decomposition Core (`efx-general-arXiv.tex` Lemma `decompose`): -/
theorem champ_decompose_bounds {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X : PAlloc m} {g : Fin m} (hUn : X g = none) {i j : Fin 4}
    (hCh : isChamp W X g i j) (hNoEnvy : ¬ envies W X i j)
    (hNoSelfI : ¬ isChamp W X g i i) (hNoSelfJ : ¬ isChamp W X g j j) :
    ∃ P : Mask m, mpsOpt W X i (augBundle X j g) = some P ∧
      P g = true ∧
      subMask (dropGood P g) (bMask X j) = true ∧
      2 ≤ countFin m P ∧
      countFin m P < countFin m (bMask X j) + 1 := by
  obtain ⟨P, hP, hPsub, hPlt, _, _⟩ := mpsOpt_of_envy hCh.1
  have hPg : P g = true := by
    cases h : P g
    · exfalso
      have hsubJ : subMask P (bMask X j) = true := by
        rw [subMask_iff]
        intro x hx
        have h1 := (subMask_iff P _).mp hPsub x hx
        simp only [augBundle, addGood, Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with hJx | rfl
        · exact hJx
        · rw [h] at hx; exact Bool.noConfusion hx
      have hleJ := maskVal_le_of_subMask hW i hsubJ
      unfold envies at hNoEnvy
      omega
    · rfl
  have hDropSub : subMask (dropGood P g) (bMask X j) = true := by
    rw [subMask_iff]
    intro x hx
    simp only [dropGood, Bool.and_eq_true] at hx
    have h1 := (subMask_iff P _).mp hPsub x hx.1
    simp only [augBundle, addGood, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with hJx | rfl
    · exact hJx
    · simp at hx
  have hCardGe2 : 2 ≤ countFin m P := by
    apply Classical.byContradiction
    intro hlt2
    have hDrop0 : countFin m (dropGood P g) = 0 := by
      have := countFin_dropGood hPg; omega
    have hP_only_g : P = (fun x ↦ x == g) := by
      funext x
      by_cases hxg : x = g
      · subst hxg; simp [hPg]
      · have hb : (x == g) = false := beq_eq_false_iff_ne.mpr hxg
        have hd0 := (countFin_zero_iff _).mp hDrop0 x
        have hbn : (x != g) = true := by simp [bne, hb]
        simp only [dropGood, hbn, Bool.and_true] at hd0
        rw [hd0, hb]
    have hValG : maskVal (W i) P = W i g := by
      rw [hP_only_g, maskVal_single]
    have hWig_gt : maskVal (W i) (bMask X i) < W i g := by omega
    have hSubI : subMask (fun x ↦ x == g) (augBundle X i g) = true := by
      rw [subMask_iff]; intro x hx; simp [augBundle, addGood, hx]
    have hEnvI : maskVal (W i) (bMask X i) < maskVal (W i) (augBundle X i g) := by
      have hFalseI : bMask X i g = false := by simp [bMask, hUn]
      unfold augBundle; rw [maskVal_addGood (W i) hFalseI]; have := hW i g; omega
    obtain ⟨Pi, _, _, _, hkapI, hminI⟩ := mpsOpt_of_envy hEnvI
    have hPi_le1 : countFin m Pi ≤ 1 := by
      rw [← countFin_single g]
      apply hminI (fun x ↦ x == g) hSubI
      rw [maskVal_single]; exact hWig_gt
    have hkapI_pos := kappa_pos hW X i (augBundle X i g)
    have hkapI_1 : kappa W X i (augBundle X i g) = 1 := by omega
    apply hNoSelfI
    refine ⟨hEnvI, fun k ↦ ?_⟩
    rw [hkapI_1]; exact kappa_pos hW X k (augBundle X i g)
  have hFalseJ : bMask X j g = false := by simp [bMask, hUn]
  have hAugCard : countFin m (augBundle X j g) = countFin m (bMask X j) + 1 :=
    countFin_addGood hFalseJ
  have hCardLt : countFin m P < countFin m (bMask X j) + 1 := by
    have hle := (countFin_le_and_eq ((subMask_iff P _).mp hPsub)).1
    rw [hAugCard] at hle
    apply Classical.byContradiction
    intro hnotlt
    have heq : countFin m P = countFin m (bMask X j) + 1 := by omega
    have hEnvJ : maskVal (W j) (bMask X j) < maskVal (W j) (augBundle X j g) := by
      unfold augBundle; rw [maskVal_addGood (W j) hFalseJ]; have := hW j g; omega
    obtain ⟨Pj, _, hPjsub, _, hkapJ, _⟩ := mpsOpt_of_envy hEnvJ
    have hPj_le : countFin m Pj ≤ countFin m (bMask X j) + 1 := by
      rw [← hAugCard]; exact (countFin_le_and_eq ((subMask_iff Pj _).mp hPjsub)).1
    have hkap_i : kappa W X i (augBundle X j g) = countFin m P := by simp [kappa, hP]
    apply hNoSelfJ
    refine ⟨hEnvJ, fun k ↦ ?_⟩
    have hk := hCh.2 k
    omega
  exact ⟨P, hP, hPg, hDropSub, hCardGe2, hCardLt⟩

/-- Corollary (Mahara Lemma 2): Every 1-agent is envied by its `g`-champion! -/
theorem champ_1agent_envies {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X : PAlloc m} {g : Fin m} (hUn : X g = none) {i j : Fin 4}
    (h1 : countFin m (bMask X j) = 1)
    (hCh : isChamp W X g i j)
    (hNoSelfI : ¬ isChamp W X g i i) (hNoSelfJ : ¬ isChamp W X g j j) :
    envies W X i j := by
  apply Classical.byContradiction
  intro hNoEnvy
  obtain ⟨P, _, _, _, hge2, hlt⟩ :=
    champ_decompose_bounds hW hUn hCh hNoEnvy hNoSelfI hNoSelfJ
  omega

/-! ### 4. Kernel-Verified Cycle Extractor on `Fin 4` (`decide +kernel`, $4^4 = 256$ functions) -/

def listMemFin4 (x : Fin 4) : List (Fin 4) → Bool
  | [] => false
  | y :: ys => (x == y) || listMemFin4 x ys

theorem listMemFin4_iff (x : Fin 4) : ∀ (ys : List (Fin 4)), listMemFin4 x ys = true ↔ x ∈ ys
  | [] => by simp [listMemFin4]
  | y :: ys => by simp [listMemFin4, listMemFin4_iff x ys]

def listNodupFin4 : List (Fin 4) → Bool
  | [] => true
  | x :: xs => (!listMemFin4 x xs) && listNodupFin4 xs

def checkForwardEdges (pred : Fin 4 → Fin 4) (first : Fin 4) : Fin 4 → List (Fin 4) → Bool
  | prev, [] => prev == pred first
  | prev, cur :: rest => (prev == pred cur) && checkForwardEdges pred first cur rest

def checkCycle4 (pred : Fin 4 → Fin 4) (cyc : List (Fin 4)) : Bool :=
  match cyc with
  | [] => false
  | first :: rest =>
      listNodupFin4 cyc && checkForwardEdges pred first first rest

def extractCycle4 (pred : Fin 4 → Fin 4) : List (Fin 4) :=
  let u0 := ag0
  let u1 := pred u0
  let u2 := pred u1
  let u3 := pred u2
  let u4 := pred u3
  if u1 == u0 then [u0]
  else if u2 == u0 then [u1, u0]
  else if u2 == u1 then [u1]
  else if u3 == u0 then [u2, u1, u0]
  else if u3 == u1 then [u2, u1]
  else if u3 == u2 then [u2]
  else if u4 == u0 then [u3, u2, u1, u0]
  else if u4 == u1 then [u3, u2, u1]
  else if u4 == u2 then [u3, u2]
  else [u3]

def checkAllEndomaps4 : Bool :=
  forallFin 4 fun p0 ↦
    forallFin 4 fun p1 ↦
      forallFin 4 fun p2 ↦
        forallFin 4 fun p3 ↦
          let f : Fin 4 → Fin 4 := fun x ↦
            match x.val with
            | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
          checkCycle4 f (extractCycle4 f)

theorem checkAllEndomaps4_ok : checkAllEndomaps4 = true := by
  decide +kernel

theorem extractCycle4_spec (pred : Fin 4 → Fin 4) :
    checkCycle4 pred (extractCycle4 pred) = true := by
  have h1 := (forallFin_iff _).mp checkAllEndomaps4_ok (pred ag0)
  have h2 := (forallFin_iff _).mp h1 (pred ag1)
  have h3 := (forallFin_iff _).mp h2 (pred ag2)
  have h4 := (forallFin_iff _).mp h3 (pred ag3)
  have heq : (fun x : Fin 4 ↦ match x.val with
      | 0 => pred ag0 | 1 => pred ag1 | 2 => pred ag2 | _ => pred ag3) = pred := by
    funext x
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  rwa [heq] at h4

/-! ### 5. Explicit Bundle Reassignment Builder & Single-`g` / Envy Cycle Rotation -/

def buildPAlloc {m : Nat} (newMask : Fin 4 → Mask m) : PAlloc m :=
  fun x ↦
    if newMask ag0 x then some ag0
    else if newMask ag1 x then some ag1
    else if newMask ag2 x then some ag2
    else if newMask ag3 x then some ag3
    else none

theorem bMask_buildPAlloc {m : Nat} (newMask : Fin 4 → Mask m)
    (hDisj : ∀ (i j : Fin 4) (x : Fin m), i ≠ j → ¬ (newMask i x = true ∧ newMask j x = true))
    (i : Fin 4) :
    bMask (buildPAlloc newMask) i = newMask i := by
  funext x
  unfold bMask buildPAlloc
  match i with
  | ⟨0, hlt⟩ =>
    have hi : (⟨0, hlt⟩ : Fin 4) = ag0 := rfl; rw [hi]
    cases h0 : newMask ag0 x
    · cases newMask ag1 x <;> cases newMask ag2 x <;> cases newMask ag3 x <;> rfl
    · rfl
  | ⟨1, hlt⟩ =>
    have hi : (⟨1, hlt⟩ : Fin 4) = ag1 := rfl; rw [hi]
    cases h1 : newMask ag1 x
    · cases newMask ag0 x <;> cases newMask ag2 x <;> cases newMask ag3 x <;> rfl
    · have h0 : newMask ag0 x = false := by
        cases ha0 : newMask ag0 x
        · rfl
        · exfalso; exact hDisj ag0 ag1 x (by decide) ⟨ha0, h1⟩
      rw [h0]; rfl
  | ⟨2, hlt⟩ =>
    have hi : (⟨2, hlt⟩ : Fin 4) = ag2 := rfl; rw [hi]
    cases h2 : newMask ag2 x
    · cases newMask ag0 x <;> cases newMask ag1 x <;> cases newMask ag3 x <;> rfl
    · have h0 : newMask ag0 x = false := by
        cases ha0 : newMask ag0 x
        · rfl
        · exfalso; exact hDisj ag0 ag2 x (by decide) ⟨ha0, h2⟩
      have h1 : newMask ag1 x = false := by
        cases ha1 : newMask ag1 x
        · rfl
        · exfalso; exact hDisj ag1 ag2 x (by decide) ⟨ha1, h2⟩
      rw [h0, h1]; rfl
  | ⟨3, hlt⟩ =>
    have hi : (⟨3, hlt⟩ : Fin 4) = ag3 := rfl; rw [hi]
    cases h3 : newMask ag3 x
    · cases newMask ag0 x <;> cases newMask ag1 x <;> cases newMask ag2 x <;> rfl
    · have h0 : newMask ag0 x = false := by
        cases ha0 : newMask ag0 x
        · rfl
        · exfalso; exact hDisj ag0 ag3 x (by decide) ⟨ha0, h3⟩
      have h1 : newMask ag1 x = false := by
        cases ha1 : newMask ag1 x
        · rfl
        · exfalso; exact hDisj ag1 ag3 x (by decide) ⟨ha1, h3⟩
      have h2 : newMask ag2 x = false := by
        cases ha2 : newMask ag2 x
        · rfl
        · exfalso; exact hDisj ag2 ag3 x (by decide) ⟨ha2, h3⟩
      rw [h0, h1, h2]; rfl

def nextInCycle (first : Fin 4) (u : Fin 4) : List (Fin 4) → Fin 4
  | [] => u
  | [x] => if u == x then first else u
  | x :: y :: rest => if u == x then y else nextInCycle first u (y :: rest)

theorem checkForwardEdges_next {pred : Fin 4 → Fin 4} {first : Fin 4} :
    ∀ {prev : Fin 4} {rest : List (Fin 4)} {u : Fin 4},
      listNodupFin4 (prev :: rest) = true →
      checkForwardEdges pred first prev rest = true →
      u ∈ (prev :: rest) →
      nextInCycle first u (prev :: rest) ∈ (first :: prev :: rest) ∧
      u = pred (nextInCycle first u (prev :: rest)) ∧
      (∀ v ∈ (prev :: rest), u ≠ v →
        nextInCycle first u (prev :: rest) ≠ nextInCycle first v (prev :: rest))
  | prev, [], u, _, hEdg, hMem => by
    have hu : u = prev := by
      rcases List.mem_cons.mp hMem with rfl | hnil
      · rfl
      · exact False.elim (List.not_mem_nil hnil)
    subst hu
    simp only [nextInCycle, beq_self_eq_true, ↓reduceIte]
    simp only [checkForwardEdges, beq_iff_eq] at hEdg
    refine ⟨List.mem_cons_self, hEdg, ?_⟩
    intro v hv hne
    rcases List.mem_cons.mp hv with rfl | hnil
    · exact absurd rfl hne
    · exact False.elim (List.not_mem_nil hnil)
  | prev, cur :: rest, u, hNod, hEdg, hMem => by
    have hNodCR : listNodupFin4 (cur :: rest) = true := by
      unfold listNodupFin4 at hNod
      exact (Bool.and_eq_true _ _).mp hNod |>.2
    simp only [checkForwardEdges, Bool.and_eq_true, beq_iff_eq] at hEdg
    by_cases hup : u = prev
    · subst hup
      simp only [nextInCycle, beq_self_eq_true, ↓reduceIte]
      refine ⟨List.mem_cons_of_mem first (List.mem_cons_of_mem u List.mem_cons_self), hEdg.1, ?_⟩
      intro v hv hne
      have hv_in : v ∈ (cur :: rest) := by
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact absurd rfl hne
        · exact hvr
      have hv_ne_u : (v == u) = false := beq_eq_false_iff_ne.mpr hne.symm
      have hv_next : nextInCycle first v (u :: cur :: rest) = nextInCycle first v (cur :: rest) := by
        simp [nextInCycle, hv_ne_u]
      simp only [hv_ne_u, Bool.false_eq_true, ↓reduceIte]
      have ih := checkForwardEdges_next hNodCR hEdg.2 hv_in
      intro heq_cur
      have hv_eq_pred : v = pred (nextInCycle first v (cur :: rest)) := ih.2.1
      rw [← heq_cur, ← hEdg.1] at hv_eq_pred
      exact hne hv_eq_pred.symm
    · have hu_in : u ∈ (cur :: rest) := by
        rcases List.mem_cons.mp hMem with rfl | hur
        · exact absurd rfl hup
        · exact hur
      have hu_ne : (u == prev) = false := beq_eq_false_iff_ne.mpr hup
      have hnext_eq : nextInCycle first u (prev :: cur :: rest) = nextInCycle first u (cur :: rest) := by
        simp [nextInCycle, hu_ne]
      rw [hnext_eq]
      have ih := checkForwardEdges_next hNodCR hEdg.2 hu_in
      refine ⟨?_, ih.2.1, ?_⟩
      · rcases List.mem_cons.mp ih.1 with hfirst | hmem_cr
        · rw [hfirst]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem first (List.mem_cons_of_mem prev hmem_cr)
      · intro v hv hne
        by_cases hvp : v = prev
        · subst hvp
          simp only [nextInCycle, beq_self_eq_true, ↓reduceIte]
          intro heq_cur
          have hu_pred := ih.2.1
          rw [heq_cur, ← hEdg.1] at hu_pred
          exact hup hu_pred
        · have hv_in : v ∈ (cur :: rest) := by
            rcases List.mem_cons.mp hv with rfl | hvr
            · exact absurd rfl hvp
            · exact hvr
          have hv_ne : (v == prev) = false := beq_eq_false_iff_ne.mpr hvp
          have hv_next : nextInCycle first v (prev :: cur :: rest) = nextInCycle first v (cur :: rest) := by
            simp [nextInCycle, hv_ne]
          rw [hv_next]
          exact ih.2.2 v hv_in hne

/-- Rotate a cycle `cyc` where EVERY edge is a pure envy edge (`pred v` envies `v`)! -/
theorem step_pure_envy_cycle {m : Nat} {W : Val 4 m} {X : PAlloc m} (hEFX : IsPEFX W X)
    {pred : Fin 4 → Fin 4} {cyc : List (Fin 4)}
    (hCyc : checkCycle4 pred cyc = true)
    (hAllEnvy : ∀ v ∈ cyc, envies W X (pred v) v) :
    ∃ Y : PAlloc m, IsPEFX W Y ∧
      (∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k)) ∧
      (∀ u ∈ cyc, maskVal (W u) (bMask X u) < maskVal (W u) (bMask Y u)) := by
  cases cyc with
  | nil => simp [checkCycle4] at hCyc
  | cons first rest =>
    simp only [checkCycle4, Bool.and_eq_true] at hCyc
    let target : Fin 4 → Fin 4 := fun k ↦
      if listMemFin4 k (first :: rest) then nextInCycle first k (first :: rest) else k
    have hMemNext : ∀ w ∈ (first :: rest), nextInCycle first w (first :: rest) ∈ (first :: rest) := by
      intro w hw
      rcases List.mem_cons.mp (checkForwardEdges_next hCyc.1 hCyc.2 hw).1 with hfirst | hm
      · rw [hfirst]; exact List.mem_cons_self
      · exact hm
    have hTarget_inj : ∀ i j : Fin 4, i ≠ j → target i ≠ target j := by
      intro i j hij
      dsimp only [target]
      by_cases hi : listMemFin4 i (first :: rest) = true <;>
      by_cases hj : listMemFin4 j (first :: rest) = true
      · rw [hi, hj]; simp only [↓reduceIte]
        exact (checkForwardEdges_next hCyc.1 hCyc.2 ((listMemFin4_iff i _).mp hi)).2.2
          j ((listMemFin4_iff j _).mp hj) hij
      · have hjF : listMemFin4 j (first :: rest) = false := Bool.eq_false_iff.mpr hj
        rw [hi, hjF]; simp only [↓reduceIte, Bool.false_eq_true]
        have hmem_t := hMemNext i ((listMemFin4_iff i _).mp hi)
        intro heq; rw [heq] at hmem_t; exact hj ((listMemFin4_iff j _).mpr hmem_t)
      · have hiF : listMemFin4 i (first :: rest) = false := Bool.eq_false_iff.mpr hi
        rw [hiF, hj]; simp only [↓reduceIte, Bool.false_eq_true]
        have hmem_t := hMemNext j ((listMemFin4_iff j _).mp hj)
        intro heq; rw [← heq] at hmem_t; exact hi ((listMemFin4_iff i _).mpr hmem_t)
      · have hiF : listMemFin4 i (first :: rest) = false := Bool.eq_false_iff.mpr hi
        have hjF : listMemFin4 j (first :: rest) = false := Bool.eq_false_iff.mpr hj
        rw [hiF, hjF]; simp [hij]
    let newMask : Fin 4 → Mask m := fun k ↦ bMask X (target k)
    have hDisj : ∀ (i j : Fin 4) (x : Fin m), i ≠ j → ¬ (newMask i x = true ∧ newMask j x = true) := by
      intro i j x hij ⟨h1, h2⟩
      simp only [newMask, bMask, beq_iff_eq] at h1 h2
      rw [h1] at h2
      injection h2 with heq
      exact hTarget_inj i j hij heq
    let Y := buildPAlloc newMask
    have hbY : ∀ k : Fin 4, bMask Y k = bMask X (target k) := bMask_buildPAlloc newMask hDisj
    have hStrict : ∀ u ∈ (first :: rest), maskVal (W u) (bMask X u) < maskVal (W u) (bMask Y u) := by
      intro u hu
      rw [hbY u]
      have huB : listMemFin4 u (first :: rest) = true := (listMemFin4_iff u _).mpr hu
      dsimp only [target]
      rw [huB]; simp only [↓reduceIte]
      have hspec := checkForwardEdges_next hCyc.1 hCyc.2 hu
      have henv := hAllEnvy (nextInCycle first u (first :: rest)) (hMemNext u hu)
      rw [← hspec.2.1] at henv
      exact henv
    have hWeak : ∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k) := by
      intro k
      by_cases hk : k ∈ (first :: rest)
      · exact Int.le_of_lt (hStrict k hk)
      · rw [hbY k]
        have hkF : listMemFin4 k (first :: rest) = false :=
          Bool.eq_false_iff.mpr (fun hb ↦ hk ((listMemFin4_iff k _).mp hb))
        dsimp only [target]
        rw [hkF]; simp
    refine ⟨Y, ?_, hWeak, hStrict⟩
    intro j
    rw [hbY j]
    exact safeSet_mono (hEFX (target j)) hWeak

/-- Rotate a cycle `cyc` containing a unique unenvied vertex `z ∈ cyc` whose incoming edge
`pred z --g--> z` is a `g`-champion edge (`isChamp W X g (pred z) z`), while every `v ∈ cyc`
with `v ≠ z` satisfies `envies W X (pred v) v`! -/
theorem step_single_champ_cycle {m : Nat} {W : Val 4 m} {X : PAlloc m} (hEFX : IsPEFX W X)
    {g : Fin m} (hUn : X g = none) {pred : Fin 4 → Fin 4} {cyc : List (Fin 4)} {z : Fin 4}
    (hCyc : checkCycle4 pred cyc = true)
    (hzMem : z ∈ cyc)
    (hChZ : isChamp W X g (pred z) z)
    (hEnvyOther : ∀ v ∈ cyc, v ≠ z → envies W X (pred v) v) :
    ∃ Y : PAlloc m, IsPEFX W Y ∧
      (∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k)) ∧
      (∀ u ∈ cyc, maskVal (W u) (bMask X u) < maskVal (W u) (bMask Y u)) := by
  cases cyc with
  | nil => exact False.elim (List.not_mem_nil hzMem)
  | cons first rest =>
    simp only [checkCycle4, Bool.and_eq_true] at hCyc
    obtain ⟨P, hP_eq, hPsub, hPlt, _, _⟩ := mpsOpt_of_envy hChZ.1
    have hP_safe : SafeSet W X P := mps_safeSet hChZ hP_eq
    let target : Fin 4 → Fin 4 := fun k ↦
      if listMemFin4 k (first :: rest) then nextInCycle first k (first :: rest) else k
    have hMemNext : ∀ w ∈ (first :: rest), nextInCycle first w (first :: rest) ∈ (first :: rest) := by
      intro w hw
      rcases List.mem_cons.mp (checkForwardEdges_next hCyc.1 hCyc.2 hw).1 with hfirst | hm
      · rw [hfirst]; exact List.mem_cons_self
      · exact hm
    have hTarget_inj : ∀ i j : Fin 4, i ≠ j → target i ≠ target j := by
      intro i j hij
      dsimp only [target]
      by_cases hi : listMemFin4 i (first :: rest) = true <;>
      by_cases hj : listMemFin4 j (first :: rest) = true
      · rw [hi, hj]; simp only [↓reduceIte]
        exact (checkForwardEdges_next hCyc.1 hCyc.2 ((listMemFin4_iff i _).mp hi)).2.2
          j ((listMemFin4_iff j _).mp hj) hij
      · have hjF : listMemFin4 j (first :: rest) = false := Bool.eq_false_iff.mpr hj
        rw [hi, hjF]; simp only [↓reduceIte, Bool.false_eq_true]
        have hmem_t := hMemNext i ((listMemFin4_iff i _).mp hi)
        intro heq; rw [heq] at hmem_t; exact hj ((listMemFin4_iff j _).mpr hmem_t)
      · have hiF : listMemFin4 i (first :: rest) = false := Bool.eq_false_iff.mpr hi
        rw [hiF, hj]; simp only [↓reduceIte, Bool.false_eq_true]
        have hmem_t := hMemNext j ((listMemFin4_iff j _).mp hj)
        intro heq; rw [← heq] at hmem_t; exact hi ((listMemFin4_iff i _).mpr hmem_t)
      · have hiF : listMemFin4 i (first :: rest) = false := Bool.eq_false_iff.mpr hi
        have hjF : listMemFin4 j (first :: rest) = false := Bool.eq_false_iff.mpr hj
        rw [hiF, hjF]; simp [hij]
    let newMask : Fin 4 → Mask m := fun k ↦
      if target k == z then P else bMask X (target k)
    have hDisj : ∀ (i j : Fin 4) (x : Fin m), i ≠ j → ¬ (newMask i x = true ∧ newMask j x = true) := by
      intro i j x hij ⟨h1, h2⟩
      have htne := hTarget_inj i j hij
      dsimp only [newMask] at h1 h2
      by_cases hti : (target i == z) = true <;> by_cases htj : (target j == z) = true
      · exfalso; exact htne ((beq_iff_eq.mp hti).trans (beq_iff_eq.mp htj).symm)
      · have htjF : (target j == z) = false := Bool.eq_false_iff.mpr htj
        rw [hti] at h1; rw [htjF] at h2; dsimp at h1 h2
        have hPx := (subMask_iff P _).mp hPsub x h1
        simp only [augBundle, addGood, Bool.or_eq_true, bMask, beq_iff_eq] at hPx h2
        rcases hPx with hXz | rfl
        · rw [hXz] at h2; injection h2 with heq; exact htj (beq_iff_eq.mpr heq.symm)
        · rw [hUn] at h2; nomatch h2
      · have htiF : (target i == z) = false := Bool.eq_false_iff.mpr hti
        rw [htiF] at h1; rw [htj] at h2; dsimp at h1 h2
        have hPx := (subMask_iff P _).mp hPsub x h2
        simp only [augBundle, addGood, Bool.or_eq_true, bMask, beq_iff_eq] at hPx h1
        rcases hPx with hXz | rfl
        · rw [hXz] at h1; injection h1 with heq; exact hti (beq_iff_eq.mpr heq.symm)
        · rw [hUn] at h1; nomatch h1
      · have htiF : (target i == z) = false := Bool.eq_false_iff.mpr hti
        have htjF : (target j == z) = false := Bool.eq_false_iff.mpr htj
        rw [htiF] at h1; rw [htjF] at h2; dsimp [bMask] at h1 h2
        have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
        rw [e1] at e2; injection e2 with heq; exact htne heq
    let Y := buildPAlloc newMask
    have hbY : ∀ k : Fin 4, bMask Y k = newMask k := bMask_buildPAlloc newMask hDisj
    have hStrict : ∀ u ∈ (first :: rest), maskVal (W u) (bMask X u) < maskVal (W u) (bMask Y u) := by
      intro u hu
      rw [hbY u]
      have huB : listMemFin4 u (first :: rest) = true := (listMemFin4_iff u _).mpr hu
      have hspec := checkForwardEdges_next hCyc.1 hCyc.2 hu
      have htu : target u = nextInCycle first u (first :: rest) := by simp [target, huB]
      dsimp only [newMask]
      rw [htu]
      by_cases htz : nextInCycle first u (first :: rest) = z
      · simp only [htz, beq_self_eq_true, ↓reduceIte]
        have hu_eq : u = pred z := by rw [← htz]; exact hspec.2.1
        subst hu_eq
        exact hPlt
      · have htzF : (nextInCycle first u (first :: rest) == z) = false := beq_eq_false_iff_ne.mpr htz
        rw [htzF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have henv := hEnvyOther (nextInCycle first u (first :: rest)) (hMemNext u hu) htz
        rw [← hspec.2.1] at henv
        exact henv
    have hWeak : ∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k) := by
      intro k
      by_cases hk : k ∈ (first :: rest)
      · exact Int.le_of_lt (hStrict k hk)
      · rw [hbY k]
        have hkF : listMemFin4 k (first :: rest) = false :=
          Bool.eq_false_iff.mpr (fun hb ↦ hk ((listMemFin4_iff k _).mp hb))
        have htk : target k = k := by simp [target, hkF]
        have hkz : (k == z) = false := beq_eq_false_iff_ne.mpr (fun e ↦ hk (e ▸ hzMem))
        dsimp only [newMask]; rw [htk, hkz]; simp
    refine ⟨Y, ?_, hWeak, hStrict⟩
    intro j
    rw [hbY j]
    dsimp only [newMask]
    by_cases htj : (target j == z) = true
    · rw [htj]; simp only [↓reduceIte]
      exact safeSet_mono hP_safe hWeak
    · have htjF : (target j == z) = false := Bool.eq_false_iff.mpr htj
      rw [htjF]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact safeSet_mono (hEFX (target j)) hWeak

/-! ### 6. Bounded Integer Lexicographic Potential `lexScore` (`0 ≤ lexScore < B^4`) -/

def valBound {m : Nat} (W : Val 4 m) : Int :=
  1 + maskVal (W ag0) (fun _ ↦ true) +
      maskVal (W ag1) (fun _ ↦ true) +
      maskVal (W ag2) (fun _ ↦ true) +
      maskVal (W ag3) (fun _ ↦ true)

theorem valBound_ge_one {m : Nat} {W : Val 4 m} (hW : PosVal W) :
    1 ≤ valBound W := by
  unfold valBound
  have h0 := maskVal_nonneg_of_pos hW ag0 (fun _ ↦ true)
  have h1 := maskVal_nonneg_of_pos hW ag1 (fun _ ↦ true)
  have h2 := maskVal_nonneg_of_pos hW ag2 (fun _ ↦ true)
  have h3 := maskVal_nonneg_of_pos hW ag3 (fun _ ↦ true)
  omega

theorem maskVal_lt_valBound {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (X : PAlloc m) (k : Fin 4) :
    maskVal (W k) (bMask X k) < valBound W := by
  have hle : maskVal (W k) (bMask X k) ≤ maskVal (W k) (fun _ ↦ true) :=
    maskVal_le_of_subMask hW k ((subMask_iff _ _).mpr (fun _ _ ↦ rfl))
  have h0 := maskVal_nonneg_of_pos hW ag0 (fun _ ↦ true)
  have h1 := maskVal_nonneg_of_pos hW ag1 (fun _ ↦ true)
  have h2 := maskVal_nonneg_of_pos hW ag2 (fun _ ↦ true)
  have h3 := maskVal_nonneg_of_pos hW ag3 (fun _ ↦ true)
  unfold valBound
  match k with
  | ⟨0, hlt⟩ => have hk : (⟨0, hlt⟩ : Fin 4) = ag0 := rfl; rw [hk] at hle ⊢; omega
  | ⟨1, hlt⟩ => have hk : (⟨1, hlt⟩ : Fin 4) = ag1 := rfl; rw [hk] at hle ⊢; omega
  | ⟨2, hlt⟩ => have hk : (⟨2, hlt⟩ : Fin 4) = ag2 := rfl; rw [hk] at hle ⊢; omega
  | ⟨3, hlt⟩ => have hk : (⟨3, hlt⟩ : Fin 4) = ag3 := rfl; rw [hk] at hle ⊢; omega

def lexScore {m : Nat} (W : Val 4 m) (X : PAlloc m) : Int :=
  (((maskVal (W ag0) (bMask X ag0) * valBound W + maskVal (W ag1) (bMask X ag1)) * valBound W +
    maskVal (W ag2) (bMask X ag2)) * valBound W) + maskVal (W ag3) (bMask X ag3)

def LexBetter {m : Nat} (W : Val 4 m) (Y X : PAlloc m) : Prop :=
  ∃ r : Fin 4,
    (∀ k : Fin 4, k.val < r.val → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k)) ∧
    maskVal (W r) (bMask X r) < maskVal (W r) (bMask Y r)

theorem lexBetter_of_pareto {m : Nat} {W : Val 4 m} {Y X : PAlloc m}
    (hWeak : ∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k))
    {u : Fin 4} (hStrict : maskVal (W u) (bMask X u) < maskVal (W u) (bMask Y u)) :
    LexBetter W Y X :=
  ⟨u, fun k _ ↦ hWeak k, hStrict⟩

theorem horner4_bounds {B v0 v1 v2 v3 : Int} (hB : 1 ≤ B)
    (h0_nn : 0 ≤ v0) (h1_nn : 0 ≤ v1) (h2_nn : 0 ≤ v2) (h3_nn : 0 ≤ v3)
    (h0_lt : v0 < B) (h1_lt : v1 < B) (h2_lt : v2 < B) (h3_lt : v3 < B) :
    0 ≤ (((v0 * B + v1) * B + v2) * B) + v3 ∧
    (((v0 * B + v1) * B + v2) * B) + v3 < B * B * B * B := by
  have hnn1 : 0 ≤ v0 * B + v1 := by
    have := Int.mul_nonneg h0_nn (by omega : 0 ≤ B); omega
  have hnn2 : 0 ≤ (v0 * B + v1) * B + v2 := by
    have := Int.mul_nonneg hnn1 (by omega : 0 ≤ B); omega
  have hnn3 : 0 ≤ ((v0 * B + v1) * B + v2) * B + v3 := by
    have := Int.mul_nonneg hnn2 (by omega : 0 ≤ B); omega
  have hub1 : v0 * B + v1 ≤ B * B - 1 := by
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : v0 ≤ B - 1) (by omega : 0 ≤ B)
    rw [Int.sub_mul, Int.one_mul] at hm; omega
  have hub2 : (v0 * B + v1) * B + v2 ≤ B * B * B - 1 := by
    have hm := Int.mul_le_mul_of_nonneg_right hub1 (by omega : 0 ≤ B)
    rw [Int.sub_mul, Int.one_mul] at hm; omega
  have hub3 : ((v0 * B + v1) * B + v2) * B + v3 ≤ B * B * B * B - 1 := by
    have hm := Int.mul_le_mul_of_nonneg_right hub2 (by omega : 0 ≤ B)
    rw [Int.sub_mul, Int.one_mul] at hm; omega
  exact ⟨hnn3, by omega⟩

theorem lexScore_lt_bound4 {m : Nat} {W : Val 4 m} (hW : PosVal W) (X : PAlloc m) :
    0 ≤ lexScore W X ∧ lexScore W X < valBound W * valBound W * valBound W * valBound W :=
  horner4_bounds (valBound_ge_one hW)
    (maskVal_nonneg_of_pos hW ag0 (bMask X ag0))
    (maskVal_nonneg_of_pos hW ag1 (bMask X ag1))
    (maskVal_nonneg_of_pos hW ag2 (bMask X ag2))
    (maskVal_nonneg_of_pos hW ag3 (bMask X ag3))
    (maskVal_lt_valBound hW X ag0)
    (maskVal_lt_valBound hW X ag1)
    (maskVal_lt_valBound hW X ag2)
    (maskVal_lt_valBound hW X ag3)

theorem horner4_diff {B y0 y1 y2 y3 x0 x1 x2 x3 : Int} :
    ((((y0 * B + y1) * B + y2) * B) + y3) - ((((x0 * B + x1) * B + x2) * B) + x3) =
      ((((y0 - x0) * B + (y1 - x1)) * B + (y2 - x2)) * B) + (y3 - x3) := by
  have h1 : (y0 - x0) * B + (y1 - x1) = (y0 * B + y1) - (x0 * B + x1) := by
    rw [Int.sub_mul]; omega
  have h2 : ((y0 * B + y1) - (x0 * B + x1)) * B + (y2 - x2) =
      ((y0 * B + y1) * B + y2) - ((x0 * B + x1) * B + x2) := by
    rw [Int.sub_mul]; omega
  have h3 : (((y0 * B + y1) * B + y2) - ((x0 * B + x1) * B + x2)) * B + (y3 - x3) =
      (((y0 * B + y1) * B + y2) * B + y3) - (((x0 * B + x1) * B + x2) * B + x3) := by
    rw [Int.sub_mul]; omega
  rw [h1, h2, h3]

theorem horner4_pos_of_lex {B d0 d1 d2 d3 : Int} (hB : 1 ≤ B)
    (hd1 : -(B - 1) ≤ d1) (hd2 : -(B - 1) ≤ d2) (hd3 : -(B - 1) ≤ d3)
    (hLex : (1 ≤ d0) ∨ (0 ≤ d0 ∧ 1 ≤ d1) ∨ (0 ≤ d0 ∧ 0 ≤ d1 ∧ 1 ≤ d2) ∨
            (0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ 1 ≤ d3)) :
    1 ≤ (((d0 * B + d1) * B + d2) * B) + d3 := by
  rcases hLex with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩
  · have s1 : 1 ≤ d0 * B + d1 := by
      have := Int.mul_le_mul_of_nonneg_right h0 (by omega : 0 ≤ B); omega
    have s2 : 1 ≤ (d0 * B + d1) * B + d2 := by
      have := Int.mul_le_mul_of_nonneg_right s1 (by omega : 0 ≤ B); omega
    have := Int.mul_le_mul_of_nonneg_right s2 (by omega : 0 ≤ B); omega
  · have s1 : 1 ≤ d0 * B + d1 := by
      have := Int.mul_nonneg h0 (by omega : 0 ≤ B); omega
    have s2 : 1 ≤ (d0 * B + d1) * B + d2 := by
      have := Int.mul_le_mul_of_nonneg_right s1 (by omega : 0 ≤ B); omega
    have := Int.mul_le_mul_of_nonneg_right s2 (by omega : 0 ≤ B); omega
  · have h01 : 0 ≤ d0 * B + d1 := by
      have := Int.mul_nonneg h0 (by omega : 0 ≤ B); omega
    have s2 : 1 ≤ (d0 * B + d1) * B + d2 := by
      have := Int.mul_nonneg h01 (by omega : 0 ≤ B); omega
    have := Int.mul_le_mul_of_nonneg_right s2 (by omega : 0 ≤ B); omega
  · have h01 : 0 ≤ d0 * B + d1 := by
      have := Int.mul_nonneg h0 (by omega : 0 ≤ B); omega
    have h012 : 0 ≤ (d0 * B + d1) * B + d2 := by
      have := Int.mul_nonneg h01 (by omega : 0 ≤ B); omega
    have := Int.mul_nonneg h012 (by omega : 0 ≤ B); omega

theorem lexScore_strict_mono {m : Nat} {W : Val 4 m} (hW : PosVal W) {Y X : PAlloc m}
    (hLex : LexBetter W Y X) :
    lexScore W X < lexScore W Y := by
  have hB := valBound_ge_one hW
  have hd1 : -(valBound W - 1) ≤ maskVal (W ag1) (bMask Y ag1) - maskVal (W ag1) (bMask X ag1) := by
    have := maskVal_nonneg_of_pos hW ag1 (bMask Y ag1)
    have := maskVal_lt_valBound hW X ag1; omega
  have hd2 : -(valBound W - 1) ≤ maskVal (W ag2) (bMask Y ag2) - maskVal (W ag2) (bMask X ag2) := by
    have := maskVal_nonneg_of_pos hW ag2 (bMask Y ag2)
    have := maskVal_lt_valBound hW X ag2; omega
  have hd3 : -(valBound W - 1) ≤ maskVal (W ag3) (bMask Y ag3) - maskVal (W ag3) (bMask X ag3) := by
    have := maskVal_nonneg_of_pos hW ag3 (bMask Y ag3)
    have := maskVal_lt_valBound hW X ag3; omega
  have hDiff : lexScore W Y - lexScore W X =
      ((((maskVal (W ag0) (bMask Y ag0) - maskVal (W ag0) (bMask X ag0)) * valBound W +
         (maskVal (W ag1) (bMask Y ag1) - maskVal (W ag1) (bMask X ag1))) * valBound W +
         (maskVal (W ag2) (bMask Y ag2) - maskVal (W ag2) (bMask X ag2))) * valBound W) +
         (maskVal (W ag3) (bMask Y ag3) - maskVal (W ag3) (bMask X ag3)) :=
    horner4_diff
  obtain ⟨r, hPre, hStr⟩ := hLex
  have hPos : 1 ≤ lexScore W Y - lexScore W X := by
    rw [hDiff]
    apply horner4_pos_of_lex hB hd1 hd2 hd3
    rcases fin4_cases r with rfl | rfl | rfl | rfl
    · left; omega
    · have p0 := hPre ag0 (by decide)
      right; left; omega
    · have p0 := hPre ag0 (by decide)
      have p1 := hPre ag1 (by decide)
      right; right; left; omega
    · have p0 := hPre ag0 (by decide)
      have p1 := hPre ag1 (by decide)
      have p2 := hPre ag2 (by decide)
      right; right; right; omega
  omega

/-- Generic Lexicographic Termination Engine: -/
theorem complete_efx0_of_lex_progress {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (hStep : ∀ X : PAlloc m, IsPEFX W X → (∃ g : Fin m, X g = none) →
      ∃ Y : PAlloc m, IsPEFX W Y ∧ LexBetter W Y X) :
    ∃ A : Alloc 4 m, IsEFX0 W A := by
  let topBound := valBound W * valBound W * valBound W * valBound W
  have hRec : ∀ (fuel : Nat) (X : PAlloc m),
      IsPEFX W X → (topBound - lexScore W X).toNat ≤ fuel →
      ∃ A : Alloc 4 m, IsEFX0 W A := by
    intro fuel
    induction fuel with
    | zero =>
      intro X _ hle
      exfalso
      have hb := lexScore_lt_bound4 hW X
      dsimp [topBound] at hle
      omega
    | succ fuel ih =>
      intro X hEFX hle
      by_cases hUn : ∃ g : Fin m, X g = none
      · obtain ⟨Y, hY_efx, hY_lex⟩ := hStep X hEFX hUn
        have hlt := lexScore_strict_mono hW hY_lex
        have hbX := lexScore_lt_bound4 hW X
        have hbY := lexScore_lt_bound4 hW Y
        have hfuelY : (topBound - lexScore W Y).toNat ≤ fuel := by
          dsimp [topBound] at hle ⊢; omega
        exact ih Y hY_efx hfuelY
      · have hComp : ∀ g : Fin m, X g ≠ none := fun g hg ↦ hUn ⟨g, hg⟩
        exact ⟨toComplete X, toComplete_isEFX0 hComp hEFX⟩
  exact hRec (topBound - lexScore W (fun _ ↦ none)).toNat (fun _ ↦ none)
    (emptyPAlloc_isPEFX hW) (Nat.le_refl _)

/-! ### 7. Decidable Predecessor Choice & Unconditional Complete `EFX_0` for `n = 4, m ≤ 6` -/

def findEnvierOpt {m : Nat} (W : Val 4 m) (X : PAlloc m) (u : Fin 4) : Option (Fin 4) :=
  if envies W X ag0 u then some ag0
  else if envies W X ag1 u then some ag1
  else if envies W X ag2 u then some ag2
  else if envies W X ag3 u then some ag3
  else none

theorem findEnvierOpt_spec {m : Nat} (W : Val 4 m) (X : PAlloc m) (u : Fin 4) :
    (match findEnvierOpt W X u with
     | some v => envies W X v u
     | none => ∀ v : Fin 4, ¬ envies W X v u) := by
  unfold findEnvierOpt
  by_cases h0 : envies W X ag0 u
  · simp [h0]
  · by_cases h1 : envies W X ag1 u
    · simp [h0, h1]
    · by_cases h2 : envies W X ag2 u
      · simp [h0, h1, h2]
      · by_cases h3 : envies W X ag3 u
        · simp [h0, h1, h2, h3]
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          intro v
          rcases fin4_cases v with rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
          · exact h3

def pickChamp {m : Nat} (W : Val 4 m) (X : PAlloc m) (g : Fin m) (u : Fin 4) : Fin 4 :=
  minFin4 (fun k : Fin 4 ↦ kappa W X k (augBundle X u g))

theorem pickChamp_isChamp {m : Nat} {W : Val 4 m} (hW : PosVal W)
    (X : PAlloc m) {g : Fin m} (hUn : X g = none) (u : Fin 4) :
    isChamp W X g (pickChamp W X g u) u := by
  let S := augBundle X u g
  let f := fun k : Fin 4 ↦ kappa W X k S
  let best := pickChamp W X g u
  have hFalse : bMask X u g = false := by simp [bMask, hUn]
  have henvU : maskVal (W u) (bMask X u) < maskVal (W u) S := by
    dsimp [S]; unfold augBundle; rw [maskVal_addGood (W u) hFalse]; have := hW u g; omega
  obtain ⟨P, _, _, _, hPu, _⟩ := mpsOpt_of_envy henvU
  have hP_le_m := countFin_le_m P
  have hbest_le_u : kappa W X best S ≤ kappa W X u S := minFin4_le f u
  have hbest_le_m : kappa W X best S ≤ m := by omega
  have henv_best : maskVal (W best) (bMask X best) < maskVal (W best) S := by
    apply Classical.byContradiction
    intro hnenv
    have htop := kappa_eq_top_of_not_envy hW hnenv
    omega
  exact ⟨henv_best, minFin4_le f⟩

def inPred {m : Nat} (W : Val 4 m) (X : PAlloc m) (g : Fin m) (u : Fin 4) : Fin 4 :=
  match findEnvierOpt W X u with
  | some v => v
  | none => pickChamp W X g u

/-- Any partial `EFX` allocation with `≤ 5` allocated items admits an immediate Pareto-improving step! -/
theorem step_when_alloc_le_5 {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X : PAlloc m} (hEFX : IsPEFX W X) {g : Fin m} (hUn : X g = none)
    (hAllocLe5 :
      countFin m (bMask X ag0) + countFin m (bMask X ag1) +
      countFin m (bMask X ag2) + countFin m (bMask X ag3) ≤ 5) :
    ∃ Y : PAlloc m, IsPEFX W Y ∧ LexBetter W Y X := by
  by_cases hexSelf : ∃ k : Fin 4, isChamp W X g k k
  · obtain ⟨k, hkSelf⟩ := hexSelf
    let predSelf : Fin 4 → Fin 4 := fun _ ↦ k
    have hCyc1 : checkCycle4 predSelf [k] = true := by
      simp [checkCycle4, listNodupFin4, listMemFin4, checkForwardEdges, predSelf]
    obtain ⟨Y, hYefx, hWeak, hStr⟩ :=
      step_single_champ_cycle hEFX hUn hCyc1 List.mem_cons_self hkSelf
        (fun v hv hne ↦ False.elim (hne (by
          rcases List.mem_cons.mp hv with rfl | hnil
          · rfl
          · exact False.elim (List.not_mem_nil hnil))))
    exact ⟨Y, hYefx, lexBetter_of_pareto hWeak (hStr k List.mem_cons_self)⟩
  · have hNoSelf : ∀ k : Fin 4, ¬ isChamp W X g k k := fun k hk ↦ hexSelf ⟨k, hk⟩
    have hb0 := nonempty_of_no_selfChamp hW hUn hNoSelf ag0
    have hb1 := nonempty_of_no_selfChamp hW hUn hNoSelf ag1
    have hb2 := nonempty_of_no_selfChamp hW hUn hNoSelf ag2
    have hb3 := nonempty_of_no_selfChamp hW hUn hNoSelf ag3
    have hUnenvGe2 : ∀ u : Fin 4, findEnvierOpt W X u = none → 2 ≤ countFin m (bMask X u) := by
      intro u hnone
      have hnoE : ∀ v : Fin 4, ¬ envies W X v u := by
        have hsp := findEnvierOpt_spec W X u; rw [hnone] at hsp; exact hsp
      by_cases h1 : countFin m (bMask X u) = 1
      · exfalso
        have hch := pickChamp_isChamp hW X hUn u
        exact hnoE _ (champ_1agent_envies hW hUn h1 hch (hNoSelf _) (hNoSelf u))
      · have hbu := nonempty_of_no_selfChamp hW hUn hNoSelf u
        omega
    have hAtMostOneUnenv : ∀ p q : Fin 4,
        findEnvierOpt W X p = none → findEnvierOpt W X q = none → p = q := by
      intro p q hp hq
      apply Classical.byContradiction
      intro hpq
      have hp2 := hUnenvGe2 p hp
      have hq2 := hUnenvGe2 q hq
      rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      first | exact hpq rfl | omega
    let pred := inPred W X g
    have hCyc := extractCycle4_spec pred
    have hNonempty : ∃ head : Fin 4, head ∈ extractCycle4 pred := by
      cases hc : extractCycle4 pred with
      | nil => rw [hc] at hCyc; simp [checkCycle4] at hCyc
      | cons hd _ => exact ⟨hd, List.mem_cons_self⟩
    obtain ⟨head, hHead⟩ := hNonempty
    by_cases hexZ : ∃ z ∈ extractCycle4 pred, findEnvierOpt W X z = none
    · obtain ⟨z, hzMem, hzNone⟩ := hexZ
      have hChZ : isChamp W X g (pred z) z := by
        dsimp [pred, inPred]; rw [hzNone]; exact pickChamp_isChamp hW X hUn z
      have hOther : ∀ v ∈ extractCycle4 pred, v ≠ z → envies W X (pred v) v := by
        intro v _ hvz
        cases hev : findEnvierOpt W X v with
        | none => exact False.elim (hvz (hAtMostOneUnenv v z hev hzNone))
        | some w =>
          have hsp := findEnvierOpt_spec W X v; rw [hev] at hsp
          dsimp [pred, inPred]; rw [hev]; exact hsp
      obtain ⟨Y, hYefx, hWeak, hStr⟩ :=
        step_single_champ_cycle hEFX hUn hCyc hzMem hChZ hOther
      exact ⟨Y, hYefx, lexBetter_of_pareto hWeak (hStr head hHead)⟩
    · have hAllEnvy : ∀ v ∈ extractCycle4 pred, envies W X (pred v) v := by
        intro v hv
        cases hev : findEnvierOpt W X v with
        | none => exact False.elim (hexZ ⟨v, hv, hev⟩)
        | some w =>
          have hsp := findEnvierOpt_spec W X v; rw [hev] at hsp
          dsimp [pred, inPred]; rw [hev]; exact hsp
      obtain ⟨Y, hYefx, hWeak, hStr⟩ := step_pure_envy_cycle hEFX hCyc hAllEnvy
      exact ⟨Y, hYefx, lexBetter_of_pareto hWeak (hStr head hHead)⟩

theorem exists_complete_efx0_4agents_m6 (V : Val 4 6) (hV : NonnegVal V) :
    ∃ A : Alloc 4 6, IsEFX0 V A := by
  have hPos : PosVal (perturbedVal V) := perturbedVal_pos hV
  obtain ⟨A, hA⟩ := complete_efx0_of_lex_progress hPos (fun X hEFX ⟨g, hUn⟩ ↦ by
    have hPart := countFin_palloc_partition X
    have hUn1 : 1 ≤ countFin 6 (unallocMask X) := by
      apply Classical.byContradiction
      intro h0
      have hz : countFin 6 (unallocMask X) = 0 := by omega
      have hF := (countFin_zero_iff _).mp hz g
      simp [unallocMask, hUn] at hF
    exact step_when_alloc_le_5 hPos hEFX hUn (by omega))
  exact ⟨A, isEFX0_of_perturbed hA⟩

/-- **Unconditional Complete `EFX_0` Existence for 4 Additive Agents with `m ≤ 6` Goods:** -/
theorem exists_complete_efx0_4agents_m_le_6 {m : Nat} (hle : m ≤ 6)
    (V : Val 4 m) (hV : NonnegVal V) :
    ∃ A : Alloc 4 m, IsEFX0 V A :=
  exists_efx0_of_le_goods hle exists_complete_efx0_4agents_m6 V hV

end EFX4Lean
