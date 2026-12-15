/-!
# Core-Lean 4 Formalization of Additive Fair Division & `EFX_0` vs `EFX_+`

Zero-Mathlib, pure Core-Lean (`v4.34.1`) foundations for `X-76`:
- Finite-sum algebra over `Fin m → Int`
- Complete allocations `Alloc n m := Fin m → Fin n`
- Strong zero-tolerant `IsEFX0` vs positive-goods `IsEFXPlus`
- Explicit allocation-level separation (`IsEFXPlus V A ∧ ¬ IsEFX0 V A`)
- Exact finite binary perturbation `Ṽ i g = 2^m * V i g + 2^g` establishing:
  1. strict positivity (`0 < Ṽ i g`),
  2. non-degeneracy (injective bundle values on `Fin m → Bool`), and
  3. universal equivalence `(∀ V, NonnegVal V → ∃ A, IsEFX0 V A) ↔ (∀ W, PosVal W → ∃ A, IsEFXPlus W A)`
- Exact row-scaling invariance & rational valuation lifting (`RatVal n m`).
-/

namespace EFX4Lean

/-! ### 1. Finite Sums over `Fin m` in Core Lean 4 -/

def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i ↦ h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFin_zero (m : Nat) : sumFin m (fun _ ↦ 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i ↦ f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i ↦ f i - g i) = sumFin m f - sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_const_mul {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin m (fun i ↦ c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_nonneg {m : Nat} {f : Fin m → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i ↦ h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_le_sumFin {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i ≤ g i) :
    sumFin m f ≤ sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i ↦ h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_single (c : Int) : ∀ {m : Nat} (g : Fin m),
    sumFin m (fun x ↦ if x == g then c else 0) = c
  | 0, g => g.elim0
  | m + 1, g => by
    simp only [sumFin]
    by_cases hgm : g.val = m
    · have hg_eq : g = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hgm
      subst hg_eq
      have hzero : sumFin m (fun i : Fin m ↦
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == ⟨m, Nat.lt_succ_self m⟩
          then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ ↦ 0)]
        · exact sumFin_zero m
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ :=
            fun heq ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
          simp [hne]
      rw [hzero]
      simp
    · have hlt : g.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) hgm
      have hlast : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == g) = false :=
        beq_eq_false_iff_ne.mpr (fun heq ↦ hgm (congrArg Fin.val heq).symm)
      have hpre : sumFin m (fun i : Fin m ↦
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == g then c else 0) =
          sumFin m (fun i : Fin m ↦ if i == ⟨g.val, hlt⟩ then c else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i.val = g.val
        · have h1 : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == g) = true :=
            beq_iff_eq.mpr (Fin.ext hi)
          have h2 : (i == ⟨g.val, hlt⟩) = true := beq_iff_eq.mpr (Fin.ext hi)
          rw [h1, h2]
        · have h1 : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) == g) = false :=
            beq_eq_false_iff_ne.mpr (fun e ↦ hi (congrArg Fin.val e))
          have h2 : (i == ⟨g.val, hlt⟩) = false :=
            beq_eq_false_iff_ne.mpr (fun e ↦ hi (congrArg Fin.val e))
          rw [h1, h2]
      rw [hpre, sumFin_single c ⟨g.val, hlt⟩, hlast]
      simp

/-! ### 2. Additive Valuations, Complete Allocations, `IsEFX0` and `IsEFXPlus` -/

abbrev Val (n m : Nat) : Type := Fin n → Fin m → Int
abbrev Alloc (n m : Nat) : Type := Fin m → Fin n

def NonnegVal {n m : Nat} (V : Val n m) : Prop :=
  ∀ (i : Fin n) (g : Fin m), 0 ≤ V i g

def PosVal {n m : Nat} (V : Val n m) : Prop :=
  ∀ (i : Fin n) (g : Fin m), 0 < V i g

def bundleVal {n m : Nat} (v : Fin m → Int) (A : Alloc n m) (j : Fin n) : Int :=
  sumFin m (fun x ↦ if A x == j then v x else 0)

def bundleValWithout {n m : Nat} (v : Fin m → Int) (A : Alloc n m) (j : Fin n) (g : Fin m) : Int :=
  sumFin m (fun x ↦ if (A x == j) && (x != g) then v x else 0)

theorem bundleVal_nonneg {n m : Nat} {v : Fin m → Int} (hv : ∀ g, 0 ≤ v g)
    (A : Alloc n m) (j : Fin n) : 0 ≤ bundleVal v A j := by
  apply sumFin_nonneg
  intro x
  split
  · exact hv x
  · omega

theorem bundleValWithout_eq_sub {n m : Nat} (v : Fin m → Int) (A : Alloc n m)
    {j : Fin n} {g : Fin m} (hAg : A g = j) :
    bundleValWithout v A j g = bundleVal v A j - v g := by
  have hsplit : ∀ x : Fin m,
      (if A x == j then v x else 0) =
        (if (A x == j) && (x != g) then v x else 0) + (if x == g then v g else 0) := by
    intro x
    by_cases hxg : x = g
    · subst hxg
      simp [hAg]
    · have hne : (x == g) = false := beq_eq_false_iff_ne.mpr hxg
      have hbn : (x != g) = true := by simp [bne, hne]
      simp [hne, hbn]
  have hsum := sumFin_congr hsplit
  rw [sumFin_add, sumFin_single (v g) g] at hsum
  unfold bundleVal bundleValWithout
  omega

/-- Strong, zero-tolerant envy-freeness up to any good (`EFX_0`, Definition 1 of `arXiv:2608.08590`):
every agent `i ≠ j` weakly prefers `A_i` to `A_j \ {g}` for *every* good `g ∈ A_j`,
including goods with `V i g = 0`. -/
def IsEFX0 {n m : Nat} (V : Val n m) (A : Alloc n m) : Prop :=
  ∀ (i j : Fin n) (g : Fin m), i ≠ j → A g = j →
    bundleValWithout (V i) A j g ≤ bundleVal (V i) A i

/-- Positive-goods envy-freeness up to any good (`EFX_+`): quantifies only over `g ∈ A_j`
with `0 < V i g`. -/
def IsEFXPlus {n m : Nat} (V : Val n m) (A : Alloc n m) : Prop :=
  ∀ (i j : Fin n) (g : Fin m), i ≠ j → A g = j → 0 < V i g →
    bundleValWithout (V i) A j g ≤ bundleVal (V i) A i

theorem isEFX0_iff_sub {n m : Nat} (V : Val n m) (A : Alloc n m) :
    IsEFX0 V A ↔ ∀ (i j : Fin n) (g : Fin m), i ≠ j → A g = j →
      bundleVal (V i) A j - V i g ≤ bundleVal (V i) A i := by
  constructor
  · intro h i j g hij hAg
    have := h i j g hij hAg
    rwa [bundleValWithout_eq_sub (V i) A hAg] at this
  · intro h i j g hij hAg
    rw [bundleValWithout_eq_sub (V i) A hAg]
    exact h i j g hij hAg

theorem isEFXPlus_of_isEFX0 {n m : Nat} {V : Val n m} {A : Alloc n m}
    (h : IsEFX0 V A) : IsEFXPlus V A :=
  fun i j g hij hAg _ ↦ h i j g hij hAg

theorem isEFX0_iff_isEFXPlus_of_pos {n m : Nat} {V : Val n m} (hpos : PosVal V) (A : Alloc n m) :
    IsEFX0 V A ↔ IsEFXPlus V A := by
  constructor
  · exact isEFXPlus_of_isEFX0
  · intro h i j g hij hAg
    exact h i j g hij hAg (hpos i g)

/-! ### 3. Decidable Boolean Checkers & Separation of `EFX_0` vs `EFX_+` on Fixed Allocations -/

def forallFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p =>
      forallFin n (fun i ↦ p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

theorem forallFin_iff {n : Nat} (p : Fin n → Bool) :
    forallFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [forallFin, true_iff]
    intro i; exact i.elim0
  | succ n ih =>
    simp only [forallFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val < n
      · have heq : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
        rw [heq]; exact h1 ⟨i.val, hi⟩
      · have hval : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi)
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i ↦ h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h ⟨n, Nat.lt_succ_self n⟩⟩

def checkEFX0Bool {n m : Nat} (V : Val n m) (A : Alloc n m) : Bool :=
  forallFin n fun i ↦
    forallFin n fun j ↦
      forallFin m fun g ↦
        if (i != j) && (A g == j) then
          decide (bundleValWithout (V i) A j g ≤ bundleVal (V i) A i)
        else true

def checkEFXPlusBool {n m : Nat} (V : Val n m) (A : Alloc n m) : Bool :=
  forallFin n fun i ↦
    forallFin n fun j ↦
      forallFin m fun g ↦
        if (i != j) && (A g == j) && decide (0 < V i g) then
          decide (bundleValWithout (V i) A j g ≤ bundleVal (V i) A i)
        else true

theorem checkEFX0Bool_iff {n m : Nat} (V : Val n m) (A : Alloc n m) :
    checkEFX0Bool V A = true ↔ IsEFX0 V A := by
  unfold checkEFX0Bool IsEFX0
  simp only [forallFin_iff]
  constructor
  · intro h i j g hij hAg
    have hijB : (i != j) = true := by simp [bne, beq_eq_false_iff_ne.mpr hij]
    have hAgB : (A g == j) = true := beq_iff_eq.mpr hAg
    have hcell := h i j g
    simp only [hijB, hAgB, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hcell
    exact hcell
  · intro h i j g
    by_cases hcond : (i != j) && (A g == j)
    · simp only [Bool.and_eq_true] at hcond
      have hij : i ≠ j := by intro heq; subst heq; simp at hcond
      have hAg : A g = j := beq_iff_eq.mp hcond.2
      simp [hij, hAg, h i j g hij hAg]
    · simp [hcond]

theorem checkEFXPlusBool_iff {n m : Nat} (V : Val n m) (A : Alloc n m) :
    checkEFXPlusBool V A = true ↔ IsEFXPlus V A := by
  unfold checkEFXPlusBool IsEFXPlus
  simp only [forallFin_iff]
  constructor
  · intro h i j g hij hAg hpos
    have hijB : (i != j) = true := by simp [bne, beq_eq_false_iff_ne.mpr hij]
    have hAgB : (A g == j) = true := beq_iff_eq.mpr hAg
    have hposB : decide (0 < V i g) = true := decide_eq_true hpos
    have hcell := h i j g
    simp only [hijB, hAgB, hposB, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hcell
    exact hcell
  · intro h i j g
    by_cases hcond : ((i != j) && (A g == j)) && decide (0 < V i g)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hij : i ≠ j := by intro heq; subst heq; simp at hcond
      have hAg : A g = j := beq_iff_eq.mp hcond.1.2
      simp [hij, hAg, hcond.2, h i j g hij hAg hcond.2]
    · simp [hcond]

def sepVal4x5 : Val 4 5 := fun i g ↦
  match i.val, g.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 1 | 0, _ => 0
  | 1, 1 => 2 | 1, _ => 1
  | 2, 2 => 2 | 2, _ => 1
  | _, 3 => 2 | _, _ => 1

def sepAlloc4x5 : Alloc 4 5 := fun g ↦
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | _ => ⟨1, by decide⟩

theorem sepVal4x5_efxPlus_check : checkEFXPlusBool sepVal4x5 sepAlloc4x5 = true := by
  decide +kernel

theorem sepVal4x5_not_efx0_check : checkEFX0Bool sepVal4x5 sepAlloc4x5 = false := by
  decide +kernel

theorem efxPlus_strictly_weaker_than_efx0 :
    ∃ (V : Val 4 5) (A : Alloc 4 5), NonnegVal V ∧ IsEFXPlus V A ∧ ¬ IsEFX0 V A := by
  refine ⟨sepVal4x5, sepAlloc4x5, ?_, ?_, ?_⟩
  · intro i g
    have h : (forallFin 4 fun i' ↦ forallFin 5 fun g' ↦ decide (0 ≤ sepVal4x5 i' g')) = true := by
      decide +kernel
    exact of_decide_eq_true (((forallFin_iff _).mp h i |> (forallFin_iff _).mp) g)
  · exact (checkEFXPlusBool_iff sepVal4x5 sepAlloc4x5).mp sepVal4x5_efxPlus_check
  · intro h0
    have hb := (checkEFX0Bool_iff sepVal4x5 sepAlloc4x5).mpr h0
    rw [sepVal4x5_not_efx0_check] at hb
    exact Bool.noConfusion hb

/-! ### 4. Exact Finite Binary Perturbation `Ṽ i g = 2^m * V i g + 2^g` (Chaudhury–Garg–Mehlhorn / Mahara) -/

def pow2Int : Nat → Int
  | 0 => 1
  | k + 1 => 2 * pow2Int k

theorem pow2Int_pos (k : Nat) : 0 < pow2Int k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [pow2Int]; omega

theorem sumFin_pow2_lt (m : Nat) (S : Fin m → Bool) :
    sumFin m (fun g ↦ if S g then pow2Int g.val else 0) < pow2Int m := by
  induction m with
  | zero => simp [sumFin, pow2Int]
  | succ m ih =>
    simp only [sumFin, pow2Int]
    have h1 := ih (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hm := pow2Int_pos m
    cases S ⟨m, Nat.lt_succ_self m⟩ <;> simp at * <;> omega

theorem sumFin_pow2_nonneg (m : Nat) (S : Fin m → Bool) :
    0 ≤ sumFin m (fun g ↦ if S g then pow2Int g.val else 0) := by
  apply sumFin_nonneg
  intro g
  cases S g
  · simp
  · exact Int.le_of_lt (pow2Int_pos g.val)

theorem sumFin_pow2_injective : ∀ (m : Nat) (S T : Fin m → Bool),
    sumFin m (fun g ↦ if S g then pow2Int g.val else 0) =
      sumFin m (fun g ↦ if T g then pow2Int g.val else 0) →
    S = T
  | 0, S, T, _ => by funext i; exact i.elim0
  | m + 1, S, T, heq => by
    simp only [sumFin] at heq
    have hS0 := sumFin_pow2_nonneg m (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hS1 := sumFin_pow2_lt m (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hT0 := sumFin_pow2_nonneg m (fun i ↦ T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hT1 := sumFin_pow2_lt m (fun i ↦ T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast : S ⟨m, Nat.lt_succ_self m⟩ = T ⟨m, Nat.lt_succ_self m⟩ := by
      cases hs : S ⟨m, Nat.lt_succ_self m⟩ <;> cases ht : T ⟨m, Nat.lt_succ_self m⟩
      · rfl
      · simp only [hs, ht, ↓reduceIte, Bool.false_eq_true] at heq; omega
      · simp only [hs, ht, ↓reduceIte, Bool.false_eq_true] at heq; omega
      · rfl
    have hpre : sumFin m (fun i : Fin m ↦ if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then pow2Int i.val else 0) =
        sumFin m (fun i : Fin m ↦ if T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then pow2Int i.val else 0) := by
      rw [hlast] at heq
      omega
    have hrec := sumFin_pow2_injective m
      (fun i ↦ S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i ↦ T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hpre
    funext i
    by_cases hi : i.val < m
    · have hi_eq : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
      rw [hi_eq]
      exact congrFun hrec ⟨i.val, hi⟩
    · have hval : i.val = m := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hi)
      have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hval
      rw [hi_eq, hlast]

def perturbedVal {n m : Nat} (V : Val n m) : Val n m :=
  fun i g ↦ pow2Int m * V i g + pow2Int g.val

theorem perturbedVal_pos {n m : Nat} {V : Val n m} (hV : NonnegVal V) :
    PosVal (perturbedVal V) := by
  intro i g
  unfold perturbedVal
  have hm := pow2Int_pos m
  have hg := pow2Int_pos g.val
  have hv := hV i g
  have hmul : 0 ≤ pow2Int m * V i g := Int.mul_nonneg (Int.le_of_lt hm) hv
  omega

theorem maskSum_perturbed {n m : Nat} (V : Val n m) (i : Fin n) (S : Fin m → Bool) :
    sumFin m (fun g ↦ if S g then perturbedVal V i g else 0) =
      pow2Int m * sumFin m (fun g ↦ if S g then V i g else 0) +
        sumFin m (fun g ↦ if S g then pow2Int g.val else 0) := by
  have h1 : ∀ g : Fin m,
      (if S g then perturbedVal V i g else 0) =
        pow2Int m * (if S g then V i g else 0) + (if S g then pow2Int g.val else 0) := by
    intro g
    cases S g <;> simp [perturbedVal]
  rw [sumFin_congr h1, sumFin_add, sumFin_const_mul]

/-- Exact non-degeneracy of `perturbedVal V`: distinct indicator masks have distinct bundle values! -/
theorem perturbedVal_nondegenerate {n m : Nat} (V : Val n m) (i : Fin n)
    (S T : Fin m → Bool)
    (heq : sumFin m (fun g ↦ if S g then perturbedVal V i g else 0) =
           sumFin m (fun g ↦ if T g then perturbedVal V i g else 0)) :
    S = T := by
  rw [maskSum_perturbed, maskSum_perturbed] at heq
  have hS0 := sumFin_pow2_nonneg m S
  have hS1 := sumFin_pow2_lt m S
  have hT0 := sumFin_pow2_nonneg m T
  have hT1 := sumFin_pow2_lt m T
  have hW := pow2Int_pos m
  have hv_eq : sumFin m (fun g ↦ if S g then V i g else 0) =
      sumFin m (fun g ↦ if T g then V i g else 0) := by
    apply Classical.byContradiction
    intro hne
    rcases Int.lt_trichotomy
        (sumFin m (fun g ↦ if S g then V i g else 0))
        (sumFin m (fun g ↦ if T g then V i g else 0)) with hlt | hsame | hgt
    · have hd : 1 ≤ sumFin m (fun g ↦ if T g then V i g else 0) -
          sumFin m (fun g ↦ if S g then V i g else 0) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hW)
      rw [Int.mul_sub] at hmul
      omega
    · exact hne hsame
    · have hd : 1 ≤ sumFin m (fun g ↦ if S g then V i g else 0) -
          sumFin m (fun g ↦ if T g then V i g else 0) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hW)
      rw [Int.mul_sub] at hmul
      omega
  have hpow_eq : sumFin m (fun g ↦ if S g then pow2Int g.val else 0) =
      sumFin m (fun g ↦ if T g then pow2Int g.val else 0) := by
    rw [hv_eq] at heq
    omega
  exact sumFin_pow2_injective m S T hpow_eq

theorem le_of_perturbed_le {n m : Nat} (V : Val n m) (i : Fin n) (S T : Fin m → Bool)
    (hle : sumFin m (fun g ↦ if S g then perturbedVal V i g else 0) ≤
           sumFin m (fun g ↦ if T g then perturbedVal V i g else 0)) :
    sumFin m (fun g ↦ if S g then V i g else 0) ≤
      sumFin m (fun g ↦ if T g then V i g else 0) := by
  rw [maskSum_perturbed, maskSum_perturbed] at hle
  have hS0 := sumFin_pow2_nonneg m S
  have hT1 := sumFin_pow2_lt m T
  have hW := pow2Int_pos m
  apply Classical.byContradiction
  intro hnot
  have hd : 1 ≤ sumFin m (fun g ↦ if S g then V i g else 0) -
      sumFin m (fun g ↦ if T g then V i g else 0) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hW)
  rw [Int.mul_sub] at hmul
  omega

theorem isEFX0_of_perturbed {n m : Nat} {V : Val n m} {A : Alloc n m}
    (h : IsEFX0 (perturbedVal V) A) : IsEFX0 V A := by
  intro i j g hij hAg
  exact le_of_perturbed_le V i
    (fun x ↦ (A x == j) && (x != g))
    (fun x ↦ A x == i)
    (h i j g hij hAg)

theorem forall_exists_efx0_iff_forall_exists_efxPlus (n m : Nat) :
    (∀ V : Val n m, NonnegVal V → ∃ A : Alloc n m, IsEFX0 V A) ↔
      (∀ W : Val n m, PosVal W → ∃ A : Alloc n m, IsEFXPlus W A) := by
  constructor
  · intro h0 W hW
    obtain ⟨A, hA⟩ := h0 W (fun i g ↦ Int.le_of_lt (hW i g))
    exact ⟨A, isEFXPlus_of_isEFX0 hA⟩
  · intro hplus V hV
    have hpos : PosVal (perturbedVal V) := perturbedVal_pos hV
    obtain ⟨A, hAplus⟩ := hplus (perturbedVal V) hpos
    have hA0 : IsEFX0 (perturbedVal V) A := (isEFX0_iff_isEFXPlus_of_pos hpos A).mpr hAplus
    exact ⟨A, isEFX0_of_perturbed hA0⟩

/-! ### 5. Exact Row-Scaling Invariance & Rational Valuation Lifting (`RatVal n m`) -/

def scaleRows {n m : Nat} (c : Fin n → Int) (V : Val n m) : Val n m :=
  fun i g ↦ c i * V i g

theorem bundleVal_scale {n m : Nat} (c : Int) (v : Fin m → Int) (A : Alloc n m) (j : Fin n) :
    bundleVal (fun g ↦ c * v g) A j = c * bundleVal v A j := by
  unfold bundleVal
  have h : ∀ x : Fin m,
      (if A x == j then c * v x else 0) = c * (if A x == j then v x else 0) := by
    intro x; split <;> simp
  rw [sumFin_congr h, sumFin_const_mul]

theorem bundleValWithout_scale {n m : Nat} (c : Int) (v : Fin m → Int)
    (A : Alloc n m) (j : Fin n) (g : Fin m) :
    bundleValWithout (fun x ↦ c * v x) A j g = c * bundleValWithout v A j g := by
  unfold bundleValWithout
  have h : ∀ x : Fin m,
      (if (A x == j) && (x != g) then c * v x else 0) =
        c * (if (A x == j) && (x != g) then v x else 0) := by
    intro x; split <;> simp
  rw [sumFin_congr h, sumFin_const_mul]

theorem isEFX0_scaleRows_iff {n m : Nat} {c : Fin n → Int} (hc : ∀ i, 0 < c i)
    (V : Val n m) (A : Alloc n m) :
    IsEFX0 (scaleRows c V) A ↔ IsEFX0 V A := by
  unfold IsEFX0 scaleRows
  constructor
  · intro h i j g hij hAg
    have h1 := h i j g hij hAg
    rw [bundleValWithout_scale, bundleVal_scale] at h1
    have hpos := hc i
    apply Classical.byContradiction
    intro hnot
    have hd : 1 ≤ bundleValWithout (V i) A j g - bundleVal (V i) A i := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hpos)
    rw [Int.mul_sub] at hm
    omega
  · intro h i j g hij hAg
    change bundleValWithout (fun x ↦ c i * V i x) A j g ≤ bundleVal (fun x ↦ c i * V i x) A i
    rw [bundleValWithout_scale, bundleVal_scale]
    exact Int.mul_le_mul_of_nonneg_left (h i j g hij hAg) (Int.le_of_lt (hc i))

structure RatEntry where
  num : Int
  den : Nat
  den_pos : 0 < den

abbrev RatVal (n m : Nat) : Type := Fin n → Fin m → RatEntry

def NonnegRatVal {n m : Nat} (R : RatVal n m) : Prop :=
  ∀ (i : Fin n) (g : Fin m), 0 ≤ (R i g).num

def prodDenRow : {m : Nat} → (Fin m → RatEntry) → Nat
  | 0, _ => 1
  | m + 1, r =>
      prodDenRow (fun i ↦ r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
        (r ⟨m, Nat.lt_succ_self m⟩).den

theorem prodDenRow_pos : ∀ {m : Nat} (r : Fin m → RatEntry), 0 < prodDenRow r
  | 0, _ => Nat.zero_lt_one
  | m + 1, r =>
      Nat.mul_pos
        (prodDenRow_pos (fun i ↦ r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (r ⟨m, Nat.lt_succ_self m⟩).den_pos

/-- Clear each agent's denominators independently by `D_i = ∏_g den(R i g) > 0`:
`(clearRatVal R) i g = R_{i,g}.num * (D_i / R_{i,g}.den)` (exact integer representation of `D_i * R_{i,g}`). -/
def clearRatVal {n m : Nat} (R : RatVal n m) : Val n m :=
  fun i g ↦ (R i g).num * ((prodDenRow (R i) / (R i g).den : Nat) : Int)

theorem clearRatVal_nonneg {n m : Nat} {R : RatVal n m} (hR : NonnegRatVal R) :
    NonnegVal (clearRatVal R) := by
  intro i g
  unfold clearRatVal
  exact Int.mul_nonneg (hR i g) (Int.natCast_nonneg _)

end EFX4Lean
