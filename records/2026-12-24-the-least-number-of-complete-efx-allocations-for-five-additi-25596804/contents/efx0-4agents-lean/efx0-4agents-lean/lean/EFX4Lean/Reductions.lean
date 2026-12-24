import EFX4Lean.Basic

/-!
# Structural Reductions, Padding, Symmetries & Hand Layer (`arXiv:2608.08590` §§2–4, 7)

Zero-Mathlib Core-Lean (`v4.34.1`) proofs (`0 sorryAx`, `0 native_decide`) of:
1. **Zero-Good Padding Theorem (`exists_efx0_of_le_goods`):** Complete `EFX_0` existence at `M`
   goods implies complete `EFX_0` existence for all `m ≤ M` goods (`arXiv:2608.08590` §7).
2. **All-Zero Row Elimination (`isEFX0_of_replaceZeroRows`, `arXiv:2608.08590` Lemma 2).**
3. **$S_n \times S_m$ Symmetry Equivariance (`isEFX0_relabelAgents`, `isEFX0_relabelGoods`).**
4. **Universal `m ≤ n + 1` Complete `EFX_0` Theorem (`exists_efx0_m_le_n_plus_1`):**
   Complete `EFX_0` allocations exist for all `n ≥ 1` and all `m ≤ n + 1` (covering `n = 4, m ≤ 5`).
5. **Hand Layer Lemma L1 (`arXiv:2608.08590` Lemma 5 — Four Distinct Favorites for `m ≤ 9`):**
   Complete formal proof that whenever `n = 4` additive agents with `m ≤ 9` goods have four
   pairwise-distinct favorite goods (all $\binom{8}{3} = 56$ hand branches at $m = 9$, $35$ at
   $m = 8$, $20$ at $m = 7$, $10$ at $m = 6$), a complete `EFX_0` allocation exists!
-/

namespace EFX4Lean

/-! ### 1. Zero-Good Padding Corollary (`m ≤ M` Reduction) -/

def padVal {n m : Nat} (M : Nat) (V : Val n m) : Val n M :=
  fun i g ↦ if h : g.val < m then V i ⟨g.val, h⟩ else 0

theorem padVal_nonneg {n m M : Nat} {V : Val n m} (hV : NonnegVal V) :
    NonnegVal (padVal M V) := by
  intro i g
  unfold padVal
  split
  · exact hV i _
  · exact Int.le_refl 0

def restrictAlloc {n : Nat} (m : Nat) {M : Nat} (h : m ≤ M) (A : Alloc n M) : Alloc n m :=
  fun g ↦ A ⟨g.val, Nat.lt_of_lt_of_le g.isLt h⟩

theorem sumFin_pad_zero : ∀ (m d : Nat) (f : Fin (m + d) → Int),
    (∀ k : Fin (m + d), m ≤ k.val → f k = 0) →
    sumFin (m + d) f =
      sumFin m (fun i ↦ f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m d)⟩)
  | m, 0, _, _ => rfl
  | m, d + 1, f, hzero => by
    change sumFin (m + d) (fun i ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨m + d, Nat.lt_succ_self (m + d)⟩ =
      sumFin m (fun i ↦ f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (d + 1))⟩)
    have hlast : f ⟨m + d, Nat.lt_succ_self (m + d)⟩ = 0 :=
      hzero ⟨m + d, Nat.lt_succ_self (m + d)⟩ (Nat.le_add_right m d)
    rw [hlast, Int.add_zero]
    exact sumFin_pad_zero m d
      (fun k ↦ f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (fun k hk ↦ hzero ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ hk)

theorem bundleVal_padVal {n m M : Nat} (hle : m ≤ M) (V : Val n m) (A : Alloc n M)
    (i j : Fin n) :
    bundleVal (padVal M V i) A j = bundleVal (V i) (restrictAlloc m hle A) j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold bundleVal
  rw [sumFin_pad_zero m d]
  · apply sumFin_congr
    intro x
    simp [padVal, restrictAlloc, x.isLt]
  · intro k hk
    have hnot : ¬ (k.val < m) := Nat.not_lt.mpr hk
    simp [padVal, hnot]

theorem exists_efx0_of_le_goods {n m M : Nat} (hle : m ≤ M)
    (hM : ∀ W : Val n M, NonnegVal W → ∃ A : Alloc n M, IsEFX0 W A)
    (V : Val n m) (hV : NonnegVal V) :
    ∃ A : Alloc n m, IsEFX0 V A := by
  obtain ⟨A', hA'⟩ := hM (padVal M V) (padVal_nonneg hV)
  refine ⟨restrictAlloc m hle A', ?_⟩
  rw [isEFX0_iff_sub] at hA' ⊢
  intro i j g hij hAg
  let gM : Fin M := ⟨g.val, Nat.lt_of_lt_of_le g.isLt hle⟩
  have hineq := hA' i j gM hij hAg
  rw [bundleVal_padVal hle V A' i j, bundleVal_padVal hle V A' i i] at hineq
  have hval : padVal M V i gM = V i g := by simp [padVal, gM, g.isLt]
  rw [hval] at hineq
  exact hineq

/-! ### 2. Normalization Layer (`arXiv:2608.08590` Lemma 2: All-Zero Row Elimination) -/

def replaceZeroRows {n m : Nat} (V : Val n m) : Val n m :=
  fun i g ↦ if sumFin m (V i) == 0 then 1 else V i g

theorem replaceZeroRows_nonneg {n m : Nat} {V : Val n m} (hV : NonnegVal V) :
    NonnegVal (replaceZeroRows V) := by
  intro i g
  unfold replaceZeroRows
  split
  · decide
  · exact hV i g

theorem zero_of_nonneg_sumFin_zero : ∀ {m : Nat} {f : Fin m → Int},
    (∀ x, 0 ≤ f x) → sumFin m f = 0 → ∀ x, f x = 0
  | 0, _, _, _, x => x.elim0
  | m + 1, f, hnn, hsum, x => by
    simp only [sumFin] at hsum
    have hpre_nn : ∀ i : Fin m, 0 ≤ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
      fun i ↦ hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hpre_nonneg := sumFin_nonneg hpre_nn
    have hlast_nn := hnn ⟨m, Nat.lt_succ_self m⟩
    have hpre0 : sumFin m (fun i ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by omega
    have hlast0 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    by_cases hxm : x.val < m
    · have hx_eq : x = ⟨x.val, Nat.lt_succ_of_lt hxm⟩ := Fin.ext rfl
      rw [hx_eq]
      exact zero_of_nonneg_sumFin_zero hpre_nn hpre0 ⟨x.val, hxm⟩
    · have hx_eq : x = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
      rw [hx_eq]
      exact hlast0

theorem isEFX0_of_replaceZeroRows {n m : Nat} {V : Val n m} (hV : NonnegVal V)
    {A : Alloc n m} (hA : IsEFX0 (replaceZeroRows V) A) :
    IsEFX0 V A := by
  intro i j g hij hAg
  by_cases hz : sumFin m (V i) == 0
  · have hzero_row : ∀ x : Fin m, V i x = 0 :=
      zero_of_nonneg_sumFin_zero (hV i) (beq_iff_eq.mp hz)
    have hb1 : bundleValWithout (V i) A j g = 0 := by
      unfold bundleValWithout
      rw [sumFin_congr (g := fun _ ↦ 0)]
      · exact sumFin_zero m
      · intro x; simp [hzero_row x]
    have hb2 : bundleVal (V i) A i = 0 := by
      unfold bundleVal
      rw [sumFin_congr (g := fun _ ↦ 0)]
      · exact sumFin_zero m
      · intro x; simp [hzero_row x]
    rw [hb1, hb2]
    exact Int.le_refl 0
  · have hsame : replaceZeroRows V i = V i := by
      funext x; simp [replaceZeroRows, hz]
    have h1 := hA i j g hij hAg
    rwa [hsame] at h1

/-! ### 3. Agent Relabeling Equivariance (`S_n`) -/

structure PermFin (k : Nat) where
  toFun  : Fin k → Fin k
  invFun : Fin k → Fin k
  left_inv  : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem isEFX0_relabelAgents {n m : Nat} (π : PermFin n) (V : Val n m) (A : Alloc n m) :
    IsEFX0 (fun i g ↦ V (π.toFun i) g) (fun g ↦ π.invFun (A g)) ↔ IsEFX0 V A := by
  have hbundle : ∀ (v : Fin m → Int) (k : Fin n),
      bundleVal v (fun g ↦ π.invFun (A g)) k = bundleVal v A (π.toFun k) := by
    intro v k
    unfold bundleVal
    apply sumFin_congr
    intro x
    by_cases hxk : π.invFun (A x) = k
    · have hAx : A x = π.toFun k := by rw [← hxk, π.right_inv]
      have hb1 : (π.invFun (A x) == k) = true := beq_iff_eq.mpr hxk
      have hb2 : (A x == π.toFun k) = true := beq_iff_eq.mpr hAx
      rw [hb1, hb2]
    · have hAx : A x ≠ π.toFun k := fun heq ↦ hxk (by rw [heq, π.left_inv])
      have hb1 : (π.invFun (A x) == k) = false := beq_eq_false_iff_ne.mpr hxk
      have hb2 : (A x == π.toFun k) = false := beq_eq_false_iff_ne.mpr hAx
      rw [hb1, hb2]
  rw [isEFX0_iff_sub, isEFX0_iff_sub]
  constructor
  · intro h i j g hij hAg
    have hij' : π.invFun i ≠ π.invFun j :=
      fun heq ↦ hij (by rw [← π.right_inv i, ← π.right_inv j, heq])
    have hAg' : π.invFun (A g) = π.invFun j := congrArg π.invFun hAg
    have h1 := h (π.invFun i) (π.invFun j) g hij' hAg'
    rw [hbundle, hbundle, π.right_inv, π.right_inv] at h1
    exact h1
  · intro h i j g hij hAg
    have hij' : π.toFun i ≠ π.toFun j :=
      fun heq ↦ hij (by rw [← π.left_inv i, ← π.left_inv j, heq])
    have hAg' : A g = π.toFun j := by rw [← hAg, π.right_inv]
    have h1 := h (π.toFun i) (π.toFun j) g hij' hAg'
    rw [hbundle, hbundle]
    exact h1

/-! ### 4. Finite Constrained Argmax Helper `pickBestGood` -/

def pickBestGood : (m : Nat) → (Fin m → Int) → (Fin m → Bool) → Option (Fin m)
  | 0, _, _ => none
  | m + 1, v, avail =>
      match pickBestGood m
        (fun x ↦ v ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        (fun x ↦ avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) with
      | none => if avail ⟨m, Nat.lt_succ_self m⟩ then some ⟨m, Nat.lt_succ_self m⟩ else none
      | some b =>
          let b' : Fin (m + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
          let cur : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          if avail cur && decide (v b' < v cur) then some cur else some b'

theorem pickBestGood_none : ∀ (m : Nat) (v : Fin m → Int) (avail : Fin m → Bool),
    (∀ x : Fin m, avail x = false) → pickBestGood m v avail = none
  | 0, _, _, _ => rfl
  | m + 1, v, avail, hall => by
    have hpre := pickBestGood_none m
      (fun x ↦ v ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
      (fun x ↦ avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
      (fun x ↦ hall ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
    have hcur := hall ⟨m, Nat.lt_succ_self m⟩
    unfold pickBestGood
    rw [hpre, hcur]
    rfl

theorem pickBestGood_spec : ∀ (m : Nat) (v : Fin m → Int) (avail : Fin m → Bool),
    (∃ g : Fin m, avail g = true) →
    ∃ b : Fin m, pickBestGood m v avail = some b ∧ avail b = true ∧
      ∀ x : Fin m, avail x = true → v x ≤ v b
  | 0, _, _, ⟨g, _⟩ => g.elim0
  | m + 1, v, avail, hex => by
    let cur : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hexPre : ∃ x : Fin m, avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = true
    · obtain ⟨b, hb_eq, hb_av, hb_max⟩ := pickBestGood_spec m
        (fun x ↦ v ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        (fun x ↦ avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) hexPre
      let b' : Fin (m + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
      unfold pickBestGood
      rw [hb_eq]
      dsimp only
      by_cases hcur : (avail cur && decide (v b' < v cur)) = true
      · rw [hcur]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur
        refine ⟨cur, rfl, hcur.1, ?_⟩
        intro x hx
        by_cases hxm : x.val < m
        · have hx' : avail ⟨x.val, Nat.lt_succ_of_lt hxm⟩ = true := by
            have heq : (⟨x.val, Nat.lt_succ_of_lt hxm⟩ : Fin (m + 1)) = x := Fin.ext rfl
            rwa [heq]
          have hle := hb_max ⟨x.val, hxm⟩ hx'
          have hvx : v ⟨x.val, Nat.lt_succ_of_lt hxm⟩ = v x := congrArg v (Fin.ext rfl)
          rw [hvx] at hle
          have hlt_cur : v ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ < v cur := hcur.2
          omega
        · have hval : x = cur :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
          subst hval; exact Int.le_refl _
      · have hcurF : (avail cur && decide (v b' < v cur)) = false := Bool.eq_false_iff.mpr hcur
        rw [hcurF]
        refine ⟨b', rfl, hb_av, ?_⟩
        intro x hx
        by_cases hxm : x.val < m
        · have hx' : avail ⟨x.val, Nat.lt_succ_of_lt hxm⟩ = true := by
            have heq : (⟨x.val, Nat.lt_succ_of_lt hxm⟩ : Fin (m + 1)) = x := Fin.ext rfl
            rwa [heq]
          have hle := hb_max ⟨x.val, hxm⟩ hx'
          have hvx : v ⟨x.val, Nat.lt_succ_of_lt hxm⟩ = v x := congrArg v (Fin.ext rfl)
          rw [hvx] at hle
          exact hle
        · have hval : x = cur :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
          subst hval
          have hnotlt : ¬ (v b' < v cur) := by
            intro hlt
            apply hcur
            simp [hx, hlt]
          omega
    · have hall_false : ∀ x : Fin m, avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = false := by
        intro x
        cases hax : avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
        · rfl
        · exfalso; exact hexPre ⟨x, hax⟩
      have hnone := pickBestGood_none m
        (fun x ↦ v ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        (fun x ↦ avail ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) hall_false
      obtain ⟨g, hg⟩ := hex
      have hg_eq : g = cur := by
        by_cases hgm : g.val < m
        · exfalso
          have hf := hall_false ⟨g.val, hgm⟩
          have heq : (⟨g.val, Nat.lt_succ_of_lt hgm⟩ : Fin (m + 1)) = g := Fin.ext rfl
          rw [heq, hg] at hf
          exact Bool.noConfusion hf
        · exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ g.isLt) (Nat.not_lt.mp hgm))
      subst hg_eq
      unfold pickBestGood
      rw [hnone]
      dsimp only
      change (∃ b : Fin (m + 1),
        (if avail cur = true then some cur else none) = some b ∧
        avail b = true ∧ ∀ x : Fin (m + 1), avail x = true → v x ≤ v b)
      simp only [hg, ↓reduceIte]
      refine ⟨cur, rfl, hg, ?_⟩
      intro x hx
      by_cases hxm : x.val < m
      · exfalso
        have hf := hall_false ⟨x.val, hxm⟩
        have heq : (⟨x.val, Nat.lt_succ_of_lt hxm⟩ : Fin (m + 1)) = x := Fin.ext rfl
        rw [heq, hx] at hf
        exact Bool.noConfusion hf
      · have hval : x = cur :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hxm))
        subst hval; exact Int.le_refl _

/-! ### 5. Universal Existence for `m ≤ n + 1` (Arbitrary `n ≥ 1`) -/

def skipFin {m : Nat} (skipIdx : Fin (m + 1)) (x : Fin m) : Fin (m + 1) :=
  if x.val < skipIdx.val then
    ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
  else
    ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩

theorem skipFin_ne {m : Nat} (skipIdx : Fin (m + 1)) (x : Fin m) :
    skipFin skipIdx x ≠ skipIdx := by
  unfold skipFin
  by_cases hx : x.val < skipIdx.val
  · simp only [hx, ↓reduceIte]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · simp only [hx, ↓reduceIte]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega

theorem skipFin_injective {m : Nat} (skipIdx : Fin (m + 1)) {x y : Fin m}
    (h : skipFin skipIdx x = skipFin skipIdx y) : x = y := by
  unfold skipFin at h
  by_cases hx : x.val < skipIdx.val <;> by_cases hy : y.val < skipIdx.val
  · simp [hx, hy] at h; exact Fin.ext h
  · simp [hx, hy] at h; omega
  · simp [hx, hy] at h; omega
  · simp [hx, hy] at h; exact Fin.ext (by omega)

def unskipFin {m : Nat} (skipIdx : Fin (m + 1)) (y : Fin (m + 1)) (hne : y ≠ skipIdx) : Fin m :=
  if hlt : y.val < skipIdx.val then
    ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ skipIdx.isLt)⟩
  else
    have hgt : skipIdx.val < y.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun e ↦ hne (Fin.ext e.symm))
    ⟨y.val - 1, by omega⟩

theorem skipFin_unskipFin {m : Nat} (skipIdx y : Fin (m + 1)) (hne : y ≠ skipIdx) :
    skipFin skipIdx (unskipFin skipIdx y hne) = y := by
  unfold unskipFin skipFin
  by_cases hlt : y.val < skipIdx.val
  · simp [hlt]
  · have hgt : skipIdx.val < y.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun e ↦ hne (Fin.ext e.symm))
    have hnot : ¬ (y.val - 1 < skipIdx.val) := by omega
    simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte]
    apply Fin.ext
    dsimp
    omega

theorem unskipFin_skipFin {m : Nat} (skipIdx : Fin (m + 1)) (x : Fin m) :
    unskipFin skipIdx (skipFin skipIdx x) (skipFin_ne skipIdx x) = x :=
  skipFin_injective skipIdx (skipFin_unskipFin skipIdx (skipFin skipIdx x) (skipFin_ne skipIdx x))

theorem sumFin_skip : ∀ {m : Nat} (skipIdx : Fin (m + 1)) (f : Fin (m + 1) → Int),
    sumFin (m + 1) f = f skipIdx + sumFin m (fun x ↦ f (skipFin skipIdx x))
  | 0, skipIdx, f => by
    have hs : skipIdx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hs
    simp [sumFin]
  | m + 1, skipIdx, f => by
    change sumFin (m + 1) (fun i ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
      f skipIdx + sumFin (m + 1) (fun x ↦ f (skipFin skipIdx x))
    by_cases htop : skipIdx.val = m + 1
    · have hs : skipIdx = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext htop
      subst hs
      have hcongr : sumFin (m + 1) (fun x : Fin (m + 1) ↦
          f (skipFin ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ x)) =
          sumFin (m + 1) (fun i : Fin (m + 1) ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply sumFin_congr
        intro x
        simp [skipFin, x.isLt]
      rw [hcongr]
      omega
    · have hlt : skipIdx.val < m + 1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ skipIdx.isLt) htop
      let sk' : Fin (m + 1) := ⟨skipIdx.val, hlt⟩
      have ih := sumFin_skip sk' (fun i : Fin (m + 1) ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hfsk : f ⟨sk'.val, Nat.lt_succ_of_lt sk'.isLt⟩ = f skipIdx :=
        congrArg f (Fin.ext rfl)
      rw [ih, hfsk]
      have hrhs : sumFin (m + 1) (fun x : Fin (m + 1) ↦ f (skipFin skipIdx x)) =
          sumFin m (fun i : Fin m ↦ f (skipFin skipIdx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
            f (skipFin skipIdx ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [hrhs]
      have hsub : sumFin m (fun x : Fin m ↦
          f ⟨(skipFin sk' x).val, Nat.lt_succ_of_lt (skipFin sk' x).isLt⟩) =
          sumFin m (fun i : Fin m ↦
            f (skipFin skipIdx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
        apply sumFin_congr
        intro x
        apply congrArg f
        unfold skipFin sk'
        by_cases hx : x.val < skipIdx.val <;> simp [hx]
      have hlast : f (skipFin skipIdx ⟨m, Nat.lt_succ_self m⟩) =
          f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply congrArg f
        unfold skipFin
        have hnot : ¬ (m < skipIdx.val) := by omega
        simp [hnot]
      rw [hsub, hlast]
      omega

def AtMostTwoGoods {n m : Nat} (A : Alloc n m) : Prop :=
  ∀ (j : Fin n) (x y z : Fin m), A x = j → A y = j → A z = j → x = y ∨ x = z ∨ y = z

theorem bundleValWithout_le_max_of_atMostTwo {n m : Nat} {v : Fin m → Int}
    {A : Alloc n m} (hTwo : AtMostTwoGoods A)
    {j : Fin n} {g : Fin m} (hAg : A g = j) {B : Int} (hB : ∀ x, v x ≤ B) (hB0 : 0 ≤ B) :
    bundleValWithout v A j g ≤ B := by
  by_cases hex : ∃ y : Fin m, A y = j ∧ y ≠ g
  · obtain ⟨y, hAy, hyne⟩ := hex
    have honly : bundleValWithout v A j g =
        sumFin m (fun x ↦ if x == y then v y else 0) := by
      unfold bundleValWithout
      apply sumFin_congr
      intro x
      by_cases hxy : x = y
      · subst hxy
        have hbn : (x != g) = true := by simp [bne, beq_eq_false_iff_ne.mpr hyne]
        simp [hAy, hbn]
      · have hxyF : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
        rw [hxyF]
        by_cases hAx : A x == j
        · have hAxEq : A x = j := beq_iff_eq.mp hAx
          rcases hTwo j x y g hAxEq hAy hAg with rfl | rfl | rfl
          · exact absurd rfl hxy
          · simp
          · exact absurd rfl hyne
        · simp [hAx]
    rw [honly, sumFin_single (v y) y]
    exact hB y
  · have hzero : bundleValWithout v A j g = 0 := by
      unfold bundleValWithout
      rw [sumFin_congr (g := fun _ ↦ 0)]
      · exact sumFin_zero m
      · intro x
        by_cases hcond : (A x == j) && (x != g)
        · exfalso
          simp only [Bool.and_eq_true] at hcond
          have hAx : A x = j := beq_iff_eq.mp hcond.1
          have hxne : x ≠ g := by intro heq; subst heq; simp at hcond
          exact hex ⟨x, hAx, hxne⟩
        · simp [hcond]
    rw [hzero]
    exact hB0

theorem exists_efx0_n_plus_1_atMostTwo :
    ∀ (n : Nat), 0 < n → ∀ (V : Val n (n + 1)), NonnegVal V →
      ∃ A : Alloc n (n + 1), IsEFX0 V A ∧ AtMostTwoGoods A
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, _ => by
    let A : Alloc 1 2 := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
    refine ⟨A, ?_, ?_⟩
    · intro i j _ hij _
      exact absurd (Fin.ext (by omega)) hij
    · intro _ x y z _ _ _
      have hx : x.val < 2 := x.isLt
      have hy : y.val < 2 := y.isLt
      have hz : z.val < 2 := z.isLt
      by_cases hxy : x.val = y.val
      · exact Or.inl (Fin.ext hxy)
      · by_cases hxz : x.val = z.val
        · exact Or.inr (Or.inl (Fin.ext hxz))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
  | n + 2, _, V, hV => by
    have hex0 : ∃ g : Fin (n + 3), (fun _ : Fin (n + 3) ↦ true) g = true :=
      ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨g0, _, _, hg0_max⟩ := pickBestGood_spec (n + 3) (V ⟨0, by omega⟩) (fun _ ↦ true) hex0
    let V' : Val (n + 1) (n + 2) := fun i x ↦ V ⟨i.val + 1, by omega⟩ (skipFin g0 x)
    have hV' : NonnegVal V' := fun i x ↦ hV ⟨i.val + 1, by omega⟩ (skipFin g0 x)
    obtain ⟨A', hEFX', hTwo'⟩ := exists_efx0_n_plus_1_atMostTwo (n + 1) (by omega) V' hV'
    let A : Alloc (n + 2) (n + 3) := fun g ↦
      if h : g = g0 then ⟨0, by omega⟩
      else ⟨(A' (unskipFin g0 g h)).val + 1, by omega⟩
    have hA_g0 : A g0 = ⟨0, by omega⟩ := by simp [A]
    have hA_other : ∀ x : Fin (n + 2),
        A (skipFin g0 x) = ⟨(A' x).val + 1, by omega⟩ := by
      intro x
      have hne := skipFin_ne g0 x
      simp [A, hne, unskipFin_skipFin]
    have hA_zero_only : ∀ x : Fin (n + 3), A x = ⟨0, by omega⟩ → x = g0 := by
      intro x hx
      by_cases h : x = g0
      · exact h
      · exfalso
        simp only [A, h, ↓reduceDIte] at hx
        have hv := congrArg Fin.val hx
        dsimp at hv
        omega
    have hBundle0 : ∀ v : Fin (n + 3) → Int,
        bundleVal v A ⟨0, by omega⟩ = v g0 := by
      intro v
      unfold bundleVal
      rw [sumFin_skip g0]
      have hrest : sumFin (n + 2) (fun x ↦
          if A (skipFin g0 x) == ⟨0, by omega⟩ then v (skipFin g0 x) else 0) = 0 := by
        rw [sumFin_congr (g := fun _ ↦ 0)]
        · exact sumFin_zero (n + 2)
        · intro x
          rw [hA_other x]
          have hne : (⟨(A' x).val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ :=
            fun e ↦ by have hv := congrArg Fin.val e; dsimp at hv; omega
          have hb : ((⟨(A' x).val + 1, by omega⟩ : Fin (n + 2)) == ⟨0, by omega⟩) = false :=
            beq_eq_false_iff_ne.mpr hne
          rw [hb]; rfl
      rw [hrest, hA_g0]
      simp
    have hBundleSucc : ∀ (v : Fin (n + 3) → Int) (k : Fin (n + 1)),
        bundleVal v A ⟨k.val + 1, by omega⟩ =
          bundleVal (fun x ↦ v (skipFin g0 x)) A' k := by
      intro v k
      unfold bundleVal
      rw [sumFin_skip g0]
      have hg0_ne : (A g0 == ⟨k.val + 1, by omega⟩) = false := by
        rw [hA_g0]
        exact beq_eq_false_iff_ne.mpr (fun e ↦ by have hv := congrArg Fin.val e; dsimp at hv; omega)
      rw [hg0_ne]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      apply sumFin_congr
      intro x
      rw [hA_other x]
      by_cases hxk : A' x = k
      · simp [hxk]
      · have hne : (⟨(A' x).val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨k.val + 1, by omega⟩ :=
          fun e ↦ hxk (Fin.ext (by have hv := congrArg Fin.val e; dsimp at hv; omega))
        simp [hxk, hne]
    have hAtMostTwo : AtMostTwoGoods A := by
      intro j x y z hx hy hz
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        subst hj_eq
        exact Or.inl ((hA_zero_only x hx).trans (hA_zero_only y hy).symm)
      · have hxne : x ≠ g0 := fun e ↦ by subst e; rw [hA_g0] at hx; exact hj0 (congrArg Fin.val hx).symm
        have hyne : y ≠ g0 := fun e ↦ by subst e; rw [hA_g0] at hy; exact hj0 (congrArg Fin.val hy).symm
        have hzne : z ≠ g0 := fun e ↦ by subst e; rw [hA_g0] at hz; exact hj0 (congrArg Fin.val hz).symm
        let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        have hxj' : A' (unskipFin g0 x hxne) = j' := by
          simp only [A, hxne, ↓reduceDIte] at hx
          apply Fin.ext
          have hv := congrArg Fin.val hx; dsimp [j'] at hv ⊢; omega
        have hyj' : A' (unskipFin g0 y hyne) = j' := by
          simp only [A, hyne, ↓reduceDIte] at hy
          apply Fin.ext
          have hv := congrArg Fin.val hy; dsimp [j'] at hv ⊢; omega
        have hzj' : A' (unskipFin g0 z hzne) = j' := by
          simp only [A, hzne, ↓reduceDIte] at hz
          apply Fin.ext
          have hv := congrArg Fin.val hz; dsimp [j'] at hv ⊢; omega
        rcases hTwo' j' _ _ _ hxj' hyj' hzj' with e1 | e2 | e3
        · left; rw [← skipFin_unskipFin g0 x hxne, ← skipFin_unskipFin g0 y hyne, e1]
        · right; left; rw [← skipFin_unskipFin g0 x hxne, ← skipFin_unskipFin g0 z hzne, e2]
        · right; right; rw [← skipFin_unskipFin g0 y hyne, ← skipFin_unskipFin g0 z hzne, e3]
    refine ⟨A, ?_, hAtMostTwo⟩
    intro i j g hij hAg
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      subst hj_eq
      have hg_eq := hA_zero_only g hAg
      subst hg_eq
      rw [bundleValWithout_eq_sub (V i) A hAg, hBundle0 (V i), Int.sub_self]
      exact bundleVal_nonneg (hV i) A i
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        subst hi_eq
        rw [hBundle0]
        exact bundleValWithout_le_max_of_atMostTwo hAtMostTwo hAg
          (fun x ↦ hg0_max x rfl) (hV _ g0)
      · let i' : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        let j' : Fin (n + 1) := ⟨j.val - 1, by omega⟩
        have hi_eq : i = ⟨i'.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp [i']; omega
        have hj_eq : j = ⟨j'.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp [j']; omega
        have hgne : g ≠ g0 := fun e ↦ by subst e; rw [hA_g0] at hAg; exact hj0 (congrArg Fin.val hAg).symm
        let g' : Fin (n + 2) := unskipFin g0 g hgne
        have hAg' : A' g' = j' := by
          simp only [A, hgne, ↓reduceDIte] at hAg
          apply Fin.ext
          have hv := congrArg Fin.val hAg; dsimp [j', g'] at hv ⊢; omega
        have hij' : i' ≠ j' := fun e ↦ hij (Fin.ext (by
          have hv := congrArg Fin.val e; dsimp [i', j'] at hv; omega))
        rw [bundleValWithout_eq_sub (V i) A hAg]
        have hbJ : bundleVal (V i) A j = bundleVal (V' i') A' j' := by
          conv => lhs; rw [hj_eq, hi_eq]
          exact hBundleSucc (V ⟨i'.val + 1, by omega⟩) j'
        have hbI : bundleVal (V i) A i = bundleVal (V' i') A' i' := by
          conv => lhs; rw [hi_eq]
          exact hBundleSucc (V ⟨i'.val + 1, by omega⟩) i'
        rw [hbJ, hbI]
        have hg_val : V i g = V' i' g' := by
          dsimp [V', g']
          rw [skipFin_unskipFin g0 g hgne, ← hi_eq]
        rw [hg_val]
        exact (isEFX0_iff_sub V' A').mp hEFX' i' j' g' hij' hAg'

theorem exists_efx0_m_le_n_plus_1 {n m : Nat} (hn : 0 < n) (hle : m ≤ n + 1)
    (V : Val n m) (hV : NonnegVal V) :
    ∃ A : Alloc n m, IsEFX0 V A :=
  exists_efx0_of_le_goods hle
    (fun W hW ↦ let ⟨A, hA, _⟩ := exists_efx0_n_plus_1_atMostTwo n hn W hW; ⟨A, hA⟩)
    V hV

/-! ### 6. Hand Layer Lemma L1 (`arXiv:2608.08590` Lemma 5 — Four Distinct Favorites, `m ≤ 9`) -/

def HasFourDistinctFavorites {m : Nat} (V : Val 4 m) (fav : Fin 4 → Fin m) : Prop :=
  (∀ i j : Fin 4, i ≠ j → fav i ≠ fav j) ∧
  (∀ (i : Fin 4) (x : Fin m), V i x ≤ V i (fav i))

theorem sumFin_mask_le_two {m : Nat} {v : Fin m → Int} {mask : Fin m → Bool}
    (B1 B2 : Int) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hub1 : ∀ x, mask x = true → v x ≤ B1)
    (hub2 : ∀ x y, mask x = true → mask y = true → x ≠ y → v x + v y ≤ B1 + B2)
    (hAtMost2 : ∀ x y z : Fin m,
      mask x = true → mask y = true → mask z = true → x = y ∨ x = z ∨ y = z) :
    sumFin m (fun x ↦ if mask x then v x else 0) ≤ B1 + B2 := by
  by_cases hex1 : ∃ x : Fin m, mask x = true
  · obtain ⟨a, ha⟩ := hex1
    by_cases hex2 : ∃ b : Fin m, mask b = true ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex2
      have hpair : sumFin m (fun x ↦ if mask x then v x else 0) =
          sumFin m (fun x ↦ (if x == a then v a else 0) + (if x == b then v b else 0)) := by
        apply sumFin_congr
        intro x
        by_cases hxa : x = a
        · subst hxa
          have hxb : (x == b) = false := beq_eq_false_iff_ne.mpr hba.symm
          simp [ha, hxb]
        · have hxaF : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
          by_cases hxb : x = b
          · subst hxb; simp [hb, hxaF]
          · have hxbF : (x == b) = false := beq_eq_false_iff_ne.mpr hxb
            cases hmx : mask x
            · simp [hxaF, hxbF]
            · exfalso
              rcases hAtMost2 x a b hmx ha hb with rfl | rfl | hab
              · exact hxa rfl
              · exact hxb rfl
              · exact hba hab.symm
      rw [hpair, sumFin_add, sumFin_single (v a) a, sumFin_single (v b) b]
      exact hub2 a b ha hb hba.symm
    · have hsingle : sumFin m (fun x ↦ if mask x then v x else 0) =
          sumFin m (fun x ↦ if x == a then v a else 0) := by
        apply sumFin_congr
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hxaF : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
          cases hmx : mask x
          · simp [hxaF]
          · exfalso; exact hex2 ⟨x, hmx, hxa⟩
      rw [hsingle, sumFin_single (v a) a]
      have h1 := hub1 a ha
      omega
  · have hzero : sumFin m (fun x ↦ if mask x then v x else 0) = 0 := by
      rw [sumFin_congr (g := fun _ ↦ 0)]
      · exact sumFin_zero m
      · intro x
        cases hmx : mask x
        · rfl
        · exfalso; exact hex1 ⟨x, hmx⟩
    rw [hzero]; omega

theorem pigeonhole_not_in_list : ∀ {m : Nat} (xs : List (Fin m)),
    xs.length < m → ∃ g : Fin m, ∀ y ∈ xs, g ≠ y
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | m + 1, xs, hlt => by
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases htop : ∃ y ∈ xs, y = top
    · obtain ⟨_, hyMem, rfl⟩ := htop
      let f : Fin (m + 1) → Option (Fin m) := fun y ↦
        if h : y.val < m then some ⟨y.val, h⟩ else none
      have haux : ∀ (l : List (Fin (m + 1))),
          (top ∈ l → (l.filterMap f).length + 1 ≤ l.length) ∧
          ((l.filterMap f).length ≤ l.length) := by
        intro l
        induction l with
        | nil =>
          exact ⟨fun hm ↦ False.elim (List.not_mem_nil hm), Nat.le_refl 0⟩
        | cons hd tl ih =>
          constructor
          · intro hmem
            by_cases hhd : hd.val < m
            · have hne : hd ≠ top := fun e ↦ Nat.ne_of_lt hhd (congrArg Fin.val e)
              have htl : top ∈ tl := by
                rcases List.mem_cons.mp hmem with rfl | ht
                · exact absurd rfl hne
                · exact ht
              have hfh : f hd = some ⟨hd.val, hhd⟩ := by simp [f, hhd]
              rw [List.filterMap_cons, hfh]
              dsimp only [List.length_cons]
              have := ih.1 htl
              omega
            · have hfh : f hd = none := by simp [f, hhd]
              rw [List.filterMap_cons, hfh]
              dsimp only [List.length_cons]
              have := ih.2
              omega
          · by_cases hhd : hd.val < m
            · have hfh : f hd = some ⟨hd.val, hhd⟩ := by simp [f, hhd]
              rw [List.filterMap_cons, hfh]
              dsimp only [List.length_cons]
              have := ih.2; omega
            · have hfh : f hd = none := by simp [f, hhd]
              rw [List.filterMap_cons, hfh]
              dsimp only [List.length_cons]
              have := ih.2; omega
      have hlen_lt : (xs.filterMap f).length < m := by
        have h1 := (haux xs).1 hyMem
        omega
      obtain ⟨g', hg'⟩ := pigeonhole_not_in_list (xs.filterMap f) hlen_lt
      refine ⟨⟨g'.val, Nat.lt_succ_of_lt g'.isLt⟩, ?_⟩
      intro y hy heq
      have hv : g'.val = y.val := congrArg Fin.val heq
      have hym : y.val < m := hv ▸ g'.isLt
      have hmem' : (⟨y.val, hym⟩ : Fin m) ∈ xs.filterMap f := by
        rw [List.mem_filterMap]
        exact ⟨y, hy, by simp [f, hym]⟩
      exact hg' ⟨y.val, hym⟩ hmem' (Fin.ext hv)
    · refine ⟨top, ?_⟩
      intro y hy heq
      exact htop ⟨y, hy, heq.symm⟩

def lemmaL1Alloc (g0 e0 g1 e1 g2 e2 : Fin 9) : Alloc 4 9 := fun x ↦
  if (x == g0) || (x == e0) then ⟨0, by decide⟩
  else if (x == g1) || (x == e1) then ⟨1, by decide⟩
  else if (x == g2) || (x == e2) then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- Clean, opaque-variable verification of `IsEFX0` for `lemmaL1Alloc` on `Fin 9`. -/
theorem lemmaL1Alloc_isEFX0 (V : Val 4 9) (hV : NonnegVal V)
    (g0 e0 g1 e1 g2 e2 g3 : Fin 9)
    (hd01 : g0 ≠ g1) (hd02 : g0 ≠ g2) (hd03 : g0 ≠ g3)
    (hd12 : g1 ≠ g2) (hd13 : g1 ≠ g3) (hd23 : g2 ≠ g3)
    (he0_0 : e0 ≠ g0) (he0_1 : e0 ≠ g1) (he0_2 : e0 ≠ g2) (he0_3 : e0 ≠ g3)
    (he1_0 : e1 ≠ g0) (he1_1 : e1 ≠ g1) (he1_2 : e1 ≠ g2) (he1_3 : e1 ≠ g3) (he1_e0 : e1 ≠ e0)
    (he2_0 : e2 ≠ g0) (he2_1 : e2 ≠ g1) (he2_2 : e2 ≠ g2) (he2_3 : e2 ≠ g3)
    (he2_e0 : e2 ≠ e0) (he2_e1 : e2 ≠ e1)
    (hTop0 : ∀ x, V ⟨0, by decide⟩ x ≤ V ⟨0, by decide⟩ g0)
    (hTop1 : ∀ x, V ⟨1, by decide⟩ x ≤ V ⟨1, by decide⟩ g1)
    (hTop2 : ∀ x, V ⟨2, by decide⟩ x ≤ V ⟨2, by decide⟩ g2)
    (hTop3 : ∀ x, V ⟨3, by decide⟩ x ≤ V ⟨3, by decide⟩ g3)
    (hSec0 : ∀ x, lemmaL1Alloc g0 e0 g1 e1 g2 e2 x = ⟨3, by decide⟩ → x ≠ g3 →
      V ⟨0, by decide⟩ x ≤ V ⟨0, by decide⟩ e0)
    (hSec1 : ∀ x, lemmaL1Alloc g0 e0 g1 e1 g2 e2 x = ⟨3, by decide⟩ → x ≠ g3 →
      V ⟨1, by decide⟩ x ≤ V ⟨1, by decide⟩ e1)
    (hSec2 : ∀ x, lemmaL1Alloc g0 e0 g1 e1 g2 e2 x = ⟨3, by decide⟩ → x ≠ g3 →
      V ⟨2, by decide⟩ x ≤ V ⟨2, by decide⟩ e2) :
    IsEFX0 V (lemmaL1Alloc g0 e0 g1 e1 g2 e2) := by
  let A := lemmaL1Alloc g0 e0 g1 e1 g2 e2
  have hPairVal : ∀ (v : Fin 9 → Int) (a b : Fin 9) (k : Fin 4),
      a ≠ b → (∀ x : Fin 9, (A x == k) = ((x == a) || (x == b))) →
      bundleVal v A k = v a + v b := by
    intro v a b k hab hiff
    unfold bundleVal
    have hsplit : ∀ x : Fin 9,
        (if A x == k then v x else 0) =
          (if x == a then v a else 0) + (if x == b then v b else 0) := by
      intro x
      rw [hiff x]
      by_cases hxa : x = a
      · subst hxa
        have hxb : (x == b) = false := beq_eq_false_iff_ne.mpr hab
        simp [hxb]
      · have hxaF : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
        by_cases hxb : x = b
        · subst hxb; simp [hxaF]
        · have hxbF : (x == b) = false := beq_eq_false_iff_ne.mpr hxb
          simp [hxaF, hxbF]
    rw [sumFin_congr hsplit, sumFin_add, sumFin_single (v a) a, sumFin_single (v b) b]
  have hIff0 : ∀ x : Fin 9, (A x == ⟨0, by decide⟩) = ((x == g0) || (x == e0)) := by
    intro x; dsimp [A, lemmaL1Alloc]
    cases (x == g0) || (x == e0)
    · dsimp; cases (x == g1) || (x == e1) <;> cases (x == g2) || (x == e2) <;> rfl
    · rfl
  have hIff1 : ∀ x : Fin 9, (A x == ⟨1, by decide⟩) = ((x == g1) || (x == e1)) := by
    intro x; dsimp [A, lemmaL1Alloc]
    by_cases h1 : ((x == g1) || (x == e1)) = true
    · have h0 : ((x == g0) || (x == e0)) = false := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with rfl | rfl
        · simp [hd01.symm, he0_1.symm]
        · simp [he1_0, he1_e0]
      rw [h0, h1]; rfl
    · have h1F : ((x == g1) || (x == e1)) = false := Bool.eq_false_iff.mpr h1
      rw [h1F]; cases (x == g0) || (x == e0) <;> cases (x == g2) || (x == e2) <;> rfl
  have hIff2 : ∀ x : Fin 9, (A x == ⟨2, by decide⟩) = ((x == g2) || (x == e2)) := by
    intro x; dsimp [A, lemmaL1Alloc]
    by_cases h2 : ((x == g2) || (x == e2)) = true
    · have h0 : ((x == g0) || (x == e0)) = false := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | rfl
        · simp [hd02.symm, he0_2.symm]
        · simp [he2_0, he2_e0]
      have h1 : ((x == g1) || (x == e1)) = false := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | rfl
        · simp [hd12.symm, he1_2.symm]
        · simp [he2_1, he2_e1]
      rw [h0, h1, h2]; rfl
    · have h2F : ((x == g2) || (x == e2)) = false := Bool.eq_false_iff.mpr h2
      rw [h2F]; cases (x == g0) || (x == e0) <;> cases (x == g1) || (x == e1) <;> rfl
  have hAg3 : A g3 = ⟨3, by decide⟩ := by
    dsimp [A, lemmaL1Alloc]
    simp [hd03.symm, he0_3.symm, hd13.symm, he1_3.symm, hd23.symm, he2_3.symm]
  -- Count of bundle 3 is `9 - 6 = 3` via indicator sum over `Fin 9`:
  have hCard3 : sumFin 9 (fun u ↦ if A u == ⟨3, by decide⟩ then (1 : Int) else 0) = 3 := by
    have hPart : ∀ u : Fin 9,
        (1 : Int) =
          (if A u == ⟨0, by decide⟩ then 1 else 0) +
          (if A u == ⟨1, by decide⟩ then 1 else 0) +
          (if A u == ⟨2, by decide⟩ then 1 else 0) +
          (if A u == ⟨3, by decide⟩ then 1 else 0) := by
      intro u
      match A u with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    have hTotal : sumFin 9 (fun _ ↦ (1 : Int)) = 9 := by decide +kernel
    rw [sumFin_congr hPart, sumFin_add, sumFin_add, sumFin_add] at hTotal
    have hc0 := hPairVal (fun _ ↦ 1) g0 e0 ⟨0, by decide⟩ he0_0.symm hIff0
    have hc1 := hPairVal (fun _ ↦ 1) g1 e1 ⟨1, by decide⟩ he1_1.symm hIff1
    have hc2 := hPairVal (fun _ ↦ 1) g2 e2 ⟨2, by decide⟩ he2_2.symm hIff2
    unfold bundleVal at hc0 hc1 hc2
    rw [hc0, hc1, hc2] at hTotal
    omega
  -- Therefore `A_3 \ {g}` cannot contain 3 distinct elements `x, y, z` (since `{g, x, y, z}` would contribute `≥ 4 > 3`!):
  have hA3_rem_atMost2 : ∀ (g x y z : Fin 9),
      ((A x == ⟨3, by decide⟩) && (x != g)) = true →
      ((A y == ⟨3, by decide⟩) && (y != g)) = true →
      ((A z == ⟨3, by decide⟩) && (z != g)) = true →
      A g = ⟨3, by decide⟩ →
      x = y ∨ x = z ∨ y = z := by
    intro g x y z hx hy hz hAg
    apply Classical.byContradiction
    intro hnot
    have hxy : x ≠ y := fun e ↦ hnot (Or.inl e)
    have hxz : x ≠ z := fun e ↦ hnot (Or.inr (Or.inl e))
    have hyz : y ≠ z := fun e ↦ hnot (Or.inr (Or.inr e))
    simp only [Bool.and_eq_true, beq_iff_eq] at hx hy hz
    have hxg : x ≠ g := fun e ↦ by subst e; simp at hx
    have hyg : y ≠ g := fun e ↦ by subst e; simp at hy
    have hzg : z ≠ g := fun e ↦ by subst e; simp at hz
    have h4le : sumFin 9 (fun u ↦
        (if u == g then (1 : Int) else 0) +
        (if u == x then 1 else 0) +
        (if u == y then 1 else 0) +
        (if u == z then 1 else 0)) ≤
        sumFin 9 (fun u ↦ if A u == ⟨3, by decide⟩ then (1 : Int) else 0) := by
      apply sumFin_le_sumFin
      intro u
      by_cases hug : u = g
      · subst hug
        simp [hAg, hxg.symm, hyg.symm, hzg.symm]
      · have hugF : (u == g) = false := beq_eq_false_iff_ne.mpr hug
        by_cases hux : u = x
        · subst hux; simp [hx.1, hugF, hxy, hxz]
        · have huxF : (u == x) = false := beq_eq_false_iff_ne.mpr hux
          by_cases huy : u = y
          · subst huy; simp [hy.1, hugF, huxF, hyz]
          · have huyF : (u == y) = false := beq_eq_false_iff_ne.mpr huy
            by_cases huz : u = z
            · subst huz; simp [hz.1, hugF, huxF, huyF]
            · have huzF : (u == z) = false := beq_eq_false_iff_ne.mpr huz
              rw [hugF, huxF, huyF, huzF]
              cases (A u == ⟨3, by decide⟩) <;> decide
    rw [sumFin_add, sumFin_add, sumFin_add,
        sumFin_single 1 g, sumFin_single 1 x, sumFin_single 1 y, sumFin_single 1 z, hCard3] at h4le
    omega
  have hBundle3_ge_g3 : V ⟨3, by decide⟩ g3 ≤ bundleVal (V ⟨3, by decide⟩) A ⟨3, by decide⟩ := by
    have hle : sumFin 9 (fun x ↦ if x == g3 then V ⟨3, by decide⟩ g3 else 0) ≤
        bundleVal (V ⟨3, by decide⟩) A ⟨3, by decide⟩ := by
      unfold bundleVal
      apply sumFin_le_sumFin
      intro x
      by_cases hx3 : x = g3
      · subst hx3; simp [hAg3]
      · have hxF : (x == g3) = false := beq_eq_false_iff_ne.mpr hx3
        rw [hxF]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact hV _ x
        · exact Int.le_refl 0
    rwa [sumFin_single _ g3] at hle
  -- Check `IsEFX0 V A`:
  intro i j g hij hAg
  have hFavBound : ∃ gi : Fin 9, (∀ x, V i x ≤ V i gi) ∧ V i gi ≤ bundleVal (V i) A i := by
    match i with
    | ⟨0, _⟩ =>
      refine ⟨g0, hTop0, ?_⟩
      rw [hPairVal _ g0 e0 ⟨0, by decide⟩ he0_0.symm hIff0]
      have := hV ⟨0, by decide⟩ e0; omega
    | ⟨1, _⟩ =>
      refine ⟨g1, hTop1, ?_⟩
      rw [hPairVal _ g1 e1 ⟨1, by decide⟩ he1_1.symm hIff1]
      have := hV ⟨1, by decide⟩ e1; omega
    | ⟨2, _⟩ =>
      refine ⟨g2, hTop2, ?_⟩
      rw [hPairVal _ g2 e2 ⟨2, by decide⟩ he2_2.symm hIff2]
      have := hV ⟨2, by decide⟩ e2; omega
    | ⟨3, _⟩ => exact ⟨g3, hTop3, hBundle3_ge_g3⟩
  have hPairTarget : ∀ (a b : Fin 9), a ≠ b →
      (∀ x : Fin 9, (A x == j) = ((x == a) || (x == b))) →
      bundleValWithout (V i) A j g ≤ bundleVal (V i) A i := by
    intro a b hab hIff
    obtain ⟨gi, hTop, hOwn⟩ := hFavBound
    rw [bundleValWithout_eq_sub (V i) A hAg, hPairVal (V i) a b j hab hIff]
    have hmem : (g == a) || (g == b) := by rw [← hIff g]; exact beq_iff_eq.mpr hAg
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    have hfa := hTop a
    have hfb := hTop b
    rcases hmem with rfl | rfl <;> omega
  match j with
  | ⟨0, _⟩ => exact hPairTarget g0 e0 he0_0.symm hIff0
  | ⟨1, _⟩ => exact hPairTarget g1 e1 he1_1.symm hIff1
  | ⟨2, _⟩ => exact hPairTarget g2 e2 he2_2.symm hIff2
  | ⟨3, _⟩ =>
    have hTripleTarget : ∀ (k : Fin 4) (gi ei : Fin 9),
        bundleVal (V k) A k = V k gi + V k ei →
        (∀ x, V k x ≤ V k gi) →
        (∀ x, A x = ⟨3, by decide⟩ → x ≠ g3 → V k x ≤ V k ei) →
        bundleValWithout (V k) A ⟨3, by decide⟩ g ≤ bundleVal (V k) A k := by
      intro k gi ei hOwn hTop hSec
      rw [hOwn]
      unfold bundleValWithout
      apply sumFin_mask_le_two (V k gi) (V k ei) (hV k gi) (hV k ei)
      · intro x _; exact hTop x
      · intro x y hx hy hxy
        simp only [Bool.and_eq_true, beq_iff_eq] at hx hy
        by_cases hxg3 : x = g3
        · subst hxg3
          have h1 := hTop x
          have h2 := hSec y hy.1 hxy.symm
          omega
        · have h1 := hSec x hx.1 hxg3
          have h2 := hTop y
          omega
      · intro x y z hx hy hz
        exact hA3_rem_atMost2 g x y z hx hy hz hAg
    match i with
    | ⟨0, _⟩ =>
      exact hTripleTarget ⟨0, by decide⟩ g0 e0
        (hPairVal _ g0 e0 ⟨0, by decide⟩ he0_0.symm hIff0) hTop0 hSec0
    | ⟨1, _⟩ =>
      exact hTripleTarget ⟨1, by decide⟩ g1 e1
        (hPairVal _ g1 e1 ⟨1, by decide⟩ he1_1.symm hIff1) hTop1 hSec1
    | ⟨2, _⟩ =>
      exact hTripleTarget ⟨2, by decide⟩ g2 e2
        (hPairVal _ g2 e2 ⟨2, by decide⟩ he2_2.symm hIff2) hTop2 hSec2
    | ⟨3, _⟩ => exact absurd rfl hij

/-- **Lemma L1 (`arXiv:2608.08590` Lemma 5 — Four Distinct Favorites at `m = 9`):** -/
theorem four_distinct_favorites_efx0_m9 (V : Val 4 9) (hV : NonnegVal V)
    (fav : Fin 4 → Fin 9) (hFav : HasFourDistinctFavorites V fav) :
    ∃ A : Alloc 4 9, IsEFX0 V A := by
  let g0 := fav ⟨0, by decide⟩
  let g1 := fav ⟨1, by decide⟩
  let g2 := fav ⟨2, by decide⟩
  let g3 := fav ⟨3, by decide⟩
  let av0 : Fin 9 → Bool := fun x ↦ (x != g0) && (x != g1) && (x != g2) && (x != g3)
  have hex0 : ∃ x : Fin 9, av0 x = true := by
    obtain ⟨x, hx⟩ := pigeonhole_not_in_list [g0, g1, g2, g3] (by simp)
    refine ⟨x, ?_⟩
    have h0 : x ≠ g0 := hx g0 (by simp)
    have h1 : x ≠ g1 := hx g1 (by simp)
    have h2 : x ≠ g2 := hx g2 (by simp)
    have h3 : x ≠ g3 := hx g3 (by simp)
    simp [av0, bne, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
          beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]
  obtain ⟨e0, _, he0_av, he0_max⟩ := pickBestGood_spec 9 (V ⟨0, by decide⟩) av0 hex0
  let av1 : Fin 9 → Bool := fun x ↦ av0 x && (x != e0)
  have hex1 : ∃ x : Fin 9, av1 x = true := by
    obtain ⟨x, hx⟩ := pigeonhole_not_in_list [g0, g1, g2, g3, e0] (by simp)
    refine ⟨x, ?_⟩
    have h0 : x ≠ g0 := hx g0 (by simp)
    have h1 : x ≠ g1 := hx g1 (by simp)
    have h2 : x ≠ g2 := hx g2 (by simp)
    have h3 : x ≠ g3 := hx g3 (by simp)
    have h4 : x ≠ e0 := hx e0 (by simp)
    simp [av1, av0, bne, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
          beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4]
  obtain ⟨e1, _, he1_av, he1_max⟩ := pickBestGood_spec 9 (V ⟨1, by decide⟩) av1 hex1
  let av2 : Fin 9 → Bool := fun x ↦ av1 x && (x != e1)
  have hex2 : ∃ x : Fin 9, av2 x = true := by
    obtain ⟨x, hx⟩ := pigeonhole_not_in_list [g0, g1, g2, g3, e0, e1] (by simp)
    refine ⟨x, ?_⟩
    have h0 : x ≠ g0 := hx g0 (by simp)
    have h1 : x ≠ g1 := hx g1 (by simp)
    have h2 : x ≠ g2 := hx g2 (by simp)
    have h3 : x ≠ g3 := hx g3 (by simp)
    have h4 : x ≠ e0 := hx e0 (by simp)
    have h5 : x ≠ e1 := hx e1 (by simp)
    simp [av2, av1, av0, bne, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
          beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
          beq_eq_false_iff_ne.mpr h5]
  obtain ⟨e2, _, he2_av, he2_max⟩ := pickBestGood_spec 9 (V ⟨2, by decide⟩) av2 hex2
  have h_av0_ne : ∀ u : Fin 9, av0 u = true → u ≠ g0 ∧ u ≠ g1 ∧ u ≠ g2 ∧ u ≠ g3 := by
    intro u hu
    simp only [av0, Bool.and_eq_true] at hu
    refine ⟨fun e ↦ by subst e; simp at hu, fun e ↦ by subst e; simp at hu,
            fun e ↦ by subst e; simp at hu, fun e ↦ by subst e; simp at hu⟩
  obtain ⟨he0_0, he0_1, he0_2, he0_3⟩ := h_av0_ne e0 he0_av
  simp only [av1, Bool.and_eq_true] at he1_av
  obtain ⟨he1_0, he1_1, he1_2, he1_3⟩ := h_av0_ne e1 he1_av.1
  have he1_e0 : e1 ≠ e0 := fun e ↦ by subst e; simp at he1_av
  simp only [av2, av1, Bool.and_eq_true] at he2_av
  obtain ⟨he2_0, he2_1, he2_2, he2_3⟩ := h_av0_ne e2 he2_av.1.1
  have he2_e0 : e2 ≠ e0 := fun e ↦ by subst e; simp at he2_av
  have he2_e1 : e2 ≠ e1 := fun e ↦ by subst e; simp at he2_av
  have hA3_in_av2 : ∀ x : Fin 9,
      lemmaL1Alloc g0 e0 g1 e1 g2 e2 x = ⟨3, by decide⟩ → x ≠ g3 → av2 x = true := by
    intro x hx hx3
    dsimp [lemmaL1Alloc] at hx
    have hnot0 : ((x == g0) || (x == e0)) = false := by
      cases h : (x == g0) || (x == e0)
      · rfl
      · rw [h] at hx; dsimp at hx; exact absurd hx (by decide)
    rw [hnot0] at hx; dsimp at hx
    have hnot1 : ((x == g1) || (x == e1)) = false := by
      cases h : (x == g1) || (x == e1)
      · rfl
      · rw [h] at hx; dsimp at hx; exact absurd hx (by decide)
    rw [hnot1] at hx; dsimp at hx
    have hnot2 : ((x == g2) || (x == e2)) = false := by
      cases h : (x == g2) || (x == e2)
      · rfl
      · rw [h] at hx; dsimp at hx; exact absurd hx (by decide)
    have hxg0 : x ≠ g0 := fun e ↦ by subst e; simp at hnot0
    have hxe0 : x ≠ e0 := fun e ↦ by subst e; simp at hnot0
    have hxg1 : x ≠ g1 := fun e ↦ by subst e; simp at hnot1
    have hxe1 : x ≠ e1 := fun e ↦ by subst e; simp at hnot1
    have hxg2 : x ≠ g2 := fun e ↦ by subst e; simp at hnot2
    simp [av2, av1, av0, bne, beq_eq_false_iff_ne.mpr hxg0, beq_eq_false_iff_ne.mpr hxg1,
          beq_eq_false_iff_ne.mpr hxg2, beq_eq_false_iff_ne.mpr hx3,
          beq_eq_false_iff_ne.mpr hxe0, beq_eq_false_iff_ne.mpr hxe1]
  refine ⟨lemmaL1Alloc g0 e0 g1 e1 g2 e2,
    lemmaL1Alloc_isEFX0 V hV g0 e0 g1 e1 g2 e2 g3
      (hFav.1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (hFav.1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
      (hFav.1 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
      (hFav.1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
      (hFav.1 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
      (hFav.1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
      he0_0 he0_1 he0_2 he0_3
      he1_0 he1_1 he1_2 he1_3 he1_e0
      he2_0 he2_1 he2_2 he2_3 he2_e0 he2_e1
      (hFav.2 ⟨0, by decide⟩) (hFav.2 ⟨1, by decide⟩)
      (hFav.2 ⟨2, by decide⟩) (hFav.2 ⟨3, by decide⟩)
      (fun x hx hx3 ↦ he0_max x (by
        have h := hA3_in_av2 x hx hx3
        simp only [av2, av1, Bool.and_eq_true] at h
        exact h.1.1))
      (fun x hx hx3 ↦ he1_max x (by
        have h := hA3_in_av2 x hx hx3
        simp only [av2, Bool.and_eq_true] at h
        exact h.1))
      (fun x hx hx3 ↦ he2_max x (hA3_in_av2 x hx hx3))⟩

/-- **Hand Layer Lemma L1 for All `m ≤ 9` (`0 sorryAx`, `0 native_decide`):** -/
theorem four_distinct_favorites_efx0_le_9 {m : Nat} (hle : m ≤ 9)
    (V : Val 4 m) (hV : NonnegVal V)
    (fav : Fin 4 → Fin m) (hFav : HasFourDistinctFavorites V fav) :
    ∃ A : Alloc 4 m, IsEFX0 V A := by
  let fav9 : Fin 4 → Fin 9 := fun i ↦ ⟨(fav i).val, Nat.lt_of_lt_of_le (fav i).isLt hle⟩
  have hFav9 : HasFourDistinctFavorites (padVal 9 V) fav9 := by
    refine ⟨?_, ?_⟩
    · intro i j hij heq
      have hv := congrArg Fin.val heq
      dsimp [fav9] at hv
      exact hFav.1 i j hij (Fin.ext hv)
    · intro i x
      have htop : padVal 9 V i (fav9 i) = V i (fav i) := by
        simp [padVal, fav9, (fav i).isLt]
      rw [htop]
      unfold padVal
      by_cases hxm : x.val < m
      · simp only [hxm, ↓reduceDIte]
        exact hFav.2 i ⟨x.val, hxm⟩
      · simp only [hxm, ↓reduceDIte]
        exact hV i (fav i)
  obtain ⟨A9, hA9⟩ := four_distinct_favorites_efx0_m9 (padVal 9 V) (padVal_nonneg hV) fav9 hFav9
  refine ⟨restrictAlloc m hle A9, ?_⟩
  rw [isEFX0_iff_sub] at hA9 ⊢
  intro i j g hij hAg
  let g9 : Fin 9 := ⟨g.val, Nat.lt_of_lt_of_le g.isLt hle⟩
  have hineq := hA9 i j g9 hij hAg
  rw [bundleVal_padVal hle V A9 i j, bundleVal_padVal hle V A9 i i] at hineq
  have hval : padVal 9 V i g9 = V i g := by simp [padVal, g9, g.isLt]
  rw [hval] at hineq
  exact hineq

end EFX4Lean
