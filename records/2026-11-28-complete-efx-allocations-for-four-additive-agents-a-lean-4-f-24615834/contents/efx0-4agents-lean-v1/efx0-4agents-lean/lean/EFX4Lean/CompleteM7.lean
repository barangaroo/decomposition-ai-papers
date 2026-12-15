import EFX4Lean.CompleteM6

/-!
# Unconditional Complete `EFX_0` Existence for 4 Additive Agents with `m ≤ 7` Goods

Zero-Mathlib Core-Lean (`v4.34.1`) formalization (`0 sorryAx`, `0 native_decide`) of Mahara's
two-champion-edge lexicographic progress theorem (`Math. Oper. Res.` 2023 / `arXiv:2107.09901`,
Section 5, Theorem `m = n + 3`) specialized to `n = 4, m = 7`, combined with:
- Zero-good padding (`exists_efx0_of_le_goods`) covering all `m ≤ 7`,
- Exact finite binary perturbation (`perturbedVal V`, `isEFX0_of_perturbed`) lifting strict
  non-degenerate `EFX_+` to strong zero-tolerant `EFX_0` on arbitrary `NonnegVal V`, and
- Exact rational denominator clearing (`clearRatVal_mul_den`, `exists_complete_efx0_4agents_rat_m_le_7`).
-/

namespace EFX4Lean

/-! ### 1. Kernel-Verified 4-Agent Champion-Cycle Classifier (`decide +kernel`, $4^6 = 4,096$ cases) -/

def extractCycle4From (start : Fin 4) (pred : Fin 4 → Fin 4) : List (Fin 4) :=
  let u0 := start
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

def checkAllEndomaps4From : Bool :=
  forallFin 4 fun s ↦
    forallFin 4 fun p0 ↦
      forallFin 4 fun p1 ↦
        forallFin 4 fun p2 ↦
          forallFin 4 fun p3 ↦
            let f : Fin 4 → Fin 4 := fun x ↦
              match x.val with
              | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
            checkCycle4 f (extractCycle4From s f)

theorem checkAllEndomaps4From_ok : checkAllEndomaps4From = true := by
  decide +kernel

theorem extractCycle4From_spec (start : Fin 4) (pred : Fin 4 → Fin 4) :
    checkCycle4 pred (extractCycle4From start pred) = true := by
  have h0 := (forallFin_iff _).mp checkAllEndomaps4From_ok start
  have h1 := (forallFin_iff _).mp h0 (pred ag0)
  have h2 := (forallFin_iff _).mp h1 (pred ag1)
  have h3 := (forallFin_iff _).mp h2 (pred ag2)
  have h4 := (forallFin_iff _).mp h3 (pred ag3)
  have heq : (fun x : Fin 4 ↦ match x.val with
      | 0 => pred ag0 | 1 => pred ag1 | 2 => pred ag2 | _ => pred ag3) = pred := by
    funext x
    match x with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rwa [heq] at h4

inductive TwoChampTag where
  | c1_len3
  | c1_len4A
  | c1_len4B
  | c2_step0
  | c2_step1
  | c2_step2

def isPerm4 (x0 x1 x2 x3 : Fin 4) : Bool :=
  (x0 != x1) && (x0 != x2) && (x0 != x3) &&
  (x1 != x2) && (x1 != x3) && (x2 != x3) &&
  forallFin 4 (fun k ↦ (k == x0) || (k == x1) || (k == x2) || (k == x3))

theorem isPerm4_mk {x0 x1 x2 x3 : Fin 4}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hcov : ∀ k : Fin 4, k = x0 ∨ k = x1 ∨ k = x2 ∨ k = x3) :
    isPerm4 x0 x1 x2 x3 = true := by
  unfold isPerm4
  have b01 : (x0 != x1) = true := by simp [bne, beq_eq_false_iff_ne.mpr h01]
  have b02 : (x0 != x2) = true := by simp [bne, beq_eq_false_iff_ne.mpr h02]
  have b03 : (x0 != x3) = true := by simp [bne, beq_eq_false_iff_ne.mpr h03]
  have b12 : (x1 != x2) = true := by simp [bne, beq_eq_false_iff_ne.mpr h12]
  have b13 : (x1 != x3) = true := by simp [bne, beq_eq_false_iff_ne.mpr h13]
  have b23 : (x2 != x3) = true := by simp [bne, beq_eq_false_iff_ne.mpr h23]
  have bc : forallFin 4 (fun k ↦ (k == x0) || (k == x1) || (k == x2) || (k == x3)) = true := by
    rw [forallFin_iff]
    intro k; rcases hcov k with hk | hk | hk | hk <;> rw [hk] <;> simp
  simp [b01, b02, b03, b12, b13, b23, bc]

def validTwoChamp (pred : Fin 4 → Fin 4) (p0 q0 : Fin 4)
    (cfg : TwoChampTag × Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let (tag, x0, x1, x2, x3) := cfg
  isPerm4 x0 x1 x2 x3 &&
  match tag with
  | .c1_len3 =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x2.val) &&
      (pred x1 == x2) && (pred x2 == x0) && (pred x0 == x1)
  | .c1_len4A =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x2.val) &&
      (pred x1 == x2) && (pred x2 == x3) && (pred x3 == x0) && (pred x0 == x1)
  | .c1_len4B =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x2.val) &&
      (pred x1 == x2) && (pred x2 == x0) && (pred x0 == x3) && (pred x3 == x1)
  | .c2_step0 =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x1.val) &&
      (pred x1 == x0)
  | .c2_step1 =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x1.val) &&
      (pred x1 == x2) && (pred x2 == x0)
  | .c2_step2 =>
      (((x0 == p0) && (x1 == q0)) || ((x0 == q0) && (x1 == p0))) &&
      decide (x0.val < x1.val) &&
      (pred x1 == x2) && (pred x2 == x3) && (pred x3 == x0)

def perms4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(ag0, ag1, ag2, ag3), (ag0, ag1, ag3, ag2), (ag0, ag2, ag1, ag3), (ag0, ag2, ag3, ag1),
   (ag0, ag3, ag1, ag2), (ag0, ag3, ag2, ag1), (ag1, ag0, ag2, ag3), (ag1, ag0, ag3, ag2),
   (ag1, ag2, ag0, ag3), (ag1, ag2, ag3, ag0), (ag1, ag3, ag0, ag2), (ag1, ag3, ag2, ag0),
   (ag2, ag0, ag1, ag3), (ag2, ag0, ag3, ag1), (ag2, ag1, ag0, ag3), (ag2, ag1, ag3, ag0),
   (ag2, ag3, ag0, ag1), (ag2, ag3, ag1, ag0), (ag3, ag0, ag1, ag2), (ag3, ag0, ag2, ag1),
   (ag3, ag1, ag0, ag2), (ag3, ag1, ag2, ag0), (ag3, ag2, ag0, ag1), (ag3, ag2, ag1, ag0)]

def allTwoChampCands : List (TwoChampTag × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  let tags := [TwoChampTag.c1_len3, .c1_len4A, .c1_len4B, .c2_step0, .c2_step1, .c2_step2]
  tags.foldr (fun t acc ↦ (perms4List.map fun (a, b, c, d) ↦ (t, a, b, c, d)) ++ acc) []

def findValidCfg (pred : Fin 4 → Fin 4) (p0 q0 : Fin 4) :
    List (TwoChampTag × Fin 4 × Fin 4 × Fin 4 × Fin 4) →
    (TwoChampTag × Fin 4 × Fin 4 × Fin 4 × Fin 4)
  | [] => (.c2_step0, ag0, ag1, ag2, ag3)
  | c :: cs => if validTwoChamp pred p0 q0 c then c else findValidCfg pred p0 q0 cs

def classifyTwoChamp4 (pred : Fin 4 → Fin 4) (p0 q0 : Fin 4) :
    TwoChampTag × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  findValidCfg pred p0 q0 allTwoChampCands

def twoChampHypBool (pred : Fin 4 → Fin 4) (p0 q0 : Fin 4) : Bool :=
  (p0 != q0) && (pred p0 != p0) && (pred q0 != q0) &&
  forallFin 4 (fun s ↦
    listMemFin4 p0 (extractCycle4From s pred) &&
    listMemFin4 q0 (extractCycle4From s pred))

def checkClassifyTwoChampAll : Bool :=
  forallFin 4 fun a0 ↦
    forallFin 4 fun a1 ↦
      forallFin 4 fun a2 ↦
        forallFin 4 fun a3 ↦
          forallFin 4 fun p0 ↦
            forallFin 4 fun q0 ↦
              let f : Fin 4 → Fin 4 := fun x ↦
                match x.val with
                | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
              if twoChampHypBool f p0 q0 then
                validTwoChamp f p0 q0 (classifyTwoChamp4 f p0 q0)
              else true

theorem checkClassifyTwoChampAll_ok : checkClassifyTwoChampAll = true := by
  decide +kernel

theorem classifyTwoChamp4_spec (pred : Fin 4 → Fin 4) (p0 q0 : Fin 4)
    (hHyp : twoChampHypBool pred p0 q0 = true) :
    validTwoChamp pred p0 q0 (classifyTwoChamp4 pred p0 q0) = true := by
  have h1 := (forallFin_iff _).mp checkClassifyTwoChampAll_ok (pred ag0)
  have h2 := (forallFin_iff _).mp h1 (pred ag1)
  have h3 := (forallFin_iff _).mp h2 (pred ag2)
  have h4 := (forallFin_iff _).mp h3 (pred ag3)
  have h5 := (forallFin_iff _).mp h4 p0
  have h6 := (forallFin_iff _).mp h5 q0
  have heq : (fun x : Fin 4 ↦ match x.val with
      | 0 => pred ag0 | 1 => pred ag1 | 2 => pred ag2 | _ => pred ag3) = pred := by
    funext x
    match x with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [heq] at h6
  dsimp only at h6
  rw [hHyp] at h6
  simpa using h6

def checkPatchedCycleHitsJ : Bool :=
  forallFin 4 fun a0 ↦
    forallFin 4 fun a1 ↦
      forallFin 4 fun a2 ↦
        forallFin 4 fun a3 ↦
          forallFin 4 fun j ↦
            forallFin 4 fun u ↦
              let f : Fin 4 → Fin 4 := fun x ↦
                match x.val with
                | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
              if forallFin 4 (fun s ↦ listMemFin4 j (extractCycle4From s f)) then
                listMemFin4 j (extractCycle4 (fun v ↦ if v == j then u else f v))
              else true

theorem checkPatchedCycleHitsJ_ok : checkPatchedCycleHitsJ = true := by
  decide +kernel

theorem patchedCycle_mem_j (pred : Fin 4 → Fin 4) (j u : Fin 4)
    (hAllJ : ∀ s : Fin 4, listMemFin4 j (extractCycle4From s pred) = true) :
    j ∈ extractCycle4 (fun v ↦ if v == j then u else pred v) := by
  have h1 := (forallFin_iff _).mp checkPatchedCycleHitsJ_ok (pred ag0)
  have h2 := (forallFin_iff _).mp h1 (pred ag1)
  have h3 := (forallFin_iff _).mp h2 (pred ag2)
  have h4 := (forallFin_iff _).mp h3 (pred ag3)
  have h5 := (forallFin_iff _).mp h4 j
  have h6 := (forallFin_iff _).mp h5 u
  have heq : (fun x : Fin 4 ↦ match x.val with
      | 0 => pred ag0 | 1 => pred ag1 | 2 => pred ag2 | _ => pred ag3) = pred := by
    funext x
    match x with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  have hallB : forallFin 4 (fun s ↦ listMemFin4 j (extractCycle4From s pred)) = true :=
    (forallFin_iff _).mpr hAllJ
  rw [heq] at h6
  dsimp only at h6
  rw [hallB] at h6
  exact (listMemFin4_iff j _).mp (by simpa using h6)

/-! ### 2. Reusable 4-Agent Bundle Assignment, Permutation, `IsPEFX`, and `LexBetter` Lemmas -/

theorem isPerm4_props {x0 x1 x2 x3 : Fin 4} (h : isPerm4 x0 x1 x2 x3 = true) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
    (∀ k : Fin 4, k = x0 ∨ k = x1 ∨ k = x2 ∨ k = x3) := by
  unfold isPerm4 at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hcov⟩ := h
  refine ⟨h01, h02, h03, h12, h13, h23, ?_⟩
  intro k
  have hk := (forallFin_iff _).mp hcov k
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with ((hk0 | hk1) | hk2) | hk3
  · left; exact hk0
  · right; left; exact hk1
  · right; right; left; exact hk2
  · right; right; right; exact hk3

def assign4 {m : Nat} (x0 x1 x2 : Fin 4) (M0 M1 M2 M3 : Mask m) : Fin 4 → Mask m :=
  fun k ↦
    if k == x0 then M0
    else if k == x1 then M1
    else if k == x2 then M2
    else M3

theorem assign4_vals {m : Nat} {x0 x1 x2 x3 : Fin 4}
    (hp : isPerm4 x0 x1 x2 x3 = true) (M0 M1 M2 M3 : Mask m) :
    assign4 x0 x1 x2 M0 M1 M2 M3 x0 = M0 ∧
    assign4 x0 x1 x2 M0 M1 M2 M3 x1 = M1 ∧
    assign4 x0 x1 x2 M0 M1 M2 M3 x2 = M2 ∧
    assign4 x0 x1 x2 M0 M1 M2 M3 x3 = M3 := by
  obtain ⟨h01, h02, h03, h12, h13, h23, _⟩ := isPerm4_props hp
  unfold assign4
  refine ⟨by rw [beq_self_eq_true]; rfl, ?_, ?_, ?_⟩
  · rw [beq_eq_false_iff_ne.mpr h01.symm, beq_self_eq_true]; rfl
  · rw [beq_eq_false_iff_ne.mpr h02.symm, beq_eq_false_iff_ne.mpr h12.symm, beq_self_eq_true]; rfl
  · rw [beq_eq_false_iff_ne.mpr h03.symm, beq_eq_false_iff_ne.mpr h13.symm,
        beq_eq_false_iff_ne.mpr h23.symm]; rfl

theorem build4_with_mps {m : Nat} {X : PAlloc m} {g : Fin m} (hUn : X g = none)
    {z u1 u2 u3 : Fin 4} (hp : isPerm4 z u1 u2 u3 = true)
    {Pz : Mask m} (hSub : subMask Pz (augBundle X z g) = true) :
    ∃ Y : PAlloc m,
      bMask Y z = Pz ∧ bMask Y u1 = bMask X u1 ∧ bMask Y u2 = bMask X u2 ∧ bMask Y u3 = bMask X u3 := by
  obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hp
  let F := assign4 z u1 u2 Pz (bMask X u1) (bMask X u2) (bMask X u3)
  have hFv := assign4_vals hp Pz (bMask X u1) (bMask X u2) (bMask X u3)
  have hPz_disj : ∀ (u : Fin 4) (x : Fin m), u ≠ z → ¬ (Pz x = true ∧ bMask X u x = true) := by
    intro u x huz ⟨hPx, hUx⟩
    have hAug := (subMask_iff Pz _).mp hSub x hPx
    simp only [augBundle, addGood, Bool.or_eq_true, bMask, beq_iff_eq] at hAug hUx
    rcases hAug with hXz | rfl
    · rw [hXz] at hUx; injection hUx with heq; exact huz heq.symm
    · rw [hUn] at hUx; nomatch hUx
  have hB_disj : ∀ (a b : Fin 4) (x : Fin m), a ≠ b → ¬ (bMask X a x = true ∧ bMask X b x = true) := by
    intro a b x hab ⟨ha, hb⟩
    simp only [bMask, beq_iff_eq] at ha hb
    rw [ha] at hb; injection hb with heq; exact hab heq
  have hDisj : ∀ (a b : Fin 4) (x : Fin m), a ≠ b → ¬ (F a x = true ∧ F b x = true) := by
    intro a b x hab
    dsimp only [F]
    rcases hcov a with ha | ha | ha | ha <;>
    rcases hcov b with hb | hb | hb | hb <;>
    rw [ha, hb] at hab ⊢
    · exact absurd rfl hab
    · rw [hFv.1, hFv.2.1]; exact hPz_disj u1 x h01.symm
    · rw [hFv.1, hFv.2.2.1]; exact hPz_disj u2 x h02.symm
    · rw [hFv.1, hFv.2.2.2]; exact hPz_disj u3 x h03.symm
    · rw [hFv.2.1, hFv.1]; intro ⟨h1, h2⟩; exact hPz_disj u1 x h01.symm ⟨h2, h1⟩
    · exact absurd rfl hab
    · rw [hFv.2.1, hFv.2.2.1]; exact hB_disj u1 u2 x h12
    · rw [hFv.2.1, hFv.2.2.2]; exact hB_disj u1 u3 x h13
    · rw [hFv.2.2.1, hFv.1]; intro ⟨h1, h2⟩; exact hPz_disj u2 x h02.symm ⟨h2, h1⟩
    · rw [hFv.2.2.1, hFv.2.1]; exact hB_disj u2 u1 x h12.symm
    · exact absurd rfl hab
    · rw [hFv.2.2.1, hFv.2.2.2]; exact hB_disj u2 u3 x h23
    · rw [hFv.2.2.2, hFv.1]; intro ⟨h1, h2⟩; exact hPz_disj u3 x h03.symm ⟨h2, h1⟩
    · rw [hFv.2.2.2, hFv.2.1]; exact hB_disj u3 u1 x h13.symm
    · rw [hFv.2.2.2, hFv.2.2.1]; exact hB_disj u3 u2 x h23.symm
    · exact absurd rfl hab
  let Y := buildPAlloc F
  have hb := bMask_buildPAlloc F hDisj
  exact ⟨Y, (hb z).trans hFv.1, (hb u1).trans hFv.2.1, (hb u2).trans hFv.2.2.1, (hb u3).trans hFv.2.2.2⟩

/-- Permute the 4 bundles of any partial allocation `Y` along a bijection `(a0..a3) ↦ (b0..b3)`! -/
theorem permutePAlloc {m : Nat} (Y : PAlloc m)
    {a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4}
    (hA : isPerm4 a0 a1 a2 a3 = true)
    (hB : isPerm4 b0 b1 b2 b3 = true) :
    ∃ Y' : PAlloc m,
      bMask Y' a0 = bMask Y b0 ∧
      bMask Y' a1 = bMask Y b1 ∧
      bMask Y' a2 = bMask Y b2 ∧
      bMask Y' a3 = bMask Y b3 := by
  obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23, hcovA⟩ := isPerm4_props hA
  obtain ⟨hb01, hb02, hb03, hb12, hb13, hb23, _⟩ := isPerm4_props hB
  let π : Fin 4 → Fin 4 := fun k ↦
    if k == a0 then b0 else if k == a1 then b1 else if k == a2 then b2 else b3
  have hπ0 : π a0 = b0 := by dsimp [π]; rw [beq_self_eq_true]; rfl
  have hπ1 : π a1 = b1 := by dsimp [π]; rw [beq_eq_false_iff_ne.mpr ha01.symm, beq_self_eq_true]; rfl
  have hπ2 : π a2 = b2 := by
    dsimp [π]; rw [beq_eq_false_iff_ne.mpr ha02.symm, beq_eq_false_iff_ne.mpr ha12.symm, beq_self_eq_true]; rfl
  have hπ3 : π a3 = b3 := by
    dsimp [π]
    rw [beq_eq_false_iff_ne.mpr ha03.symm, beq_eq_false_iff_ne.mpr ha13.symm, beq_eq_false_iff_ne.mpr ha23.symm]
    rfl
  let F : Fin 4 → Mask m := fun k ↦ bMask Y (π k)
  have hDisj : ∀ (u v : Fin 4) (x : Fin m), u ≠ v → ¬ (F u x = true ∧ F v x = true) := by
    have hπ_inj : ∀ u v : Fin 4, u ≠ v → π u ≠ π v := by
      intro u v huv
      rcases hcovA u with hu | hu | hu | hu <;>
      rcases hcovA v with hv | hv | hv | hv <;>
      rw [hu, hv] at huv ⊢
      · exact absurd rfl huv
      · rw [hπ0, hπ1]; exact hb01
      · rw [hπ0, hπ2]; exact hb02
      · rw [hπ0, hπ3]; exact hb03
      · rw [hπ1, hπ0]; exact hb01.symm
      · exact absurd rfl huv
      · rw [hπ1, hπ2]; exact hb12
      · rw [hπ1, hπ3]; exact hb13
      · rw [hπ2, hπ0]; exact hb02.symm
      · rw [hπ2, hπ1]; exact hb12.symm
      · exact absurd rfl huv
      · rw [hπ2, hπ3]; exact hb23
      · rw [hπ3, hπ0]; exact hb03.symm
      · rw [hπ3, hπ1]; exact hb13.symm
      · rw [hπ3, hπ2]; exact hb23.symm
      · exact absurd rfl huv
    intro u v x huv ⟨h1, h2⟩
    simp only [F, bMask, beq_iff_eq] at h1 h2
    rw [h1] at h2; injection h2 with heq; exact hπ_inj u v huv heq
  let Y' := buildPAlloc F
  have hb := bMask_buildPAlloc F hDisj
  exact ⟨Y', (hb a0).trans (congrArg (bMask Y) hπ0),
             (hb a1).trans (congrArg (bMask Y) hπ1),
             (hb a2).trans (congrArg (bMask Y) hπ2),
             (hb a3).trans (congrArg (bMask Y) hπ3)⟩

theorem pefx_of_two_big_and_two_small {m : Nat} {W : Val 4 m} (hW : PosVal W)
    {X Y : PAlloc m} {i z2 s1 s2 : Fin 4}
    (hcov : ∀ u : Fin 4, u = i ∨ u = z2 ∨ u = s1 ∨ u = s2)
    (hSafeI : SafeSet W X (bMask Y i))
    (hSafeZ2 : SafeSet W X (bMask Y z2))
    (hCardS1 : countFin m (bMask Y s1) ≤ 1)
    (hCardS2 : countFin m (bMask Y s2) ≤ 1)
    (hWeakNotI : ∀ k : Fin 4, k ≠ i → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k))
    (hINoEnvyZ2 : maskVal (W i) (bMask Y z2) ≤ maskVal (W i) (bMask Y i)) :
    IsPEFX W Y := by
  intro u
  rcases hcov u with hu | hu | hu | hu <;> rw [hu]
  · intro k h hYh
    by_cases hki : k = i
    · rw [hki]
      apply maskVal_le_of_subMask hW i
      rw [subMask_iff]
      intro x hx; simp only [dropGood, Bool.and_eq_true] at hx; exact hx.1
    · exact Int.le_trans (hSafeI k h hYh) (hWeakNotI k hki)
  · intro k h hYh
    by_cases hki : k = i
    · rw [hki]
      have hsub : subMask (dropGood (bMask Y z2) h) (bMask Y z2) = true := by
        rw [subMask_iff]
        intro x hx; simp only [dropGood, Bool.and_eq_true] at hx; exact hx.1
      exact Int.le_trans (maskVal_le_of_subMask hW i hsub) hINoEnvyZ2
    · exact Int.le_trans (hSafeZ2 k h hYh) (hWeakNotI k hki)
  · exact safeSet_of_countFin_le_one hW Y hCardS1
  · exact safeSet_of_countFin_le_one hW Y hCardS2

theorem lexBetter_of_improve_before_sacrifice {m : Nat} {W : Val 4 m} {Y X : PAlloc m}
    {j i : Fin 4} (hji : j.val < i.val)
    (hWeakNotI : ∀ k : Fin 4, k ≠ i → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y k))
    (hStrictJ : maskVal (W j) (bMask X j) < maskVal (W j) (bMask Y j)) :
    LexBetter W Y X := by
  refine ⟨j, ?_, hStrictJ⟩
  intro k hkj
  exact hWeakNotI k (fun heq ↦ by rw [heq] at hkj; omega)

/-! ### 3. Unallocated Remainder Good & Case 2-1 Shared Lemma -/

theorem exists_dropped_good_of_decompose {m : Nat} {Xi Pi : Mask m} {g : Fin m}
    (hXiG : Xi g = false) (hPiG : Pi g = true)
    (hSub : subMask (dropGood Pi g) Xi = true)
    (hCardXi : countFin m Xi = 2) (hCardPi : countFin m Pi = 2) :
    ∃ g' : Fin m, g' ≠ g ∧ Xi g' = true ∧ Pi g' = false := by
  let Ti := dropGood Pi g
  have hCardTi : countFin m Ti = 1 := by
    have := countFin_dropGood hPiG; dsimp [Ti] at *; omega
  have hNe : Ti ≠ Xi := fun heq ↦ by rw [heq, hCardXi] at hCardTi; omega
  have hex : ∃ g' : Fin m, Xi g' = true ∧ Ti g' = false := by
    apply Classical.byContradiction
    intro hno
    apply hNe
    funext x
    cases hTx : Ti x <;> cases hXx : Xi x
    · rfl
    · exfalso; exact hno ⟨x, hXx, hTx⟩
    · exfalso
      have h1 := (subMask_iff Ti Xi).mp hSub x hTx
      rw [hXx] at h1; exact Bool.noConfusion h1
    · rfl
  obtain ⟨g', hXig', hTig'⟩ := hex
  have hne_g : g' ≠ g := fun heq ↦ by rw [heq, hXiG] at hXig'; exact Bool.noConfusion hXig'
  have hPig' : Pi g' = false := by
    have hbne : (g' != g) = true := by simp [bne, beq_eq_false_iff_ne.mpr hne_g]
    dsimp [Ti, dropGood] at hTig'
    rw [hbne, Bool.and_true] at hTig'
    exact hTig'
  exact ⟨g', hne_g, hXig', hPig'⟩

/-- Shared proof of Mahara's Case 2-1 (`Z = T_i ∪ {g}`) across all Case 2 cycle lengths! -/
theorem case2_1_step {V : Val 4 7} (hV : NonnegVal V)
    {X X' : PAlloc 7} (hEFX : IsPEFX (perturbedVal V) X)
    {g : Fin 7} (hUn : X g = none)
    {x0 x1 x2 x3 : Fin 4} (hPerm : isPerm4 x0 x1 x2 x3 = true)
    (hji : x0.val < x1.val)
    (hc1 : countFin 7 (bMask X x1) = 2)
    (hc2 : countFin 7 (bMask X x2) = 1)
    (hc3 : countFin 7 (bMask X x3) = 1)
    {pred : Fin 4 → Fin 4}
    (hAllJ : ∀ s : Fin 4, listMemFin4 x0 (extractCycle4From s pred) = true)
    (hEnvX2 : envies (perturbedVal V) X (pred x2) x2)
    (hEnvX3 : envies (perturbedVal V) X (pred x3) x3)
    {Pi : Mask 7} (hPiG : Pi g = true)
    (hPiDrop : subMask (dropGood Pi g) (bMask X x1) = true)
    (hCardPi : countFin 7 Pi = 2)
    (hPiSafe : SafeSet (perturbedVal V) X Pi)
    (hPiLt : maskVal (perturbedVal V (pred x1)) (bMask X (pred x1)) < maskVal (perturbedVal V (pred x1)) Pi)
    (hb1' : bMask X' x1 = Pi)
    (hb0' : bMask X' x0 = bMask X x0)
    (hb2' : bMask X' x2 = bMask X x2)
    (hb3' : bMask X' x3 = bMask X x3)
    (hCmp : maskVal (perturbedVal V x1) (bMask X x0) ≤ maskVal (perturbedVal V x1) Pi) :
    ∃ Y : PAlloc 7, IsPEFX (perturbedVal V) Y ∧ LexBetter (perturbedVal V) Y X := by
  let W := perturbedVal V
  have hW : PosVal W := perturbedVal_pos hV
  obtain ⟨h01, _, _, h12, h13, _, hcov⟩ := isPerm4_props hPerm
  have hWeak' : ∀ k : Fin 4, k ≠ x1 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask X' k) := by
    intro k hk
    rcases hcov k with hk0 | hk1 | hk2 | hk3
    · rw [hk0, hb0']; exact Int.le_refl _
    · exact absurd hk1 hk
    · rw [hk2, hb2']; exact Int.le_refl _
    · rw [hk3, hb3']; exact Int.le_refl _
  have hPEFX' : IsPEFX W X' := by
    apply pefx_of_two_big_and_two_small (i := x1) (z2 := x0) (s1 := x2) (s2 := x3) hW
    · intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
    · rw [hb1']; exact hPiSafe
    · rw [hb0']; exact hEFX x0
    · rw [hb2', hc2]; exact Nat.le_refl 1
    · rw [hb3', hc3]; exact Nat.le_refl 1
    · exact hWeak'
    · rw [hb0', hb1']; exact hCmp
  by_cases hImproveI : maskVal (W x1) (bMask X x1) ≤ maskVal (W x1) Pi
  · have hNeMask : bMask X x1 ≠ Pi := by
      intro heq
      have hF : bMask X x1 g = false := by simp [bMask, hUn]
      rw [heq, hPiG] at hF; exact Bool.noConfusion hF
    have hNeVal : maskVal (W x1) (bMask X x1) ≠ maskVal (W x1) Pi :=
      fun hv ↦ hNeMask (perturbedVal_nondegenerate V x1 (bMask X x1) Pi hv)
    have hStrI : maskVal (W x1) (bMask X x1) < maskVal (W x1) (bMask X' x1) := by
      rw [hb1']; omega
    have hAllWeak : ∀ k : Fin 4, maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask X' k) := by
      intro k; by_cases hk : k = x1
      · rw [hk]; exact Int.le_of_lt hStrI
      · exact hWeak' k hk
    exact ⟨X', hPEFX', lexBetter_of_pareto hAllWeak hStrI⟩
  · have hXiG : bMask X x1 g = false := by simp [bMask, hUn]
    obtain ⟨g', _, hXig', hPig'⟩ :=
      exists_dropped_good_of_decompose hXiG hPiG hPiDrop hc1 hCardPi
    have hUn' : X' g' = none := by
      cases hXg' : X' g' with
      | none => rfl
      | some owner =>
        exfalso
        have hOwn : bMask X' owner g' = true := by simp [bMask, hXg']
        rcases hcov owner with ho | ho | ho | ho <;> rw [ho] at hOwn
        · rw [hb0'] at hOwn; simp only [bMask, beq_iff_eq] at hOwn hXig'
          rw [hOwn] at hXig'; injection hXig' with heq; exact h01 heq
        · rw [hb1', hPig'] at hOwn; exact Bool.noConfusion hOwn
        · rw [hb2'] at hOwn; simp only [bMask, beq_iff_eq] at hOwn hXig'
          rw [hOwn] at hXig'; injection hXig' with heq; exact h12 heq.symm
        · rw [hb3'] at hOwn; simp only [bMask, beq_iff_eq] at hOwn hXig'
          rw [hOwn] at hXig'; injection hXig' with heq; exact h13 heq.symm
    let u_ch := pickChamp W X' g' x0
    let pred' : Fin 4 → Fin 4 := fun v ↦ if v == x0 then u_ch else pred v
    have hjMem' : x0 ∈ extractCycle4 pred' := patchedCycle_mem_j pred x0 u_ch hAllJ
    have hCyc' : checkCycle4 pred' (extractCycle4 pred') = true := extractCycle4_spec pred'
    have hChJ' : isChamp W X' g' (pred' x0) x0 := by
      have hp0 : pred' x0 = u_ch := by dsimp [pred']; rw [beq_self_eq_true]; rfl
      rw [hp0]; exact pickChamp_isChamp hW X' hUn' x0
    have hValLeAll : ∀ k : Fin 4, maskVal (W k) (bMask X' k) ≤ maskVal (W k) (bMask X k) := by
      intro k
      rcases hcov k with hk | hk | hk | hk <;> rw [hk]
      · rw [hb0']; exact Int.le_refl _
      · rw [hb1']; omega
      · rw [hb2']; exact Int.le_refl _
      · rw [hb3']; exact Int.le_refl _
    have hEnvyOther' : ∀ v ∈ extractCycle4 pred', v ≠ x0 → envies W X' (pred' v) v := by
      intro v _ hv0
      have hpv : pred' v = pred v := by dsimp [pred']; rw [beq_eq_false_iff_ne.mpr hv0]; rfl
      rw [hpv]
      rcases hcov v with hv0' | hv1 | hv2 | hv3
      · exact absurd hv0' hv0
      · rw [hv1]; unfold envies; have := hValLeAll (pred x1); rw [hb1']; dsimp [W] at *; omega
      · rw [hv2]; unfold envies at hEnvX2 ⊢; have := hValLeAll (pred x2); rw [hb2']; dsimp [W] at *; omega
      · rw [hv3]; unfold envies at hEnvX3 ⊢; have := hValLeAll (pred x3); rw [hb3']; dsimp [W] at *; omega
    obtain ⟨X'', hPEFX'', hWeak'', hStr''⟩ :=
      step_single_champ_cycle hPEFX' hUn' hCyc' hjMem' hChJ' hEnvyOther'
    have hWeakFromX : ∀ k : Fin 4, k ≠ x1 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask X'' k) :=
      fun k hk ↦ Int.le_trans (hWeak' k hk) (hWeak'' k)
    have hStrJ : maskVal (W x0) (bMask X x0) < maskVal (W x0) (bMask X'' x0) := by
      have h1 := hStr'' x0 hjMem'; rwa [hb0'] at h1
    exact ⟨X'', hPEFX'', lexBetter_of_improve_before_sacrifice hji hWeakFromX hStrJ⟩

/-! ### 4. Mahara's Full `m = 7` Progress Theorem (`step_m7`) -/

theorem step_m7 {V : Val 4 7} (hV : NonnegVal V)
    (X : PAlloc 7) (hEFX : IsPEFX (perturbedVal V) X)
    (hexUn : ∃ g : Fin 7, X g = none) :
    ∃ Y : PAlloc 7, IsPEFX (perturbedVal V) Y ∧ LexBetter (perturbedVal V) Y X := by
  let W := perturbedVal V
  have hW : PosVal W := perturbedVal_pos hV
  obtain ⟨g, hUn⟩ := hexUn
  have hPart := countFin_palloc_partition X
  by_cases hLe5 :
      countFin 7 (bMask X ag0) + countFin 7 (bMask X ag1) +
      countFin 7 (bMask X ag2) + countFin 7 (bMask X ag3) ≤ 5
  · exact step_when_alloc_le_5 hW hEFX hUn hLe5
  · have hUn1 : 1 ≤ countFin 7 (unallocMask X) := by
      apply Classical.byContradiction
      intro h0
      have hz : countFin 7 (unallocMask X) = 0 := by omega
      have hF := (countFin_zero_iff _).mp hz g
      simp [unallocMask, hUn] at hF
    have hAlloc6 :
        countFin 7 (bMask X ag0) + countFin 7 (bMask X ag1) +
        countFin 7 (bMask X ag2) + countFin 7 (bMask X ag3) = 6 := by omega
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
      have hUnenvGe2 : ∀ u : Fin 4, findEnvierOpt W X u = none → 2 ≤ countFin 7 (bMask X u) := by
        intro u hnone
        have hnoE : ∀ v : Fin 4, ¬ envies W X v u := by
          have hsp := findEnvierOpt_spec W X u; rw [hnone] at hsp; exact hsp
        by_cases h1 : countFin 7 (bMask X u) = 1
        · exfalso
          have hch := pickChamp_isChamp hW X hUn u
          exact hnoE _ (champ_1agent_envies hW hUn h1 hch (hNoSelf _) (hNoSelf u))
        · have hbu := nonempty_of_no_selfChamp hW hUn hNoSelf u
          omega
      let pred := inPred W X g
      by_cases hexPI : ∃ s : Fin 4,
          ∀ p q : Fin 4, p ∈ extractCycle4From s pred → q ∈ extractCycle4From s pred →
            findEnvierOpt W X p = none → findEnvierOpt W X q = none → p = q
      · obtain ⟨s, hAtMost1⟩ := hexPI
        let cyc := extractCycle4From s pred
        have hCyc : checkCycle4 pred cyc = true := extractCycle4From_spec s pred
        have hNonempty : ∃ head : Fin 4, head ∈ cyc := by
          cases hc : extractCycle4From s pred with
          | nil => dsimp [cyc] at hCyc; rw [hc] at hCyc; simp [checkCycle4] at hCyc
          | cons hd _ => exact ⟨hd, by dsimp [cyc]; rw [hc]; exact List.mem_cons_self⟩
        obtain ⟨head, hHead⟩ := hNonempty
        by_cases hexZ : ∃ z ∈ cyc, findEnvierOpt W X z = none
        · obtain ⟨z, hzMem, hzNone⟩ := hexZ
          have hChZ : isChamp W X g (pred z) z := by
            dsimp [pred, inPred]; rw [hzNone]; exact pickChamp_isChamp hW X hUn z
          have hOther : ∀ v ∈ cyc, v ≠ z → envies W X (pred v) v := by
            intro v hv hvz
            cases hev : findEnvierOpt W X v with
            | none => exact False.elim (hvz (hAtMost1 v z hv hzMem hev hzNone))
            | some w =>
              have hsp := findEnvierOpt_spec W X v; rw [hev] at hsp
              dsimp [pred, inPred]; rw [hev]; exact hsp
          obtain ⟨Y, hYefx, hWeak, hStr⟩ :=
            step_single_champ_cycle hEFX hUn hCyc hzMem hChZ hOther
          exact ⟨Y, hYefx, lexBetter_of_pareto hWeak (hStr head hHead)⟩
        · have hAllEnvy : ∀ v ∈ cyc, envies W X (pred v) v := by
            intro v hv
            cases hev : findEnvierOpt W X v with
            | none => exact False.elim (hexZ ⟨v, hv, hev⟩)
            | some w =>
              have hsp := findEnvierOpt_spec W X v; rw [hev] at hsp
              dsimp [pred, inPred]; rw [hev]; exact hsp
          obtain ⟨Y, hYefx, hWeak, hStr⟩ := step_pure_envy_cycle hEFX hCyc hAllEnvy
          exact ⟨Y, hYefx, lexBetter_of_pareto hWeak (hStr head hHead)⟩
      · have hexTwo : ∃ p0 q0 : Fin 4,
            p0 ≠ q0 ∧ findEnvierOpt W X p0 = none ∧ findEnvierOpt W X q0 = none := by
          apply Classical.byContradiction
          intro hno2
          apply hexPI
          refine ⟨ag0, fun p q _ _ hp hq ↦ ?_⟩
          apply Classical.byContradiction
          intro hpq
          exact hno2 ⟨p, q, hpq, hp, hq⟩
        obtain ⟨p0, q0, hpq0, hp0None, hq0None⟩ := hexTwo
        have hp0_ge2 := hUnenvGe2 p0 hp0None
        have hq0_ge2 := hUnenvGe2 q0 hq0None
        have hSizes : countFin 7 (bMask X p0) = 2 ∧ countFin 7 (bMask X q0) = 2 ∧
            (∀ u : Fin 4, u ≠ p0 → u ≠ q0 → countFin 7 (bMask X u) = 1) := by
          rcases fin4_cases p0 with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases q0 with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hpq0
          | (refine ⟨by omega, by omega, ?_⟩;
             intro u hu1 hu2;
             rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
             first | exact absurd rfl hu1 | exact absurd rfl hu2 | omega)
        have hOnlyTwoUnenv : ∀ u : Fin 4, findEnvierOpt W X u = none → u = p0 ∨ u = q0 := by
          intro u huNone
          by_cases h1 : u = p0
          · left; exact h1
          · by_cases h2 : u = q0
            · right; exact h2
            · exfalso
              have hc1 := hSizes.2.2 u h1 h2
              have huGe2 := hUnenvGe2 u huNone
              omega
        have hEnvy1Agent : ∀ u : Fin 4, u ≠ p0 → u ≠ q0 → envies W X (pred u) u := by
          intro u hu1 hu2
          cases hev : findEnvierOpt W X u with
          | none =>
            rcases hOnlyTwoUnenv u hev with rfl | rfl
            · exact absurd rfl hu1
            · exact absurd rfl hu2
          | some w =>
            have hsp := findEnvierOpt_spec W X u; rw [hev] at hsp
            dsimp [pred, inPred]; rw [hev]; exact hsp
        have hBothInAll : ∀ s : Fin 4,
            listMemFin4 p0 (extractCycle4From s pred) = true ∧
            listMemFin4 q0 (extractCycle4From s pred) = true := by
          intro s
          have hHas2 : ∃ a b : Fin 4,
              a ∈ extractCycle4From s pred ∧ b ∈ extractCycle4From s pred ∧
              findEnvierOpt W X a = none ∧ findEnvierOpt W X b = none ∧ a ≠ b := by
            apply Classical.byContradiction
            intro hno
            apply hexPI
            refine ⟨s, fun a b ha hb haN hbN ↦ ?_⟩
            apply Classical.byContradiction
            intro hab
            exact hno ⟨a, b, ha, hb, haN, hbN, hab⟩
          obtain ⟨a, b, haM, hbM, haN, hbN, hab⟩ := hHas2
          rcases hOnlyTwoUnenv a haN with rfl | rfl <;>
          rcases hOnlyTwoUnenv b hbN with rfl | rfl
          · exact absurd rfl hab
          · exact ⟨(listMemFin4_iff _ _).mpr haM, (listMemFin4_iff _ _).mpr hbM⟩
          · exact ⟨(listMemFin4_iff _ _).mpr hbM, (listMemFin4_iff _ _).mpr haM⟩
          · exact absurd rfl hab
        have hChamp2Agent : ∀ z : Fin 4, (z = p0 ∨ z = q0) →
            findEnvierOpt W X z = none ∧
            isChamp W X g (pred z) z ∧
            pred z ≠ z ∧
            ∃ Pz : Mask 7, mpsOpt W X (pred z) (augBundle X z g) = some Pz ∧
              Pz g = true ∧
              subMask Pz (augBundle X z g) = true ∧
              subMask (dropGood Pz g) (bMask X z) = true ∧
              countFin 7 Pz = 2 ∧
              SafeSet W X Pz ∧
              maskVal (W (pred z)) (bMask X (pred z)) < maskVal (W (pred z)) Pz := by
          intro z hz
          have hzNone : findEnvierOpt W X z = none := by
            rcases hz with rfl | rfl
            · exact hp0None
            · exact hq0None
          have hzCard : countFin 7 (bMask X z) = 2 := by
            rcases hz with rfl | rfl
            · exact hSizes.1
            · exact hSizes.2.1
          have hCh : isChamp W X g (pred z) z := by
            dsimp [pred, inPred]; rw [hzNone]; exact pickChamp_isChamp hW X hUn z
          have hNeSelf : pred z ≠ z := fun heq ↦ by rw [heq] at hCh; exact hNoSelf z hCh
          have hNoEnvy : ¬ envies W X (pred z) z := by
            have hsp := findEnvierOpt_spec W X z; rw [hzNone] at hsp; exact hsp (pred z)
          obtain ⟨Pz, hPz_eq, hPzG, hDropSub, hGe2, hLt3⟩ :=
            champ_decompose_bounds hW hUn hCh hNoEnvy (hNoSelf (pred z)) (hNoSelf z)
          obtain ⟨Pz', hPz'_eq, hPzSub, hPzLt, _, _⟩ := mpsOpt_of_envy hCh.1
          rw [hPz_eq] at hPz'_eq; injection hPz'_eq with heqP; subst heqP
          have hCardPz : countFin 7 Pz = 2 := by omega
          exact ⟨hzNone, hCh, hNeSelf, Pz, hPz_eq, hPzG, hPzSub, hDropSub, hCardPz,
                 mps_safeSet hCh hPz_eq, hPzLt⟩
        have hHypB : twoChampHypBool pred p0 q0 = true := by
          unfold twoChampHypBool
          have hne0 : (p0 != q0) = true := by simp [bne, beq_eq_false_iff_ne.mpr hpq0]
          have hnep : (pred p0 != p0) = true := by
            simp [bne, beq_eq_false_iff_ne.mpr (hChamp2Agent p0 (Or.inl rfl)).2.2.1]
          have hneq : (pred q0 != q0) = true := by
            simp [bne, beq_eq_false_iff_ne.mpr (hChamp2Agent q0 (Or.inr rfl)).2.2.1]
          have hall : forallFin 4 (fun s ↦
              listMemFin4 p0 (extractCycle4From s pred) &&
              listMemFin4 q0 (extractCycle4From s pred)) = true := by
            rw [forallFin_iff]
            intro s; simp [(hBothInAll s).1, (hBothInAll s).2]
          simp [hne0, hnep, hneq, hall]
        have hValid := classifyTwoChamp4_spec pred p0 q0 hHypB
        match hCfg : classifyTwoChamp4 pred p0 q0 with
        | (tag, x0, x1, x2, x3) =>
          rw [hCfg] at hValid
          have hPairHelper : ∀ (a b c d : Fin 4),
              isPerm4 a b c d = true →
              ((a = p0 ∧ b = q0) ∨ (a = q0 ∧ b = p0)) →
              (a = p0 ∨ a = q0) ∧ (b = p0 ∨ b = q0) ∧
              countFin 7 (bMask X a) = 2 ∧ countFin 7 (bMask X b) = 2 ∧
              countFin 7 (bMask X c) = 1 ∧ countFin 7 (bMask X d) = 1 ∧
              envies W X (pred c) c ∧ envies W X (pred d) d := by
            intro a b c d hperm hpair
            obtain ⟨_, hac, had, hbc, hbd, _, _⟩ := isPerm4_props hperm
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl rfl, Or.inr rfl, hSizes.1, hSizes.2.1,
                     hSizes.2.2 c hac.symm hbc.symm, hSizes.2.2 d had.symm hbd.symm,
                     hEnvy1Agent c hac.symm hbc.symm, hEnvy1Agent d had.symm hbd.symm⟩
            · exact ⟨Or.inr rfl, Or.inl rfl, hSizes.2.1, hSizes.1,
                     hSizes.2.2 c hbc.symm hac.symm, hSizes.2.2 d hbd.symm had.symm,
                     hEnvy1Agent c hbc.symm hac.symm, hEnvy1Agent d hbd.symm had.symm⟩
          cases tag with
          | c1_len3 =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨⟨⟨hPair, hji⟩, _⟩, hPredI⟩, hPredJ⟩ := hValid
            obtain ⟨h0_2, _, _, _, hc2, hc3, hEnvI, _⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pj, _, _, hPjSub, _, _, hPjSafe, hPjLt⟩ := hChamp2Agent x0 h0_2
            rw [hPredJ] at hPjLt; rw [hPredI] at hEnvI
            obtain ⟨Y, hb0, hb1, hb2, hb3⟩ :=
              build4_with_mps (u1 := x1) (u2 := x2) (u3 := x3) hUn hPerm hPjSub
            have hcov2103 : ∀ u : Fin 4, u = x2 ∨ u = x1 ∨ u = x0 ∨ u = x3 := by
              intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
            by_cases hCmp : maskVal (W x2) (bMask X x1) ≤ maskVal (W x2) Pj
            · -- Case 1-1: `(x0 ↦ X_x2, x1 ↦ X_x1, x2 ↦ Pj, x3 ↦ X_x3)`
              have hB : isPerm4 x2 x1 x0 x3 = true :=
                isPerm4_mk h12.symm h02.symm h23 h01.symm h13 h03 hcov2103
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb2] at hy0; rw [hb1] at hy1; rw [hb0] at hy2; rw [hb3] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvI
                · rw [hk1, hy1]; exact Int.le_refl _
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_refl _
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x1) (s1 := x0) (s2 := x3) hW hcov2103
                · rw [hy2]; exact hPjSafe
                · rw [hy1]; exact hEFX x1
                · rw [hy0, hc2]; exact Nat.le_refl 1
                · rw [hy3, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy1, hy2]; exact hCmp
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvI)⟩
            · -- Case 1-2: `(x0 ↦ X_x2, x1 ↦ Pj, x2 ↦ X_x1, x3 ↦ X_x3)`
              have hB : isPerm4 x2 x0 x1 x3 = true :=
                isPerm4_mk h02.symm h12.symm h23 h01 h03 h13
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb2] at hy0; rw [hb0] at hy1; rw [hb1] at hy2; rw [hb3] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvI
                · rw [hk1, hy1]; exact Int.le_of_lt hPjLt
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_refl _
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x1) (s1 := x0) (s2 := x3) hW hcov2103
                · rw [hy2]; exact hEFX x1
                · rw [hy1]; exact hPjSafe
                · rw [hy0, hc2]; exact Nat.le_refl 1
                · rw [hy3, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy1, hy2]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvI)⟩

          | c1_len4A =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨⟨⟨⟨hPair, hji⟩, _⟩, hPredI⟩, hPredB⟩, hPredJ⟩ := hValid
            obtain ⟨h0_2, _, _, _, hc2, hc3, hEnvI, hEnvB⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pj, _, _, hPjSub, _, _, hPjSafe, hPjLt⟩ := hChamp2Agent x0 h0_2
            rw [hPredJ] at hPjLt; rw [hPredI] at hEnvI; rw [hPredB] at hEnvB
            obtain ⟨Y, hb0, hb1, hb2, hb3⟩ :=
              build4_with_mps (u1 := x1) (u2 := x2) (u3 := x3) hUn hPerm hPjSub
            have hcov2103 : ∀ u : Fin 4, u = x2 ∨ u = x1 ∨ u = x0 ∨ u = x3 := by
              intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
            by_cases hCmp : maskVal (W x2) (bMask X x1) ≤ maskVal (W x2) Pj
            · -- Case 1-1: `(x0 ↦ X_x3, x1 ↦ X_x1, x2 ↦ Pj, x3 ↦ X_x2)`
              have hB : isPerm4 x3 x1 x0 x2 = true :=
                isPerm4_mk h13.symm h03.symm h23.symm h01.symm h12 h02
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb3] at hy0; rw [hb1] at hy1; rw [hb0] at hy2; rw [hb2] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvB
                · rw [hk1, hy1]; exact Int.le_refl _
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_of_lt hEnvI
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x1) (s1 := x0) (s2 := x3) hW hcov2103
                · rw [hy2]; exact hPjSafe
                · rw [hy1]; exact hEFX x1
                · rw [hy0, hc3]; exact Nat.le_refl 1
                · rw [hy3, hc2]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy1, hy2]; exact hCmp
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvB)⟩
            · -- Case 1-2: `(x0 ↦ X_x3, x1 ↦ Pj, x2 ↦ X_x1, x3 ↦ X_x2)`
              have hB : isPerm4 x3 x0 x1 x2 = true :=
                isPerm4_mk h03.symm h13.symm h23.symm h01 h02 h12
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb3] at hy0; rw [hb0] at hy1; rw [hb1] at hy2; rw [hb2] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvB
                · rw [hk1, hy1]; exact Int.le_of_lt hPjLt
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_of_lt hEnvI
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x1) (s1 := x0) (s2 := x3) hW hcov2103
                · rw [hy2]; exact hEFX x1
                · rw [hy1]; exact hPjSafe
                · rw [hy0, hc3]; exact Nat.le_refl 1
                · rw [hy3, hc2]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy1, hy2]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvB)⟩

          | c1_len4B =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨⟨⟨⟨hPair, hji⟩, _⟩, hPredI⟩, hPredJ⟩, hPredB⟩ := hValid
            obtain ⟨h0_2, _, _, _, hc2, hc3, hEnvI, hEnvB⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pj, _, _, hPjSub, _, _, hPjSafe, hPjLt⟩ := hChamp2Agent x0 h0_2
            rw [hPredJ] at hPjLt; rw [hPredI] at hEnvI; rw [hPredB] at hEnvB
            obtain ⟨Y, hb0, hb1, hb2, hb3⟩ :=
              build4_with_mps (u1 := x1) (u2 := x2) (u3 := x3) hUn hPerm hPjSub
            by_cases hCmp : maskVal (W x2) (bMask X x1) ≤ maskVal (W x2) Pj
            · -- Case 1-1: `(x0 ↦ X_x2, x1 ↦ X_x1, x2 ↦ Pj, x3 ↦ X_x3)`
              have hcov2103 : ∀ u : Fin 4, u = x2 ∨ u = x1 ∨ u = x0 ∨ u = x3 := by
                intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
              have hB : isPerm4 x2 x1 x0 x3 = true :=
                isPerm4_mk h12.symm h02.symm h23 h01.symm h13 h03 hcov2103
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb2] at hy0; rw [hb1] at hy1; rw [hb0] at hy2; rw [hb3] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvI
                · rw [hk1, hy1]; exact Int.le_refl _
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_refl _
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x1) (s1 := x0) (s2 := x3) hW hcov2103
                · rw [hy2]; exact hPjSafe
                · rw [hy1]; exact hEFX x1
                · rw [hy0, hc2]; exact Nat.le_refl 1
                · rw [hy3, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy1, hy2]; exact hCmp
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvI)⟩
            · -- Case 1-2: `(x0 ↦ X_x2, x1 ↦ X_x3, x2 ↦ X_x1, x3 ↦ Pj)`
              have hcov2301 : ∀ u : Fin 4, u = x2 ∨ u = x3 ∨ u = x0 ∨ u = x1 := by
                intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
              have hB : isPerm4 x2 x3 x1 x0 = true :=
                isPerm4_mk h23 h12.symm h02.symm h13.symm h03.symm h01.symm
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc Y hPerm hB
              rw [hb2] at hy0; rw [hb3] at hy1; rw [hb1] at hy2; rw [hb0] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x2 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvI
                · rw [hk1, hy1]; exact Int.le_of_lt hEnvB
                · exact absurd hk2 hk
                · rw [hk3, hy3]; exact Int.le_of_lt hPjLt
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x2) (z2 := x3) (s1 := x0) (s2 := x1) hW hcov2301
                · rw [hy2]; exact hEFX x1
                · rw [hy3]; exact hPjSafe
                · rw [hy0, hc2]; exact Nat.le_refl 1
                · rw [hy1, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy3, hy2]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvI)⟩

          | c2_step0 =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨hPair, hji⟩, hPredI⟩ := hValid
            obtain ⟨h0_2, h1_2, _, hc1, hc2, hc3, hEnvA, hEnvB⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pi, _, hPiG, hPiSub, hPiDrop, hCardPi, hPiSafe, hPiLt⟩ := hChamp2Agent x1 h1_2
            have hPermI : isPerm4 x1 x0 x2 x3 = true :=
              isPerm4_mk h01.symm h12 h13 h02 h03 h23
                (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
            obtain ⟨X', hb1', hb0', hb2', hb3'⟩ :=
              build4_with_mps (u1 := x0) (u2 := x2) (u3 := x3) hUn hPermI hPiSub
            have hAllJ : ∀ s : Fin 4, listMemFin4 x0 (extractCycle4From s pred) = true := by
              intro s; rcases h0_2 with rfl | rfl
              · exact (hBothInAll s).1
              · exact (hBothInAll s).2
            by_cases hCmp : maskVal (W x1) (bMask X x0) ≤ maskVal (W x1) Pi
            · exact case2_1_step hV hEFX hUn hPerm hji hc1 hc2 hc3 hAllJ hEnvA hEnvB
                hPiG hPiDrop hCardPi hPiSafe hPiLt hb1' hb0' hb2' hb3' hCmp
            · -- Case 2-2 (`pred i = j`): `(x0 ↦ Pi, x1 ↦ X_x0, x2 ↦ X_x2, x3 ↦ X_x3)`
              rw [hPredI] at hPiLt
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc X' hPerm hPermI
              rw [hb1'] at hy0; rw [hb0'] at hy1; rw [hb2'] at hy2; rw [hb3'] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x1 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hPiLt
                · exact absurd hk1 hk
                · rw [hk2, hy2]; exact Int.le_refl _
                · rw [hk3, hy3]; exact Int.le_refl _
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x1) (z2 := x0) (s1 := x2) (s2 := x3) hW
                · intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
                · rw [hy1]; exact hEFX x0
                · rw [hy0]; exact hPiSafe
                · rw [hy2, hc2]; exact Nat.le_refl 1
                · rw [hy3, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy0, hy1]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hPiLt)⟩

          | c2_step1 =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨⟨hPair, hji⟩, hPredI⟩, hPredA⟩ := hValid
            obtain ⟨h0_2, h1_2, _, hc1, hc2, hc3, hEnvA, hEnvB⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pi, _, hPiG, hPiSub, hPiDrop, hCardPi, hPiSafe, hPiLt⟩ := hChamp2Agent x1 h1_2
            have hPermI : isPerm4 x1 x0 x2 x3 = true :=
              isPerm4_mk h01.symm h12 h13 h02 h03 h23
                (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
            obtain ⟨X', hb1', hb0', hb2', hb3'⟩ :=
              build4_with_mps (u1 := x0) (u2 := x2) (u3 := x3) hUn hPermI hPiSub
            have hAllJ : ∀ s : Fin 4, listMemFin4 x0 (extractCycle4From s pred) = true := by
              intro s; rcases h0_2 with rfl | rfl
              · exact (hBothInAll s).1
              · exact (hBothInAll s).2
            by_cases hCmp : maskVal (W x1) (bMask X x0) ≤ maskVal (W x1) Pi
            · exact case2_1_step hV hEFX hUn hPerm hji hc1 hc2 hc3 hAllJ hEnvA hEnvB
                hPiG hPiDrop hCardPi hPiSafe hPiLt hb1' hb0' hb2' hb3' hCmp
            · -- Case 2-2 (`pred i = a, pred a = j`): `(x0 ↦ X_x2, x1 ↦ X_x0, x2 ↦ Pi, x3 ↦ X_x3)`
              rw [hPredI] at hPiLt; rw [hPredA] at hEnvA
              have hB : isPerm4 x2 x0 x1 x3 = true :=
                isPerm4_mk h02.symm h12.symm h23 h01 h03 h13
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc X' hPerm hB
              rw [hb2'] at hy0; rw [hb0'] at hy1; rw [hb1'] at hy2; rw [hb3'] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x1 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvA
                · exact absurd hk1 hk
                · rw [hk2, hy2]; exact Int.le_of_lt hPiLt
                · rw [hk3, hy3]; exact Int.le_refl _
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x1) (z2 := x2) (s1 := x0) (s2 := x3) hW
                · intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
                · rw [hy1]; exact hEFX x0
                · rw [hy2]; exact hPiSafe
                · rw [hy0, hc2]; exact Nat.le_refl 1
                · rw [hy3, hc3]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy2, hy1]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvA)⟩

          | c2_step2 =>
            simp only [validTwoChamp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
            obtain ⟨hPerm, ⟨⟨⟨hPair, hji⟩, hPredI⟩, hPredA⟩, hPredB⟩ := hValid
            obtain ⟨h0_2, h1_2, _, hc1, hc2, hc3, hEnvA, hEnvB⟩ := hPairHelper x0 x1 x2 x3 hPerm hPair
            obtain ⟨h01, h02, h03, h12, h13, h23, hcov⟩ := isPerm4_props hPerm
            obtain ⟨_, _, _, Pi, _, hPiG, hPiSub, hPiDrop, hCardPi, hPiSafe, hPiLt⟩ := hChamp2Agent x1 h1_2
            have hPermI : isPerm4 x1 x0 x2 x3 = true :=
              isPerm4_mk h01.symm h12 h13 h02 h03 h23
                (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
            obtain ⟨X', hb1', hb0', hb2', hb3'⟩ :=
              build4_with_mps (u1 := x0) (u2 := x2) (u3 := x3) hUn hPermI hPiSub
            have hAllJ : ∀ s : Fin 4, listMemFin4 x0 (extractCycle4From s pred) = true := by
              intro s; rcases h0_2 with rfl | rfl
              · exact (hBothInAll s).1
              · exact (hBothInAll s).2
            by_cases hCmp : maskVal (W x1) (bMask X x0) ≤ maskVal (W x1) Pi
            · exact case2_1_step hV hEFX hUn hPerm hji hc1 hc2 hc3 hAllJ hEnvA hEnvB
                hPiG hPiDrop hCardPi hPiSafe hPiLt hb1' hb0' hb2' hb3' hCmp
            · -- Case 2-2 (`pred i = a, pred a = b, pred b = j`): `(x0 ↦ X_x3, x1 ↦ X_x0, x2 ↦ Pi, x3 ↦ X_x2)`
              rw [hPredI] at hPiLt; rw [hPredA] at hEnvA; rw [hPredB] at hEnvB
              have hB : isPerm4 x3 x0 x1 x2 = true :=
                isPerm4_mk h03.symm h13.symm h23.symm h01 h02 h12
                  (fun u ↦ by rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp)
              obtain ⟨Y', hy0, hy1, hy2, hy3⟩ := permutePAlloc X' hPerm hB
              rw [hb3'] at hy0; rw [hb0'] at hy1; rw [hb1'] at hy2; rw [hb2'] at hy3
              have hWeak : ∀ k : Fin 4, k ≠ x1 → maskVal (W k) (bMask X k) ≤ maskVal (W k) (bMask Y' k) := by
                intro k hk; rcases hcov k with hk0 | hk1 | hk2 | hk3
                · rw [hk0, hy0]; exact Int.le_of_lt hEnvB
                · exact absurd hk1 hk
                · rw [hk2, hy2]; exact Int.le_of_lt hPiLt
                · rw [hk3, hy3]; exact Int.le_of_lt hEnvA
              have hPEFX' : IsPEFX W Y' := by
                apply pefx_of_two_big_and_two_small (i := x1) (z2 := x2) (s1 := x0) (s2 := x3) hW
                · intro u; rcases hcov u with hu | hu | hu | hu <;> rw [hu] <;> simp
                · rw [hy1]; exact hEFX x0
                · rw [hy2]; exact hPiSafe
                · rw [hy0, hc3]; exact Nat.le_refl 1
                · rw [hy3, hc2]; exact Nat.le_refl 1
                · exact hWeak
                · rw [hy2, hy1]; omega
              exact ⟨Y', hPEFX', lexBetter_of_improve_before_sacrifice hji hWeak (by rw [hy0]; exact hEnvB)⟩

/-! ### 5. Top-Level Unconditional Theorems (`m = 7`, `m ≤ 7`, and Rational `RatVal 4 m`) -/

theorem exists_complete_efx0_4agents_m7 (V : Val 4 7) (hV : NonnegVal V) :
    ∃ A : Alloc 4 7, IsEFX0 V A := by
  have hPos : PosVal (perturbedVal V) := perturbedVal_pos hV
  obtain ⟨A, hA⟩ := complete_efx0_of_lex_progress hPos (step_m7 hV)
  exact ⟨A, isEFX0_of_perturbed hA⟩

/-- **Flagship Unconditional Theorem (`n = 4, m ≤ 7`):**
For every `m ≤ 7` and every nonnegative additive valuation matrix `V : Val 4 m` (allowing arbitrary
ties and zero-valued goods), a **complete** strong zero-tolerant `EFX_0` allocation exists! -/
theorem exists_complete_efx0_4agents_m_le_7 {m : Nat} (hle : m ≤ 7)
    (V : Val 4 m) (hV : NonnegVal V) :
    ∃ A : Alloc 4 m, IsEFX0 V A :=
  exists_efx0_of_le_goods hle exists_complete_efx0_4agents_m7 V hV

theorem den_dvd_prodDenRow : ∀ {m : Nat} (r : Fin m → RatEntry) (g : Fin m),
    (r g).den ∣ prodDenRow r
  | 0, _, g => g.elim0
  | m + 1, r, g => by
    simp only [prodDenRow]
    by_cases hgm : g.val = m
    · have hg : g = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hgm
      rw [hg]; exact Nat.dvd_mul_left _ _
    · have hlt : g.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) hgm
      have ih := den_dvd_prodDenRow (fun i ↦ r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨g.val, hlt⟩
      have heq : r ⟨g.val, Nat.lt_succ_of_lt hlt⟩ = r g := congrArg r (Fin.ext rfl)
      rw [heq] at ih
      obtain ⟨k, hk⟩ := ih
      exact ⟨k * (r ⟨m, Nat.lt_succ_self m⟩).den, by rw [hk, Nat.mul_assoc]⟩

theorem clearRatVal_mul_den {n m : Nat} (R : RatVal n m) (i : Fin n) (g : Fin m) :
    clearRatVal R i g * ((R i g).den : Int) = (R i g).num * (prodDenRow (R i) : Int) := by
  unfold clearRatVal
  have hdvd := den_dvd_prodDenRow (R i) g
  have hmul : (prodDenRow (R i) / (R i g).den) * (R i g).den = prodDenRow (R i) :=
    Nat.div_mul_cancel hdvd
  rw [Int.mul_assoc]
  congr 1
  exact_mod_cast hmul

/-- Exact rational valuation corollary (`RatVal 4 m`, `m ≤ 7`): -/
theorem exists_complete_efx0_4agents_rat_m_le_7 {m : Nat} (hle : m ≤ 7)
    (R : RatVal 4 m) (hR : NonnegRatVal R) :
    ∃ A : Alloc 4 m, IsEFX0 (clearRatVal R) A :=
  exists_complete_efx0_4agents_m_le_7 hle (clearRatVal R) (clearRatVal_nonneg hR)

end EFX4Lean
