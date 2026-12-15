import Circles15.LocalAnalytic

/-!
# Pure-Kernel Reflection Checker for the 15-Circle Split Trees & Canonical Compositions

This file defines:
1. `buildNodes`: maps a composition `comp : List Nat` (`n_in ∈ {5, 6, 7}`, summing to `15 - n_in`)
   to its 15 cyclic nodes `(isOuter : Bool, idx : Nat)`.
2. `CertTree` & `EdgeHint`: inductive binary split tree with `anal`, `sym`, `pair`, and `cycle`
   leaves (each edge carrying a single verified integer hint so the Lean kernel performs zero
   square-root searches).
3. `checkTree`: pure-`Bool` computable checker verified by `by decide` (zero `native_decide`).
4. `checkTree_sound`: proves `checkTree = true → ¬ HasConfigInBox ...`.
5. `canonical_composition_reduction`: proves that EVERY `IsStrictPacking15 p` produces a
   `HasConfigInBox` for a canonical composition in `(5, 10)` (dihedral), `(6, 9)` (dihedral),
   or `(7, 8)` (rooted reversal)!
-/

namespace Circles15

open EuclideanGeometry

/-! ### Cyclic node layout from a composition `comp : List Nat` -/

def buildNodesAux : List Nat → Nat → Nat → List (Bool × Nat)
  | [], _, _ => []
  | c :: rest, inIdx, outIdx =>
    (false, inIdx) :: (List.range c |>.map (fun s => (true, outIdx + s))) ++
    buildNodesAux rest (inIdx + 1) (outIdx + c)

def buildNodes (comp : List Nat) : List (Bool × Nat) :=
  buildNodesAux comp 0 0

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-! ### Canonical dihedral and rooted-reversal representatives -/

def listLexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else listLexLt xs ys

def listRot (c : List Nat) (r : Nat) : List Nat :=
  c.drop r ++ c.take r

def canonDihedralAux (c best : List Nat) : Nat → List Nat
  | 0 => best
  | r + 1 =>
    let rot := listRot c r
    let best1 := if listLexLt rot best then rot else best
    let rev := rot.reverse
    let best2 := if listLexLt rev best1 then rev else best1
    canonDihedralAux c best2 r

def canonDihedral (c : List Nat) : List Nat :=
  canonDihedralAux c c c.length

def canonRootedRev (c : List Nat) : List Nat :=
  let rev := c.reverse
  if listLexLt rev c then rev else c

/-! ### Certificate tree and pure-`Bool` kernel checker -/

inductive EdgeHint where
  | zero
  | thPos (u : Nat)
  | thNeg (v : Nat)
  | outer
  | psi (u : Nat)
  deriving Repr

inductive CertTree where
  | split (dim : Nat) (cut : Nat) (left right : CertTree)
  | anal
  | sym
  | pair (i j : Nat)
  | cycle (steps : List (Nat × EdgeHint))
  deriving Repr

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNat xs n

def listSetNat : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetNat xs n v

def listGetNode : List (Bool × Nat) → Nat → Bool × Nat
  | [], _ => (false, 0)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNode xs n

/-- One-pass exact propagation `l[j] = max(lo[j], max_{i ≠ j} (2*QR - hi[i]))`. -/
def propLowerAt (lo hi : List Nat) (j : Nat) : Nat :=
  let base := listGetNat lo j
  let rec go (i : Nat) (hs : List Nat) (acc : Nat) : Nat :=
    match hs with
    | [] => acc
    | hi_i :: rest =>
      let acc' :=
        if i == j then acc
        else
          let bound := 2 * QR - hi_i
          if bound > acc then bound else acc
      go (i + 1) rest acc'
  go 0 hi base

def propagateLower (lo hi : List Nat) : List Nat :=
  let rec go (j : Nat) (ls : List Nat) : List Nat :=
    match ls with
    | [] => []
    | _ :: rest => propLowerAt lo hi j :: go (j + 1) rest
  go 0 lo

def checkEdgeHint (nodes : List (Bool × Nat)) (n_in n_out : Nat)
    (l h : List Nat) (u v : Nat) (eh : EdgeHint) : Option Nat :=
  if u ≥ 15 || v ≥ 15 || u == v then none
  else
    let (tu, iu) := listGetNode nodes u
    let (tv, iv) := listGetNode nodes v
    match eh with
    | .zero => some 0
    | .thPos uh =>
      if !tu && !tv && iu != iv && iu < n_in && iv < n_in then
        let lu := listGetNat l iu; let hu := listGetNat h iu
        let lv := listGetNat l iv; let hv := listGetNat h iv
        if 0 < lu && lu ≤ hu && 0 < lv && lv ≤ hv &&
           checkThetaPosCorner lu lv uh && checkThetaPosCorner lu hv uh &&
           checkThetaPosCorner hu lv uh && checkThetaPosCorner hu hv uh then
          some (p8Lo uh)
        else none
      else none
    | .thNeg vh =>
      if !tu && !tv && iu != iv && iu < n_in && iv < n_in && 2 * vh * vh ≤ SCALE * SCALE then
        let lu := listGetNat l iu; let hu := listGetNat h iu
        let lv := listGetNat l iv; let hv := listGetNat h iv
        if 0 < lu && lu ≤ hu && 0 < lv && lv ≤ hv &&
           checkThetaNegCorner lu lv vh && checkThetaNegCorner lu hv vh &&
           checkThetaNegCorner hu lv vh && checkThetaNegCorner hu hv vh then
          some (PI_LO_N - p8Hi vh)
        else none
      else none
    | .outer =>
      if tu && tv && iu != iv && iu < n_out && iv < n_out then
        let cnt := (iv + n_out - iu) % n_out
        if 0 < cnt && cnt < n_out then some (cnt * TH0_LO_N) else none
      else none
    | .psi uh =>
      if !tu && tv && iu < n_in then
        let lu := listGetNat l iu
        if 0 < lu && checkPsiHint lu uh then some (p8Lo uh) else none
      else if tu && !tv && iv < n_in then
        let lv := listGetNat l iv
        if 0 < lv && checkPsiHint lv uh then some (p8Lo uh) else none
      else none

def checkCycleSteps (nodes : List (Bool × Nat)) (n_in n_out : Nat)
    (l h : List Nat) (firstU : Nat) : List (Nat × EdgeHint) → Nat → Nat → Bool
  | [], _, _ => false
  | [(u, eh)], sumLb, wind =>
    match checkEdgeHint nodes n_in n_out l h u firstU eh with
    | none => false
    | some w =>
      let wind' := wind + (if u < firstU then 0 else 1)
      let sum' := sumLb + w
      (wind' ≥ 1) && (wind' * TWO_PI_HI_N < sum')
  | (u, eh) :: (v, eh2) :: rest, sumLb, wind =>
    match checkEdgeHint nodes n_in n_out l h u v eh with
    | none => false
    | some w =>
      let wind' := wind + (if u < v then 0 else 1)
      checkCycleSteps nodes n_in n_out l h firstU ((v, eh2) :: rest) (sumLb + w) wind'

def checkAnalBox : List Nat → List Nat → Bool
  | [], [] => true
  | l :: ls, h :: hs => (109449 ≤ l) && (h ≤ 113544) && checkAnalBox ls hs
  | _, _ => false

def checkSymBox (lo hi : List Nat) : Bool :=
  let h0 := listGetNat hi 0
  (h0 < listGetNat lo 1) || (h0 < listGetNat lo 2) ||
  (h0 < listGetNat lo 3) || (h0 < listGetNat lo 4) ||
  (listGetNat hi 4 < listGetNat lo 1)

def checkTreeNodes (nodes : List (Bool × Nat)) (n_in n_out : Nat) (is22222 : Bool)
    (lo hi : List Nat) : CertTree → Bool
  | .split dim cut left right =>
    if dim < n_in then
      let l := listGetNat lo dim
      let h := listGetNat hi dim
      if l < cut && cut < h then
        checkTreeNodes nodes n_in n_out is22222 lo (listSetNat hi dim cut) left &&
        checkTreeNodes nodes n_in n_out is22222 (listSetNat lo dim cut) hi right
      else false
    else false
  | .anal => is22222 && checkAnalBox lo hi
  | .sym => is22222 && checkSymBox lo hi
  | .pair i j =>
    (i < n_in) && (j < n_in) && (i != j) && (listGetNat hi i + listGetNat hi j ≤ 2 * QR)
  | .cycle steps =>
    match steps with
    | [] => false
    | (u0, _) :: _ =>
      let l := propagateLower lo hi
      checkCycleSteps nodes n_in n_out l hi u0 steps 0 0

def checkTree (comp : List Nat) (n_in n_out : Nat) (is22222 : Bool)
    (lo hi : List Nat) (t : CertTree) : Bool :=
  (comp.length == n_in) && (listSum comp == n_out) && (n_in + n_out == 15) &&
  (lo.length == n_in) && (hi.length == n_in) &&
  (!is22222 || comp == [2, 2, 2, 2, 2]) &&
  checkTreeNodes (buildNodes comp) n_in n_out is22222 lo hi t

/-! ### Semantic specification `HasConfigInBox` and soundness theorem `checkTree_sound` -/

/-- A valid 15-point strict packing realized on the cyclic node layout `buildNodes comp`,
    with inner radii inside `[lo/QR, hi/QR]`. -/
structure ConfigInBox (comp : List Nat) (n_in n_out : Nat) (is22222 : Bool)
    (lo hi : List Nat) where
  p : Fin 15 → ℝ²
  hp : IsStrictPacking15 p
  α : Fin 15 → ℝ
  hα_mono : Monotone α
  hα_mem : ∀ u : Fin 15, 0 ≤ α u ∧ α u ≤ 2 * Real.pi
  hα_cos : ∀ u v : Fin 15, p u ≠ 0 → p v ≠ 0 →
    Real.cos (α v - α u) = Real.cos (ang (p v) - ang (p u))
  h_inner : ∀ (u : Fin 15) (k : Nat), listGetNode (buildNodes comp) u.val = (false, k) →
    k < n_in ∧ 0 < ‖p u‖ ∧ ‖p u‖ < D15 ∧
    (listGetNat lo k : ℝ) / QR ≤ ‖p u‖ ∧ ‖p u‖ ≤ (listGetNat hi k : ℝ) / QR
  h_outer : ∀ (u : Fin 15) (oi : Nat), listGetNode (buildNodes comp) u.val = (true, oi) →
    oi < n_out ∧ D15 ≤ ‖p u‖
  h_in_inj : ∀ (u v : Fin 15) (k : Nat),
    listGetNode (buildNodes comp) u.val = (false, k) →
    listGetNode (buildNodes comp) v.val = (false, k) → u = v
  h_out_pos : ∀ oi : Nat, oi < n_out → ∃ u : Fin 15, listGetNode (buildNodes comp) u.val = (true, oi)
  h_out_mono : ∀ (u v : Fin 15) (oi oj : Nat),
    listGetNode (buildNodes comp) u.val = (true, oi) →
    listGetNode (buildNodes comp) v.val = (true, oj) →
    (oi < oj ↔ u < v)
  h_in_exists : ∀ k : Nat, k < n_in → ∃ u : Fin 15, listGetNode (buildNodes comp) u.val = (false, k)
  h_sym : is22222 = true →
    comp = [2, 2, 2, 2, 2] ∧
    (∀ (u0 ui : Fin 15) (i : Nat),
      listGetNode (buildNodes comp) u0.val = (false, 0) →
      listGetNode (buildNodes comp) ui.val = (false, i) → ‖p ui‖ ≤ ‖p u0‖) ∧
    (∀ (u1 u4 : Fin 15),
      listGetNode (buildNodes comp) u1.val = (false, 1) →
      listGetNode (buildNodes comp) u4.val = (false, 4) → ‖p u1‖ ≤ ‖p u4‖)

lemma config_minAngle_le_cyclicGap {comp n_in n_out is22222 lo hi}
    (cfg : ConfigInBox comp n_in n_out is22222 lo hi)
    {u v : Fin 15} (hu : cfg.p u ≠ 0) (hv : cfg.p v ≠ 0) :
    minAngle (cfg.p u) (cfg.p v) ≤ cyclicGap cfg.α u v := by
  rw [minAngle_eq_arccos_cos hu hv, ← cfg.hα_cos u v hu hv]
  have hcos : Real.cos (cfg.α v - cfg.α u) = Real.cos (cyclicGap cfg.α u v) := by
    unfold cyclicGap
    split_ifs
    · simp
    · rw [Real.cos_add_two_pi]
  rw [hcos]
  have hmem : 0 ≤ cyclicGap cfg.α u v ∧ cyclicGap cfg.α u v ≤ 2 * Real.pi := by
    unfold cyclicGap
    split_ifs with h
    · have hle := cfg.hα_mono h.le
      exact ⟨by linarith, by linarith [(cfg.hα_mem u).1, (cfg.hα_mem v).2]⟩
    · push Not at h
      have hle := cfg.hα_mono h
      exact ⟨by linarith [(cfg.hα_mem u).2, (cfg.hα_mem v).1], by linarith⟩
  exact arccos_cos_le_of_mem hmem.1 hmem.2

private lemma listGetNat_set_eq (xs : List Nat) (i v : Nat) (hi : i < xs.length) :
    listGetNat (listSetNat xs i v) i = v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (by simp at hi; omega)

private lemma listGetNat_set_ne (xs : List Nat) (i j v : Nat) (hne : i ≠ j) :
    listGetNat (listSetNat xs i v) j = listGetNat xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m => exact ih n m (by omega)

private lemma listSetNat_length (xs : List Nat) (i v : Nat) :
    (listSetNat xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => simp [listSetNat]
    | succ n => simp [listSetNat, ih]

private lemma listGetNat_propagateLower (lo hi : List Nat) (j : Nat) (hj : j < lo.length) :
    listGetNat (propagateLower lo hi) j = propLowerAt lo hi j := by
  unfold propagateLower
  suffices ∀ (k : Nat) (ls : List Nat) (m : Nat), m < ls.length →
      listGetNat (propagateLower.go lo hi k ls) m = propLowerAt lo hi (k + m) by
    simpa using this 0 lo j hj
  intro k ls
  induction ls generalizing k with
  | nil => intro m hm; simp at hm
  | cons x rest ih =>
    intro m hm
    cases m with
    | zero => simp [propagateLower.go, listGetNat]
    | succ m' =>
      simp only [propagateLower.go, listGetNat]
      have h := ih (k + 1) m' (by simp at hm; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 m'] using h

private lemma propLowerAt_sound {comp n_in n_out is22222 lo hi}
    (cfg : ConfigInBox comp n_in n_out is22222 lo hi)
    (_hlo_len : lo.length = n_in) (hhi_len : hi.length = n_in)
    {u : Fin 15} {j : Nat} (hu : listGetNode (buildNodes comp) u.val = (false, j)) :
    (propLowerAt lo hi j : ℝ) / QR ≤ ‖cfg.p u‖ := by
  have hj_lt := (cfg.h_inner u j hu).1
  have hbase : (listGetNat lo j : ℝ) / QR ≤ ‖cfg.p u‖ := (cfg.h_inner u j hu).2.2.2.1
  unfold propLowerAt
  suffices ∀ (i : Nat) (hs : List Nat) (acc : Nat),
      (∀ t, t < hs.length → listGetNat hs t = listGetNat hi (i + t)) →
      i + hs.length ≤ n_in →
      (acc : ℝ) / QR ≤ ‖cfg.p u‖ →
      (propLowerAt.go j i hs acc : ℝ) / QR ≤ ‖cfg.p u‖ by
    exact this 0 hi (listGetNat lo j) (fun t _ => by simp) (by omega) hbase
  intro i hs
  induction hs generalizing i with
  | nil => intro acc _ _ hacc; exact hacc
  | cons hi_i rest ih =>
    intro acc hmatch hlen hacc
    simp only [propLowerAt.go]
    have hhi_eq : hi_i = listGetNat hi i := by
      have h0 := hmatch 0 (by simp)
      simpa [listGetNat] using h0
    have hacc' : ((if i == j then acc else if 2 * QR - hi_i > acc then 2 * QR - hi_i else acc : Nat) : ℝ) / QR ≤ ‖cfg.p u‖ := by
      split_ifs with heq hgt
      · exact hacc
      · have hne_ij : i ≠ j := by intro h; simp [h] at heq
        have hi_lt : i < n_in := by simp at hlen; omega
        obtain ⟨ui, hui⟩ := cfg.h_in_exists i hi_lt
        have hne_u : ui ≠ u := by
          intro hequ; rw [hequ, hu] at hui
          exact hne_ij (Prod.mk.inj hui).2.symm
        have hsum := inner_inner_sum_gt_two (cfg.hp.2 ui u hne_u)
        have hui_hi : ‖cfg.p ui‖ ≤ (hi_i : ℝ) / QR := by
          rw [hhi_eq]; exact (cfg.h_inner ui i hui).2.2.2.2
        have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
        by_cases hle2 : hi_i ≤ 2 * QR
        · rw [Nat.cast_sub hle2, sub_div]
          have h2 : ((2 * QR : Nat) : ℝ) / QR = 2 := by push_cast; field_simp [hQR.ne']
          rw [h2]; linarith
        · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero, zero_div]
          exact norm_nonneg _
      · exact hacc
    exact ih (i + 1) _ (fun t ht => by
      have h := hmatch (t + 1) (by simp; omega)
      simpa [listGetNat, Nat.add_assoc, Nat.add_comm 1 t] using h) (by simp at hlen; omega) hacc'

private lemma checkEdgeHint_sound {comp n_in n_out is22222 lo hi}
    (cfg : ConfigInBox comp n_in n_out is22222 lo hi)
    (hlo_len : lo.length = n_in) (hhi_len : hi.length = n_in)
    {u v : Nat} {eh : EdgeHint} {w : Nat}
    (hok : checkEdgeHint (buildNodes comp) n_in n_out (propagateLower lo hi) hi u v eh = some w) :
    ∃ (hu : u < 15) (hv : v < 15),
      (w : ℝ) / SCALE ≤ cyclicGap cfg.α ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold checkEdgeHint at hok
  by_cases hbad : u ≥ 15 ∨ v ≥ 15 ∨ u = v
  · have : (decide (u ≥ 15) || decide (v ≥ 15) || (u == v)) = true := by
      rcases hbad with h | h | h <;> simp [h]
    simp [this] at hok
  · push Not at hbad
    rcases hbad with ⟨hu15, hv15, hne⟩
    have hcond : (decide (u ≥ 15) || decide (v ≥ 15) || (u == v)) = false := by
      simp [show ¬ (u ≥ 15) by omega, show ¬ (v ≥ 15) by omega, hne]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hok
    set uf : Fin 15 := ⟨u, hu15⟩
    set vf : Fin 15 := ⟨v, hv15⟩
    have hne_f : uf ≠ vf := fun h => hne (congrArg Fin.val h)
    refine ⟨hu15, hv15, ?_⟩
    set nu := listGetNode (buildNodes comp) u
    set nv := listGetNode (buildNodes comp) v
    rcases hnu : nu with ⟨tu, iu⟩
    rcases hnv : nv with ⟨tv, iv⟩
    rw [hnu, hnv] at hok
    have hmem_gap : 0 ≤ cyclicGap cfg.α uf vf := by
      unfold cyclicGap
      split_ifs with h
      · linarith [cfg.hα_mono h.le]
      · push Not at h; linarith [(cfg.hα_mem uf).2, (cfg.hα_mem vf).1]
    cases eh with
    | zero =>
      simp only [Option.some.injEq] at hok
      subst hok; simpa using hmem_gap
    | thPos uh =>
      dsimp only at hok
      split_ifs at hok with h1 h2
      · simp only [Option.some.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨htu, htv⟩, _⟩, hiu_lt⟩, hiv_lt⟩
        rcases h2 with ⟨⟨⟨⟨⟨⟨⟨hlu_pos, hlu_le⟩, hlv_pos⟩, hlv_le⟩, hc00⟩, hc01⟩, hc10⟩, hc11⟩
        subst htu; subst htv
        have hiu_node : listGetNode (buildNodes comp) uf.val = (false, iu) := hnu
        have hiv_node : listGetNode (buildNodes comp) vf.val = (false, iv) := hnv
        have hiu_in := cfg.h_inner uf iu hiu_node
        have hiv_in := cfg.h_inner vf iv hiv_node
        have hlu_eq : listGetNat (propagateLower lo hi) iu = propLowerAt lo hi iu :=
          listGetNat_propagateLower lo hi iu (by omega)
        have hlv_eq : listGetNat (propagateLower lo hi) iv = propLowerAt lo hi iv :=
          listGetNat_propagateLower lo hi iv (by omega)
        have hlu_le_a : (listGetNat (propagateLower lo hi) iu : ℝ) / QR ≤ ‖cfg.p uf‖ := by
          rw [hlu_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hiu_node
        have hlv_le_b : (listGetNat (propagateLower lo hi) iv : ℝ) / QR ≤ ‖cfg.p vf‖ := by
          rw [hlv_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hiv_node
        have hhu_pos : 0 < listGetNat hi iu := by omega
        have hhv_pos : 0 < listGetNat hi iv := by omega
        have c00 := checkThetaPosCorner_sound hlu_pos hlv_pos hc00
        have c01 := checkThetaPosCorner_sound hlu_pos hhv_pos hc01
        have c10 := checkThetaPosCorner_sound hhu_pos hlv_pos hc10
        have c11 := checkThetaPosCorner_sound hhu_pos hhv_pos hc11
        have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
        have hbox := Theta_ge_corner_min (div_pos (Nat.cast_pos.mpr hlu_pos) hQR)
          hlu_le_a hiu_in.2.2.2.2 (div_pos (Nat.cast_pos.mpr hlv_pos) hQR) hlv_le_b hiv_in.2.2.2.2
        have hth := inner_inner_angle_ge_Theta hiu_in.2.1 hiv_in.2.1 (cfg.hp.2 uf vf hne_f)
        have hgap := config_minAngle_le_cyclicGap cfg (norm_pos_iff.mp hiu_in.2.1) (norm_pos_iff.mp hiv_in.2.1)
        exact ((le_min (le_min c00 c01) (le_min c10 c11)).trans hbox).trans (hth.trans hgap)
    | thNeg vh =>
      dsimp only at hok
      split_ifs at hok with h1 h2
      · simp only [Option.some.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨⟨htu, htv⟩, _⟩, hiu_lt⟩, hiv_lt⟩, hvh_half⟩
        rcases h2 with ⟨⟨⟨⟨⟨⟨⟨hlu_pos, hlu_le⟩, hlv_pos⟩, hlv_le⟩, hc00⟩, hc01⟩, hc10⟩, hc11⟩
        subst htu; subst htv
        have hiu_node : listGetNode (buildNodes comp) uf.val = (false, iu) := hnu
        have hiv_node : listGetNode (buildNodes comp) vf.val = (false, iv) := hnv
        have hiu_in := cfg.h_inner uf iu hiu_node
        have hiv_in := cfg.h_inner vf iv hiv_node
        have hlu_eq : listGetNat (propagateLower lo hi) iu = propLowerAt lo hi iu :=
          listGetNat_propagateLower lo hi iu (by omega)
        have hlv_eq : listGetNat (propagateLower lo hi) iv = propLowerAt lo hi iv :=
          listGetNat_propagateLower lo hi iv (by omega)
        have hlu_le_a : (listGetNat (propagateLower lo hi) iu : ℝ) / QR ≤ ‖cfg.p uf‖ := by
          rw [hlu_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hiu_node
        have hlv_le_b : (listGetNat (propagateLower lo hi) iv : ℝ) / QR ≤ ‖cfg.p vf‖ := by
          rw [hlv_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hiv_node
        have hhu_pos : 0 < listGetNat hi iu := by omega
        have hhv_pos : 0 < listGetNat hi iv := by omega
        have c00 := checkThetaNegCorner_sound hlu_pos hlv_pos hvh_half hc00
        have c01 := checkThetaNegCorner_sound hlu_pos hhv_pos hvh_half hc01
        have c10 := checkThetaNegCorner_sound hhu_pos hlv_pos hvh_half hc10
        have c11 := checkThetaNegCorner_sound hhu_pos hhv_pos hvh_half hc11
        have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
        have hbox := Theta_ge_corner_min (div_pos (Nat.cast_pos.mpr hlu_pos) hQR)
          hlu_le_a hiu_in.2.2.2.2 (div_pos (Nat.cast_pos.mpr hlv_pos) hQR) hlv_le_b hiv_in.2.2.2.2
        have hth := inner_inner_angle_ge_Theta hiu_in.2.1 hiv_in.2.1 (cfg.hp.2 uf vf hne_f)
        have hgap := config_minAngle_le_cyclicGap cfg (norm_pos_iff.mp hiu_in.2.1) (norm_pos_iff.mp hiv_in.2.1)
        exact ((le_min (le_min c00 c01) (le_min c10 c11)).trans hbox).trans (hth.trans hgap)
    | outer =>
      dsimp only at hok
      split_ifs at hok with h1 h2
      · simp only [Option.some.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨htu, htv⟩, hne_o⟩, hiu_lt⟩, hiv_lt⟩
        subst htu; subst htv
        have hn_out_pos : 0 < n_out := by omega
        -- Build strict monotone map pos : Fin n_out → Fin 15 of the outer points!
        let pos : Fin n_out → Fin 15 := fun o => Classical.choose (cfg.h_out_pos o.val o.isLt)
        have hpos_spec : ∀ o : Fin n_out, listGetNode (buildNodes comp) (pos o).val = (true, o.val) :=
          fun o => Classical.choose_spec (cfg.h_out_pos o.val o.isLt)
        have hpos_strict : StrictMono pos := fun o1 o2 h =>
          (cfg.h_out_mono (pos o1) (pos o2) o1.val o2.val (hpos_spec o1) (hpos_spec o2)).mp h
        have hpos_eq : ∀ (x : Fin 15) (o : Fin n_out),
            listGetNode (buildNodes comp) x.val = (true, o.val) → pos o = x := by
          intro x o hx
          have h1 := cfg.h_out_mono (pos o) x o.val o.val (hpos_spec o) hx
          have h2 := cfg.h_out_mono x (pos o) o.val o.val hx (hpos_spec o)
          have hnot1 : ¬ (pos o < x) := fun hlt => lt_irrefl o.val (h1.mpr hlt)
          have hnot2 : ¬ (x < pos o) := fun hlt => lt_irrefl o.val (h2.mpr hlt)
          exact le_antisymm (not_lt.mp hnot2) (not_lt.mp hnot1)
        let oiu : Fin n_out := ⟨iu, hiu_lt⟩
        let oiv : Fin n_out := ⟨iv, hiv_lt⟩
        have hne_o_fin : oiu ≠ oiv := fun h => hne_o (congrArg Fin.val h)
        have hpu : pos oiu = uf := hpos_eq uf oiu hnu
        have hpv : pos oiv = vf := hpos_eq vf oiv hnv
        have hchain := cyclicGap_chain_eq hn_out_pos cfg.α pos hpos_strict oiu oiv hne_o_fin
        rw [hpu, hpv] at hchain
        rw [← hchain]
        set cnt := (iv + n_out - iu) % n_out
        have hstep : ∀ r : Fin cnt,
            (TH0_LO_N : ℝ) / SCALE ≤
            cyclicGap cfg.α (pos ⟨(iu + r.val) % n_out, Nat.mod_lt _ hn_out_pos⟩)
                            (pos ⟨(iu + r.val + 1) % n_out, Nat.mod_lt _ hn_out_pos⟩) := by
          intro r
          let o1 : Fin n_out := ⟨(iu + r.val) % n_out, Nat.mod_lt _ hn_out_pos⟩
          let o2 : Fin n_out := ⟨(iu + r.val + 1) % n_out, Nat.mod_lt _ hn_out_pos⟩
          have hne_o12 : o1 ≠ o2 := by
            intro h; have hv : o1.val = o2.val := congrArg Fin.val h
            have hn2 : 2 ≤ n_out := by omega
            dsimp [o1, o2] at hv
            have hstep_m : ((iu + r.val) % n_out + 1) % n_out = (iu + r.val + 1) % n_out := by
              simp [Nat.add_mod]
            set q := (iu + r.val) % n_out
            have hq : q < n_out := Nat.mod_lt _ hn_out_pos
            rw [← hstep_m] at hv
            by_cases hq1 : q + 1 < n_out
            · rw [Nat.mod_eq_of_lt hq1] at hv; omega
            · rw [show q + 1 = n_out by omega, Nat.mod_self] at hv; omega
          have hne_p12 : pos o1 ≠ pos o2 := fun h => hne_o12 (hpos_strict.injective h)
          have ho1 := (cfg.h_outer (pos o1) o1.val (hpos_spec o1)).2
          have ho2 := (cfg.h_outer (pos o2) o2.val (hpos_spec o2)).2
          have hth := outer_angle_gt_th0 ho1 (cfg.hp.1 _) ho2 (cfg.hp.1 _) (cfg.hp.2 _ _ hne_p12)
          have hgap := config_minAngle_le_cyclicGap cfg
            (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho1))
            (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho2))
          exact th0_lo_le_th0.trans (hth.le.trans hgap)
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun r _ => hstep r
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        have hcast : ((cnt * TH0_LO_N : Nat) : ℝ) / SCALE = (cnt : ℝ) * ((TH0_LO_N : ℝ) / SCALE) := by
          push_cast; ring
        rw [hcast]; exact hsum_le
    | psi uh =>
      dsimp only at hok
      split_ifs at hok with h1 h2 h3 h4
      · simp only [Option.some.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨htu, htv⟩, hiu_lt⟩
        rcases h2 with ⟨hlu_pos, hpsi_ok⟩
        subst htu; subst htv
        have hiu_in := cfg.h_inner uf iu hnu
        have hiv_out := cfg.h_outer vf iv hnv
        have hlu_eq : listGetNat (propagateLower lo hi) iu = propLowerAt lo hi iu :=
          listGetNat_propagateLower lo hi iu (by omega)
        have hlu_le_a : (listGetNat (propagateLower lo hi) iu : ℝ) / QR ≤ ‖cfg.p uf‖ := by
          rw [hlu_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hnu
        have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
        have h1 := checkPsiHint_sound hlu_pos hpsi_ok
        have h2 := psi_mono (div_pos (Nat.cast_pos.mpr hlu_pos) hQR) hlu_le_a (hiu_in.2.2.1.le.trans D15_lt_grid.le)
        have h3 := inner_outer_angle_ge_psi hiu_in.2.1 hiu_in.2.2.1 hiv_out.2 (cfg.hp.1 vf) (cfg.hp.2 uf vf hne_f)
        have h4 := config_minAngle_le_cyclicGap cfg
          (norm_pos_iff.mp hiu_in.2.1) (norm_pos_iff.mp (lt_of_lt_of_le D15_pos hiv_out.2))
        exact h1.trans (h2.trans (h3.trans h4))
      · simp only [Option.some.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3 h4
        rcases h3 with ⟨⟨htu, htv⟩, hiv_lt⟩
        rcases h4 with ⟨hlv_pos, hpsi_ok⟩
        subst htu; subst htv
        have hiu_out := cfg.h_outer uf iu hnu
        have hiv_in := cfg.h_inner vf iv hnv
        have hlv_eq : listGetNat (propagateLower lo hi) iv = propLowerAt lo hi iv :=
          listGetNat_propagateLower lo hi iv (by omega)
        have hlv_le_b : (listGetNat (propagateLower lo hi) iv : ℝ) / QR ≤ ‖cfg.p vf‖ := by
          rw [hlv_eq]; exact propLowerAt_sound cfg hlo_len hhi_len hnv
        have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
        have h1 := checkPsiHint_sound hlv_pos hpsi_ok
        have h2 := psi_mono (div_pos (Nat.cast_pos.mpr hlv_pos) hQR) hlv_le_b (hiv_in.2.2.1.le.trans D15_lt_grid.le)
        have h3 := inner_outer_angle_ge_psi hiv_in.2.1 hiv_in.2.2.1 hiu_out.2 (cfg.hp.1 uf) (cfg.hp.2 vf uf hne_f.symm)
        have hsymm : minAngle (cfg.p vf) (cfg.p uf) = minAngle (cfg.p uf) (cfg.p vf) := by
          unfold minAngle; congr 3; ring
        rw [hsymm] at h3
        have h4 := config_minAngle_le_cyclicGap cfg
          (norm_pos_iff.mp (lt_of_lt_of_le D15_pos hiu_out.2)) (norm_pos_iff.mp hiv_in.2.1)
        exact h1.trans (h2.trans (h3.trans h4))

private lemma checkCycleSteps_sound {comp n_in n_out is22222 lo hi}
    (cfg : ConfigInBox comp n_in n_out is22222 lo hi)
    (hlo_len : lo.length = n_in) (hhi_len : hi.length = n_in)
    {firstU : Nat} (hfirst : firstU < 15)
    (steps : List (Nat × EdgeHint)) (sumLb wind : Nat)
    (hok : checkCycleSteps (buildNodes comp) n_in n_out (propagateLower lo hi) hi firstU steps sumLb wind = true)
    (hinv : ∀ (u0 : Fin 15), steps.head?.map Prod.fst = some u0.val →
      ∃ (gapAcc : ℝ),
        (sumLb : ℝ) / SCALE ≤ gapAcc ∧
        gapAcc - cfg.α u0 + cfg.α ⟨firstU, hfirst⟩ = 2 * Real.pi * (wind : ℝ)) : False := by
  induction steps generalizing sumLb wind with
  | nil => simp [checkCycleSteps] at hok
  | cons hd tl ih =>
    rcases hd with ⟨u, eh⟩
    cases tl with
    | nil =>
      simp only [checkCycleSteps] at hok
      cases hstep : checkEdgeHint (buildNodes comp) n_in n_out (propagateLower lo hi) hi u firstU eh with
      | none => simp [hstep] at hok
      | some w =>
        rw [hstep] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hu15, _, hgap_e⟩ := checkEdgeHint_sound cfg hlo_len hhi_len hstep
        obtain ⟨gapAcc, hacc_le, hacc_eq⟩ := hinv ⟨u, hu15⟩ rfl
        have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
        set wind' := wind + if u < firstU then 0 else 1
        set sum' := sumLb + w
        have hlt_iff : (u < firstU) ↔ (⟨u, hu15⟩ : Fin 15) < ⟨firstU, hfirst⟩ := Iff.rfl
        have hwind_eq : (wind' : ℝ) = (wind : ℝ) + if (⟨u, hu15⟩ : Fin 15) < ⟨firstU, hfirst⟩ then 0 else 1 := by
          dsimp [wind']; by_cases h : u < firstU <;> simp [h, hlt_iff.mp]
        have htot_eq : gapAcc + cyclicGap cfg.α ⟨u, hu15⟩ ⟨firstU, hfirst⟩ = 2 * Real.pi * (wind' : ℝ) := by
          unfold cyclicGap
          rw [hwind_eq]
          split_ifs <;> linarith
        have htot_le : (sum' : ℝ) / SCALE ≤ 2 * Real.pi * (wind' : ℝ) := by
          rw [← htot_eq]
          have : (sum' : ℝ) / SCALE = (sumLb : ℝ) / SCALE + (w : ℝ) / SCALE := by
            dsimp [sum']; push_cast; ring
          linarith
        have hstrictR : (wind' : ℝ) * ((TWO_PI_HI_N : ℝ) / SCALE) < (sum' : ℝ) / SCALE := by
          rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hS]
          exact_mod_cast hok.2
        have hpi_w : 2 * Real.pi * (wind' : ℝ) < (wind' : ℝ) * ((TWO_PI_HI_N : ℝ) / SCALE) := by
          have hw_pos : (0 : ℝ) < (wind' : ℝ) := Nat.cast_pos.mpr (by omega)
          have hpi := two_pi_lt_two_pi_hi
          nlinarith
        linarith
    | cons hd2 tl2 =>
      rcases hd2 with ⟨v, eh2⟩
      simp only [checkCycleSteps] at hok
      cases hstep : checkEdgeHint (buildNodes comp) n_in n_out (propagateLower lo hi) hi u v eh with
      | none => simp [hstep] at hok
      | some w =>
        rw [hstep] at hok
        obtain ⟨hu15, hv15, hgap_e⟩ := checkEdgeHint_sound cfg hlo_len hhi_len hstep
        obtain ⟨gapAcc, hacc_le, hacc_eq⟩ := hinv ⟨u, hu15⟩ rfl
        refine ih (sumLb + w) (wind + if u < v then 0 else 1) hok ?_
        intro v0 hv0
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hv0
        have hv0_eq : v0 = ⟨v, hv15⟩ := Fin.ext hv0.symm
        subst hv0_eq
        refine ⟨gapAcc + cyclicGap cfg.α ⟨u, hu15⟩ ⟨v, hv15⟩, ?_, ?_⟩
        · have : ((sumLb + w : Nat) : ℝ) / SCALE = (sumLb : ℝ) / SCALE + (w : ℝ) / SCALE := by
            push_cast; ring
          linarith
        · unfold cyclicGap
          have hlt_iff : (u < v) ↔ (⟨u, hu15⟩ : Fin 15) < ⟨v, hv15⟩ := Iff.rfl
          by_cases h : u < v
          · have hf : (⟨u, hu15⟩ : Fin 15) < ⟨v, hv15⟩ := hlt_iff.mp h
            simp only [h, hf, ↓reduceIte, Nat.add_zero]
            linarith
          · have hf : ¬ ((⟨u, hu15⟩ : Fin 15) < ⟨v, hv15⟩) := fun hx => h (hlt_iff.mpr hx)
            simp only [h, hf, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            linarith

private lemma checkAnalBox_sound {lo hi : List Nat} (hok : checkAnalBox lo hi = true)
    (k : Nat) (hk : k < lo.length) (hlen : lo.length = hi.length) :
    109449 ≤ listGetNat lo k ∧ listGetNat hi k ≤ 113544 := by
  induction lo generalizing hi k with
  | nil => simp at hk
  | cons l ls ih =>
    cases hi with
    | nil => simp at hlen
    | cons h hs =>
      simp only [checkAnalBox, Bool.and_eq_true, decide_eq_true_eq] at hok
      cases k with
      | zero => exact ⟨hok.1.1, hok.1.2⟩
      | succ m => exact ih hok.2 m (by simp at hk; omega) (by simp at hlen; omega)

/-- **Master soundness theorem of the pure-kernel binary tree checker.** -/
theorem checkTree_sound {comp : List Nat} {n_in n_out : Nat} {is22222 : Bool}
    {lo hi : List Nat} {t : CertTree}
    (hok : checkTree comp n_in n_out is22222 lo hi t = true) :
    IsEmpty (ConfigInBox comp n_in n_out is22222 lo hi) := by
  refine ⟨fun cfg => ?_⟩
  unfold checkTree at hok
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hclen, hcsum⟩, h15⟩, hlo_len⟩, hhi_len⟩, h222⟩, htree⟩
  induction t generalizing lo hi with
  | split dim cut left right ihL ihR =>
    simp only [checkTreeNodes] at htree
    split_ifs at htree with hdim hcut
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdim hcut htree
      obtain ⟨ud, hud⟩ := cfg.h_in_exists dim hdim
      have hin := cfg.h_inner ud dim hud
      by_cases hle : ‖cfg.p ud‖ ≤ (cut : ℝ) / QR
      · -- Goes into left branch: hi[dim] := cut
        let cfgL : ConfigInBox comp n_in n_out is22222 lo (listSetNat hi dim cut) :=
          { cfg with
            h_inner := fun u k hu => by
              have h0 := cfg.h_inner u k hu
              refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_⟩
              by_cases hkd : k = dim
              · subst hkd
                rw [listGetNat_set_eq hi k cut (by omega)]
                have hequ : u = ud := cfg.h_in_inj u ud k hu hud
                rw [hequ]; exact hle
              · rw [listGetNat_set_ne hi dim k cut (Ne.symm hkd)]
                exact h0.2.2.2.2 }
        exact ihL cfgL htree.1 (by rw [listSetNat_length]; exact hhi_len) hlo_len
      · -- Goes into right branch: lo[dim] := cut
        push Not at hle
        let cfgR : ConfigInBox comp n_in n_out is22222 (listSetNat lo dim cut) hi :=
          { cfg with
            h_inner := fun u k hu => by
              have h0 := cfg.h_inner u k hu
              refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_, h0.2.2.2.2⟩
              by_cases hkd : k = dim
              · subst hkd
                rw [listGetNat_set_eq lo k cut (by omega)]
                have hequ : u = ud := cfg.h_in_inj u ud k hu hud
                rw [hequ]; exact hle.le
              · rw [listGetNat_set_ne lo dim k cut (Ne.symm hkd)]
                exact h0.2.2.2.1 }
        exact ihR cfgR htree.2 hhi_len (by rw [listSetNat_length]; exact hlo_len)
  | anal =>
    simp only [checkTreeNodes, Bool.and_eq_true] at htree
    rcases htree with ⟨his2, hbox⟩
    have hcomp_eq : comp = [2, 2, 2, 2, 2] := (cfg.h_sym his2).1
    subst hcomp_eq
    have hn5 : n_in = 5 := by simp at hclen; omega
    -- On [2,2,2,2,2], inner node k is at Fin 15 index 3*k, outer nodes between k and k+1 are 3*k+1 and 3*k+2!
    let inIdx (k : Fin 5) : Fin 15 := ⟨3 * k.val, by omega⟩
    let out1 (k : Fin 5) : Fin 15 := ⟨3 * k.val + 1, by omega⟩
    let out2 (k : Fin 5) : Fin 15 := ⟨3 * k.val + 2, by omega⟩
    have hnode_in : ∀ k : Fin 5, listGetNode (buildNodes [2, 2, 2, 2, 2]) (inIdx k).val = (false, k.val) := by
      intro k; fin_cases k <;> rfl
    have hnode_o1 : ∀ k : Fin 5, listGetNode (buildNodes [2, 2, 2, 2, 2]) (out1 k).val = (true, 2 * k.val) := by
      intro k; fin_cases k <;> rfl
    have hnode_o2 : ∀ k : Fin 5, listGetNode (buildNodes [2, 2, 2, 2, 2]) (out2 k).val = (true, 2 * k.val + 1) := by
      intro k; fin_cases k <;> rfl
    let a : Fin 5 → ℝ := fun k => ‖cfg.p (inIdx k)‖
    let next5 (k : Fin 5) : Fin 5 := ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let gap : Fin 5 → ℝ := fun k => cyclicGap cfg.α (inIdx k) (inIdx (next5 k))
    have ha_ball : ∀ k : Fin 5, |a k - rho5| ≤ 1 / 32 := by
      intro k
      have hk_in := cfg.h_inner (inIdx k) k.val (hnode_in k)
      have hbk := checkAnalBox_sound hbox k.val (by omega) (by omega)
      have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
      have hlo_ge : (109449 : ℝ) / 65536 ≤ a k := by
        have : (109449 : ℝ) / QR ≤ (listGetNat lo k.val : ℝ) / QR := by
          rw [div_le_div_iff_of_pos_right hQR]; exact_mod_cast hbk.1
        have hq : (109449 : ℝ) / QR = (109449 : ℝ) / 65536 := by unfold QR; norm_num
        dsimp [a]; linarith [hk_in.2.2.2.1]
      have hhi_le : a k ≤ (113544 : ℝ) / 65536 := by
        have : (listGetNat hi k.val : ℝ) / QR ≤ (113544 : ℝ) / QR := by
          rw [div_le_div_iff_of_pos_right hQR]; exact_mod_cast hbk.2
        have hq : (113544 : ℝ) / QR = (113544 : ℝ) / 65536 := by unfold QR; norm_num
        dsimp [a]; linarith [hk_in.2.2.2.2]
      rw [abs_le]
      exact ⟨by linarith [anal_lo_in_ball], by linarith [anal_hi_in_ball]⟩
    have hgap_sum : ∑ k : Fin 5, gap k = 2 * Real.pi := by
      have hcyc := cyclicGap_cycle_sum (by omega : 0 < 5) cfg.α inIdx
      have hwind : (∑ k : Fin 5, if inIdx k < inIdx (next5 k) then (0 : ℝ) else 1) = 1 := by
        simp [Fin.sum_univ_five, inIdx, next5]
      simpa [gap, next5, hwind] using hcyc
    have hTh_gt : ∀ k : Fin 5, Theta (a k) (a (next5 k)) < gap k := by
      intro k
      have hk_in := cfg.h_inner (inIdx k) k.val (hnode_in k)
      have hk'_in := cfg.h_inner (inIdx (next5 k)) (next5 k).val (hnode_in (next5 k))
      have hne : inIdx k ≠ inIdx (next5 k) := by
        fin_cases k <;> simp [inIdx, next5, Fin.ext_iff]
      have hdiff : |a k - a (next5 k)| < 2 := by
        have h1 := abs_le.mp (ha_ball k)
        have h2 := abs_le.mp (ha_ball (next5 k))
        rw [abs_lt]; constructor <;> linarith
      have hgt := inner_inner_angle_gt_Theta hk_in.2.1 hk'_in.2.1 hdiff (cfg.hp.2 _ _ hne)
      have hle := config_minAngle_le_cyclicGap cfg
        (norm_pos_iff.mp hk_in.2.1) (norm_pos_iff.mp hk'_in.2.1)
      exact lt_of_lt_of_le hgt hle
    have hPsi_gt : ∀ k : Fin 5, th0 + psi (a k) + psi (a (next5 k)) < gap k := by
      intro k
      have hk_in := cfg.h_inner (inIdx k) k.val (hnode_in k)
      have hk'_in := cfg.h_inner (inIdx (next5 k)) (next5 k).val (hnode_in (next5 k))
      have ho1 := cfg.h_outer (out1 k) (2 * k.val) (hnode_o1 k)
      have ho2 := cfg.h_outer (out2 k) (2 * k.val + 1) (hnode_o2 k)
      have h_amin1 : r15 - 2 < a k := by
        have h1 := (abs_le.mp (ha_ball k)).1
        linarith [rho5_gt, r15_lt]
      have h_amin2 : r15 - 2 < a (next5 k) := by
        have h2 := (abs_le.mp (ha_ball (next5 k))).1
        linarith [rho5_gt, r15_lt]
      have hne1 : inIdx k ≠ out1 k := by fin_cases k <;> simp [inIdx, out1, Fin.ext_iff]
      have hne2 : out1 k ≠ out2 k := by fin_cases k <;> simp [out1, out2, Fin.ext_iff]
      have hne3 : inIdx (next5 k) ≠ out2 k := by fin_cases k <;> simp [inIdx, out2, next5, Fin.ext_iff]
      have hg1 := inner_outer_angle_gt_psi h_amin1 hk_in.2.2.1 ho1.2 (cfg.hp.1 _) (cfg.hp.2 _ _ hne1)
      have hg2 := outer_angle_gt_th0 ho1.2 (cfg.hp.1 _) ho2.2 (cfg.hp.1 _) (cfg.hp.2 _ _ hne2)
      have hg3 := inner_outer_angle_gt_psi h_amin2 hk'_in.2.2.1 ho2.2 (cfg.hp.1 _) (cfg.hp.2 _ _ hne3)
      have hsymm : minAngle (cfg.p (inIdx (next5 k))) (cfg.p (out2 k)) =
          minAngle (cfg.p (out2 k)) (cfg.p (inIdx (next5 k))) := by
        unfold minAngle; congr 3; ring
      rw [hsymm] at hg3
      have hl1 := config_minAngle_le_cyclicGap cfg (norm_pos_iff.mp hk_in.2.1) (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho1.2))
      have hl2 := config_minAngle_le_cyclicGap cfg (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho1.2)) (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho2.2))
      have hl3 := config_minAngle_le_cyclicGap cfg (norm_pos_iff.mp (lt_of_lt_of_le D15_pos ho2.2)) (norm_pos_iff.mp hk'_in.2.1)
      have hadd : cyclicGap cfg.α (inIdx k) (out1 k) +
          cyclicGap cfg.α (out1 k) (out2 k) +
          cyclicGap cfg.α (out2 k) (inIdx (next5 k)) = gap k := by
        dsimp [gap]; unfold cyclicGap
        fin_cases k <;> (simp [inIdx, out1, out2, next5]; try ring)
      linarith
    exact lemma5_local_22222_impossible a gap ha_ball hgap_sum hTh_gt hPsi_gt
  | sym =>
    simp only [checkTreeNodes, checkSymBox, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htree
    rcases htree with ⟨his2, hsym_cond⟩
    have ⟨hcomp_eq, hmax0, h1le4⟩ := cfg.h_sym his2
    subst hcomp_eq
    have hn5 : n_in = 5 := by simp at hclen; omega
    obtain ⟨u0, hu0⟩ := cfg.h_in_exists 0 (by omega)
    obtain ⟨u1, hu1⟩ := cfg.h_in_exists 1 (by omega)
    obtain ⟨u2, hu2⟩ := cfg.h_in_exists 2 (by omega)
    obtain ⟨u3, hu3⟩ := cfg.h_in_exists 3 (by omega)
    obtain ⟨u4, hu4⟩ := cfg.h_in_exists 4 (by omega)
    have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
    rcases hsym_cond with (((h | h) | h) | h) | h
    · have hltR : (listGetNat hi 0 : ℝ) / QR < (listGetNat lo 1 : ℝ) / QR := by
        rw [div_lt_div_iff_of_pos_right hQR]; exact_mod_cast h
      linarith [(cfg.h_inner u0 0 hu0).2.2.2.2, (cfg.h_inner u1 1 hu1).2.2.2.1, hmax0 u0 u1 1 hu0 hu1]
    · have hltR : (listGetNat hi 0 : ℝ) / QR < (listGetNat lo 2 : ℝ) / QR := by
        rw [div_lt_div_iff_of_pos_right hQR]; exact_mod_cast h
      linarith [(cfg.h_inner u0 0 hu0).2.2.2.2, (cfg.h_inner u2 2 hu2).2.2.2.1, hmax0 u0 u2 2 hu0 hu2]
    · have hltR : (listGetNat hi 0 : ℝ) / QR < (listGetNat lo 3 : ℝ) / QR := by
        rw [div_lt_div_iff_of_pos_right hQR]; exact_mod_cast h
      linarith [(cfg.h_inner u0 0 hu0).2.2.2.2, (cfg.h_inner u3 3 hu3).2.2.2.1, hmax0 u0 u3 3 hu0 hu3]
    · have hltR : (listGetNat hi 0 : ℝ) / QR < (listGetNat lo 4 : ℝ) / QR := by
        rw [div_lt_div_iff_of_pos_right hQR]; exact_mod_cast h
      linarith [(cfg.h_inner u0 0 hu0).2.2.2.2, (cfg.h_inner u4 4 hu4).2.2.2.1, hmax0 u0 u4 4 hu0 hu4]
    · have hltR : (listGetNat hi 4 : ℝ) / QR < (listGetNat lo 1 : ℝ) / QR := by
        rw [div_lt_div_iff_of_pos_right hQR]; exact_mod_cast h
      linarith [(cfg.h_inner u4 4 hu4).2.2.2.2, (cfg.h_inner u1 1 hu1).2.2.2.1, h1le4 u1 u4 hu1 hu4]
  | pair i j =>
    simp only [checkTreeNodes, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at htree
    rcases htree with ⟨⟨⟨hi_lt, hj_lt⟩, hne_ij⟩, hsum_le⟩
    obtain ⟨ui, hui⟩ := cfg.h_in_exists i hi_lt
    obtain ⟨uj, huj⟩ := cfg.h_in_exists j hj_lt
    have hne_u : ui ≠ uj := by
      intro h; rw [h, huj] at hui; exact hne_ij (Prod.mk.inj hui).2.symm
    have hsum := inner_inner_sum_gt_two (cfg.hp.2 ui uj hne_u)
    have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
    have hleR : (listGetNat hi i : ℝ) / QR + (listGetNat hi j : ℝ) / QR ≤ 2 := by
      rw [← add_div, div_le_iff₀ hQR]
      have hcast : ((listGetNat hi i + listGetNat hi j : Nat) : ℝ) ≤ ((2 * QR : Nat) : ℝ) := by
        exact_mod_cast hsum_le
      push_cast at hcast; linarith
    linarith [(cfg.h_inner ui i hui).2.2.2.2, (cfg.h_inner uj j huj).2.2.2.2]
  | cycle steps =>
    cases steps with
    | nil => simp [checkTreeNodes] at htree
    | cons hd tl =>
      rcases hd with ⟨u0, eh0⟩
      simp only [checkTreeNodes] at htree
      -- Extract u0 < 15 from the first edge check inside checkCycleSteps!
      have hu0_lt : u0 < 15 := by
        cases tl with
        | nil =>
          simp only [checkCycleSteps] at htree
          cases hst : checkEdgeHint (buildNodes comp) n_in n_out (propagateLower lo hi) hi u0 u0 eh0 with
          | none => simp [hst] at htree
          | some _ =>
            unfold checkEdgeHint at hst
            simp at hst
        | cons hd2 tl2 =>
          rcases hd2 with ⟨v, eh2⟩
          simp only [checkCycleSteps] at htree
          cases hst : checkEdgeHint (buildNodes comp) n_in n_out (propagateLower lo hi) hi u0 v eh0 with
          | none => simp [hst] at htree
          | some _ =>
            unfold checkEdgeHint at hst
            by_contra hge
            have : (decide (u0 ≥ 15) || decide (v ≥ 15) || (u0 == v)) = true := by
              simp [show u0 ≥ 15 by omega]
            simp [this] at hst
      refine checkCycleSteps_sound cfg hlo_len hhi_len hu0_lt ((u0, eh0) :: tl) 0 0 htree ?_
      intro u0' hu0'
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hu0'
      have heq : u0' = ⟨u0, hu0_lt⟩ := Fin.ext hu0'.symm
      subst heq
      exact ⟨0, by simp, by ring⟩

end Circles15
