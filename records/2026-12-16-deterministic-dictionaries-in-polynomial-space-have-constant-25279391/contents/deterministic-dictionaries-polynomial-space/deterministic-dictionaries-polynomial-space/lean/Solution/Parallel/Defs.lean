import Solution.Decoupled.Defs

/-!
# Round-Structured Parallel Cell-Probe Model (`Solution.Parallel.Defs`)

Formalizes Section 10.1 of `PROOF.md`:
1. `ParROTree bCell S` — read-only parallel decision trees (`halt`, `parRead addrs next`),
   round-width profile `HasRoundWidths (ws : List ℕ)`, zero-head collapse `collapseZeroHead`,
   root padding `padRoot`, and the tree transformations `overrideReads`, `bypassRound1`,
   and `pinRound1` (handling duplicate addresses cleanly via structural `fillVals`).
2. `ParIOTree bCell S M_ram` and `ParMembershipStructure u bCell S M_ram` — read-write
   parallel I/O decision trees with free mutable internal RAM `M_ram`, execution,
   `HasIORoundWidths`, `HasIOReadRounds`, `HasIORound1WidthAtMost`, overlay extraction
   `extractParROTree`, truncated extraction `extractTruncParROTree`, and space embedding
   `embedParIOStructure`.
3. `ParCacheStruct u bCell S ws B ρ U` and `ParOnlinePlayer` — cache-determined parallel
   structures and online batch players for Proposition 10.1.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled

/-! ## 1. Parallel Read-Only Lookup Trees (`ParROTree`) -/

/-- Read-only parallel cell-probe decision tree over `S` external `bCell`-bit cells:
each `parRead addrs next` queries all addresses in `addrs` simultaneously in one non-adaptive
round and branches on the returned tuple of cell contents. -/
inductive ParROTree (bCell S : ℕ) where
  | halt (y : Bool)
  | parRead (addrs : List (Fin S)) (next : (Fin addrs.length → Fin (2 ^ bCell)) → ParROTree bCell S)

/-- Evaluate a `ParROTree` on external memory `M`. -/
def ParROTree.eval {bCell S : ℕ} (M : Mem bCell S) : ParROTree bCell S → Bool
  | .halt y => y
  | .parRead addrs next => (next (fun i => M (addrs[i.val]))).eval M

/-- Round-width profile predicate `HasRoundWidths ws t`: requires no monotonicity on `ws`. -/
def ParROTree.HasRoundWidths {bCell S : ℕ} : List ℕ → ParROTree bCell S → Prop
  | _, .halt _ => True
  | [], .parRead _ _ => False
  | w :: rest, .parRead addrs next =>
      addrs.length ≤ w ∧ ∀ vals, ParROTree.HasRoundWidths rest (next vals)

/-- Every `ParROTree` with `HasRoundWidths (0 :: rest)` has `addrs = []` at any root `parRead`;
`collapseZeroHead` strips the empty first round with zero evaluation change. -/
def ParROTree.collapseZeroHead {bCell S : ℕ} : ParROTree bCell S → ParROTree bCell S
  | .halt y => .halt y
  | .parRead [] next => next Fin.elim0
  | .parRead (_ :: _) _ => .halt false

theorem ParROTree.collapseZeroHead_eval {bCell S : ℕ} {rest : List ℕ}
    (M : Mem bCell S) (t : ParROTree bCell S) (hw : t.HasRoundWidths (0 :: rest)) :
    t.collapseZeroHead.eval M = t.eval M := by
  cases t with
  | halt y => rfl
  | parRead addrs next =>
      cases addrs with
      | nil =>
          dsimp [ParROTree.collapseZeroHead, ParROTree.eval]
          congr 2; funext i; exact Fin.elim0 i
      | cons a as =>
          dsimp [ParROTree.HasRoundWidths] at hw
          omega

theorem ParROTree.collapseZeroHead_roundWidths {bCell S : ℕ} {rest : List ℕ}
    (t : ParROTree bCell S) (hw : t.HasRoundWidths (0 :: rest)) :
    t.collapseZeroHead.HasRoundWidths rest := by
  cases t with
  | halt y => cases rest <;> trivial
  | parRead addrs next =>
      cases addrs with
      | nil => exact hw.2 Fin.elim0
      | cons a as =>
          dsimp [ParROTree.HasRoundWidths] at hw
          omega

/-- Predicate asserting a `ParROTree` performs a nonempty `parRead` at the root. -/
def ParROTree.IsRootNonempty {bCell S : ℕ} : ParROTree bCell S → Prop
  | .halt _ => False
  | .parRead addrs _ => addrs ≠ []

/-- Pad `.halt y` and `.parRead [] next` with a single dummy read `[⟨0, hS⟩]` so that
every active key reads at least one cell in Round 1. -/
def ParROTree.padRoot {bCell S : ℕ} (hS : 0 < S) : ParROTree bCell S → ParROTree bCell S
  | .halt y => .parRead [⟨0, hS⟩] (fun _ => .halt y)
  | .parRead [] next => .parRead [⟨0, hS⟩] (fun _ => next Fin.elim0)
  | .parRead (a :: as) next => .parRead (a :: as) next

theorem ParROTree.padRoot_isRootNonempty {bCell S : ℕ} (hS : 0 < S) (t : ParROTree bCell S) :
    (t.padRoot hS).IsRootNonempty := by
  cases t with
  | halt y => simp [ParROTree.padRoot, ParROTree.IsRootNonempty]
  | parRead addrs next =>
      cases addrs <;> simp [ParROTree.padRoot, ParROTree.IsRootNonempty]

theorem ParROTree.padRoot_eval {bCell S : ℕ} (hS : 0 < S) (M : Mem bCell S) (t : ParROTree bCell S) :
    (t.padRoot hS).eval M = t.eval M := by
  cases t with
  | halt y => rfl
  | parRead addrs next =>
      cases addrs with
      | nil =>
          dsimp [ParROTree.padRoot, ParROTree.eval]
          congr 2; funext i; exact Fin.elim0 i
      | cons a as => rfl

theorem ParROTree.padRoot_roundWidths {bCell S : ℕ} (hS : 0 < S) {w₁ : ℕ} {rest : List ℕ}
    (t : ParROTree bCell S) (hw : t.HasRoundWidths ((w₁ + 1) :: rest)) :
    (t.padRoot hS).HasRoundWidths ((w₁ + 1) :: rest) := by
  cases t with
  | halt y =>
      refine ⟨by simp, fun _ => ?_⟩
      cases rest <;> trivial
  | parRead addrs next =>
      cases addrs with
      | nil => exact ⟨by simp, fun _ => hw.2 Fin.elim0⟩
      | cons a as => exact hw

/-- List of Round-1 addresses read at the root of a `ParROTree` (`[]` for `.halt`). -/
def ParROTree.rootAddrs {bCell S : ℕ} : ParROTree bCell S → List (Fin S)
  | .halt _ => []
  | .parRead addrs _ => addrs

/-- Finset of Round-1 addresses read at the root of a `ParROTree`. -/
def ParROTree.rootAddrSet {bCell S : ℕ} (t : ParROTree bCell S) : Finset (Fin S) :=
  t.rootAddrs.toFinset

/-- Extract the `j`-th Round-1 address of `t` (clamping to head or `0` if out of range). -/
def ParROTree.rootAddrAt {bCell S : ℕ} (hS : 0 < S) (t : ParROTree bCell S) (j : ℕ) : Fin S :=
  match t.rootAddrs with
  | [] => ⟨0, hS⟩
  | a :: as =>
      if h : j < (a :: as).length then (a :: as)[j] else a

theorem ParROTree.rootAddrs_nonempty_of_isRootNonempty {bCell S : ℕ} {t : ParROTree bCell S}
    (h : t.IsRootNonempty) : t.rootAddrs ≠ [] := by
  cases t with
  | halt _ => exact False.elim h
  | parRead addrs _ => exact h

theorem ParROTree.rootAddrAt_mem_rootAddrSet {bCell S : ℕ} (hS : 0 < S) {t : ParROTree bCell S}
    (h : t.IsRootNonempty) (j : ℕ) : t.rootAddrAt hS j ∈ t.rootAddrSet := by
  cases t with
  | halt _ => exact False.elim h
  | parRead addrs next =>
      cases addrs with
      | nil => exact False.elim (h rfl)
      | cons a as =>
          dsimp [ParROTree.rootAddrAt, ParROTree.rootAddrSet, ParROTree.rootAddrs]
          split_ifs with hj
          · exact List.mem_toFinset.mpr (List.getElem_mem hj)
          · exact List.mem_toFinset.mpr (by simp)

theorem ParROTree.rootAddrSet_card_le {bCell S : ℕ} {w : ℕ} {rest : List ℕ} {t : ParROTree bCell S}
    (hw : t.HasRoundWidths (w :: rest)) : t.rootAddrSet.card ≤ w := by
  cases t with
  | halt _ => simp [ParROTree.rootAddrSet, ParROTree.rootAddrs]
  | parRead addrs next =>
      exact le_trans (List.toFinset_card_le addrs) hw.1

theorem ParROTree.rootAddrSet_nonempty {bCell S : ℕ} {t : ParROTree bCell S}
    (h : t.IsRootNonempty) : t.rootAddrSet.Nonempty := by
  cases t with
  | halt _ => exact False.elim h
  | parRead addrs next =>
      cases addrs with
      | nil => exact False.elim (h rfl)
      | cons a as => exact ⟨a, List.mem_toFinset.mpr (by simp [ParROTree.rootAddrs])⟩

theorem ParROTree.exists_rootAddrAt_eq_of_mem {bCell S : ℕ} (hS : 0 < S) {w : ℕ} {rest : List ℕ}
    {t : ParROTree bCell S} (hw : t.HasRoundWidths (w :: rest))
    {c : Fin S} (hc : c ∈ t.rootAddrSet) :
    ∃ j : Fin w, t.rootAddrAt hS j.val = c := by
  cases t with
  | halt _ => simp [ParROTree.rootAddrSet, ParROTree.rootAddrs] at hc
  | parRead addrs next =>
      cases addrs with
      | nil => simp [ParROTree.rootAddrSet, ParROTree.rootAddrs] at hc
      | cons a as =>
          have hmem : c ∈ a :: as := List.mem_toFinset.mp hc
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
          have hjw : j < w := lt_of_lt_of_le hj hw.1
          refine ⟨⟨j, hjw⟩, ?_⟩
          dsimp only [ParROTree.rootAddrAt, ParROTree.rootAddrs]
          rw [dite_eq_left hj]
          exact hget

/-! ### Tree Transformations: `overrideReads`, `bypassRound1`, `pinRound1` -/

/-- Keep every `parRead` address list verbatim while overriding known cells from `lookup`.
Preserves `HasRoundWidths ws` for arbitrary (possibly non-monotonic) `ws`. -/
def ParROTree.overrideReads {bCell S : ℕ} (lookup : Fin S → Option (Fin (2 ^ bCell))) :
    ParROTree bCell S → ParROTree bCell S
  | .halt y => .halt y
  | .parRead addrs next =>
      .parRead addrs (fun vals =>
        (next (fun i => (lookup (addrs[i.val])).getD (vals i))).overrideReads lookup)

theorem ParROTree.overrideReads_roundWidths {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) :
    ∀ {ws : List ℕ} (t : ParROTree bCell S),
      t.HasRoundWidths ws → (t.overrideReads lookup).HasRoundWidths ws
  | ws, .halt _, _ => by cases ws <;> trivial
  | [], .parRead _ _, hw => False.elim hw
  | _ :: rest, .parRead addrs next, hw =>
      ⟨hw.1, fun vals =>
        ParROTree.overrideReads_roundWidths lookup
          (next (fun i => (lookup (addrs[i.val])).getD (vals i))) (hw.2 _)⟩

theorem ParROTree.overrideReads_eval {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) (M₀ M₁ : Mem bCell S)
    (hsome : ∀ c val, lookup c = some val → M₁ c = val)
    (hnone : ∀ c, lookup c = none → M₀ c = M₁ c) :
    ∀ (t : ParROTree bCell S), (t.overrideReads lookup).eval M₀ = t.eval M₁
  | .halt _ => rfl
  | .parRead addrs next => by
      dsimp [ParROTree.overrideReads, ParROTree.eval]
      have harg : (fun i : Fin addrs.length => (lookup addrs[i.val]).getD (M₀ addrs[i.val])) =
          (fun i : Fin addrs.length => M₁ addrs[i.val]) := by
        funext i
        cases h : lookup addrs[i.val] with
        | none => exact hnone _ h
        | some v => exact (hsome _ v h).symm
      rw [harg]
      exact ParROTree.overrideReads_eval lookup M₀ M₁ hsome hnone _

/-- Collapse the entire first parallel round when every address in `t.rootAddrs` is known
in `lookup`, dropping `HasRoundWidths (w :: rest)` straight to `HasRoundWidths rest`. -/
def ParROTree.bypassRound1 {bCell S : ℕ} (lookup : Fin S → Option (Fin (2 ^ bCell))) :
    ParROTree bCell S → ParROTree bCell S
  | .halt y => .halt y
  | .parRead addrs next =>
      (next (fun i => (lookup (addrs[i.val])).getD ⟨0, Nat.two_pow_pos bCell⟩)).overrideReads lookup

theorem ParROTree.bypassRound1_roundWidths {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) {w : ℕ} {rest : List ℕ}
    (t : ParROTree bCell S) (hw : t.HasRoundWidths (w :: rest)) :
    (t.bypassRound1 lookup).HasRoundWidths rest := by
  cases t with
  | halt y => cases rest <;> trivial
  | parRead addrs next =>
      exact ParROTree.overrideReads_roundWidths lookup _ (hw.2 _)

theorem ParROTree.bypassRound1_eval {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) (M₀ M₁ : Mem bCell S)
    (hsome : ∀ c val, lookup c = some val → M₁ c = val)
    (hnone : ∀ c, lookup c = none → M₀ c = M₁ c)
    (t : ParROTree bCell S)
    (hall : ∀ c ∈ t.rootAddrs, (lookup c).isSome) :
    (t.bypassRound1 lookup).eval M₀ = t.eval M₁ := by
  cases t with
  | halt _ => rfl
  | parRead addrs next =>
      dsimp [ParROTree.bypassRound1, ParROTree.eval]
      rw [ParROTree.overrideReads_eval lookup M₀ M₁ hsome hnone]
      congr 2
      funext i
      have his : (lookup addrs[i.val]).isSome := hall _ (List.getElem_mem i.isLt)
      cases h : lookup addrs[i.val] with
      | none => simp [h] at his
      | some v => exact (hsome _ v h).symm

/-- Structural helper reconstructing full `Fin addrs.length → Fin (2 ^ bCell)` values from
the filtered unpinned sublist `addrs.filter (fun c => (lookup c).isNone)`, handling
duplicate addresses without requiring `Nodup`. -/
def fillParVals {bCell S : ℕ} (lookup : Fin S → Option (Fin (2 ^ bCell))) :
    (addrs : List (Fin S)) →
    (Fin (addrs.filter (fun c => (lookup c).isNone)).length → Fin (2 ^ bCell)) →
    Fin addrs.length → Fin (2 ^ bCell)
  | [], _, i => Fin.elim0 i
  | a :: rest, vals, ⟨idx, hidx⟩ =>
      match h : lookup a with
      | some v =>
          match idx with
          | 0 => v
          | idx' + 1 =>
              have hfilt : (a :: rest).filter (fun c => (lookup c).isNone) =
                  rest.filter (fun c => (lookup c).isNone) := by
                simp [h]
              fillParVals lookup rest (fun j => vals (j.cast (congrArg List.length hfilt.symm)))
                ⟨idx', by simp at hidx; omega⟩
      | none =>
          have hfilt : (a :: rest).filter (fun c => (lookup c).isNone) =
              a :: rest.filter (fun c => (lookup c).isNone) := by
            simp [h]
          match idx with
          | 0 => vals ⟨0, by simp [hfilt]⟩
          | idx' + 1 =>
              fillParVals lookup rest
                (fun j => vals ⟨j.val + 1, by
                  rw [hfilt, List.length_cons]
                  exact Nat.succ_lt_succ j.isLt⟩)
                ⟨idx', by simp at hidx; omega⟩

theorem fillParVals_eval {bCell S : ℕ} (lookup : Fin S → Option (Fin (2 ^ bCell)))
    (M₀ M₁ : Mem bCell S)
    (hsome : ∀ c val, lookup c = some val → M₁ c = val)
    (hnone : ∀ c, lookup c = none → M₀ c = M₁ c) :
    ∀ (addrs : List (Fin S)) (i : Fin addrs.length),
      fillParVals lookup addrs
        (fun j => M₀ ((addrs.filter (fun c => (lookup c).isNone))[j.val])) i = M₁ (addrs[i.val])
  | [], i => Fin.elim0 i
  | a :: rest, ⟨idx, hidx⟩ => by
      unfold fillParVals
      split
      · rename_i v h
        cases idx with
        | zero => exact (hsome a v h).symm
        | succ idx' =>
            dsimp only
            have hfilt : (a :: rest).filter (fun c => (lookup c).isNone) =
                rest.filter (fun c => (lookup c).isNone) := by
              simp [h]
            have hfun : (fun j : Fin (rest.filter (fun c => (lookup c).isNone)).length =>
                M₀ (((a :: rest).filter (fun c => (lookup c).isNone))[(j.cast (congrArg List.length hfilt.symm)).val])) =
                (fun j => M₀ ((rest.filter (fun c => (lookup c).isNone))[j.val])) := by
              funext j
              congr 1
              simp [hfilt]
            rw [hfun]
            exact fillParVals_eval lookup M₀ M₁ hsome hnone rest ⟨idx', by simp at hidx; omega⟩
      · rename_i h
        have hfilt : (a :: rest).filter (fun c => (lookup c).isNone) =
            a :: rest.filter (fun c => (lookup c).isNone) := by
          simp [h]
        cases idx with
        | zero =>
            dsimp only
            have h0 : ((a :: rest).filter (fun c => (lookup c).isNone))[0]'(by simp [hfilt]) = a := by
              simp [hfilt]
            rw [h0]
            exact hnone a h
        | succ idx' =>
            dsimp only
            have hfun : (fun j : Fin (rest.filter (fun c => (lookup c).isNone)).length =>
                M₀ (((a :: rest).filter (fun c => (lookup c).isNone))[j.val + 1]'(by
                  rw [hfilt, List.length_cons]
                  exact Nat.succ_lt_succ j.isLt))) =
                (fun j => M₀ ((rest.filter (fun c => (lookup c).isNone))[j.val])) := by
              funext j
              congr 1
              simp [hfilt]
            rw [hfun]
            exact fillParVals_eval lookup M₀ M₁ hsome hnone rest ⟨idx', by simp at hidx; omega⟩

theorem filter_isNone_length_lt_of_exists_isSome {α β : Type*} {p : α → Option β} :
    ∀ {l : List α}, (∃ a ∈ l, (p a).isSome) →
      (l.filter (fun a => (p a).isNone)).length < l.length
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: rest, h => by
      rcases h with ⟨x, hx, hpx⟩
      simp only [List.mem_cons] at hx
      cases hpa : p a with
      | some v =>
          simp only [List.filter_cons, hpa, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ rest)
      | none =>
          rcases hx with rfl | hx'
          · simp [hpa] at hpx
          · simp only [List.filter_cons, hpa, Option.isNone_none, ↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (filter_isNone_length_lt_of_exists_isSome ⟨x, hx', hpx⟩)

/-- Pin Round 1 by removing all addresses known in `lookup`, reducing head width
`w₁ + 1 → w₁` whenever at least one Round-1 address is known. -/
def ParROTree.pinRound1 {bCell S : ℕ} (lookup : Fin S → Option (Fin (2 ^ bCell))) :
    ParROTree bCell S → ParROTree bCell S
  | .halt y => .halt y
  | .parRead addrs next =>
      .parRead (addrs.filter (fun c => (lookup c).isNone)) (fun vals =>
        (next (fillParVals lookup addrs vals)).overrideReads lookup)

theorem ParROTree.pinRound1_roundWidths {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) {w₁ : ℕ} {rest : List ℕ}
    (t : ParROTree bCell S) (hw : t.HasRoundWidths ((w₁ + 1) :: rest))
    (hex : t.IsRootNonempty → ∃ c ∈ t.rootAddrs, (lookup c).isSome) :
    (t.pinRound1 lookup).HasRoundWidths (w₁ :: rest) := by
  cases t with
  | halt y => trivial
  | parRead addrs next =>
      cases addrs with
      | nil =>
          refine ⟨by simp, fun vals => ParROTree.overrideReads_roundWidths lookup _ (hw.2 _)⟩
      | cons a as =>
          have hlt := filter_isNone_length_lt_of_exists_isSome
            (hex (by simp [ParROTree.IsRootNonempty]))
          dsimp only [ParROTree.rootAddrs] at hlt
          have hle : ((a :: as).filter (fun c => (lookup c).isNone)).length ≤ w₁ := by
            dsimp [ParROTree.HasRoundWidths] at hw
            have h1 := hw.1
            simp only [List.length_cons] at h1 hlt
            omega
          exact ⟨hle, fun vals => ParROTree.overrideReads_roundWidths lookup _ (hw.2 _)⟩

theorem ParROTree.pinRound1_eval {bCell S : ℕ}
    (lookup : Fin S → Option (Fin (2 ^ bCell))) (M₀ M₁ : Mem bCell S)
    (hsome : ∀ c val, lookup c = some val → M₁ c = val)
    (hnone : ∀ c, lookup c = none → M₀ c = M₁ c)
    (t : ParROTree bCell S) :
    (t.pinRound1 lookup).eval M₀ = t.eval M₁ := by
  cases t with
  | halt _ => rfl
  | parRead addrs next =>
      dsimp [ParROTree.pinRound1, ParROTree.eval]
      rw [ParROTree.overrideReads_eval lookup M₀ M₁ hsome hnone]
      congr 2
      funext i
      exact fillParVals_eval lookup M₀ M₁ hsome hnone addrs i

/-! ## 2. Parallel Read-Write I/O Model (`ParIOTree`, `ParMembershipStructure`) -/

/-- Deterministic parallel read-write I/O decision tree over `S` external `bCell`-bit cells
with free mutable `M_ram`-bit internal memory. -/
inductive ParIOTree (bCell S M_ram : ℕ) where
  | halt (y : Bool) (c' : Fin (2 ^ M_ram))
  | parRead (addrs : List (Fin S))
      (next : (Fin addrs.length → Fin (2 ^ bCell)) → ParIOTree bCell S M_ram)
  | write (a : Fin S) (v : Fin (2 ^ bCell)) (next : ParIOTree bCell S M_ram)

/-- Execute a `ParIOTree` on external memory `M`, returning `(M', c', y, totalExternalProbes)`.
Each `parRead addrs` charges `addrs.length` cell probes; each `write` charges `1` cell probe. -/
def execParIOTree {bCell S M_ram : ℕ} (M : Mem bCell S) :
    ParIOTree bCell S M_ram → Mem bCell S × Fin (2 ^ M_ram) × Bool × ℕ
  | .halt y c' => (M, c', y, 0)
  | .parRead addrs next =>
      let res := execParIOTree M (next (fun i => M (addrs[i.val])))
      (res.1, res.2.1, res.2.2.1, res.2.2.2 + addrs.length)
  | .write a v next =>
      let res := execParIOTree (updateMem M a v) next
      (res.1, res.2.1, res.2.2.1, res.2.2.2 + 1)

theorem hammingDist_execParIOTree_le {bCell S M_ram : ℕ} :
    ∀ (M : Mem bCell S) (t : ParIOTree bCell S M_ram),
      Internal.hammingDist M (execParIOTree M t).1 ≤ (execParIOTree M t).2.2.2
  | M, .halt _ _ => by simp [execParIOTree, Internal.hammingDist_self]
  | M, .parRead addrs next => by
      dsimp [execParIOTree]
      exact le_trans (hammingDist_execParIOTree_le M _) (Nat.le_add_right _ _)
  | M, .write a v next => by
      dsimp [execParIOTree]
      have h1 : Internal.hammingDist M (updateMem M a v) ≤ 1 := Internal.hammingDist_updateMem_le M a v
      have h2 := hammingDist_execParIOTree_le (updateMem M a v) next
      have htri := Internal.hammingDist_triangle M (updateMem M a v) (execParIOTree (updateMem M a v) next).1
      omega

/-- Exact round-width profile on a `ParIOTree` (`write` does not consume a read round). -/
def ParIOTree.HasIORoundWidths {bCell S M_ram : ℕ} :
    List ℕ → ParIOTree bCell S M_ram → Prop
  | _, .halt _ _ => True
  | ws, .write _ _ next => ParIOTree.HasIORoundWidths ws next
  | [], .parRead _ _ => False
  | w :: rest, .parRead addrs next =>
      addrs.length ≤ w ∧ ∀ vals, ParIOTree.HasIORoundWidths rest (next vals)

/-- Maximum number of parallel read rounds `≤ k` on a `ParIOTree`. -/
def ParIOTree.HasIOReadRounds {bCell S M_ram : ℕ} :
    ℕ → ParIOTree bCell S M_ram → Prop
  | _, .halt _ _ => True
  | k, .write _ _ next => ParIOTree.HasIOReadRounds k next
  | 0, .parRead _ _ => False
  | k + 1, .parRead _ next => ∀ vals, ParIOTree.HasIOReadRounds k (next vals)

/-- First parallel read round has width at most `c₁` (writes before the first read preserve it). -/
def ParIOTree.HasIORound1WidthAtMost {bCell S M_ram : ℕ} (c₁ : ℕ) :
    ParIOTree bCell S M_ram → Prop
  | .halt _ _ => True
  | .write _ _ next => ParIOTree.HasIORound1WidthAtMost c₁ next
  | .parRead addrs _ => addrs.length ≤ c₁

/-- Apply a finite overlay map to memory `M`. -/
def applyParOverlay {bCell S : ℕ} (M : Mem bCell S)
    (ov : Fin S → Option (Fin (2 ^ bCell))) : Mem bCell S :=
  fun a => (ov a).getD (M a)

/-- Update overlay at address `a` with value `v`. -/
def updateParOverlay {bCell S : ℕ} (ov : Fin S → Option (Fin (2 ^ bCell)))
    (a : Fin S) (v : Fin (2 ^ bCell)) : Fin S → Option (Fin (2 ^ bCell)) :=
  fun c => if c = a then some v else ov c

private lemma applyParOverlay_update {bCell S : ℕ} (M : Mem bCell S)
    (ov : Fin S → Option (Fin (2 ^ bCell))) (a : Fin S) (v : Fin (2 ^ bCell)) :
    applyParOverlay M (updateParOverlay ov a v) = updateMem (applyParOverlay M ov) a v := by
  funext c
  dsimp [applyParOverlay, updateParOverlay, updateMem]
  split_ifs <;> rfl

/-- Untruncated read-only extraction of a `ParIOTree` via write overlay. -/
def extractParROTree {bCell S M_ram : ℕ}
    (ov : Fin S → Option (Fin (2 ^ bCell))) : ParIOTree bCell S M_ram → ParROTree bCell S
  | .halt y _ => .halt y
  | .write a v next => extractParROTree (updateParOverlay ov a v) next
  | .parRead addrs next =>
      .parRead addrs (fun vals =>
        extractParROTree ov (next (fun i => (ov (addrs[i.val])).getD (vals i))))

theorem extractParROTree_eval {bCell S M_ram : ℕ} (M : Mem bCell S) :
    ∀ (ov : Fin S → Option (Fin (2 ^ bCell))) (t : ParIOTree bCell S M_ram),
      (extractParROTree ov t).eval M = (execParIOTree (applyParOverlay M ov) t).2.2.1
  | _, .halt _ _ => rfl
  | ov, .write a v next => by
      dsimp [extractParROTree, execParIOTree]
      rw [extractParROTree_eval M (updateParOverlay ov a v) next, applyParOverlay_update]
  | ov, .parRead addrs next => by
      dsimp [extractParROTree, execParIOTree, ParROTree.eval]
      exact extractParROTree_eval M ov (next (fun i => applyParOverlay M ov addrs[i.val]))

theorem extractParROTree_eval_empty {bCell S M_ram : ℕ} (M : Mem bCell S)
    (t : ParIOTree bCell S M_ram) :
    (extractParROTree (fun _ => none) t).eval M = (execParIOTree M t).2.2.1 := by
  have hM : applyParOverlay M (fun _ => none) = M := funext fun _ => rfl
  simpa [hM] using extractParROTree_eval M (fun _ => none) t

theorem extractParROTree_roundWidths {bCell S M_ram : ℕ} :
    ∀ {ws : List ℕ} (ov : Fin S → Option (Fin (2 ^ bCell))) (t : ParIOTree bCell S M_ram),
      t.HasIORoundWidths ws → (extractParROTree ov t).HasRoundWidths ws
  | ws, _, .halt _ _, _ => by cases ws <;> trivial
  | ws, ov, .write a v next, hw => extractParROTree_roundWidths (updateParOverlay ov a v) next hw
  | [], _, .parRead _ _, hw => False.elim hw
  | _ :: rest, ov, .parRead addrs next, hw =>
      ⟨hw.1, fun vals => extractParROTree_roundWidths ov _ (hw.2 _)⟩

/-- Cumulative-probe-truncated read-only extraction of a `ParIOTree` at budget `L`. -/
def extractTruncParROTree {bCell S M_ram : ℕ} :
    ℕ → (Fin S → Option (Fin (2 ^ bCell))) → ParIOTree bCell S M_ram → ParROTree bCell S
  | _, _, .halt y _ => .halt y
  | 0, _, .write _ _ _ => .halt true
  | L + 1, ov, .write a v next => extractTruncParROTree L (updateParOverlay ov a v) next
  | L, ov, .parRead addrs next =>
      if addrs.length ≤ L then
        .parRead addrs (fun vals =>
          extractTruncParROTree (L - addrs.length) ov
            (next (fun i => (ov (addrs[i.val])).getD (vals i))))
      else
        .halt true

theorem extractTruncParROTree_eval_of_le {bCell S M_ram : ℕ} (M : Mem bCell S) :
    ∀ (L : ℕ) (ov : Fin S → Option (Fin (2 ^ bCell))) (t : ParIOTree bCell S M_ram),
      (execParIOTree (applyParOverlay M ov) t).2.2.2 ≤ L →
      (extractTruncParROTree L ov t).eval M = (execParIOTree (applyParOverlay M ov) t).2.2.1
  | _, _, .halt _ _, _ => rfl
  | 0, ov, .write a v next, hle => by
      dsimp [execParIOTree] at hle; omega
  | L + 1, ov, .write a v next, hle => by
      dsimp [extractTruncParROTree, execParIOTree] at hle ⊢
      rw [← applyParOverlay_update M ov a v] at hle ⊢
      exact extractTruncParROTree_eval_of_le M L (updateParOverlay ov a v) next (by omega)
  | L, ov, .parRead addrs next, hle => by
      dsimp [execParIOTree] at hle
      have hlen : addrs.length ≤ L := by omega
      dsimp [extractTruncParROTree]
      rw [ite_eq_left hlen]
      dsimp [ParROTree.eval, execParIOTree]
      exact extractTruncParROTree_eval_of_le M (L - addrs.length) ov
        (next (fun i => applyParOverlay M ov addrs[i.val])) (by omega)

theorem extractTruncParROTree_eval_empty_of_le {bCell S M_ram : ℕ} (M : Mem bCell S)
    (L : ℕ) (t : ParIOTree bCell S M_ram) (hle : (execParIOTree M t).2.2.2 ≤ L) :
    (extractTruncParROTree L (fun _ => none) t).eval M = (execParIOTree M t).2.2.1 := by
  have hM : applyParOverlay M (fun _ => none) = M := funext fun _ => rfl
  rw [← hM] at hle ⊢
  exact extractTruncParROTree_eval_of_le M L (fun _ => none) t hle

theorem extractTruncParROTree_roundWidths_mono {bCell S M_ram : ℕ} :
    ∀ {k L₁ L₂ : ℕ} (_hL : L₁ ≤ L₂) (ov : Fin S → Option (Fin (2 ^ bCell)))
      (t : ParIOTree bCell S M_ram),
      t.HasIOReadRounds k →
      (extractTruncParROTree L₁ ov t).HasRoundWidths (List.replicate k L₂)
  | k, _, _, _, _, .halt _ _, _ => by cases List.replicate k _ <;> trivial
  | k, 0, _, _, _, .write _ _ _, _ => by
      dsimp [extractTruncParROTree]; cases List.replicate k _ <;> trivial
  | k, L₁ + 1, L₂, hL, ov, .write a v next, hk =>
      extractTruncParROTree_roundWidths_mono (by omega : L₁ ≤ L₂) (updateParOverlay ov a v) next hk
  | 0, _, _, _, _, .parRead _ _, hk => False.elim hk
  | k + 1, L₁, L₂, hL, ov, .parRead addrs next, hk => by
      dsimp [extractTruncParROTree]
      split_ifs with hlen
      · rw [List.replicate_succ]
        refine ⟨le_trans hlen hL, fun vals => ?_⟩
        exact extractTruncParROTree_roundWidths_mono (by omega : L₁ - addrs.length ≤ L₂) ov _ (hk _)
      · rw [List.replicate_succ]; trivial

theorem extractTruncParROTree_roundWidths_replicate {bCell S M_ram : ℕ}
    {k L : ℕ} (ov : Fin S → Option (Fin (2 ^ bCell))) (t : ParIOTree bCell S M_ram)
    (hk : t.HasIOReadRounds k) :
    (extractTruncParROTree L ov t).HasRoundWidths (List.replicate k L) :=
  extractTruncParROTree_roundWidths_mono le_rfl ov t hk

theorem extractTruncParROTree_roundWidths_oneAdaptive {bCell S M_ram : ℕ} :
    ∀ {c₁ L₁ L₂ : ℕ} (_hL : L₁ ≤ L₂) (ov : Fin S → Option (Fin (2 ^ bCell)))
      (t : ParIOTree bCell S M_ram),
      t.HasIOReadRounds 2 → t.HasIORound1WidthAtMost c₁ →
      (extractTruncParROTree L₁ ov t).HasRoundWidths [c₁, L₂]
  | _, _, _, _, _, .halt _ _, _, _ => trivial
  | _, 0, _, _, _, .write _ _ _, _, _ => trivial
  | c₁, L₁ + 1, L₂, hL, ov, .write a v next, h2, h1 =>
      extractTruncParROTree_roundWidths_oneAdaptive (by omega : L₁ ≤ L₂)
        (updateParOverlay ov a v) next h2 h1
  | c₁, L₁, L₂, hL, ov, .parRead addrs next, h2, h1 => by
      dsimp [extractTruncParROTree]
      split_ifs with hlen
      · refine ⟨h1, fun vals => ?_⟩
        simpa [List.replicate] using
          extractTruncParROTree_roundWidths_mono (k := 1) (by omega : L₁ - addrs.length ≤ L₂)
            ov _ (h2 _)
      · trivial

/-! ### Parallel Membership Structures & Space Embedding -/

/-- Deterministic `(u, bCell, S, M_ram)` parallel cell-probe membership structure. -/
structure ParMembershipStructure (u bCell S M_ram : ℕ) where
  tree : Fin (2 ^ M_ram) → Op u → ParIOTree bCell S M_ram

/-- Execute an operation sequence sequentially on a `ParMembershipStructure`. -/
def execParIOSeqFrom {u bCell S M_ram : ℕ} (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    List (Op u) → Mem bCell S × Fin (2 ^ M_ram) × Finset (Fin (2 ^ u)) × Bool × ℕ
  | [] => (M, c, X, true, 0)
  | σ :: rest =>
      let r1 := execParIOTree M (D.tree c σ)
      let stepOk : Bool :=
        match σ with
        | .lookup x => (r1.2.2.1 == decide (x ∈ X))
        | _ => true
      let r2 := execParIOSeqFrom D r1.1 r1.2.1 (applyOp X σ) rest
      (r2.1, r2.2.1, r2.2.2.1, stepOk && r2.2.2.2.1, r1.2.2.2 + r2.2.2.2.2)

theorem execParIOSeqFrom_append {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq₁ seq₂ : List (Op u)) :
    let r1 := execParIOSeqFrom D M c X seq₁
    let r2 := execParIOSeqFrom D r1.1 r1.2.1 r1.2.2.1 seq₂
    execParIOSeqFrom D M c X (seq₁ ++ seq₂) =
      (r2.1, r2.2.1, r2.2.2.1, r1.2.2.2.1 && r2.2.2.2.1, r1.2.2.2.2 + r2.2.2.2.2) := by
  induction seq₁ generalizing M c X with
  | nil => simp [execParIOSeqFrom]
  | cons σ rest ih =>
      dsimp only [List.cons_append, execParIOSeqFrom]
      have h := ih (execParIOTree M (D.tree c σ)).1 (execParIOTree M (D.tree c σ)).2.1
        (applyOp X σ)
      dsimp only at h
      rw [h]
      simp [Bool.and_assoc, Nat.add_assoc]

/-- Cumulative step-by-step external Hamming block changes along `seq`. -/
def parIOCellChangesFrom {u bCell S M_ram : ℕ} (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) : List (Op u) → ℕ
  | [] => 0
  | σ :: rest =>
      let r1 := execParIOTree M (D.tree c σ)
      Internal.hammingDist M r1.1 + parIOCellChangesFrom D r1.1 r1.2.1 rest

theorem parIOCellChangesFrom_append {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq₁ seq₂ : List (Op u)) :
    parIOCellChangesFrom D M c (seq₁ ++ seq₂) =
      parIOCellChangesFrom D M c seq₁ +
        parIOCellChangesFrom D (execParIOSeqFrom D M c X seq₁).1
          (execParIOSeqFrom D M c X seq₁).2.1 seq₂ := by
  induction seq₁ generalizing M c X with
  | nil => simp [parIOCellChangesFrom, execParIOSeqFrom]
  | cons σ rest ih =>
      dsimp only [List.cons_append, parIOCellChangesFrom, execParIOSeqFrom]
      rw [ih (execParIOTree M (D.tree c σ)).1 (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ)]
      omega

theorem parIOCellChangesFrom_le_probes {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    ∀ seq : List (Op u),
      parIOCellChangesFrom D M c seq ≤ (execParIOSeqFrom D M c X seq).2.2.2.2
  | [] => by simp [parIOCellChangesFrom, execParIOSeqFrom]
  | σ :: rest => by
      dsimp only [parIOCellChangesFrom, execParIOSeqFrom]
      have h1 := hammingDist_execParIOTree_le M (D.tree c σ)
      have h2 := parIOCellChangesFrom_le_probes D (execParIOTree M (D.tree c σ)).1
        (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ) rest
      omega

/-- `δ`-AMQ validity of `D` at joint state `(M, c)` for set `X`. -/
def IsParIODeltaValid {u bCell S M_ram : ℕ} (D : ParMembershipStructure u bCell S M_ram)
    (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) : Prop :=
  (∀ x ∈ X, (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true) ∧
  (((Finset.univ.filter fun x : Fin (2 ^ u) =>
      x ∉ X ∧ (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true).card : ℝ) ≤ δ * (2 : ℝ) ^ u)

/-- `D` maintains `δ`-AMQ validity at every prefix of `seq` starting from `(M, c, X)`. -/
def allStepsParIODeltaValidFrom {u bCell S M_ram : ℕ} (D : ParMembershipStructure u bCell S M_ram)
    (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    List (Op u) → Prop
  | [] => IsParIODeltaValid D δ M c X
  | σ :: rest =>
      let r1 := execParIOTree M (D.tree c σ)
      IsParIODeltaValid D δ M c X ∧
        allStepsParIODeltaValidFrom D δ r1.1 r1.2.1 (applyOp X σ) rest

theorem allStepsParIODeltaValidFrom_prefix {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (δ : ℝ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq₁ seq₂ : List (Op u))
    (h : allStepsParIODeltaValidFrom D δ M c X (seq₁ ++ seq₂)) :
    let r1 := execParIOSeqFrom D M c X seq₁
    IsParIODeltaValid D δ r1.1 r1.2.1 r1.2.2.1 := by
  induction seq₁ generalizing M c X with
  | nil =>
      cases seq₂ with
      | nil => simpa [allStepsParIODeltaValidFrom, execParIOSeqFrom] using h
      | cons _ _ => simpa [allStepsParIODeltaValidFrom, execParIOSeqFrom] using h.1
  | cons σ rest ih =>
      dsimp only [List.cons_append, allStepsParIODeltaValidFrom] at h
      simpa [execParIOSeqFrom] using ih _ _ _ h.2

/-- Symmetric amortized `δ`-AMQ execution within `T` total external cell probes per operation. -/
def CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (δ : ℝ) (seq : List (Op u)) (T : ℝ) : Prop :=
  let res := execParIOSeqFrom D M_init c_init ∅ seq
  allStepsParIODeltaValidFrom D δ M_init c_init ∅ seq ∧
    (res.2.2.2.2 : ℝ) ≤ T * (seq.length : ℝ)

/-- Worst-case round-profile `ws` goodness on insertion sequence `ks`. -/
def IsParIOGoodOnInserts {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (ws : List ℕ) (δ : ℝ) (maxChanges : ℕ) (ks : List (Fin (2 ^ u))) : Prop :=
  (∀ t : ℕ, t ≤ ks.length →
    let res := execParIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)
    IsParIODeltaValid D δ res.1 res.2.1 (ks.take t).toFinset ∧
    ∀ x : Fin (2 ^ u), (D.tree res.2.1 (.lookup x)).HasIORoundWidths ws) ∧
  parIOCellChangesFrom D M_init c_init (ks.map Op.insert) ≤ maxChanges

/-- Space embedding of a `ParIOTree` from `S` cells into `S'` cells (`S ≤ S'`). -/
def embedParIOTree {bCell S S' M_ram : ℕ} (hS : S ≤ S') :
    ParIOTree bCell S M_ram → ParIOTree bCell S' M_ram
  | .halt y c' => .halt y c'
  | .parRead addrs next =>
      .parRead (addrs.map (Fin.castLE hS)) (fun vals =>
        embedParIOTree hS (next (fun i => vals ⟨i.val, by simp⟩)))
  | .write a v next => .write (Fin.castLE hS a) v (embedParIOTree hS next)

def embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram) : ParMembershipStructure u bCell S' M_ram where
  tree c σ := embedParIOTree hS (D.tree c σ)

theorem embedParIOTree_roundWidths {bCell S S' M_ram : ℕ} (hS : S ≤ S') :
    ∀ {ws : List ℕ} (t : ParIOTree bCell S M_ram),
      t.HasIORoundWidths ws → (embedParIOTree hS t).HasIORoundWidths ws
  | ws, .halt _ _, _ => by cases ws <;> trivial
  | ws, .write _ _ next, hw => embedParIOTree_roundWidths hS next hw
  | [], .parRead _ _, hw => False.elim hw
  | _ :: rest, .parRead addrs next, hw =>
      ⟨by simpa [List.length_map] using hw.1, fun vals => embedParIOTree_roundWidths hS _ (hw.2 _)⟩

theorem embedParIOTree_readRounds {bCell S S' M_ram : ℕ} (hS : S ≤ S') :
    ∀ {k : ℕ} (t : ParIOTree bCell S M_ram),
      t.HasIOReadRounds k → (embedParIOTree hS t).HasIOReadRounds k
  | _, .halt _ _, _ => trivial
  | _, .write _ _ next, hk => embedParIOTree_readRounds hS next hk
  | 0, .parRead _ _, hk => False.elim hk
  | _ + 1, .parRead _ _, hk => fun _ => embedParIOTree_readRounds hS _ (hk _)

theorem embedParIOTree_round1Width {bCell S S' M_ram : ℕ} (hS : S ≤ S') {c₁ : ℕ} :
    ∀ (t : ParIOTree bCell S M_ram),
      t.HasIORound1WidthAtMost c₁ → (embedParIOTree hS t).HasIORound1WidthAtMost c₁
  | .halt _ _, _ => trivial
  | .write _ _ next, h1 => embedParIOTree_round1Width hS next h1
  | .parRead addrs _, h1 => by simpa [embedParIOTree, ParIOTree.HasIORound1WidthAtMost] using h1

theorem execParIOTree_embedParIOTree {bCell S S' M_ram : ℕ} (hS : S ≤ S') :
    ∀ (M : Mem bCell S') (t : ParIOTree bCell S M_ram),
      let r1 := execParIOTree M (embedParIOTree hS t)
      let r2 := execParIOTree (restrictIOMem hS M) t
      restrictIOMem hS r1.1 = r2.1 ∧
      (∀ a : Fin S', S ≤ a.val → r1.1 a = M a) ∧
      r1.2 = r2.2
  | M, .halt y c' => ⟨rfl, fun _ _ => rfl, rfl⟩
  | M, .parRead addrs next => by
      dsimp only [embedParIOTree, execParIOTree]
      have harg : (fun i : Fin addrs.length =>
          M ((addrs.map (Fin.castLE hS))[i.val]'(by simp))) =
          (fun i : Fin addrs.length => restrictIOMem hS M addrs[i.val]) := by
        funext i; simp [restrictIOMem]
      rw [harg]
      have ih := execParIOTree_embedParIOTree hS M (next (fun i => restrictIOMem hS M addrs[i.val]))
      dsimp only at ih
      refine ⟨ih.1, ih.2.1, ?_⟩
      simp [List.length_map, ih.2.2]
  | M, .write a v next => by
      dsimp only [embedParIOTree, execParIOTree]
      have hupd : restrictIOMem hS (updateMem M (Fin.castLE hS a) v) =
          updateMem (restrictIOMem hS M) a v := by
        funext c
        dsimp [restrictIOMem, updateMem]
        by_cases hca : c = a
        · subst hca; simp
        · have hne : Fin.castLE hS c ≠ Fin.castLE hS a :=
            fun h => hca (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hca, hne]
      have ih := execParIOTree_embedParIOTree hS (updateMem M (Fin.castLE hS a) v) next
      dsimp only at ih
      rw [hupd] at ih
      refine ⟨ih.1, fun c hc => ?_, ?_⟩
      · rw [ih.2.1 c hc]
        have hne : c ≠ Fin.castLE hS a := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [updateMem, hne]
      · simp [ih.2.2]

theorem execParIOSeqFrom_embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S') (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq : List (Op u)) :
    let r1 := execParIOSeqFrom (embedParIOStructure hS D) M c X seq
    let r2 := execParIOSeqFrom D (restrictIOMem hS M) c X seq
    restrictIOMem hS r1.1 = r2.1 ∧ r1.2 = r2.2 := by
  induction seq generalizing M c X with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ rest ih =>
      simp only [execParIOSeqFrom]
      have htree : (embedParIOStructure hS D).tree c σ = embedParIOTree hS (D.tree c σ) := rfl
      rw [htree]
      have ht := execParIOTree_embedParIOTree hS M (D.tree c σ)
      dsimp only at ht
      have hrest := ih (execParIOTree M (embedParIOTree hS (D.tree c σ))).1
        (execParIOTree M (embedParIOTree hS (D.tree c σ))).2.1 (applyOp X σ)
      dsimp only at hrest
      have hc1 : (execParIOTree M (embedParIOTree hS (D.tree c σ))).2.1 =
          (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 :=
        congrArg Prod.fst ht.2.2
      have hc2 : (execParIOTree M (embedParIOTree hS (D.tree c σ))).2.2.1 =
          (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.2.1 :=
        congrArg (fun p => p.2.1) ht.2.2
      have hp2 : (execParIOTree M (embedParIOTree hS (D.tree c σ))).2.2.2 =
          (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.2.2 :=
        congrArg (fun p => p.2.2) ht.2.2
      rw [ht.1, hc1] at hrest
      rw [hc1]
      refine ⟨hrest.1, ?_⟩
      have hr21 : (execParIOSeqFrom (embedParIOStructure hS D)
            (execParIOTree M (embedParIOTree hS (D.tree c σ))).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.1 =
          (execParIOSeqFrom D (execParIOTree (restrictIOMem hS M) (D.tree c σ)).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.1 :=
        congrArg Prod.fst hrest.2
      have hr221 : (execParIOSeqFrom (embedParIOStructure hS D)
            (execParIOTree M (embedParIOTree hS (D.tree c σ))).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.1 =
          (execParIOSeqFrom D (execParIOTree (restrictIOMem hS M) (D.tree c σ)).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.1 :=
        congrArg (fun p => p.2.1) hrest.2
      have hr2221 : (execParIOSeqFrom (embedParIOStructure hS D)
            (execParIOTree M (embedParIOTree hS (D.tree c σ))).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.2.1 =
          (execParIOSeqFrom D (execParIOTree (restrictIOMem hS M) (D.tree c σ)).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.2.1 :=
        congrArg (fun p => p.2.2.1) hrest.2
      have hr2222 : (execParIOSeqFrom (embedParIOStructure hS D)
            (execParIOTree M (embedParIOTree hS (D.tree c σ))).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.2.2 =
          (execParIOSeqFrom D (execParIOTree (restrictIOMem hS M) (D.tree c σ)).1
            (execParIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 (applyOp X σ) rest).2.2.2.2 :=
        congrArg (fun p => p.2.2.2) hrest.2
      simp only [hc2, hp2, hr21, hr221, hr2221, hr2222]

theorem parIOCellChangesFrom_embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S') (c : Fin (2 ^ M_ram)) (seq : List (Op u)) :
    parIOCellChangesFrom (embedParIOStructure hS D) M c seq =
      parIOCellChangesFrom D (restrictIOMem hS M) c seq := by
  induction seq generalizing M c with
  | nil => rfl
  | cons σ rest ih =>
      simp only [parIOCellChangesFrom]
      have htree : (embedParIOStructure hS D).tree c σ = embedParIOTree hS (D.tree c σ) := rfl
      rw [htree]
      have ht := execParIOTree_embedParIOTree hS M (D.tree c σ)
      dsimp only at ht
      have hhd : Internal.hammingDist M (execParIOTree M (embedParIOTree hS (D.tree c σ))).1 =
          Internal.hammingDist (restrictIOMem hS M) (execParIOTree (restrictIOMem hS M) (D.tree c σ)).1 := by
        rw [← ht.1]
        symm
        unfold Internal.hammingDist
        refine Finset.card_bij (fun a _ => Fin.castLE hS a) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨Finset.mem_univ _, ha.2⟩
        · intro a₁ _ a₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb
          rw [Finset.mem_filter] at hb
          by_cases hlt : b.val < S
          · refine ⟨⟨b.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
          · exact False.elim (hb.2 (ht.2.1 b (by omega)).symm)
      rw [hhd, ih, ht.1, congrArg Prod.fst ht.2.2]

theorem isParIODeltaValid_embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram) (δ : ℝ)
    (M : Mem bCell S') (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    IsParIODeltaValid (embedParIOStructure hS D) δ M c X ↔
      IsParIODeltaValid D δ (restrictIOMem hS M) c X := by
  have heval : ∀ x : Fin (2 ^ u),
      (execParIOTree M ((embedParIOStructure hS D).tree c (.lookup x))).2.2.1 =
      (execParIOTree (restrictIOMem hS M) (D.tree c (.lookup x))).2.2.1 := fun x =>
    congrArg (fun p => p.2.1) (execParIOTree_embedParIOTree hS M (D.tree c (.lookup x))).2.2
  simp [IsParIODeltaValid, heval]

theorem allStepsParIODeltaValidFrom_embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram) (δ : ℝ)
    (M : Mem bCell S') (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq : List (Op u)) :
    allStepsParIODeltaValidFrom (embedParIOStructure hS D) δ M c X seq ↔
      allStepsParIODeltaValidFrom D δ (restrictIOMem hS M) c X seq := by
  induction seq generalizing M c X with
  | nil => exact isParIODeltaValid_embedParIOStructure hS D δ M c X
  | cons σ rest ih =>
      dsimp only [allStepsParIODeltaValidFrom]
      have ht := execParIOTree_embedParIOTree hS M (D.tree c σ)
      dsimp only at ht
      rw [isParIODeltaValid_embedParIOStructure hS D δ M c X, ih]
      simp [embedParIOStructure, ht.1, congrArg Prod.fst ht.2.2]

theorem correctlyExecutesParIODeltaAMQWithinAmortizedFrom_embedParIOStructure
    {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S)
    (c_init : Fin (2 ^ M_ram)) (δ : ℝ) (seq : List (Op u)) (T : ℝ) :
    CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom
      (embedParIOStructure hS D) (padIOMem hS M_init) c_init δ seq T ↔
    CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T := by
  dsimp only [CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom]
  rw [allStepsParIODeltaValidFrom_embedParIOStructure, restrictIOMem_padIOMem]
  have heq := execParIOSeqFrom_embedParIOStructure hS D (padIOMem hS M_init) c_init ∅ seq
  dsimp only at heq
  rw [restrictIOMem_padIOMem] at heq
  have hp : (execParIOSeqFrom (embedParIOStructure hS D) (padIOMem hS M_init) c_init ∅ seq).2.2.2.2 =
      (execParIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 :=
    congrArg (fun p => p.2.2.2) heq.2
  rw [hp]

theorem isParIOGoodOnInserts_embedParIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S)
    (c_init : Fin (2 ^ M_ram)) (ws : List ℕ) (δ : ℝ) (maxChanges : ℕ)
    (ks : List (Fin (2 ^ u)))
    (hgood : IsParIOGoodOnInserts D M_init c_init ws δ maxChanges ks) :
    IsParIOGoodOnInserts (embedParIOStructure hS D) (padIOMem hS M_init) c_init
      ws δ maxChanges ks := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have hstep := hgood.1 t ht
    have hseq := execParIOSeqFrom_embedParIOStructure hS D (padIOMem hS M_init) c_init ∅
      ((ks.take t).map Op.insert)
    dsimp only at hseq hstep ⊢
    rw [restrictIOMem_padIOMem] at hseq
    refine ⟨?_, fun x => ?_⟩
    · rw [isParIODeltaValid_embedParIOStructure, hseq.1, congrArg Prod.fst hseq.2]
      exact hstep.1
    · rw [congrArg Prod.fst hseq.2]
      exact embedParIOTree_roundWidths hS _ (hstep.2 x)
  · rw [parIOCellChangesFrom_embedParIOStructure, restrictIOMem_padIOMem]
    exact hgood.2

/-! ## 3. Parallel Cache-Determined Structures & Online Players -/

/-- Parallel cache-determined `(ws, B, ρ)`-structure over `S` external `bCell`-bit cells
and active sub-universe `U ⊆ Fin (2 ^ u)`. -/
structure ParCacheStruct (u bCell S : ℕ) (ws : List ℕ) (B : ℕ) (ρ : ℝ)
    (U : Finset (Fin (2 ^ u))) where
  numCache : ℕ
  hNumPos : 0 < numCache
  hNumLe : numCache ≤ 2 ^ B
  active : Fin numCache → Finset (Fin (2 ^ u))
  hActiveSub : ∀ v, active v ⊆ U
  hActiveCard : ∀ v, ρ * (U.card : ℝ) ≤ ((active v).card : ℝ)
  rtree : Fin numCache → Fin (2 ^ u) → ParROTree bCell S
  hWidths : ∀ v, ∀ x ∈ active v, (rtree v x).HasRoundWidths ws

/-- `(N, Λ)`-validity of `(M, v)` for set `X` in `ParCacheStruct`. -/
def ParCacheStruct.IsValidState {u bCell S B : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S ws B ρ U)
    (N : ℕ) (Λ : ℝ) (X : Finset (Fin (2 ^ u))) (M : Mem bCell S) (v : Fin st.numCache) : Prop :=
  (∀ x ∈ X ∩ st.active v, (st.rtree v x).eval M = true) ∧
  ((((st.active v).filter (fun x => (st.rtree v x).eval M = true)).card : ℝ) ≤ Λ * (N : ℝ))

/-- Collapse a `0 :: rest` `ParCacheStruct` directly to `rest` with zero loss. -/
def ParCacheStruct.collapseZeroHead {u bCell S B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S (0 :: rest) B ρ U) :
    ParCacheStruct u bCell S rest B ρ U where
  numCache := st.numCache
  hNumPos := st.hNumPos
  hNumLe := st.hNumLe
  active := st.active
  hActiveSub := st.hActiveSub
  hActiveCard := st.hActiveCard
  rtree v x := (st.rtree v x).collapseZeroHead
  hWidths v x hx := ParROTree.collapseZeroHead_roundWidths _ (st.hWidths v x hx)

theorem ParCacheStruct.collapseZeroHead_isValidState {u bCell S B N : ℕ} {rest : List ℕ}
    {ρ Λ : ℝ} {U X : Finset (Fin (2 ^ u))}
    (st : ParCacheStruct u bCell S (0 :: rest) B ρ U) (M : Mem bCell S) (v : Fin st.numCache) :
    st.collapseZeroHead.IsValidState N Λ X M v ↔ st.IsValidState N Λ X M v := by
  have heval : ∀ x ∈ st.active v, (st.collapseZeroHead.rtree v x).eval M = (st.rtree v x).eval M :=
    fun x hx => ParROTree.collapseZeroHead_eval M (st.rtree v x) (st.hWidths v x hx)
  dsimp only [ParCacheStruct.IsValidState, ParCacheStruct.collapseZeroHead] at heval ⊢
  constructor <;> intro ⟨h1, h2⟩
  · refine ⟨fun x hx => ?_, ?_⟩
    · rw [← heval x (Finset.mem_inter.mp hx).2]; exact h1 x hx
    · have hf : (st.active v).filter (fun x => (st.rtree v x).eval M = true) =
          (st.active v).filter (fun x => (st.rtree v x).collapseZeroHead.eval M = true) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, (heval x hx).symm ▸ h⟩, fun ⟨hx, h⟩ => ⟨hx, heval x hx ▸ h⟩⟩
      rwa [hf]
  · refine ⟨fun x hx => ?_, ?_⟩
    · rw [heval x (Finset.mem_inter.mp hx).2]; exact h1 x hx
    · have hf : (st.active v).filter (fun x => (st.rtree v x).collapseZeroHead.eval M = true) =
          (st.active v).filter (fun x => (st.rtree v x).eval M = true) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, heval x hx ▸ h⟩, fun ⟨hx, h⟩ => ⟨hx, (heval x hx).symm ▸ h⟩⟩
      rwa [hf]

/-- Root-pad a `(w₁ + 1) :: rest` `ParCacheStruct` so every active key has nonempty Round-1
address list of length `1 ≤ |rootAddrs| ≤ w₁ + 1`. -/
def ParCacheStruct.padRoot {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U) :
    ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U where
  numCache := st.numCache
  hNumPos := st.hNumPos
  hNumLe := st.hNumLe
  active := st.active
  hActiveSub := st.hActiveSub
  hActiveCard := st.hActiveCard
  rtree v x := (st.rtree v x).padRoot hS
  hWidths v x hx := ParROTree.padRoot_roundWidths hS _ (st.hWidths v x hx)

theorem ParCacheStruct.padRoot_isRootNonempty {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U) (v : Fin st.numCache) (x : Fin (2 ^ u)) :
    ((st.padRoot hS).rtree v x).IsRootNonempty :=
  ParROTree.padRoot_isRootNonempty hS (st.rtree v x)

theorem ParCacheStruct.padRoot_isValidState {u bCell S w₁ B N : ℕ} {rest : List ℕ}
    {ρ Λ : ℝ} {U X : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U) (M : Mem bCell S) (v : Fin st.numCache) :
    (st.padRoot hS).IsValidState N Λ X M v ↔ st.IsValidState N Λ X M v := by
  simp [ParCacheStruct.IsValidState, ParCacheStruct.padRoot, ParROTree.padRoot_eval]

/-- Round-1 address set `A(v, x)` of key `x` at snapshot `v`. -/
def ParCacheStruct.addrSet {u bCell S B : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S ws B ρ U)
    (v : Fin st.numCache) (x : Fin (2 ^ u)) : Finset (Fin S) :=
  (st.rtree v x).rootAddrSet

/-- Round-1 overlap set `{x ∈ active(v) ∩ active(v₀) : A(v, x) ∩ A(v₀, x) ≠ ∅}`. -/
noncomputable def ParCacheStruct.probeOverlap {u bCell S B : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S ws B ρ U)
    (v v₀ : Fin st.numCache) : Finset (Fin (2 ^ u)) :=
  (st.active v ∩ st.active v₀).filter (fun x => (st.addrSet v x ∩ st.addrSet v₀ x).Nonempty)

theorem ParCacheStruct.probeOverlap_comm {u bCell S B : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S ws B ρ U)
    (v₁ v₂ : Fin st.numCache) :
    st.probeOverlap v₁ v₂ = st.probeOverlap v₂ v₁ := by
  ext x
  simp only [ParCacheStruct.probeOverlap, Finset.mem_filter, Finset.mem_inter]
  constructor <;> rintro ⟨⟨h1, h2⟩, hne⟩
  · exact ⟨⟨h2, h1⟩, by rwa [Finset.inter_comm]⟩
  · exact ⟨⟨h2, h1⟩, by rwa [Finset.inter_comm]⟩

/-- Deterministic online batch player for `ParCacheStruct` (mirrors `DecOnlinePlayer`). -/
structure ParOnlinePlayer {u bCell S B : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (st : ParCacheStruct u bCell S ws B ρ U)
    (X_init : Finset (Fin (2 ^ u))) (N' : ℕ)
    (M_init : Mem bCell S) (v_init : Fin st.numCache) where
  step : (H : List (Batch u)) → Mem bCell S × Fin st.numCache → Batch u →
    Mem bCell S × Fin st.numCache

def ParOnlinePlayer.run {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) :
    List (Batch u) → Mem bCell S × Fin st.numCache × ℕ
  | [] => (M_init, v_init, 0)
  | b :: rest =>
      let prev := P.run rest
      let nxt := P.step rest.reverse (prev.1, prev.2.1) b
      (nxt.1, nxt.2, prev.2.2 + Internal.hammingDist prev.1 nxt.1)

def ParOnlinePlayer.memOf {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Mem bCell S :=
  (P.run H.reverse).1

def ParOnlinePlayer.cacheOf {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Fin st.numCache :=
  (P.run H.reverse).2.1

def ParOnlinePlayer.totalCost {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : ℕ :=
  (P.run H.reverse).2.2

theorem ParOnlinePlayer.run_snoc {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) (b : Batch u) :
    P.run (H ++ [b]).reverse =
      let prev := P.run H.reverse
      let nxt := P.step H (prev.1, prev.2.1) b
      (nxt.1, nxt.2, prev.2.2 + Internal.hammingDist prev.1 nxt.1) := by
  simp [ParOnlinePlayer.run]

theorem ParOnlinePlayer.totalCost_snoc {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) (b : Batch u) :
    P.totalCost (H ++ [b]) = P.totalCost H + Internal.hammingDist (P.memOf H) (P.memOf (H ++ [b])) := by
  simp only [ParOnlinePlayer.totalCost, ParOnlinePlayer.memOf, ParOnlinePlayer.run_snoc]

theorem ParOnlinePlayer.memOf_nil {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) : P.memOf [] = M_init := rfl

theorem ParOnlinePlayer.cacheOf_nil {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) : P.cacheOf [] = v_init := rfl

theorem ParOnlinePlayer.totalCost_nil {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) : P.totalCost [] = 0 := rfl

theorem ParOnlinePlayer.hammingDist_le_totalCost {u bCell S B N' : ℕ} {ws : List ℕ} {ρ : ℝ}
    {U X_init : Finset (Fin (2 ^ u))} {st : ParCacheStruct u bCell S ws B ρ U}
    {M_init : Mem bCell S} {v_init : Fin st.numCache}
    (P : ParOnlinePlayer st X_init N' M_init v_init) :
    ∀ H : List (Batch u), Internal.hammingDist M_init (P.memOf H) ≤ P.totalCost H := by
  intro H
  induction H using List.reverseRecOn with
  | nil => simp [ParOnlinePlayer.memOf, ParOnlinePlayer.totalCost, ParOnlinePlayer.run, Internal.hammingDist_self]
  | append_singleton H b ih =>
      rw [P.totalCost_snoc]
      exact le_trans (Internal.hammingDist_triangle M_init (P.memOf H) (P.memOf (H ++ [b])))
        (Nat.add_le_add_right ih _)

end CellProbeMembership.Parallel
